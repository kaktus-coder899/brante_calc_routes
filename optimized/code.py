#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Brante route planner — локальный планировщик маршрутов с ОДНИМ ОБЯЗАТЕЛЬНЫМ достижением.

Лексикографическая оптимизация (CP-SAT), три уровня строго по порядку, без взвешенных сумм:
  №1 (абсолютный): получить обязательное достижение (жёсткое ограничение).
  №2: среди таких маршрутов — максимум остальных достижений (обязательное в подсчёт не входит).
  №3: среди маршрутов с этим максимумом — минимум решений игрока (событий с выбором;
      события с единственным решением «Продолжить» в длину не входят).
Если обязательное достижение недостижимо — программа сообщает об этом, объясняет причину
и маршрут НЕ выдаёт.

Модель (условия событий и решений, эффекты, пределы характеристик) извлекается из собранной
BranteCalculatorWPF.dll прямо из IL-кода выражений калькулятора. Итоговый маршрут проверяется
(1) независимым симулятором правил (порядок как в GetNextEvent калькулятора) и
(2) реальным кодом калькулятора (консольная сборка из ваших исходников; нужен .NET SDK).

Установка:   pip install ortools dnfile dncil
Запуск:      cmd /c "python -X utf8 code.py > code_out.txt"
             (вопросы и ход расчёта выводятся в консоль, результат — в code_out.txt)
Параметры (все необязательные):
  --input файл.txt      список ещё не полученных достижений (по умолчанию achievements.txt рядом)
  --mandatory "Название" обязательное достижение (иначе будет вопрос в консоли)
  --path ПД|ПБ|ПС        зафиксировать путь (по умолчанию — по метке обязательного достижения)
  --time СЕК             лимит времени уровня 2 (максимум достижений) на один путь (по умолчанию 900)
  --time-length СЕК      лимит времени уровня 3 (кратчайший маршрут) на один путь (по умолчанию 300)
  --workers N            число потоков CP-SAT (по умолчанию — число ядер)
  --explain none|fast|full  объяснение невключённых достижений (по умолчанию fast)
  --no-verify            не запускать проверку кодом калькулятора
  --list                 только показать список достижений
  --two-battles          разрешить два варианта «Битвы за Анизотти» подряд (по умолчанию запрещено)
"""
import os
import re
import sys
import json
import time
import shutil
import subprocess
import collections
import traceback


try:
    sys.stdout.reconfigure(line_buffering=True)
except Exception:
    pass


def eprint(*a):
    print(*a, file=sys.stderr)
    sys.stderr.flush()


def die(msg, code=2):
    eprint(msg)
    sys.exit(code)


try:
    from ortools.sat.python import cp_model
    import dnfile
    from dncil.cil.body import CilMethodBody
    from dncil.cil.body.reader import CilMethodBodyReaderBytes
    from dncil.clr.token import Token
except ImportError as _e:
    die("Не хватает библиотек (%s).\nУстановите:  pip install ortools dnfile dncil" % _e)

ROOT = os.path.dirname(os.path.abspath(__file__))
PATH_TAGS = {"ПД": "PathOfTheNobleman", "ПБ": "PathOfTheLotless", "ПС": "PathOfThePriest"}
PATH_NAMES = {v: k for k, v in PATH_TAGS.items()}
BATTLE_EVENT = "EVENTS_REVOLT_GENERAL_THE_BATTLE_FOR_ANIZOTTE"
SKIP_DIRS = {".git", "node_modules", "obj", ".verify_harness", "__pycache__", ".vs"}
BATTLE_ONE = True   # правило: за прохождение возможен только один вариант «Битвы за Анизотти» (--two-battles отключает)


# ======================================================================================
# 1. ПОИСК ФАЙЛОВ ПРОЕКТА ОТНОСИТЕЛЬНО РАСПОЛОЖЕНИЯ СКРИПТА
# ======================================================================================
def walk_files(root, maxdepth=7):
    base = root.rstrip(os.sep).count(os.sep)
    for dp, dn, fn in os.walk(root):
        if dp.count(os.sep) - base >= maxdepth:
            dn[:] = []
        dn[:] = [d for d in dn if d not in SKIP_DIRS]
        for f in fn:
            yield os.path.join(dp, f)


def find_dll():
    def scan():
        return [p for p in walk_files(ROOT) if os.path.basename(p).lower() == "brantecalculatorwpf.dll"]
    cands = scan()
    if not cands:
        # попытка собрать проект (Windows; .NET SDK есть, раз приложение собирается)
        proj = [p for p in walk_files(ROOT) if p.lower().endswith("brantecalculatorwpf.csproj")]
        if proj and shutil.which("dotnet"):
            eprint("DLL не найдена — собираю проект: dotnet build -c Release ...")
            subprocess.run(["dotnet", "build", proj[0], "-c", "Release", "-v", "q"], cwd=os.path.dirname(proj[0]))
            cands = scan()
    if not cands:
        return None
    cands.sort(key=lambda p: -os.path.getmtime(p))
    return cands[0]


def find_source_dir():
    for p in walk_files(ROOT):
        if os.path.basename(p) == "Storage.cs" and os.path.basename(os.path.dirname(p)) == "Entities":
            d = os.path.dirname(os.path.dirname(p))
            if os.path.isfile(os.path.join(d, "MainWindow.xaml.cs")):
                return d
    return None


def find_loc_json():
    best = None
    for p in walk_files(ROOT):
        if not p.lower().endswith(".json"):
            continue
        b = os.path.basename(p)
        if b in ("Русский.json", "Russian.json"):
            return p
        try:
            if os.path.getsize(p) > 50000 and best is None:
                with open(p, "rb") as f:
                    head = f.read(3000000)
                if b"EVENTS_CHILDHOOD_BIRTH" in head and re.search("[\u0410-\u044f]".encode("utf-8"), head):
                    best = p
        except OSError:
            pass
    return best


# ======================================================================================
# 2. IL-СЛОЙ: чтение методов DLL
# ======================================================================================
PE = MD = RAW = None


def S(x):
    return x.value.decode() if hasattr(x, "value") and isinstance(x.value, bytes) else str(x)


def init_il(path):
    global PE, MD, RAW
    PE = dnfile.dnPE(path)
    MD = PE.net.mdtables
    RAW = PE.__data__


def resolve(op):
    try:
        t = op if isinstance(op, Token) else Token(op)
        tb, rid = t.table, t.rid
        if tb == 0x70:
            return '"' + PE.net.user_strings.get(rid).value + '"'
        if tb == 0x0A:
            r = MD.MemberRef.rows[rid - 1]
            p = r.Class.row
            return "%s::%s" % (S(getattr(p, "TypeName", "")), S(r.Name))
        if tb == 0x06:
            return "M%d:%s" % (rid, S(MD.MethodDef.rows[rid - 1].Name))
        if tb == 0x04:
            return "F%d:%s" % (rid, S(MD.Field.rows[rid - 1].Name))
        if tb == 0x2B:
            r = MD.MethodSpec.rows[rid - 1]
            return "spec " + S(r.Method.row.Name)
        if tb == 0x02:
            return "T:" + S(MD.TypeDef.rows[rid - 1].TypeName)
        if tb == 0x01:
            return "T:" + S(MD.TypeRef.rows[rid - 1].TypeName)
        return hex(t.value)
    except Exception:
        return "?%s" % (op,)


def dis(rid):
    row = MD.MethodDef.rows[rid - 1]
    off = PE.get_offset_from_rva(row.Rva)
    body = CilMethodBody(CilMethodBodyReaderBytes(RAW[off:off + 400000]))
    out = []
    for i in body.instructions:
        op = i.operand
        s = str(i.opcode.name)
        if op is not None:
            if hasattr(op, "table") or isinstance(op, Token):
                s += " " + resolve(op)
            else:
                s += " " + str(op)
        out.append("%05x %s" % (i.offset, s))
    return out


def find_methods(typename, mname):
    res = []
    for t in MD.TypeDef:
        if S(t.TypeName) == typename:
            for m in t.MethodList:
                if S(m.row.Name) == mname:
                    res.append(MD.MethodDef.rows.index(m.row) + 1)
    return res


def parse_ops(rid):
    out = []
    for x in dis(rid):
        p = x.split(" ", 2)
        out.append((p[1], p[2] if len(p) > 2 else ""))
    return out


def cval_il(op, arg):
    if op == "ldc.i4.m1":
        return -1
    m = re.match(r"ldc\.i4\.(\d)$", op)
    if m:
        return int(m.group(1))
    if op in ("ldc.i4", "ldc.i4.s"):
        return int(arg)
    return None


BIN = {"Equal", "NotEqual", "GreaterThanOrEqual", "LessThanOrEqual", "LessThan", "GreaterThan", "AndAlso", "OrElse"}


def sym_run(rid, init_stack=None, handlers=None):
    """символьное выполнение IL, строящего деревья выражений и билдеры событий"""
    st = list(init_stack or [])
    for op, arg in parse_ops(rid):
        v = cval_il(op, arg)
        if v is not None:
            st.append(("int", v))
            continue
        if op in ("nop", "castclass", "br.s", "brtrue.s"):
            if op == "brtrue.s":
                st.pop()
            continue
        if op == "ldnull":
            st.append(None)
            continue
        if op in ("ldarg.0", "ldarg.1"):
            st.append(("arg", op[-1]))
            continue
        if op == "ldtoken":
            st.append(("tok", arg))
            continue
        if op == "ldstr":
            st.append(("str", arg.strip('"')))
            continue
        if op == "box":
            continue
        if op == "dup":
            st.append(st[-1])
            continue
        if op == "pop":
            st.pop()
            continue
        if op == "ldsfld":
            r = handlers["__ldsfld"](arg) if handlers and "__ldsfld" in handlers else None
            st.append(r if r is not None else ("sfld", arg))
            continue
        if op == "stsfld":
            v = st.pop()
            if handlers and "__stsfld" in handlers:
                handlers["__stsfld"](arg, v)
            continue
        if op == "ldftn":
            st.append(("ftn", arg))
            continue
        if op == "newarr":
            st.pop()
            st.append(("arr", []))
            continue
        if op == "stelem.ref":
            val = st.pop()
            st.pop()
            arr = st.pop()
            arr[1].append(val)
            continue
        if op == "ret":
            break
        if op in ("call", "callvirt", "newobj"):
            a = re.sub(r"^M\d+:", "", arg)
            if a == "MethodBase::GetMethodFromHandle":
                t = st.pop()
                if isinstance(t, tuple) and isinstance(t[1], str) and t[1].startswith("0x1b"):
                    t = st.pop()
                st.append(("mi", t[1]))
                continue
            if a == "FieldInfo::GetFieldFromHandle":
                t = st.pop()
                st.append(("fi", t[1]))
                continue
            if a == "Type::GetTypeFromHandle":
                t = st.pop()
                st.append(("type", t[1]))
                continue
            if a == "spec Empty":
                st.append(("arr", []))
                continue
            if a == "Expression::Constant":
                st.pop()
                val = st.pop()
                st.append(("const", val))
                continue
            if a == "Expression::Property":
                mi = st.pop()
                inst = st.pop()
                st.append(("prop", mi[1], inst))
                continue
            if a == "Expression::Field":
                fi = st.pop()
                inst = st.pop()
                st.append(("field", fi[1], inst))
                continue
            if a == "Expression::Call":
                args = st.pop()
                mi = st.pop()
                inst = st.pop()
                st.append(("call", mi[1], inst, args[1]))
                continue
            m = re.match(r"Expression::(\w+)$", a)
            if m and m.group(1) in BIN:
                if m.group(1) in ("AndAlso", "OrElse"):
                    r = st.pop()
                    l = st.pop()
                    st.append(("bin", m.group(1), l, r, None))
                    continue
                mi = st.pop()
                st.pop()
                r = st.pop()
                l = st.pop()
                st.append(("bin", m.group(1), l, r, mi))
                continue
            if a == "Expression::Not":
                st.append(("not", st.pop()))
                continue
            if a == "spec Lambda":
                st.pop()
                body = st.pop()
                st.append(("lambda", body))
                continue
            if handlers:
                hk = handlers.get(arg) or handlers.get(a)
                if hk:
                    hk(st, None, arg)
                    continue
            raise Exception("необработанная инструкция %s %s" % (op, arg))
        raise Exception("необработанный опкод %s %s" % (op, arg))
    return st


def extract_events():
    """InitializeEvents -> события, решения, условия, последствия (деревья выражений)"""
    events, store, fieldmap = [], {}, {}

    def rid_of(arg):
        return int(re.match(r"M(\d+):", arg).group(1))

    def decision_handlers(dec):
        def mk(kind):
            def h(st, log, arg):
                lam = st.pop()
                b = st.pop()
                dec[kind].append(lam[1])
                st.append(b)
            return h
        return {"WithRequirement": mk("reqs"), "WithConsequence": mk("cons"), "WithHiddenConsequence": mk("hcons")}

    def ctor_delegate(st, log, arg):
        f = st.pop()
        st.pop()
        st.append(("delegate", rid_of(f[1])))

    def ctor1(st, log, arg):
        n = st.pop()
        st.append(("evb", {"name": n[1], "vt": False, "vreq": [], "hreq": [], "decs": []}))

    def ctor2(st, log, arg):
        vt = st.pop()
        n = st.pop()
        st.append(("evb", {"name": n[1], "vt": bool(vt[1]), "vreq": [], "hreq": [], "decs": []}))

    def wreq(st, log, arg):
        lam = st.pop()
        e = st.pop()
        e[1]["vreq"].append(lam[1])
        st.append(e)

    def whreq(st, log, arg):
        lam = st.pop()
        e = st.pop()
        e[1]["hreq"].append(lam[1])
        st.append(e)

    def wdec(st, log, arg):
        d = st.pop()
        n = st.pop()
        e = st.pop()
        dec = {"name": n[1], "reqs": [], "cons": [], "hcons": []}
        sym_run(d[1], None, decision_handlers(dec))
        e[1]["decs"].append(dec)
        st.append(e)

    def build(st, log, arg):
        e = st.pop()
        st.append(("event", e[1]))

    def getev(st, log, arg):
        st.append(("list",))

    def addev(st, log, arg):
        item = st.pop()
        st.pop()
        events.append(item[1])

    H = {"::.ctor": ctor_delegate, "WithDecision": wdec, "Build": build, "get_Events": getev, "::Add": addev,
         "WithRequirement": wreq, "WithHiddenRequirement": whreq}
    ids = {}
    for t in MD.TypeDef:
        if S(t.TypeName) == "EventBuilder":
            for m in t.MethodList:
                if S(m.row.Name) == ".ctor":
                    ids[MD.MethodDef.rows.index(m.row) + 1] = len(ids)
    for rid, k in ids.items():
        H["M%d:.ctor" % rid] = ctor1 if k == 0 else ctor2

    def _st(arg, v):
        if isinstance(v, tuple) and v and v[0] == "event":
            store[arg] = v
            fieldmap[arg] = v[1]["name"]
    H["__stsfld"] = _st
    H["__ldsfld"] = lambda arg: store.get(arg)
    init = find_methods("Storage", "InitializeEvents")
    if not init:
        raise Exception("в DLL не найден метод Storage.InitializeEvents")
    sym_run(init[0], None, H)
    idx = {}
    for k, v in store.items():
        for i, ev in enumerate(events):
            if ev is v[1]:
                idx[k] = i
    return {"events": events, "fieldmap": fieldmap, "fieldidx": idx}


def parse_key_props(method_name):
    """InitializeFlags / InitializeCharacters: ключ локализации -> имя свойства (+ последнее int перед set_)"""
    res = []
    rids = find_methods("Storage", method_name)
    if not rids:
        return res
    name = None
    val = None
    for op, arg in parse_ops(rids[0]):
        if op == "ldstr":
            name = arg.strip('"')
        v = cval_il(op, arg)
        if v is not None:
            val = v
        if op == "call" and "set_" in arg and name:
            res.append((arg.split("set_")[1], name, val))
            name = None
    return res


def load_raw_model(dll):
    st = os.stat(dll)
    cache = os.path.join(ROOT, ".brante_model_cache.json")
    sig = [os.path.basename(dll), st.st_size, int(st.st_mtime)]
    if os.path.isfile(cache):
        try:
            c = json.load(open(cache, encoding="utf-8"))
            if c.get("sig") == sig:
                return c["data"]
        except Exception:
            pass
    eprint("Извлекаю модель игры из IL калькулятора (один раз, результат кэшируется)...")
    data = extract_events()
    data = json.loads(json.dumps(data, default=str))
    data["flags"] = parse_key_props("InitializeFlags")
    data["chars"] = parse_key_props("InitializeCharacters")
    try:
        json.dump({"sig": sig, "data": data}, open(cache, "w", encoding="utf-8"))
    except OSError:
        pass
    return data


# ======================================================================================
# 3. МОДЕЛЬ ИГРЫ (характеристики, условия, эффекты, симулятор порядка событий)
# ======================================================================================
STATS = {  # имя: (старт, мин, макс) — значения из Storage.InitializeStats
    "Willpower": (0, -10, 30), "Deaths": (0, 0, 4), "Reputation": (3, 0, 10), "Wealth": (5, 0, 10), "Unity": (7, 0, 10),
    "Order": (8, 0, 10), "WealthOfMagra": (6, 0, 10), "Power": (-4, -5, 5), "Church": (-4, -5, 5),
    "Diplomacy": (0, 0, 20), "Valor": (0, 0, 20), "Theology": (0, 0, 20), "Eloquence": (0, 0, 20),
    "Manipulation": (0, 0, 20), "Scheming": (0, 0, 20),
    "Determination": (0, 0, 10), "Perception": (0, 0, 10), "Nobility": (0, 0, 10), "Ingenuity": (0, 0, 10),
    "Spirituality": (0, 0, 10),
    "Career": (4, 0, 10), "Justice": (4, 0, 10), "Inquisition": (4, 0, 10), "Tolerance": (4, 0, 10),
    "Unrest": (4, 0, 10), "Network": (4, 0, 10),
    "Revolt": (0, 0, 10), "Troops": (0, 0, 3), "Nobles": (0, 0, 3), "Clergy": (0, 0, 3), "CommonFolk": (0, 0, 3)}
LINKS = {"Determination": ["Eloquence", "Valor", "Scheming"], "Perception": ["Diplomacy", "Manipulation", "Theology"],
         "Nobility": ["Diplomacy", "Valor"], "Ingenuity": ["Manipulation", "Scheming"],
         "Spirituality": ["Eloquence", "Theology"]}
CHARS = {}          # имя -> стартовое отношение (из IL)
FLAGS = []          # имена свойств-флагов
FLAGKEY = {}        # ключ локализации FLAG_* -> свойство
CHARKEY = {}        # ключ локализации CHARACTER_* -> свойство
EVFIELDIDX = {}
EVS = []
MI = {}
LOC = {}
RS = set()
RR = set()
RT = set()
RF = set()


def mid(s):
    m = re.match(r"M(\d+):", s)
    return int(m.group(1)) if m else None


def pn(s):
    return s.split(":", 1)[1].replace("get_", "")


def ru(k):
    return LOC.get(k, k)


CMP = {"op_GreaterThanOrEqual": lambda a, b: a >= b, "op_LessThanOrEqual": lambda a, b: a <= b,
       "op_LessThan": lambda a, b: a < b, "op_GreaterThan": lambda a, b: a > b,
       "op_Equality": lambda a, b: a == b, "op_Inequality": lambda a, b: a != b}


def cval(n):
    if n is None:
        return None
    if n[0] == "const":
        return None if n[1] is None else n[1][1]
    if n[0] == "field":
        return n[1].split(":", 1)[1]
    raise Exception("val " + str(n))


def comp(n):
    k = n[0]
    if k == "not":
        f = comp(n[1])
        return lambda S_: not f(S_)
    if k == "bin":
        op = n[1]
        if op in ("AndAlso", "OrElse"):
            a, b = comp(n[2]), comp(n[3])
            return (lambda S_: a(S_) and b(S_)) if op == "AndAlso" else (lambda S_: a(S_) or b(S_))
        ty, name = MI[mid(n[4][1])]
        left = n[2]
        right = cval(n[3])
        f = CMP[name]
        if ty == "Stat":
            nm = pn(left[1])
            return lambda S_: f(S_.stats[nm], right)
        if ty == "Character":
            nm = pn(left[1])
            if name in ("op_Equality", "op_Inequality"):
                return lambda S_: f(S_.status[nm], right)
            return lambda S_: f(S_.rel[nm], right)
        if ty == "Flag":
            nm = pn(left[1])
            r = bool(right)
            return lambda S_: f(S_.flags[nm], r)
        raise Exception("bin type " + ty)
    if k == "prop" and pn(n[1]) == "HasPassed":
        ev = EVFIELDIDX[n[2][1]]
        return lambda S_: ev in S_.passed
    raise Exception("expr " + str(n)[:100])


def comp_cons(n):
    ty, name = MI[mid(n[1])] if n[1].startswith("M") else ("?", n[1])
    if ty == "Stat" and name == "Add":
        return ("stat", pn(n[2][1]), cval(n[3][0]))
    if ty == "Character" and name == "Add":
        return ("rel", pn(n[2][1]), cval(n[3][0]))
    if ty == "Character" and name == "Set":
        return ("status", pn(n[2][1]), cval(n[3][0]))
    if ty == "Flag" and name == "Check":
        return ("flag", pn(n[2][1]))
    return ("noop", name)


class State:
    __slots__ = ("stats", "rel", "status", "flags", "passed")

    def __init__(s):
        s.stats = {k: v[0] for k, v in STATS.items()}
        s.rel = dict(CHARS)
        s.status = {k: None for k in CHARS}
        s.flags = {f: False for f in FLAGS}
        s.passed = set()

    def copy(s):
        t = State.__new__(State)
        t.stats = dict(s.stats)
        t.rel = dict(s.rel)
        t.status = dict(s.status)
        t.flags = dict(s.flags)
        t.passed = set(s.passed)
        return t

    def apply(s, c):
        k = c[0]
        if k == "stat":
            nm, d = c[1], c[2]
            for t in [nm] + LINKS.get(nm, []):
                lo, hi = STATS[t][1], STATS[t][2]
                s.stats[t] = max(lo, min(hi, s.stats[t] + d))
        elif k == "rel":
            s.rel[c[1]] = max(-5, min(5, s.rel[c[1]] + c[2]))
        elif k == "status":
            s.status[c[1]] = c[2]
        elif k == "flag":
            s.flags[c[1]] = True


class Ev:
    pass


def build_model(raw, loc_path):
    global EVS, EVFIELDIDX, MI, LOC, CHARS, FLAGS, FLAGKEY, CHARKEY
    MI = {}
    for t in MD.TypeDef:
        for m in t.MethodList:
            MI[MD.MethodDef.rows.index(m.row) + 1] = (S(t.TypeName), S(m.row.Name))
    EVFIELDIDX = raw["fieldidx"]
    FLAGS = [p for p, k, v in raw["flags"]]
    FLAGKEY = {k: p for p, k, v in raw["flags"]}
    CHARS = {p: (v if v is not None else 0) for p, k, v in raw["chars"]}
    CHARKEY = {k: p for p, k, v in raw["chars"]}
    LOC = {}
    if loc_path:
        try:
            LOC = json.load(open(loc_path, encoding="utf-8-sig"))
        except Exception as e:
            eprint("Предупреждение: не удалось прочитать локализацию %s: %s" % (loc_path, e))
    EVS = []
    for i, e in enumerate(raw["events"]):
        o = Ev()
        o.i = i
        o.name = e["name"]
        o.vt = e["vt"]
        o.reqs_raw = e["vreq"] + e["hreq"]
        o.reqs = [comp(x) for x in o.reqs_raw]
        o.decs = []
        for d in e["decs"]:
            dd = Ev()
            dd.name = d["name"]
            dd.reqs_raw = d["reqs"]
            dd.reqs = [comp(x) for x in d["reqs"]]
            dd.cons = [comp_cons(x) for x in d["cons"] + d["hcons"]]
            dd.ev = o
            o.decs.append(dd)
        EVS.append(o)
    RS.clear(); RR.clear(); RT.clear(); RF.clear()

    def scan(n):
        k = n[0]
        if k == "not":
            scan(n[1])
        elif k == "bin":
            if n[1] in ("AndAlso", "OrElse"):
                scan(n[2]); scan(n[3])
            else:
                ty, name = MI[mid(n[4][1])]
                l = pn(n[2][1])
                if ty == "Stat":
                    RS.add(l)
                elif ty == "Flag":
                    RF.add(l)
                elif name in ("op_Equality", "op_Inequality"):
                    RT.add(l)
                else:
                    RR.add(l)
    for e in EVS:
        for r in e.reqs_raw:
            scan(r)
        for d in e.decs:
            for r in d.reqs_raw:
                scan(r)


def avail(e, S_):
    return e.i not in S_.passed and all(r(S_) for r in e.reqs)


def next_event(S_):
    """точная копия MainWindow.GetNextEvent: сначала опциональные по порядку списка, затем линейные"""
    for e in EVS:
        if e.i not in S_.passed and e.vt and avail(e, S_):
            return e
    for e in EVS:
        if e.i in S_.passed or e.vt:
            continue
        if not avail(e, S_):
            S_.passed.add(e.i)
        else:
            return e
    return None


def dec_ok(d, S_):
    return all(r(S_) for r in d.reqs)


def choose(S_, d):
    for c in d.cons:
        S_.apply(c)
    S_.passed.add(d.ev.i)


def pp(n):
    k = n[0]
    if k == "not":
        return "НЕ(" + pp(n[1]) + ")"
    if k == "bin":
        if n[1] in ("AndAlso", "OrElse"):
            return "(" + pp(n[2]) + (" И " if n[1] == "AndAlso" else " ИЛИ ") + pp(n[3]) + ")"
        ty, name = MI[mid(n[4][1])]
        sym = {"op_GreaterThanOrEqual": ">=", "op_LessThanOrEqual": "<=", "op_LessThan": "<", "op_GreaterThan": ">",
               "op_Equality": "==", "op_Inequality": "!="}[name]
        r = cval(n[3])
        l = pn(n[2][1])
        if ty == "Flag":
            return ("" if (r and sym == "==") or (not r and sym == "!=") else "НЕ ") + "флаг " + l
        if ty == "Character" and name in ("op_Equality", "op_Inequality"):
            return "статус %s %s %s" % (l, sym, r)
        return "%s %s %s" % (l, sym, r)
    if k == "prop":
        return "пройдено %s" % EVS[EVFIELDIDX[n[2][1]]].name
    return str(n)


# ======================================================================================
# 4. CP-SAT МОДЕЛЬ ПРОХОЖДЕНИЯ
# ======================================================================================
def L_not(a):
    return (not a) if isinstance(a, bool) else a.Not()


class CP:
    def __init__(self, path_flag, extra_flags=(), extra_rel=(), K=3):
        self.K = K
        self.m = cp_model.CpModel()
        self.path_flag = path_flag
        self.fixed = {f: False for f in PATH_NAMES if f != path_flag}
        self.stats = set(RS) | {"Deaths"}
        self.rels = set(RR) | set(extra_rel)
        self.statuses = set(RT)
        self.flags = (set(RF) | set(extra_flags) | {path_flag, "TrueDeath"}) - set(self.fixed)
        codes = {None: 0}

        def reg(v):
            if v not in codes:
                codes[v] = len(codes)
        for e in EVS:
            for d in e.decs:
                for c in d.cons:
                    if c[0] == "status":
                        reg(c[2])

        def scan(n):
            if not isinstance(n, list) or not n:
                return
            if n[0] == "bin" and n[1] not in ("AndAlso", "OrElse"):
                ty, nm = MI[mid(n[4][1])]
                if ty == "Character" and nm in ("op_Equality", "op_Inequality"):
                    reg(cval(n[3]))
            for x in n[1:]:
                if isinstance(x, list):
                    scan(x)
        for e in EVS:
            for r in e.reqs_raw:
                scan(r)
            for d in e.decs:
                for r in d.reqs_raw:
                    scan(r)
        self.codes = codes
        self.cur_stat = {n: STATS[n][0] for n in self.stats}
        self.cur_rel = {n: CHARS[n] for n in self.rels}
        self.cur_status = {n: 0 for n in self.statuses}
        self.cur_flag = {n: False for n in self.flags}
        self.passed_vt = {}
        self.acache = {}
        self.lcache = {}
        self.x = {}
        self.plays = []
        self.allowed = {e.i for e in EVS if e.vt and e.i != 0}

    def land(self, l):
        l = [x for x in l if not (x is True)]
        if any(x is False for x in l):
            return False
        if not l:
            return True
        if len(l) == 1:
            return l[0]
        k = ("a", tuple(sorted(x.Index() for x in l)))
        if k in self.lcache:
            return self.lcache[k]
        b = self.m.NewBoolVar("")
        self.m.AddBoolAnd(l).OnlyEnforceIf(b)
        self.m.AddBoolOr([x.Not() for x in l]).OnlyEnforceIf(b.Not())
        self.lcache[k] = b
        return b

    def lor(self, l):
        l = [x for x in l if not (x is False)]
        if any(x is True for x in l):
            return True
        if not l:
            return False
        if len(l) == 1:
            return l[0]
        k = ("o", tuple(sorted(x.Index() for x in l)))
        if k in self.lcache:
            return self.lcache[k]
        b = self.m.NewBoolVar("")
        self.m.AddBoolOr(l).OnlyEnforceIf(b)
        self.m.AddBoolAnd([x.Not() for x in l]).OnlyEnforceIf(b.Not())
        self.lcache[k] = b
        return b

    def atom(self, x, op, c):
        if isinstance(x, int):
            return {"op_GreaterThanOrEqual": x >= c, "op_LessThanOrEqual": x <= c, "op_LessThan": x < c,
                    "op_GreaterThan": x > c, "op_Equality": x == c, "op_Inequality": x != c}[op]
        k = (x.Index(), op, c)
        if k in self.acache:
            return self.acache[k]
        b = self.m.NewBoolVar("")
        m = self.m
        if op == "op_GreaterThanOrEqual":
            m.Add(x >= c).OnlyEnforceIf(b); m.Add(x <= c - 1).OnlyEnforceIf(b.Not())
        elif op == "op_LessThanOrEqual":
            m.Add(x <= c).OnlyEnforceIf(b); m.Add(x >= c + 1).OnlyEnforceIf(b.Not())
        elif op == "op_LessThan":
            m.Add(x <= c - 1).OnlyEnforceIf(b); m.Add(x >= c).OnlyEnforceIf(b.Not())
        elif op == "op_GreaterThan":
            m.Add(x >= c + 1).OnlyEnforceIf(b); m.Add(x <= c).OnlyEnforceIf(b.Not())
        elif op == "op_Equality":
            m.Add(x == c).OnlyEnforceIf(b); m.Add(x != c).OnlyEnforceIf(b.Not())
        else:
            m.Add(x != c).OnlyEnforceIf(b); m.Add(x == c).OnlyEnforceIf(b.Not())
        self.acache[k] = b
        return b

    def passed(self, idx, ctx):
        e = EVS[idx]
        if e.vt:
            return self.passed_vt.get(idx, False)
        return e.i < ctx

    def comp(self, n, ctx):
        k = n[0]
        if k == "not":
            return L_not(self.comp(n[1], ctx))
        if k == "bin":
            if n[1] == "AndAlso":
                return self.land([self.comp(n[2], ctx), self.comp(n[3], ctx)])
            if n[1] == "OrElse":
                return self.lor([self.comp(n[2], ctx), self.comp(n[3], ctx)])
            ty, name = MI[mid(n[4][1])]
            l = pn(n[2][1])
            r = cval(n[3])
            if ty == "Stat":
                return self.atom(self.cur_stat[l], name, r)
            if ty == "Character":
                if name in ("op_Equality", "op_Inequality"):
                    return self.atom(self.cur_status[l], name, self.codes[r])
                return self.atom(self.cur_rel[l], name, r)
            if ty == "Flag":
                lit = self.fixed[l] if l in self.fixed else self.cur_flag[l]
                val = bool(r)
                eq = (name == "op_Equality")
                return lit if val == eq else L_not(lit)
        if k == "prop":
            return self.passed(EVFIELDIDX[n[2][1]], ctx)
        raise Exception(str(n)[:80])

    def reqs(self, raws, ctx):
        return self.land([self.comp(r, ctx) for r in raws])

    def play(self, e, a, ctx, tag):
        m = self.m
        if a is False:
            return None
        xs = []
        for d in e.decs:
            ok = self.reqs(d.reqs_raw, ctx)
            if ok is False:
                xs.append((d, None))
                continue
            x = m.NewBoolVar("")
            if ok is not True:
                m.AddImplication(x, ok)
            xs.append((d, x))
            self.x[(e.i, d.name, tag)] = x
        live = [x for d, x in xs if x is not None]
        if a is True:
            m.Add(sum(live) == 1)
        else:
            m.Add(sum(live) == 1).OnlyEnforceIf(a)
            m.Add(sum(live) == 0).OnlyEnforceIf(a.Not())
        self.plays.append((tag, e.i, a, xs))
        touched_stat = {}
        touched_rel = {}
        touched_status = {}
        touched_flag = {}
        for d, x in xs:
            if x is None:
                continue
            ds = {}
            dr = {}
            if any(c[0] == "flag" and c[1] in self.fixed for c in d.cons):
                m.Add(x == 0)
            for c in d.cons:
                if c[0] == "stat":
                    for t in [c[1]] + LINKS.get(c[1], []):
                        if t in self.stats:
                            ds[t] = ds.get(t, 0) + c[2]
                elif c[0] == "rel" and c[1] in self.rels:
                    dr[c[1]] = dr.get(c[1], 0) + c[2]
                elif c[0] == "status" and c[1] in self.statuses:
                    touched_status.setdefault(c[1], []).append((x, self.codes[c[2]]))
                elif c[0] == "flag" and c[1] in self.flags:
                    touched_flag.setdefault(c[1], []).append(x)
            for t, v in ds.items():
                if v:
                    touched_stat.setdefault(t, []).append((x, v))
            for t, v in dr.items():
                if v:
                    touched_rel.setdefault(t, []).append((x, v))

        def clampvar(old, terms, lo, hi):
            mn = sum(min(0, v) for _, v in terms)
            mx = sum(max(0, v) for _, v in terms)
            oldlo = old if isinstance(old, int) else lo
            oldhi = old if isinstance(old, int) else hi
            raw = m.NewIntVar(oldlo + mn, oldhi + mx, "")
            m.Add(raw == old + sum(v * x for x, v in terms))
            c1 = m.NewIntVar(min(oldlo + mn, hi), hi, "")
            m.AddMinEquality(c1, [raw, hi])
            new = m.NewIntVar(lo, hi, "")
            m.AddMaxEquality(new, [c1, lo])
            return new
        for t, terms in touched_stat.items():
            self.cur_stat[t] = clampvar(self.cur_stat[t], terms, STATS[t][1], STATS[t][2])
        for t, terms in touched_rel.items():
            self.cur_rel[t] = clampvar(self.cur_rel[t], terms, -5, 5)
        for t, sets in touched_status.items():
            old = self.cur_status[t]
            new = m.NewIntVar(0, len(self.codes), "")
            anyset = self.lor([x for x, _ in sets])
            for x, v in sets:
                m.Add(new == v).OnlyEnforceIf(x)
            if anyset is not True:
                if anyset is False:
                    m.Add(new == old)
                else:
                    m.Add(new == old).OnlyEnforceIf(anyset.Not())
            self.cur_status[t] = new
        for t, xl in touched_flag.items():
            self.cur_flag[t] = self.lor([self.cur_flag[t]] + xl)
        return xs

    def build(self, goals, hard=()):
        m = self.m
        self.end = EVS[0]
        over = False
        K = self.K

        def checkpoint(ctx, over):
            for slot in range(K):
                endl = self.reqs(self.end.reqs_raw, ctx)
                over = self.lor([over, endl])
                avs = []
                for e in EVS:
                    if not e.vt or e is self.end or e.i not in self.allowed:
                        continue
                    pv = self.passed_vt.get(e.i, False)
                    av = self.land([self.reqs(e.reqs_raw, ctx), L_not(pv), L_not(over)])
                    if av is not False:
                        avs.append((e, av))
                none_before = True
                for e, av in avs:
                    p = self.land([av, none_before])
                    none_before = self.land([none_before, L_not(av)])
                    if p is not False:
                        self.play(e, p, ctx, ("vt", ctx, slot))
                        self.passed_vt[e.i] = self.lor([self.passed_vt.get(e.i, False), p])
            endl = self.reqs(self.end.reqs_raw, ctx)
            over = self.lor([over, endl])
            for e in EVS:
                if e.vt and e is not self.end:
                    pv = self.passed_vt.get(e.i, False)
                    av = self.land([self.reqs(e.reqs_raw, ctx), L_not(pv), L_not(over)])
                    if av is True:
                        self.m.Add(0 == 1)
                    elif av is not False:
                        self.m.Add(av == 0)
            return over
        over = checkpoint(0, over)
        for e in EVS:
            if e.vt:
                continue
            a = self.land([self.reqs(e.reqs_raw, e.i), L_not(over)])
            if a is False:
                continue
            self.play(e, a, e.i, ("r", e.i))
            over = checkpoint(e.i + 1, over)
        self.over = over
        for h in hard:
            l = h(self)
            if l is False:
                m.Add(0 == 1)
            elif l is not True:
                m.Add(l == 1)
        self.goal_lits = {n: g(self) for n, g in goals.items()}
        return self.goal_lits

    def chosen(self, decname):
        return self.lor([x for (en, dn, tag), x in self.x.items() if dn == decname])

    def extract(self, solver):
        moves = []
        for tag, en, a, xs in self.plays:
            av = a if isinstance(a, bool) else solver.BooleanValue(a)
            if not av:
                continue
            for d, x in xs:
                if x is not None and solver.BooleanValue(x):
                    moves.append((en, d.name))
                    break
        return moves


# ======================================================================================
# 5. ДОСТИЖЕНИЯ: разбор входного файла и вычисление условий
# ======================================================================================
class Goal:
    def __init__(self, name, tags, expr, raw):
        self.name, self.tags, self.expr, self.raw = name, tags, expr, raw
        self.warn = []

    @property
    def paths(self):
        return sorted({PATH_TAGS[t] for t in self.tags if t in PATH_TAGS})

    def label(self):
        return self.name + ((" (%s)" % "/".join(sorted(self.tags))) if self.tags else "")


CLAUSE_RE = re.compile(r'"?(?P<key>[A-Z][A-Z0-9_]{4,})"?\s*:\s*"(?P<label>[^"]*)"(?P<rel>\s*Отношения:\s*(?P<relv>[+-]?\d+))?')
TOKEN_RE = re.compile(
    r'(?P<clause>"?[A-Z][A-Z0-9_]{4,}"?\s*:\s*"[^"]*"(?:\s*Отношения:\s*[+-]?\d+)?)|(?P<lp>\()|(?P<rp>\))|(?P<and>\bи\b)|(?P<or>\bили\b)',
    re.U)


def parse_condition(text, decisions):
    """-> (expr, warnings). expr: ('flag',p) ('dec',key) ('rel',p,n) ('nodeath',) ('and',[..]) ('or',[..])"""
    warns = []
    if "STAT_LIFETIME_DEATHS" in text:
        return ("nodeath",), warns
    toks = []
    for m in TOKEN_RE.finditer(text):
        if m.group("clause"):
            toks.append(("C", CLAUSE_RE.match(m.group("clause"))))
        elif m.group("lp"):
            toks.append(("(", None))
        elif m.group("rp"):
            toks.append((")", None))
        elif m.group("and"):
            toks.append(("AND", None))
        elif m.group("or"):
            toks.append(("OR", None))
    pos = [0]

    def clause(m):
        key = m.group("key")
        if key.startswith("FLAG_"):
            if key in FLAGKEY:
                return ("flag", FLAGKEY[key])
            warns.append("неизвестный флаг %s" % key)
        elif key.startswith("EVENTS_"):
            if key in decisions:
                return ("dec", key)
            warns.append("неизвестное решение %s" % key)
        elif key.startswith("CHARACTER_") and m.group("relv") is not None:
            if key in CHARKEY:
                return ("rel", CHARKEY[key], int(m.group("relv")))
            warns.append("неизвестный персонаж %s" % key)
        else:
            warns.append("неподдерживаемое условие %s" % key)
        return ("unknown",)

    def factor():
        if pos[0] >= len(toks):
            return ("unknown",)
        t, m = toks[pos[0]]
        if t == "C":
            pos[0] += 1
            return clause(m)
        if t == "(":
            pos[0] += 1
            e = expr_or()
            if pos[0] < len(toks) and toks[pos[0]][0] == ")":
                pos[0] += 1
            return e
        pos[0] += 1
        return ("unknown",)

    def expr_and():
        items = [factor()]
        while pos[0] < len(toks) and toks[pos[0]][0] == "AND":
            pos[0] += 1
            items.append(factor())
        return items[0] if len(items) == 1 else ("and", items)

    def expr_or():
        items = [expr_and()]
        while pos[0] < len(toks) and toks[pos[0]][0] == "OR":
            pos[0] += 1
            items.append(expr_and())
        return items[0] if len(items) == 1 else ("or", items)
    e = expr_or()
    return e, warns


def has_unknown(e):
    if e[0] == "unknown":
        return True
    if e[0] in ("and", "or"):
        return any(has_unknown(x) for x in e[1])
    return False


def parse_achievements(path, decisions):
    goals, problems = [], []
    txt = open(path, encoding="utf-8-sig").read()
    for ln in txt.splitlines():
        line = ln.strip()
        if not line or line.startswith("#"):
            continue
        m = re.search(r'"?(?:FLAG|EVENTS|CHARACTER|STAT)_[A-Z0-9_]+', line)
        if not m:
            problems.append("строка пропущена (нет ключа условия): %s" % line[:90])
            continue
        namepart = line[:m.start()].strip(" \t:")
        cond = line[m.start():]
        tags = set()
        tm = re.search(r"\(([^)]*)\)\s*$", namepart)
        if tm:
            for t in PATH_TAGS:
                if t in tm.group(1):
                    tags.add(t)
            namepart = namepart[:tm.start()].strip()
        name = namepart.strip()
        if len(name) > 1 and name[0] == '"' and name[-1] == '"':
            name = name[1:-1]
        expr, warns = parse_condition(cond, decisions)
        g = Goal(name, tags, expr, line)
        g.warn = warns
        if has_unknown(expr):
            problems.append("достижение «%s» не поддержано: %s" % (name, "; ".join(warns) or "условие не разобрано"))
            continue
        goals.append(g)
    return goals, problems


def goal_flags_rels(e, fl, rl):
    if e[0] == "flag":
        fl.add(e[1])
    elif e[0] == "rel":
        rl.add(e[1])
    elif e[0] in ("and", "or"):
        for x in e[1]:
            goal_flags_rels(x, fl, rl)


def goal_lit(c, e):
    k = e[0]
    if k == "flag":
        if e[1] in c.fixed:
            return c.fixed[e[1]]
        return c.cur_flag[e[1]]
    if k == "dec":
        return c.chosen(e[1])
    if k == "rel":
        return c.atom(c.cur_rel[e[1]], "op_GreaterThanOrEqual", e[2])
    if k == "nodeath":
        return c.land([c.atom(c.cur_stat["Deaths"], "op_Equality", 0), L_not(c.cur_flag["TrueDeath"])])
    if k == "and":
        return c.land([goal_lit(c, x) for x in e[1]])
    if k == "or":
        return c.lor([goal_lit(c, x) for x in e[1]])
    raise Exception("goal " + str(e))


def goal_sim(e, S_, chosen):
    k = e[0]
    if k == "flag":
        return bool(S_.flags.get(e[1], False))
    if k == "dec":
        return e[1] in chosen
    if k == "rel":
        return S_.rel[e[1]] >= e[2]
    if k == "nodeath":
        return S_.stats["Deaths"] == 0 and not S_.flags["TrueDeath"]
    if k == "and":
        return all(goal_sim(x, S_, chosen) for x in e[1])
    if k == "or":
        return any(goal_sim(x, S_, chosen) for x in e[1])
    raise Exception("goal " + str(e))


def goal_state_check(e, flags, rels, deaths, chosen):
    k = e[0]
    if k == "flag":
        return bool(flags.get(e[1], False))
    if k == "dec":
        return e[1] in chosen
    if k == "rel":
        return rels.get(e[1], -99) >= e[2]
    if k == "nodeath":
        return deaths == 0 and not flags.get("TrueDeath", False)
    if k == "and":
        return all(goal_state_check(x, flags, rels, deaths, chosen) for x in e[1])
    if k == "or":
        return any(goal_state_check(x, flags, rels, deaths, chosen) for x in e[1])
    raise Exception("goal " + str(e))


# ======================================================================================
# 6. ОПТИМИЗАЦИЯ
# ======================================================================================
class Progress(cp_model.CpSolverSolutionCallback):
    def __init__(self, label, t0):
        super().__init__()
        self.label, self.t0 = label, t0

    def on_solution_callback(self):
        eprint("  [%s] найдено решение: целевая функция=%s, %.0f c" % (
            self.label, self.ObjectiveValue(), time.time() - self.t0))


def build_cp(path_flag, goals, battle_one=None):
    if battle_one is None:
        battle_one = BATTLE_ONE
    fl, rl = set(), set()
    for g in goals:
        goal_flags_rels(g.expr, fl, rl)
    c = CP(path_flag, extra_flags=fl, extra_rel=rl)
    ge = {g.name: (lambda gg: (lambda s: goal_lit(s, gg.expr)))(g) for g in goals}
    lits = c.build(ge, hard=[lambda s: s.cur_flag[path_flag]])
    if battle_one:
        bx = [x for (ei, dn, tag), x in c.x.items() if EVS[ei].name == BATTLE_EVENT]
        if bx:
            c.m.Add(sum(bx) <= 1)
    return c, lits


def run_solver(c, tlimit, workers, objective_terms=None, label="", hint=None, minimize=False):
    m = c.m
    if objective_terms is not None:
        try:
            m.ClearObjective()
        except Exception:
            pass
        if minimize:
            m.Minimize(sum(objective_terms))
        else:
            m.Maximize(sum(objective_terms))
    if hint is not None:
        try:
            h = m.Proto().solution_hint
            del h.vars[:]
            del h.values[:]
            h.vars.extend(range(len(hint)))
            h.values.extend(hint)
        except Exception:
            pass
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(tlimit)
    solver.parameters.num_workers = int(workers)
    t0 = time.time()
    if objective_terms is not None:
        r = solver.Solve(m, Progress(label, t0))
    else:
        r = solver.Solve(m)
    return solver, r


def real_steps(moves):
    """длина маршрута = число решений игрока: события, где есть выбор (больше одного решения);
    события с единственным решением («Продолжить») не считаются"""
    return sum(1 for ei, dn in moves if len(EVS[ei].decs) > 1)


def replay(moves):
    """независимый симулятор: (ok, сообщение, S_конечное, выбранные решения, шаги)"""
    S_ = State()
    steps = []
    chosen = set()
    for n, (ei, dn) in enumerate(moves, 1):
        e = next_event(S_)
        if e is None or e.i != ei:
            return False, "шаг %d: симулятор ждёт событие %s, маршрут содержит %s" % (
                n, (e.name if e else "—"), EVS[ei].name), S_, chosen, steps
        d = [x for x in e.decs if x.name == dn]
        if not d or not dec_ok(d[0], S_):
            return False, "шаг %d: решение %s недоступно" % (n, dn), S_, chosen, steps
        steps.append((e, d[0], S_.copy()))
        choose(S_, d[0])
        chosen.add(dn)
    return True, "", S_, chosen, steps


def solve_for_path(path_flag, goals, mand, opts):
    """Три уровня строго по порядку:
       1) обязательное достижение — жёсткое условие;
       2) максимум остальных достижений (доказательство оптимальности решателем);
       3) при зафиксированном максимуме — минимум решений игрока (доказательство оптимальности решателем)."""
    others = [g for g in goals if g is not mand and (not g.paths or path_flag in g.paths)]
    use = [mand] + others
    t0 = time.time()
    pname = PATH_NAMES[path_flag]
    eprint("[%s] строю модель..." % pname)
    c, lits = build_cp(path_flag, use)
    ml = lits[mand.name]
    res = {"path": path_flag, "others": others, "status": None, "reason": None}
    if ml is False:
        res["status"] = "INFEASIBLE"
        res["reason"] = "условие обязательного достижения заведомо ложно в модели на этом пути"
        return res
    if ml is not True:
        c.m.Add(ml == 1)
    eprint("[%s] уровень 1: достижимо ли обязательное достижение..." % pname)
    s1, r1 = run_solver(c, min(opts.time, 300), opts.workers, None, "уровень1")
    if r1 == cp_model.INFEASIBLE:
        res["status"] = "INFEASIBLE"
        res["reason"] = "решатель доказал: при выбранном пути и правилах обязательное достижение недостижимо"
        return res
    if r1 not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        res["status"] = "UNKNOWN"
        res["reason"] = "за %d с решатель не нашёл маршрут и не доказал невозможность" % min(opts.time, 300)
        return res
    res["moves"] = c.extract(s1)
    res["status"] = "FEASIBLE"
    terms = []
    for g in others:
        l = lits[g.name]
        terms.append((1 if l else 0) if isinstance(l, bool) else l)
    K = 0
    s_last = s1
    if terms:
        eprint("[%s] уровень 2: максимум остальных достижений (%d шт.), до %d с..." % (pname, len(others), opts.time))
        hint = None
        try:
            hint = list(s1.ResponseProto().solution)
        except Exception:
            pass
        s2, r2 = run_solver(c, opts.time, opts.workers, terms, pname, hint)
        if r2 in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            res["moves"] = c.extract(s2)
            res["status"] = "OPTIMAL" if r2 == cp_model.OPTIMAL else "FEASIBLE"
            res["objective"] = s2.ObjectiveValue()
            res["bound"] = s2.BestObjectiveBound()
            K = int(round(s2.ObjectiveValue()))
            s_last = s2
    else:
        res["status"] = "OPTIMAL"
        res["objective"] = 0
        res["bound"] = 0
    res["moves2"] = res["moves"]
    res["steps2"] = real_steps(res["moves2"])
    # ---- уровень 3: самый короткий маршрут среди маршрутов с найденным максимумом
    len_terms, const = [], 0
    for tag, ei, a, xs in c.plays:
        if len(EVS[ei].decs) > 1:
            if isinstance(a, bool):
                const += 1 if a else 0
            else:
                len_terms.append(a)
    if len_terms:
        eprint("[%s] уровень 3: кратчайший маршрут при %d остальных достижениях, до %d с..." % (pname, K, opts.time_len))
        if terms:
            c.m.Add(sum(terms) >= K)
        hint = None
        try:
            hint = list(s_last.ResponseProto().solution)
        except Exception:
            pass
        s3, r3 = run_solver(c, opts.time_len, opts.workers, len_terms, pname + " длина", hint, minimize=True)
        if r3 in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            moves3 = c.extract(s3)
            if real_steps(moves3) <= res["steps2"]:
                res["moves"] = moves3
            res["len_status"] = "OPTIMAL" if r3 == cp_model.OPTIMAL else "FEASIBLE"
            res["len_bound"] = int(round(s3.BestObjectiveBound())) + const
        else:
            res["len_status"] = "UNKNOWN"
            res["len_bound"] = None
    else:
        res["len_status"] = "OPTIMAL"
        res["len_bound"] = const
    res["seconds"] = time.time() - t0
    return res


def compat_check(path_flag, mand, g, tlimit, workers):
    """можно ли получить g вместе с обязательным? (без оптимизации)"""
    c, lits = build_cp(path_flag, [mand, g])
    for gg in (mand, g):
        l = lits[gg.name]
        if l is False:
            return "INFEASIBLE"
        if l is not True:
            c.m.Add(l == 1)
    s, r = run_solver(c, tlimit, workers, None)
    return {cp_model.INFEASIBLE: "INFEASIBLE", cp_model.OPTIMAL: "FEASIBLE", cp_model.FEASIBLE: "FEASIBLE"}.get(r, "UNKNOWN")


def forced_optimum(path_flag, goals, mand, g, opts):
    others = [x for x in goals if x is not mand and x is not g and (not x.paths or path_flag in x.paths)]
    c, lits = build_cp(path_flag, [mand, g] + others)
    for gg in (mand, g):
        l = lits[gg.name]
        if l is False:
            return None
        if l is not True:
            c.m.Add(l == 1)
    terms = [(1 if lits[x.name] else 0) if isinstance(lits[x.name], bool) else lits[x.name] for x in others]
    s, r = run_solver(c, min(opts.time, 240), opts.workers, terms, "с «%s»" % g.name)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return int(round(s.ObjectiveValue())), r == cp_model.OPTIMAL
    return None


def setters_of(g):
    """решения/флаги, дающие достижение (для объяснения невозможности)"""
    out = []

    def walk(e):
        if e[0] == "flag":
            for ev in EVS:
                for d in ev.decs:
                    if any(c[0] == "flag" and c[1] == e[1] for c in d.cons):
                        out.append((ev, d, "флаг " + e[1]))
        elif e[0] == "dec":
            for ev in EVS:
                for d in ev.decs:
                    if d.name == e[1]:
                        out.append((ev, d, "решение"))
        elif e[0] in ("and", "or"):
            for x in e[1]:
                walk(x)
    walk(g.expr)
    return out


def explain_infeasible(mand, path_flag, opts):
    lines = []
    if mand.paths and path_flag not in mand.paths:
        lines.append("Достижение помечено путём %s, а расчёт идёт для пути %s." % (
            "/".join(PATH_NAMES[p] for p in mand.paths), PATH_NAMES[path_flag]))
    if mand.expr[0] == "nodeath":
        lines.append("Условие: ни одной смерти за всё прохождение.")
    for ev, d, why in setters_of(mand)[:6]:
        req = " & ".join(pp(r) for r in ev.reqs_raw + d.reqs_raw) or "без условий"
        lines.append("Даёт его: %s — «%s» (%s). Условия: %s" % (ru(ev.name), ru(d.name), why, req[:300]))
    eprint("Диагностика недостижимости (проверка без дополнительных правил)...")
    if BATTLE_ONE:
        c, lits = build_cp(path_flag, [mand], battle_one=False)
        ml = lits[mand.name]
        if ml is not False:
            if ml is not True:
                c.m.Add(ml == 1)
            s, r = run_solver(c, 120, opts.workers, None)
            if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                lines.append("Без правила «одна концовка боя за Анизотти» достижение возможно: оно блокируется этим правилом.")
                return lines
    for other in PATH_TAGS.values():
        if other == path_flag:
            continue
        c, lits = build_cp(other, [mand], battle_one=False)
        ml = lits[mand.name]
        if ml is False:
            continue
        if ml is not True:
            c.m.Add(ml == 1)
        s, r = run_solver(c, 90, opts.workers, None)
        if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            lines.append("На пути %s достижение достижимо; на выбранном пути %s — нет." % (
                PATH_NAMES[other], PATH_NAMES[path_flag]))
            return lines
    lines.append("Не получается ни на одном пути и без дополнительных правил: достижение недостижимо в модели калькулятора.")
    return lines


# ======================================================================================
# 7. ПРОВЕРКА КОДОМ КАЛЬКУЛЯТОРА (консольная сборка из ваших исходников)
# ======================================================================================
HARNESS_MAINWINDOW = r'''using BranteCalculator.Entities;
using BranteCalculator.Entities.Events;
using BulbulatorLocalization;
namespace BulbulatorLocalization { public class Localizer { public string? GetLocalizedString(string locale, string name) => name; } }
namespace BranteCalculatorWPF
{
    public class MainWindow
    {
        public static Localizer Localizer { get; } = new Localizer();
        private static MainViewModel _viewModel;
        public static MainViewModel ViewModel { get { if (_viewModel == null) { _viewModel = new MainViewModel(); } return _viewModel; } }
        public static Settings Settings { get; set; } = new Settings("English");
        public Dictionary<Event, Decision> SavedDecisions = new Dictionary<Event, Decision>();

        public void AddNextEvent()
        {
            Event? nextEvent = GetNextEvent();
            if (nextEvent == null) { return; }
            ViewModel.Events.Add(nextEvent);
            if (SavedDecisions.ContainsKey(nextEvent))
            {
                Decision savedDecision = SavedDecisions[nextEvent];
                foreach (Decision decision in nextEvent.Decisions) { decision.UpdateAvailability(); }
                if (savedDecision.IsAvailable) { savedDecision.Select(); AddNextEvent(); return; }
                else { savedDecision.IsChecked = false; }
            }
            else if (nextEvent.SelectedDecision != null) { nextEvent.SelectedDecision.IsChecked = false; }
        }

        public void Recalculate(Event changedEvent, Decision changedDecision, bool stopAt = false)
        {
            List<Event> selectedEvents = ViewModel.Events.ToList();
            List<Event> newList = new List<Event>();
            ViewModel.Reset();
            int changedEventPosition = selectedEvents.IndexOf(changedEvent);
            for (int i = 0; i < changedEventPosition + 1; i++)
            {
                Event selectedEvent = selectedEvents[i];
                foreach (Decision decision in selectedEvent.Decisions) { selectedEvent.HasPassed = false; bool isAvailable = decision.IsAvailable; }
                newList.Add(selectedEvent);
                if (selectedEvent.SelectedDecision != null && (stopAt == false || selectedEvent != changedEvent)) { selectedEvent.SelectedDecision.Select(); }
            }
            int lastAvailableCalculated = 0; bool addNextEvent = false;
            if (stopAt == false)
            {
                for (int i = changedEventPosition + 1; i < selectedEvents.Count; i++)
                {
                    Event selectedEvent = selectedEvents[i];
                    if (GetNextEvent() != selectedEvent) { lastAvailableCalculated = i; addNextEvent = true; break; }
                    if (!selectedEvent.IsAvalaible) { lastAvailableCalculated = i; addNextEvent = true; break; }
                    Decision? selectedDecision = selectedEvent.SelectedDecision;
                    if (selectedDecision == null) { newList.Add(selectedEvent); lastAvailableCalculated = i; break; }
                    if (selectedDecision.IsAvailable) { newList.Add(selectedEvent); selectedEvent.SelectedDecision.Select(); }
                    else { selectedEvent.SelectedDecision.IsChecked = false; addNextEvent = true; lastAvailableCalculated = i; break; };
                }
            }
            else { if (changedEvent.SelectedDecision != null) { changedEvent.SelectedDecision.IsChecked = false; } }
            for (int i = lastAvailableCalculated; i < selectedEvents.Count; i++)
            {
                Event selectedEvent = selectedEvents[i];
                if (selectedEvent.SelectedDecision != null) { SavedDecisions[selectedEvent] = selectedEvent.SelectedDecision; }
            }
            ViewModel.Events = new BranteCalculatorWPF.Util.ItemsChangeObservableCollection<Event>(newList);
            if (addNextEvent) { AddNextEvent(); }
        }

        public Event? GetNextEvent()
        {
            Event? optionalEvent = ViewModel.AllEvents.Where(e => !e.HasPassed && e.IsVariableTime && e.IsAvalaible).FirstOrDefault();
            if (optionalEvent != null) { return optionalEvent; }
            List<Event> linearEvents = ViewModel.AllEvents.Where(e => !e.HasPassed && !e.IsVariableTime).ToList();
            foreach (Event linearEvent in linearEvents)
            {
                if (!linearEvent.IsAvalaible) { linearEvent.HasPassed = true; }
                else { return linearEvent; }
            }
            return null;
        }

        // == EventControl.Decision_Checked (клик по решению) ==
        public void Click(Decision selectedDecision)
        {
            var events = ViewModel.Events;
            var ev = events.FirstOrDefault(e => e.Decisions.Contains(selectedDecision));
            foreach (var decision in ev.Decisions) { if (decision != selectedDecision && decision.IsChecked) decision.IsChecked = false; }
            selectedDecision.Select();
            var gameEvent = events.FirstOrDefault(e => e.Decisions.Contains(selectedDecision));
            if (gameEvent != null && gameEvent.Equals(events.Last())) { AddNextEvent(); }
            else { Recalculate(gameEvent, selectedDecision); }
        }
    }
}
'''

HARNESS_PROGRAM = r'''using BranteCalculator.Entities; using BranteCalculator.Entities.Events; using BranteCalculator.Entities.Stats;
using BranteCalculator.Entities.Characters; using BranteCalculatorWPF; using BranteCalculatorWPF.Entities;
using System.Reflection; using System.Text.Json;
var all = Storage.Instance.Events; var vm = MainWindow.ViewModel;
var route = JsonSerializer.Deserialize<List<string[]>>(File.ReadAllText(args[0]))!;
var q = new Dictionary<string, Queue<string>>();
foreach (var r in route) { if (!q.ContainsKey(r[0])) q[r[0]] = new Queue<string>(); q[r[0]].Enqueue(r[1]); }
vm.Reset(); foreach (var e in all) foreach (var d in e.Decisions) d.IsChecked = false;
var win = new MainWindow(); win.AddNextEvent();
string note = "";
for (int guard = 0; guard < 600; guard++)
{
    var last = vm.Events.LastOrDefault(); if (last == null) break;
    if (!q.TryGetValue(last.Name, out var qq) || qq.Count == 0) { note = "NOT_IN_ROUTE " + last.Name; break; }
    var dk = qq.Peek();
    var dec = last.Decisions.FirstOrDefault(d => d.Name == dk);
    if (dec == null) { note = "NO_DECISION " + last.Name + " " + dk; break; }
    if (!dec.IsAvailable) { note = "UNAVAILABLE " + last.Name + " " + dk; break; }
    qq.Dequeue();
    int before = vm.Events.Count;
    win.Click(dec);
    if (vm.Events.Count == before) { note = "END"; break; }
}
Console.WriteLine("ORDER " + string.Join(",", vm.Events.Select(e => e.Name)));
Console.WriteLine("NOTE " + note);
foreach (var p in typeof(Storage).GetProperties(BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static))
{
    object? v = null;
    try { v = p.GetGetMethod()!.IsStatic ? p.GetValue(null) : p.GetValue(Storage.Instance); } catch { continue; }
    if (v is Flag f) { if (f.Value) Console.WriteLine("FLAG " + p.Name); }
    else if (v is Stat s) Console.WriteLine("STAT " + p.Name + " " + s.Value);
    else if (v is Character ch) Console.WriteLine("REL " + p.Name + " " + ch.Relations.Value);
}
'''


def _method_span(src, name):
    m = re.search(r"public\s+[\w<>?\[\]]+\s+" + name + r"\s*\([^)]*\)\s*\{", src)
    if not m:
        return None
    i = m.end()
    depth = 1
    while depth and i < len(src):
        ch = src[i]
        depth += (ch == "{") - (ch == "}")
        i += 1
    return m.start(), i


def verify_with_calculator(src_dir, moves):
    """Прогон маршрута через настоящий код калькулятора. -> dict(ok, msg, flags, rels, stats)"""
    if not src_dir:
        return {"ok": None, "msg": "исходники калькулятора (Entities\\Storage.cs) не найдены рядом со скриптом"}
    if not shutil.which("dotnet"):
        return {"ok": None, "msg": "в системе нет .NET SDK (команда dotnet), сборка проверочной программы невозможна"}
    h = os.path.join(ROOT, ".verify_harness")
    shutil.rmtree(h, ignore_errors=True)
    os.makedirs(os.path.join(h, "Util"))
    shutil.copytree(os.path.join(src_dir, "Entities"), os.path.join(h, "Entities"))
    for f in ("MainViewModel.cs", "Settings.cs"):
        if os.path.isfile(os.path.join(src_dir, f)):
            shutil.copy(os.path.join(src_dir, f), os.path.join(h, f))
    for f in ("ItemsChangedObservableCollection.cs", "ExpressionTool.cs", "LocalizibleObject.cs"):
        p = os.path.join(src_dir, "Util", f)
        if os.path.isfile(p):
            shutil.copy(p, os.path.join(h, "Util", f))
    for dp, _, fn in os.walk(h):
        for f in fn:
            if f.endswith(".cs"):
                p = os.path.join(dp, f)
                t = open(p, encoding="utf-8-sig").read().replace("\r", "")
                t = re.sub(r"^\s*using System\.Windows[^\n]*\n", "", t, flags=re.M)
                t = re.sub(r"^\s*using System\.DirectoryServices[^\n]*\n", "", t, flags=re.M)
                t = re.sub(r"^\s*using System\.Security\.Policy;\n", "", t, flags=re.M)
                open(p, "w", encoding="utf-8").write(t)
    mw = HARNESS_MAINWINDOW
    try:
        real = open(os.path.join(src_dir, "MainWindow.xaml.cs"), encoding="utf-8-sig").read().replace("\r", "")
        for nm in ("AddNextEvent", "Recalculate", "GetNextEvent"):
            a = _method_span(real, nm)
            b = _method_span(mw, nm)
            if a and b:
                mw = mw[:b[0]] + real[a[0]:a[1]].replace("ScrollToEnd();", "") + mw[b[1]:]
    except Exception:
        pass
    open(os.path.join(h, "MainWindow.cs"), "w", encoding="utf-8").write(mw)
    open(os.path.join(h, "Program.cs"), "w", encoding="utf-8").write(HARNESS_PROGRAM)
    fw = "net8.0"
    for p in walk_files(src_dir, 2):
        if p.lower().endswith(".csproj"):
            m = re.search(r"<TargetFramework>(net[\d.]+)", open(p, encoding="utf-8-sig").read())
            if m:
                fw = m.group(1)
            break
    open(os.path.join(h, "Harness.csproj"), "w", encoding="utf-8").write(
        '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><OutputType>Exe</OutputType><UseAppHost>false</UseAppHost>'
        '<TargetFramework>%s</TargetFramework><Nullable>enable</Nullable><ImplicitUsings>enable</ImplicitUsings>'
        '<NoWarn>CS8618;CS8625;CS8600;CS8602;CS8604;CS0108;CS0114;CS8765;CS8767;CS0659;CS0661;CS0252;CS0253;CS8603;CS0168;CS0219;CS0649;CS0169;CS8601;CS8629</NoWarn>'
        '</PropertyGroup></Project>' % fw)
    open(os.path.join(h, "nuget.config"), "w", encoding="utf-8").write(
        '<?xml version="1.0" encoding="utf-8"?><configuration><packageSources><clear /></packageSources></configuration>')
    json.dump([[EVS[ei].name, dn] for ei, dn in moves], open(os.path.join(h, "route.json"), "w", encoding="utf-8"))
    env = dict(os.environ, DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_NOLOGO="1")
    b = subprocess.run(["dotnet", "build", "-c", "Release", "-v", "q"], cwd=h, capture_output=True, text=True,
                       env=env, encoding="utf-8", errors="replace")
    dll = os.path.join(h, "bin", "Release", fw, "Harness.dll")
    if not os.path.isfile(dll):
        err = "\n".join([l for l in (b.stdout + b.stderr).splitlines() if " error " in l][:5])
        return {"ok": None, "msg": "проверочная программа не собралась: " + err[:600]}
    o = subprocess.run(["dotnet", dll, "route.json"], cwd=h, capture_output=True, text=True, env=env,
                       encoding="utf-8", errors="replace", timeout=900)
    order, note, flags, rels, stats = [], "", {}, {}, {}
    for ln in o.stdout.splitlines():
        if ln.startswith("ORDER "):
            order = [x for x in ln[6:].split(",") if x]
        elif ln.startswith("NOTE "):
            note = ln[5:].strip()
        elif ln.startswith("FLAG "):
            flags[ln[5:].strip()] = True
        elif ln.startswith("REL "):
            _, n, v = ln.split()
            rels[n] = int(v)
        elif ln.startswith("STAT "):
            _, n, v = ln.split()
            stats[n] = int(v)
    if not order:
        return {"ok": None, "msg": "проверочная программа не вернула результат: " + (o.stderr or o.stdout)[:400]}
    want = [EVS[ei].name for ei, _ in moves]
    n = len(want)
    # после последнего решения маршрута калькулятор показывает следующее событие — это нормально
    ok = order[:n] == want and note.startswith(("NOT_IN_ROUTE", "END"))
    msg = ("порядок событий и доступность решений совпали с кодом калькулятора (%d из %d)" % (n, n)) if ok else \
        "РАСХОЖДЕНИЕ с кодом калькулятора (%s); совпало событий: %d из %d" % (
            note, sum(1 for a, b2 in zip(order, want) if a == b2), n)
    return {"ok": ok, "msg": msg, "flags": flags, "rels": rels, "stats": stats, "note": note}


# ======================================================================================
# 8. ВВОД, ВЫВОД, ГЛАВНАЯ ЛОГИКА
# ======================================================================================
def pick_mandatory(goals, name_arg):
    def match(q):
        qn = re.sub(r"\s+", " ", q.strip().lower())
        ex = [g for g in goals if g.name.lower() == qn]
        if ex:
            return ex
        return [g for g in goals if qn and qn in g.name.lower()]
    if name_arg:
        r = match(name_arg)
        if len(r) == 1:
            return r[0]
        die("Обязательное достижение «%s»: %s.\nДоступные названия: %s" % (
            name_arg, "не найдено" if not r else "неоднозначно (%s)" % ", ".join(g.name for g in r),
            "; ".join(g.name for g in goals)))
    eprint("\nСписок достижений (из входного файла):")
    for i, g in enumerate(goals, 1):
        eprint("  %2d. %s" % (i, g.label()))
    while True:
        eprint("\nВведите номер или название ОБЯЗАТЕЛЬНОГО достижения: ")
        line = sys.stdin.readline()
        if not line:
            die("Ввод недоступен. Укажите --mandatory \"Название\".")
        line = line.strip()
        if line.isdigit() and 1 <= int(line) <= len(goals):
            return goals[int(line) - 1]
        r = match(line)
        if len(r) == 1:
            return r[0]
        eprint("Не найдено одно подходящее достижение (%s). Повторите." % (
            "нет совпадений" if not r else "совпадений: %d" % len(r)))


def goal_progress_marks(steps, goals):
    """на каком шаге достижение впервые выполнено"""
    marks = collections.defaultdict(list)
    done = set()
    chosen = set()
    for n, (e, d, before) in enumerate(steps):
        after = before.copy()
        choose(after, d)
        chosen.add(d.name)
        for g in goals:
            if g.name in done or g.expr[0] == "nodeath":
                continue
            if goal_sim(g.expr, after, chosen):
                done.add(g.name)
                marks[n].append(g.name)
    return marks


def main():
    import argparse
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("--input", default=None)
    ap.add_argument("--mandatory", default=None)
    ap.add_argument("--path", default=None, choices=list(PATH_TAGS))
    ap.add_argument("--time", type=int, default=900)
    ap.add_argument("--time-length", dest="time_len", type=int, default=300)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--explain", default="fast", choices=["none", "fast", "full"])
    ap.add_argument("--no-verify", action="store_true")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--two-battles", action="store_true")
    opts = ap.parse_args()
    global BATTLE_ONE
    BATTLE_ONE = not opts.two_battles

    dll = find_dll()
    if not dll:
        die("Не найден BranteCalculatorWPF.dll рядом со скриптом (и сборка проекта не удалась).\n"
            "Соберите проект калькулятора (dotnet build -c Release) и запустите снова.")
    eprint("DLL: %s" % dll)
    init_il(dll)
    raw = load_raw_model(dll)
    loc = find_loc_json()
    eprint("Локализация: %s" % (loc or "не найдена (будут показаны ключи)"))
    build_model(raw, loc)
    eprint("Модель: событий %d, решений %d, флагов %d" % (len(EVS), sum(len(e.decs) for e in EVS), len(FLAGS)))
    src_dir = find_source_dir()

    inp = opts.input or os.path.join(ROOT, "achievements.txt")
    if not os.path.isfile(inp):
        die("Не найден входной файл достижений: %s\nПоложите achievements.txt рядом со скриптом или укажите --input." % inp)
    decisions = {d.name for e in EVS for d in e.decs}
    goals, problems = parse_achievements(inp, decisions)
    if not goals:
        die("Во входном файле нет поддерживаемых достижений.")
    if opts.list:
        for i, g in enumerate(goals, 1):
            print("%2d. %s" % (i, g.label()))
        return
    mand = pick_mandatory(goals, opts.mandatory)

    if opts.path:
        paths = [PATH_TAGS[opts.path]]
    elif mand.paths:
        paths = mand.paths
    else:
        paths = list(PATH_TAGS.values())

    print("=== BRANTE ROUTE PLANNER ===")
    print("Обязательное достижение: %s" % mand.label())
    print("Входной файл: %s (достижений: %d)" % (os.path.basename(inp), len(goals)))
    for p in problems:
        print("Предупреждение входного файла: " + p)

    results = []
    for pf in paths:
        r = solve_for_path(pf, goals, mand, opts)
        results.append(r)
        eprint("[%s] статус: %s" % (PATH_NAMES[pf], r["status"]))
    good = [r for r in results if r["status"] in ("OPTIMAL", "FEASIBLE") and r.get("moves")]
    if not good:
        print("\n!!! ОБЯЗАТЕЛЬНОЕ ДОСТИЖЕНИЕ НЕ ПОЛУЧЕНО — МАРШРУТ НЕ ПОСТРОЕН !!!")
        for r in results:
            print("Путь %s: %s — %s" % (PATH_NAMES[r["path"]], r["status"], r["reason"]))
        if all(r["status"] == "INFEASIBLE" for r in results):
            for r in results:
                print("\nПричина (путь %s):" % PATH_NAMES[r["path"]])
                for l in explain_infeasible(mand, r["path"], opts):
                    print("  - " + l)
        else:
            print("Часть расчётов не завершилась за отведённое время (UNKNOWN): увеличьте --time.")
        sys.exit(3)

    best = None
    for r in good:
        ok, msg, S_, chosen, steps = replay(r["moves"])
        if not ok:
            r["sim_error"] = msg
            continue
        got = [g for g in r["others"] if goal_sim(g.expr, S_, chosen)]
        r["got"], r["steps"], r["S"], r["chosen"] = got, steps, S_, chosen
        r["mand_sim"] = goal_sim(mand.expr, S_, chosen)
        r["steps_real"] = real_steps(r["moves"])
        if r["mand_sim"] and (best is None or (len(got), -r["steps_real"]) > (len(best["got"]), -best["steps_real"])):
            best = r
    if best is None:
        print("\n!!! Найденный маршрут не подтвердился симулятором: %s" % "; ".join(
            r.get("sim_error", "обязательное достижение не подтверждено") for r in good))
        sys.exit(4)

    pf = best["path"]
    got = best["got"]
    missed = [g for g in best["others"] if g not in got]
    outside = [g for g in goals if g is not mand and g.paths and pf not in g.paths]
    verify = {"ok": None, "msg": "проверка отключена (--no-verify)"}
    if not opts.no_verify:
        eprint("Проверка маршрута кодом калькулятора...")
        verify = verify_with_calculator(src_dir, best["moves"])
    mand_calc = None
    calc_conf = None
    if verify.get("flags") is not None:
        ds = verify["stats"].get("Deaths", 0)
        mand_calc = goal_state_check(mand.expr, verify["flags"], verify["rels"], ds, best["chosen"])
        calc_conf = [g for g in [mand] + got
                     if goal_state_check(g.expr, verify["flags"], verify["rels"], ds, best["chosen"])]

    print("Путь: %s" % PATH_NAMES[pf])
    for r in results:
        if r is not best:
            extra = (" — получено остальных: %d" % len(r["got"])) if r.get("got") is not None else (
                " — %s" % (r.get("reason") or r["status"]))
            print("  (другой путь %s: %s%s)" % (PATH_NAMES[r["path"]], r["status"], extra))
    print("Обязательное достижение получено: ДА (подтверждено симулятором правил%s)" % (
        "; подтверждено кодом калькулятора" if mand_calc else
        ("; НЕ подтверждено кодом калькулятора!" if mand_calc is False else "")))
    print("Остальных достижений получено: %d из %d доступных на этом пути" % (len(got), len(best["others"])))
    if best["status"] == "OPTIMAL":
        print("Статус: НАЙДЕН ОПТИМАЛЬНЫЙ РЕЗУЛЬТАТ — решатель доказал, что больше остальных достижений в рамках модели получить нельзя.")
    else:
        print("Статус: результат найден, оптимальность НЕ доказана (лимит времени). Верхняя оценка остальных: %s" % (
            int(best["bound"]) if best.get("bound") is not None else "?"))
    steps_final = best["steps_real"]
    steps_before = best.get("steps2", steps_final)
    ev_final, ev_before = len(best["moves"]), len(best.get("moves2", best["moves"]))
    print("Длина маршрута: %d решений игрока (событий с выбором); всего событий в списке: %d." % (steps_final, ev_final))
    if best.get("len_status") == "OPTIMAL":
        print("Минимальная длина: ДОКАЗАНА решателем — при этом числе достижений более короткого маршрута не существует.")
    else:
        print("Минимальная длина: НЕ доказана (лимит времени уровня 3, --time-length). Нижняя оценка решателя: %s решений." % (
            best.get("len_bound") if best.get("len_bound") is not None else "?"))
    print("Сравнение: до оптимизации длины — %d решений (%d событий); после — %d решений (%d событий); "
          "сокращение на %d решений." % (steps_before, ev_before, steps_final, ev_final, steps_before - steps_final))
    print("Уровни оптимизации (строго по порядку): 1) обязательное достижение — выполнено; "
          "2) остальных достижений — %d (%s); 3) решений игрока — %d (%s)." % (
              len(got), "оптимум доказан" if best["status"] == "OPTIMAL" else "оптимум не доказан",
              steps_final, "минимум доказан" if best.get("len_status") == "OPTIMAL" else "минимум не доказан"))
    print("Проверка кодом калькулятора: %s" % verify["msg"])
    if calc_conf is not None:
        total_g = 1 + len(got)
        print("Достижений подтверждено кодом калькулятора: %d из %d%s" % (
            len(calc_conf), total_g, "" if len(calc_conf) == total_g else
            " (НЕ подтверждены: %s)" % ", ".join(g.name for g in [mand] + got if g not in calc_conf)))
    print("Правила модели: %s; порядок событий — как в GetNextEvent." % (
        "одна концовка «Битвы за Анизотти» за прохождение" if BATTLE_ONE else
        "ограничение одной концовки боя ОТКЛЮЧЕНО (--two-battles)"))

    marks = goal_progress_marks(best["steps"], [mand] + got)
    print("\n--- МАРШРУТ ---")
    for n, (e, d, before) in enumerate(best["steps"]):
        tags = [("[ОБЯЗАТЕЛЬНОЕ] " if nm == mand.name else "") + nm for nm in marks.get(n, [])]
        print("%d. %s: %s%s" % (n + 1, ru(e.name), ru(d.name), ("   <<< " + ", ".join(tags)) if tags else ""))
    for g in [mand] + got:
        if g.expr[0] == "nodeath":
            print("(%s: ни одной смерти за всё прохождение)" % g.name)

    print("\n--- ПОЛУЧЕННЫЕ ДОСТИЖЕНИЯ ---")
    print("Обязательное: %s" % mand.name)
    for g in got:
        print("  + %s" % g.name)

    print("\n--- НЕ ВКЛЮЧЕНО И ПОЧЕМУ ---")
    if not missed and not outside:
        print("Все достижения входного файла получены.")
    for g in outside:
        print("  - %s: доступно только на пути %s (расчёт для пути %s)" % (
            g.label(), "/".join(PATH_NAMES[p] for p in g.paths), PATH_NAMES[pf]))
    if missed:
        if opts.explain == "none":
            for g in missed:
                print("  - %s" % g.label())
        else:
            eprint("Объяснение невключённых достижений (%d шт.)..." % len(missed))
            best_cnt = len(got)
            for g in missed:
                st = compat_check(pf, mand, g, 90, opts.workers)
                if st == "INFEASIBLE":
                    print("  - %s: несовместимо с обязательным достижением на этом пути (доказано решателем)." % g.label())
                elif st == "UNKNOWN":
                    print("  - %s: совместимость не доказана за отведённое время." % g.label())
                else:
                    msg = "возможно вместе с обязательным, но не входит в оптимальный набор: его получение вытесняет других"
                    if opts.explain == "full":
                        fo = forced_optimum(pf, goals, mand, g, opts)
                        if fo:
                            msg += " (с ним максимум остальных: %d%s вместо %d)" % (
                                fo[0] + 1, "" if fo[1] else "+", best_cnt)
                    print("  - %s: %s." % (g.label(), msg))
    if verify.get("ok") is False:
        print("\n!!! ВНИМАНИЕ: код калькулятора выдал другую последовательность: %s" % verify["msg"])
    sys.stdout.flush()


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception:
        eprint("Ошибка выполнения:\n" + traceback.format_exc())
        sys.exit(1)