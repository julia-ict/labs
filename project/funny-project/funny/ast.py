"""AST языка Funny.

Разделение контекстов:
  * int-выражения: Num, Var, Call, Length, Select, UnOp('neg'), BinOp(+ - * /)
  * предикаты/условия: BoolLit, Not, And, Or, Imp, Cmp, Quant (+ всё, что выше)
Call используется и для вызовов функций (int), и для ссылок на формулы
(в предикатах) — разрешение имён в sema.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional

Loc = tuple  # (line, col)


# ---------- объявления ----------

@dataclass
class FuncDef:
    name: str
    params: list            # [(имя, тип)]  тип: 'int' | 'int[]'
    requires: object        # предикат или None (по умолчанию true)
    returns: list           # [(имя, тип)]
    ensures: object         # предикат или None (по умолчанию false!)
    uses: list              # [(имя, тип или None)]
    body: object            # statement
    loc: Loc = None


@dataclass
class FormulaDef:
    name: str
    params: list            # [(имя, тип)]
    body: object            # предикат
    loc: Loc = None


@dataclass
class Module:
    items: list             # FuncDef | FormulaDef


# ---------- инструкции ----------

@dataclass
class ScalarAssign:
    name: str
    expr: object
    loc: Loc = None


@dataclass
class ArrayAssign:
    """a[i] = v — синтаксический сахар для a = set(a, i, v)."""
    name: str
    idx: object
    expr: object
    loc: Loc = None


@dataclass
class TupleAssign:
    """x1, ..., xk = f(args) — только вызов функции."""
    names: list             # [str]
    callee: str
    args: list
    loc: Loc = None


@dataclass
class If:
    cond: object
    then_body: object       # statement
    else_body: object       # statement или None
    loc: Loc = None


@dataclass
class While:
    cond: object
    invariant: object       # предикат или None (по умолчанию true)
    body: object            # statement
    loc: Loc = None


@dataclass
class Block:
    stmts: list
    loc: Loc = None


@dataclass
class Assert:
    pred: object
    loc: Loc = None


@dataclass
class Assume:
    pred: object
    loc: Loc = None


# ---------- int-выражения ----------

@dataclass
class Num:
    val: int
    loc: Loc = None


@dataclass
class Var:
    name: str
    loc: Loc = None


@dataclass
class Call:
    name: str
    args: list
    loc: Loc = None


@dataclass
class Length:
    arg: object
    loc: Loc = None


@dataclass
class Select:
    name: str               # база — только переменная (arrayAccess = varName[expr])
    idx: object
    loc: Loc = None


@dataclass
class UnOp:
    op: str                 # 'neg'
    arg: object
    loc: Loc = None


@dataclass
class BinOp:
    op: str                 # + - * /
    left: object
    right: object
    loc: Loc = None


# ---------- предикаты ----------

@dataclass
class BoolLit:
    val: bool
    loc: Loc = None


@dataclass
class Not:
    arg: object
    loc: Loc = None


@dataclass
class And:
    left: object
    right: object
    loc: Loc = None


@dataclass
class Or:
    left: object
    right: object
    loc: Loc = None


@dataclass
class Imp:
    """Импликация p -> q, правоассоциативная."""
    left: object
    right: object
    loc: Loc = None


@dataclass
class Cmp:
    op: str                 # == != < <= > >=
    left: object
    right: object
    loc: Loc = None


@dataclass
class Quant:
    kind: str               # 'forall' | 'exists'
    var: str
    vtype: str
    body: object
    loc: Loc = None


# ---------- текстовый дамп (для CLI и эталонных тестов) ----------

def _loc(loc) -> str:
    return f" @{loc[0]}:{loc[1]}" if loc else ""


def dump_stmt(s, ind: str = "") -> str:
    out = []
    if isinstance(s, Block):
        out.append(f"{ind}Block{_loc(s.loc)}")
        for st in s.stmts:
            out.append(dump_stmt(st, ind + "  "))
    elif isinstance(s, ScalarAssign):
        out.append(f"{ind}Assign {s.name} ={_loc(s.loc)}")
        out.append(dump_expr(s.expr, ind + "  "))
    elif isinstance(s, ArrayAssign):
        out.append(f"{ind}AssignArray {s.name}[..] =   # обессахаривание: {s.name} = set({s.name}, .., ..){_loc(s.loc)}")
        out.append(dump_expr(s.idx, ind + "  idx="))
        out.append(dump_expr(s.expr, ind + "  val="))
    elif isinstance(s, TupleAssign):
        out.append(f"{ind}AssignTuple {', '.join(s.names)} = {s.callee}(...){_loc(s.loc)}")
        for a in s.args:
            out.append(dump_expr(a, ind + "  arg="))
    elif isinstance(s, If):
        out.append(f"{ind}If{_loc(s.loc)}")
        out.append(dump_expr(s.cond, ind + "  cond="))
        out.append(dump_stmt(s.then_body, ind + "  then: "))
        if s.else_body is not None:
            out.append(dump_stmt(s.else_body, ind + "  else: "))
    elif isinstance(s, While):
        out.append(f"{ind}While{_loc(s.loc)}")
        out.append(dump_expr(s.cond, ind + "  cond="))
        if s.invariant is not None:
            out.append(dump_expr(s.invariant, ind + "  invariant="))
        out.append(dump_stmt(s.body, ind + "  body: "))
    elif isinstance(s, Assert):
        out.append(f"{ind}Assert{_loc(s.loc)}")
        out.append(dump_expr(s.pred, ind + "  "))
    elif isinstance(s, Assume):
        out.append(f"{ind}Assume{_loc(s.loc)}")
        out.append(dump_expr(s.pred, ind + "  "))
    else:
        out.append(f"{ind}?{type(s).__name__}")
    return "\n".join(out)


def dump_expr(e, ind: str = "") -> str:
    p = ind + " "
    if isinstance(e, Num):
        return f"{ind}Num {e.val}"
    if isinstance(e, BoolLit):
        return f"{ind}Bool {'true' if e.val else 'false'}"
    if isinstance(e, Var):
        return f"{ind}Var {e.name}{_loc(e.loc)}"
    if isinstance(e, Call):
        args = "\n".join(dump_expr(a, p + "arg=") for a in e.args)
        return f"{ind}Call {e.name}{_loc(e.loc)}" + ("\n" + args if args else "")
    if isinstance(e, Length):
        return f"{ind}Length\n" + dump_expr(e.arg, p)
    if isinstance(e, Select):
        return f"{ind}Select {e.name}\n" + dump_expr(e.idx, p + "idx=")
    if isinstance(e, UnOp):
        return f"{ind}Neg\n" + dump_expr(e.arg, p)
    if isinstance(e, BinOp):
        return f"{ind}Bin {e.op}\n" + dump_expr(e.left, p) + "\n" + dump_expr(e.right, p)
    if isinstance(e, Not):
        return f"{ind}Not\n" + dump_expr(e.arg, p)
    if isinstance(e, And):
        return f"{ind}And\n" + dump_expr(e.left, p) + "\n" + dump_expr(e.right, p)
    if isinstance(e, Or):
        return f"{ind}Or\n" + dump_expr(e.left, p) + "\n" + dump_expr(e.right, p)
    if isinstance(e, Imp):
        return f"{ind}Imp\n" + dump_expr(e.left, p) + "\n" + dump_expr(e.right, p)
    if isinstance(e, Cmp):
        return f"{ind}Cmp {e.op}\n" + dump_expr(e.left, p) + "\n" + dump_expr(e.right, p)
    if isinstance(e, Quant):
        return f"{ind}{e.kind.capitalize()} {e.var}: {e.vtype}\n" + dump_expr(e.body, p)
    return f"{ind}?{type(e).__name__}"


def dump_module(m: Module) -> str:
    out = []
    for it in m.items:
        if isinstance(it, FormulaDef):
            ps = ", ".join(f"{n}:{t}" for n, t in it.params)
            out.append(f"formula {it.name}({ps}) =>{_loc(it.loc)}")
            out.append(dump_expr(it.body, "  "))
        else:
            ps = ", ".join(f"{n}:{t}" for n, t in it.params)
            rs = ", ".join(f"{n}:{t}" for n, t in it.returns)
            us = ", ".join(f"{n}:{t if t else '?'}" for n, t in it.uses)
            out.append(f"function {it.name}({ps}) returns {rs}{_loc(it.loc)}")
            if it.requires is not None:
                out.append(dump_expr(it.requires, "  requires="))
            if it.ensures is not None:
                out.append(dump_expr(it.ensures, "  ensures="))
            if us:
                out.append(f"  uses {us}")
            out.append(dump_stmt(it.body, "  "))
        out.append("")
    return "\n".join(out)
