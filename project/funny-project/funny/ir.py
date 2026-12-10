"""Трёхадресный код (TAC) + CFG — промежуточное представление проекта.

Все значения живут в именованных слотах (программные переменные и
временные t%N). Каждый операнд — константа ('c', v) или слот ('v', name).

Инструкции:
    Const/Copy/Bin/Neg/Length/Get/Set/Call/TupleRead/TupleBuild
    CmpBr (условный переход на две метки), GotoBr, Label, Ret

assert/assume в TAC не попадают (верификационные аннотации, не код).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional

from . import ast as A
from .errors import FunnyRuntimeError

# Операнды: ('c', значение) | ('v', имя слота)


@dataclass
class Const:
    target: str
    val: int


@dataclass
class Copy:
    target: str
    src: str            # имя слота


@dataclass
class Bin:
    target: str
    op: str             # + - * /
    lhs: tuple
    rhs: tuple


@dataclass
class Neg:
    target: str
    src: tuple


@dataclass
class Length:
    target: str
    arr: str            # слот с массивом


@dataclass
class Get:
    target: str
    arr: str
    idx: tuple


@dataclass
class Set:
    target: str
    arr: str
    idx: tuple
    val: tuple


@dataclass
class Call:
    target: str
    fname: str
    args: list          # [Operand]


@dataclass
class TupleRead:
    target: str
    src: str
    k: int


@dataclass
class TupleBuild:
    target: str
    items: list         # [Operand]


@dataclass
class CmpBr:
    op: str             # == != < <= > >=
    lhs: tuple
    rhs: tuple
    if_true: str
    if_false: str


@dataclass
class GotoBr:
    label: str


@dataclass
class Label:
    name: str


@dataclass
class Ret:
    items: list         # [Operand]


class TacGen:
    """AST функции -> TAC."""

    def __init__(self):
        self.instrs = []
        self.nt = 0
        self.nl = 0

    def temp(self) -> str:
        self.nt += 1
        return f"t%{self.nt}"

    def label(self) -> str:
        self.nl += 1
        return f"L%{self.nl}"

    def emit(self, ins):
        self.instrs.append(ins)

    # ----- выражения -----
    def expr(self, e) -> tuple:
        if isinstance(e, A.Num):
            return ("c", e.val)
        if isinstance(e, A.Var):
            return ("v", e.name)
        if isinstance(e, A.Select):
            idx = self.expr(e.idx)
            t = self.temp()
            self.emit(Get(t, e.name, idx))
            return ("v", t)
        if isinstance(e, A.Length):
            src = self.expr(e.arg)
            if src[0] != "v":
                raise FunnyRuntimeError("Internal", "length() от константы")
            t = self.temp()
            self.emit(Length(t, src[1]))
            return ("v", t)
        if isinstance(e, A.UnOp):
            src = self.expr(e.arg)
            t = self.temp()
            self.emit(Neg(t, src))
            return ("v", t)
        if isinstance(e, A.BinOp):
            l = self.expr(e.left)
            r = self.expr(e.right)
            t = self.temp()
            self.emit(Bin(t, e.op, l, r))
            return ("v", t)
        if isinstance(e, A.Call):
            args = [self.expr(a) for a in e.args]
            t = self.temp()
            self.emit(Call(t, e.name, args))
            return ("v", t)
        raise FunnyRuntimeError("Internal", f"выражение {type(e).__name__} не является int")

    # ----- условия: emit_cond прыгает на Lt/Lf, короткое замыкание -----
    def cond(self, e, lt: str, lf: str):
        if isinstance(e, A.BoolLit):
            self.emit(GotoBr(lt if e.val else lf))
            return
        if isinstance(e, A.Not):
            self.cond(e.arg, lf, lt)
            return
        if isinstance(e, A.And):
            lm = self.label()
            self.cond(e.left, lm, lf)
            self.emit(Label(lm))
            self.cond(e.right, lt, lf)
            return
        if isinstance(e, A.Or):
            lm = self.label()
            self.cond(e.left, lt, lm)
            self.emit(Label(lm))
            self.cond(e.right, lt, lf)
            return
        if isinstance(e, A.Imp):
            lm = self.label()
            self.cond(e.left, lm, lt)   # p ложь => импликация истинна
            self.emit(Label(lm))
            self.cond(e.right, lt, lf)
            return
        if isinstance(e, A.Cmp):
            l = self.expr(e.left)
            r = self.expr(e.right)
            self.emit(CmpBr(e.op, l, r, lt, lf))
            return
        raise FunnyRuntimeError("Internal", f"условие {type(e).__name__} не скомпилировано")

    # ----- инструкции -----
    def stmt(self, s):
        if isinstance(s, A.Block):
            for st in s.stmts:
                self.stmt(st)
        elif isinstance(s, A.ScalarAssign):
            v = self.expr(s.expr)
            if v[0] == "c":
                self.emit(Const(s.name, v[1]))
            else:
                self.emit(Copy(s.name, v[1]))
        elif isinstance(s, A.ArrayAssign):
            idx = self.expr(s.idx)
            val = self.expr(s.expr)
            self.emit(Set(s.name, s.name, idx, val))
        elif isinstance(s, A.TupleAssign):
            args = [self.expr(a) for a in s.args]
            t = self.temp()
            self.emit(Call(t, s.callee, args))
            for k, name in enumerate(s.names):
                self.emit(TupleRead(name, t, k))
        elif isinstance(s, A.If):
            lthen, lend = self.label(), self.label()
            if s.else_body is not None:
                lelse = self.label()
                self.cond(s.cond, lthen, lelse)
                self.emit(Label(lthen))
                self.stmt(s.then_body)
                self.emit(GotoBr(lend))
                self.emit(Label(lelse))
                self.stmt(s.else_body)
                self.emit(Label(lend))
            else:
                self.cond(s.cond, lthen, lend)
                self.emit(Label(lthen))
                self.stmt(s.then_body)
                self.emit(Label(lend))
        elif isinstance(s, A.While):
            ltest, lbody, lend = self.label(), self.label(), self.label()
            self.emit(Label(ltest))
            self.cond(s.cond, lbody, lend)
            self.emit(Label(lbody))
            self.stmt(s.body)
            self.emit(GotoBr(ltest))
            self.emit(Label(lend))
        elif isinstance(s, (A.Assert, A.Assume)):
            pass  # верификационные аннотации — не исполняются
        else:
            raise FunnyRuntimeError("Internal", f"инструкция {type(s).__name__}")

    def finish(self, ret_names: list):
        self.emit(Ret([("v", n) for n in ret_names]))
        return self.instrs


def gen_function(f) -> list:
    """TAC одной функции (список инструкций)."""
    g = TacGen()
    g.stmt(f.body)
    ret_names = [n for n, _ in f.returns]
    return g.finish(ret_names)


# ---------- печать ----------

def op_str(o: tuple) -> str:
    return str(o[1]) if o[0] == "c" else o[1]


def instr_str(ins) -> str:
    if isinstance(ins, Const):
        return f"{ins.target} = {ins.val}"
    if isinstance(ins, Copy):
        return f"{ins.target} = {ins.src}"
    if isinstance(ins, Bin):
        return f"{ins.target} = {op_str(ins.lhs)} {ins.op} {op_str(ins.rhs)}"
    if isinstance(ins, Neg):
        return f"{ins.target} = -{op_str(ins.src)}"
    if isinstance(ins, Length):
        return f"{ins.target} = length({ins.arr})"
    if isinstance(ins, Get):
        return f"{ins.target} = {ins.arr}[{op_str(ins.idx)}]"
    if isinstance(ins, Set):
        return f"{ins.target} = set({ins.arr}, {op_str(ins.idx)}, {op_str(ins.val)})"
    if isinstance(ins, Call):
        return f"{ins.target} = call {ins.fname}({', '.join(op_str(a) for a in ins.args)})"
    if isinstance(ins, TupleRead):
        return f"{ins.target} = {ins.src}[{ins.k}]"
    if isinstance(ins, TupleBuild):
        return f"{ins.target} = tuple({', '.join(op_str(x) for x in ins.items)})"
    if isinstance(ins, CmpBr):
        return (f"if {op_str(ins.lhs)} {ins.op} {op_str(ins.rhs)} "
                f"goto {ins.if_true} else goto {ins.if_false}")
    if isinstance(ins, GotoBr):
        return f"goto {ins.label}"
    if isinstance(ins, Label):
        return f"{ins.name}:"
    if isinstance(ins, Ret):
        return f"ret ({', '.join(op_str(x) for x in ins.items)})"
    return "?"


def print_tac(fname: str, params, rets, instrs) -> str:
    ps = ", ".join(f"{n}:{t}" for n, t in params)
    rs = ", ".join(f"{n}:{t}" for n, t in rets)
    out = [f"функция {fname}({ps}) returns ({rs})"]
    for ins in instrs:
        out.append(f"  {instr_str(ins)}")
    return "\n".join(out)


# ---------- CFG ----------

@dataclass
class BasicBlock:
    bid: int
    label: Optional[str]        # метка, с которой начинается блок (или None)
    instrs: list                # без завершающей инструкции-перехода
    terminator: object          # CmpBr | GotoBr | Ret | None (падение — не бывает)
    succ: list = field(default_factory=list)  # [bid]


def build_cfg(instrs: list):
    """Разбиение на базовые блоки + рёбра. Метка -> bid."""
    label2idx = {}
    for i, ins in enumerate(instrs):
        if isinstance(ins, Label):
            label2idx[ins.name] = i
    leaders = {0}
    for i, ins in enumerate(instrs):
        if isinstance(ins, Label):
            leaders.add(i)
        if isinstance(ins, (CmpBr, GotoBr, Ret)):
            leaders.add(i + 1)
    leaders.discard(len(instrs))
    starts = sorted(leaders)
    blocks = []
    for bid, start in enumerate(starts):
        end = starts[bid + 1] if bid + 1 < len(starts) else len(instrs)
        body = list(instrs[start:end])
        term = None
        if body and isinstance(body[-1], (CmpBr, GotoBr, Ret)):
            term = body.pop()
        lab = None
        if body and isinstance(body[0], Label):
            lab = body[0].name
            body.pop(0)
        blocks.append(BasicBlock(bid, lab, body, term))
    # рёбра
    block_of_label = {b.label: b.bid for b in blocks if b.label}
    for b in blocks:
        if isinstance(b.terminator, GotoBr):
            b.succ = [block_of_label[b.terminator.label]]
        elif isinstance(b.terminator, CmpBr):
            b.succ = [block_of_label[b.terminator.if_true],
                      block_of_label[b.terminator.if_false]]
        else:
            # без терминатора: провал в следующий блок (if/while без перехода)
            b.succ = [b.bid + 1] if b.bid + 1 < len(blocks) else []
    return blocks


def print_cfg(fname: str, blocks) -> str:
    out = [f"CFG {fname}"]
    for b in blocks:
        head = f"  B{b.bid}" + (f" [{b.label}]" if b.label else "") + ":"
        out.append(head)
        for ins in b.instrs:
            out.append(f"    {instr_str(ins)}")
        term = instr_str(b.terminator) if b.terminator is not None else "(конец)"
        out.append(f"    {term}")
        out.append(f"    -> {', '.join(f'B{s}' for s in b.succ) if b.succ else '(выход)'}")
    return "\n".join(out)


def reachable_blocks(blocks) -> set:
    seen = set()
    work = [0] if blocks else []
    while work:
        bid = work.pop()
        if bid in seen:
            continue
        seen.add(bid)
        work.extend(blocks[bid].succ)
    return seen
