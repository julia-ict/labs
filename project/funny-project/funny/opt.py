"""Базовые локальные оптимизации TAC (контрольная точка T1):

  * константная свертка и распространение констант/копий внутри базового
    блока (арифметика — с 32-битным переполнением; деление на константный
    ноль НЕ сворачивается, чтобы сохранить исключение времени исполнения);
  * удаление недостижимых блоков;
  * локальный DCE: удаление «мёртвых» определений временных слотов
    (только безобидные Const/Copy/TupleRead — инструкции, которые могут
    бросить исключение или вызвать функцию, не удаляются).

Семантика наблюдаемо не меняется.
"""

from __future__ import annotations

from .interp import trunc_div, wrap32
from .ir import (Bin, Call, CmpBr, Const, Copy, GotoBr, Label, Length, Get,
                 Neg, Ret, Set, TupleBuild, TupleRead, reachable_blocks)


def _fold_bin(op: str, a: int, b: int):
    """Свертка арифметики; None — если свернуть нельзя (деление на 0)."""
    if op == "+":
        return wrap32(a + b)
    if op == "-":
        return wrap32(a - b)
    if op == "*":
        return wrap32(a * b)
    if op == "/":
        if b == 0:
            return None          # сохраняем исключение времени исполнения
        return trunc_div(a, b)
    return None


def optimize_block(instrs):
    """Константная свертка + распространение в пределах блока."""
    env = {}            # слот -> ('const', v) | ('copy', слот-источник)
    out = []

    def resolve(o):
        # о ('c', v) | ('v', name) -> максимально известный операнд
        if o[0] == "c":
            return o
        seen = set()
        cur = o[1]
        while cur in env and cur not in seen:
            kind, val = env[cur]
            seen.add(cur)
            if kind == "const":
                return ("c", val)
            if kind == "copy":
                cur = val
            else:
                break
        return ("v", cur)

    def invalidate(name):
        env.pop(name, None)

    for ins in instrs:
        if isinstance(ins, Const):
            env[ins.target] = ("const", ins.val)
            out.append(ins)
        elif isinstance(ins, Copy):
            src = resolve(("v", ins.src))
            if src[0] == "c":
                env[ins.target] = ("const", src[1])
                out.append(Const(ins.target, src[1]))
            else:
                env[ins.target] = ("copy", src[1])
                out.append(Copy(ins.target, src[1]))
        elif isinstance(ins, Bin):
            l = resolve(ins.lhs)
            r = resolve(ins.rhs)
            if l[0] == "c" and r[0] == "c":
                v = _fold_bin(ins.op, l[1], r[1])
                if v is not None:
                    env[ins.target] = ("const", v)
                    out.append(Const(ins.target, v))
                    continue
            out.append(Bin(ins.target, ins.op, l, r))
            invalidate(ins.target)
        elif isinstance(ins, Neg):
            s = resolve(ins.src)
            if s[0] == "c":
                v = wrap32(-s[1])
                env[ins.target] = ("const", v)
                out.append(Const(ins.target, v))
                continue
            out.append(Neg(ins.target, s))
            invalidate(ins.target)
        elif isinstance(ins, Length):
            out.append(Length(ins.target, ins.arr))
            invalidate(ins.target)
        elif isinstance(ins, Get):
            out.append(Get(ins.target, ins.arr, resolve(ins.idx)))
            invalidate(ins.target)
        elif isinstance(ins, Set):
            out.append(Set(ins.target, ins.arr, resolve(ins.idx), resolve(ins.val)))
            invalidate(ins.target)
        elif isinstance(ins, Call):
            out.append(Call(ins.target, ins.fname, [resolve(a) for a in ins.args]))
            invalidate(ins.target)
        elif isinstance(ins, TupleRead):
            out.append(TupleRead(ins.target, ins.src, ins.k))
            invalidate(ins.target)
        elif isinstance(ins, TupleBuild):
            out.append(TupleBuild(ins.target, [resolve(x) for x in ins.items]))
            invalidate(ins.target)
        elif isinstance(ins, CmpBr):
            out.append(CmpBr(ins.op, resolve(ins.lhs), resolve(ins.rhs),
                             ins.if_true, ins.if_false))
        elif isinstance(ins, (GotoBr, Label, Ret)):
            if isinstance(ins, Ret):
                out.append(Ret([resolve(x) for x in ins.items]))
            else:
                out.append(ins)
        else:
            out.append(ins)
    return out


def _reads(ins):
    """Слоты, читаемые инструкцией."""
    if isinstance(ins, Copy):
        return {ins.src}
    if isinstance(ins, Bin):
        return {x[1] for x in (ins.lhs, ins.rhs) if x[0] == "v"}
    if isinstance(ins, Neg):
        return {ins.src[1]} if ins.src[0] == "v" else set()
    if isinstance(ins, Length):
        return {ins.arr}
    if isinstance(ins, Get):
        return {ins.arr} | ({ins.idx[1]} if ins.idx[0] == "v" else set())
    if isinstance(ins, Set):
        s = {ins.arr}
        s |= {ins.idx[1]} if ins.idx[0] == "v" else set()
        s |= {ins.val[1]} if ins.val[0] == "v" else set()
        return s
    if isinstance(ins, Call):
        return {a[1] for a in ins.args if a[0] == "v"}
    if isinstance(ins, TupleRead):
        return {ins.src}
    if isinstance(ins, TupleBuild):
        return {x[1] for x in ins.items if x[0] == "v"}
    if isinstance(ins, CmpBr):
        s = set()
        s |= {ins.lhs[1]} if ins.lhs[0] == "v" else set()
        s |= {ins.rhs[1]} if ins.rhs[0] == "v" else set()
        return s
    if isinstance(ins, Ret):
        return {x[1] for x in ins.items if x[0] == "v"}
    return set()


def _writes(ins):
    if isinstance(ins, (Const, Copy, Bin, Neg, Length, Get, Set, Call,
                        TupleRead, TupleBuild)):
        return {ins.target}
    return set()


def dce_blocks(blocks):
    """Удаление мёртвых определений временных слотов (liveness по CFG).

    Безопасность: удаляются только Const/Copy/TupleRead во временные
    слоты (t%...) — они не бросают исключений и не вызывают функции.
    """
    is_temp = lambda name: name.startswith("t%")
    n = len(blocks)
    live_in = [set() for _ in range(n)]
    changed = True
    while changed:
        changed = False
        for b in reversed(range(n)):
            out = set()
            for s in blocks[b].succ:
                out |= live_in[s]
            seq = list(blocks[b].instrs)
            if isinstance(blocks[b].terminator, (CmpBr, Ret)):
                seq.append(blocks[b].terminator)
            live = set(out)
            for ins in reversed(seq):
                live -= _writes(ins)
                live |= _reads(ins)
            if live != live_in[b]:
                live_in[b] = live
                changed = True
    removed = 0
    for b in blocks:
        seq = list(b.instrs)
        live = set(live_in[b.bid])
        for s in b.succ:
            live |= live_in[s]
        kept = []
        # обрабатываем от конца к началу; терминатор жив
        tail = []
        if isinstance(b.terminator, (CmpBr, Ret)):
            tail = [b.terminator]
            live -= _writes(b.terminator)
            live |= _reads(b.terminator)
        for ins in reversed(seq):
            wl, rl = _writes(ins), _reads(ins)
            dead = (is_temp(ins.target) and
                    isinstance(ins, (Const, Copy, TupleRead)) and
                    ins.target not in live)
            if dead:
                removed += 1
            else:
                kept.append(ins)
                live |= rl
                live -= wl
        b.instrs = list(reversed(kept))
        b.terminator = tail[0] if tail else b.terminator
    return blocks, removed


def optimize(instrs):
    """Полный конвейер: свертка по блокам -> удаление недостижимых -> DCE.

    Возвращает (новые instrs, статистика).
    """
    from .ir import build_cfg
    blocks = build_cfg(instrs)
    folded = 0
    for b in blocks:
        before = b.instrs
        b.instrs = optimize_block(b.instrs)
        folded += sum(1 for x in before if isinstance(x, (Const, Copy))) - \
            sum(1 for x in b.instrs if isinstance(x, (Const, Copy)))
    # недостижимые блоки
    reach = reachable_blocks(blocks)
    drop_labels = {b.label for b in blocks if b.bid not in reach and b.label}
    live_blocks = [b for b in blocks if b.bid in reach]
    # чистка: убрать инструкции падших блоков уже сделано фильтром; собираем TAC
    new_instrs = []
    for b in live_blocks:
        if b.label:
            new_instrs.append(Label(b.label))
        new_instrs.extend(b.instrs)
        if b.terminator is not None:
            new_instrs.append(b.terminator)
    # повторное построение CFG для DCE (после свертки структура та же)
    blocks2 = build_cfg(new_instrs)
    blocks2, removed = dce_blocks(blocks2)
    final = []
    for b in blocks2:
        if b.label:
            final.append(Label(b.label))
        final.extend(b.instrs)
        if b.terminator is not None:
            final.append(b.terminator)
    stats = {"folded_consts": max(0, folded), "dead_removed": removed}
    return final, stats
