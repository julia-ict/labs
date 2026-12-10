"""Парсер языка Funny: рекурсивный спуск по EBNF из funny.ru.md.

Грамматика (уровни выражений, от низшего к высшему):
    импликация -> (правоассоциативна) < or < and < not < сравнение < + - < * / < унарный минус < индексация < атомы

Предикаты и условия разбираются одной грамматикой; ограничения
(например, «кванторы не допускаются в условиях if/while») проверяет sema.
"""

from __future__ import annotations

from . import ast as A
from .errors import ParseError
from .lexer import Tok, tokenize

_CMP_OPS = ("==", "!=", "<=", ">=", "<", ">")
_CMP_KINDS = {"<=", ">=", "<", ">", "==", "!="}


class Parser:
    def __init__(self, toks):
        self.toks = toks
        self.i = 0

    # ----- служебные -----
    def peek(self, k: int = 0) -> Tok:
        j = min(self.i + k, len(self.toks) - 1)
        return self.toks[j]

    def advance(self) -> Tok:
        t = self.toks[self.i]
        if t.kind != "eof":
            self.i += 1
        return t

    def error(self, msg: str, tok: Tok = None):
        tok = tok or self.peek()
        found = f" (найдено: {tok.text!r})" if tok.text else " (конец файла)"
        raise ParseError(msg + found, (tok.line, tok.col))

    def at_punct(self, text: str) -> bool:
        t = self.peek()
        return t.kind == "punct" and t.text == text

    def at_kw(self, text: str) -> bool:
        t = self.peek()
        return t.kind == "kw" and t.text == text

    def eat_punct(self, text: str) -> Tok:
        if not self.at_punct(text):
            self.error(f"ожидался символ {text!r}")
        return self.advance()

    def eat_kw(self, text: str) -> Tok:
        if not self.at_kw(text):
            self.error(f"ожидалось ключевое слово {text!r}")
        return self.advance()

    def eat_ident(self) -> Tok:
        if self.peek().kind != "ident":
            self.error("ожидался идентификатор")
        return self.advance()

    # ----- модуль -----
    def parse_module(self) -> A.Module:
        items = []
        while self.peek().kind != "eof":
            items.append(self.parse_item())
        if not items:
            self.error("модуль пуст: ожидаются функции или формулы")
        return A.Module(items)

    def parse_item(self):
        tok = self.peek()
        name = self.eat_ident().text
        self.eat_punct("(")
        params = self.parse_vardefs(")")
        self.eat_punct(")")
        if self.at_punct("=>"):
            self.advance()
            body = self.parse_expr()
            if self.at_punct(";"):       # допускаем ; после тела формулы (как в step12)
                self.advance()
            return A.FormulaDef(name, params, body, (tok.line, tok.col))
        # функция
        requires = None
        if self.at_kw("requires"):
            self.advance()
            requires = self.parse_expr()
        self.eat_kw("returns")
        returns = self.parse_vardefs(None)
        ensures = None
        if self.at_kw("ensures"):
            self.advance()
            ensures = self.parse_expr()
        uses = []
        if self.at_kw("uses"):
            self.advance()
            uses = self.parse_localdefs()
        body = self.parse_stmt()
        return A.FuncDef(name, params, requires, returns, ensures, uses, body,
                         (tok.line, tok.col))

    def parse_vardefs(self, stop_punct):
        """variableDef = identifier ":" variableType — для параметров и возвратов."""
        defs = []
        if stop_punct is not None and self.at_punct(stop_punct):
            return defs
        while True:
            name = self.eat_ident().text
            self.eat_punct(":")
            ty = self.parse_type()
            defs.append((name, ty))
            if self.at_punct(","):
                self.advance()
                continue
            break
        return defs

    def parse_localdefs(self):
        """localVarDef = identifier [":" variableType] — элементы uses."""
        defs = []
        while True:
            name = self.eat_ident().text
            ty = None
            if self.at_punct(":"):
                self.advance()
                ty = self.parse_type()
            defs.append((name, ty))
            if self.at_punct(","):
                self.advance()
                continue
            break
        return defs

    def parse_type(self) -> str:
        t = self.peek()
        if t.kind == "kw" and t.text == "int":
            self.advance()
            if self.at_punct("["):
                self.advance()
                self.eat_punct("]")
                return "int[]"
            return "int"
        self.error("ожидался тип (int или int[])")

    # ----- инструкции -----
    def parse_stmt(self):
        t = self.peek()
        if self.at_kw("if"):
            self.advance()
            self.eat_punct("(")
            cond = self.parse_expr()
            self.eat_punct(")")
            then_body = self.parse_stmt()
            else_body = None
            if self.at_kw("else"):
                self.advance()
                else_body = self.parse_stmt()
            return A.If(cond, then_body, else_body, (t.line, t.col))
        if self.at_kw("while"):
            self.advance()
            self.eat_punct("(")
            cond = self.parse_expr()
            self.eat_punct(")")
            inv = None
            if self.at_kw("invariant"):
                self.advance()
                inv = self.parse_expr()
            body = self.parse_stmt()
            return A.While(cond, inv, body, (t.line, t.col))
        if self.at_punct("{"):
            self.advance()
            stmts = []
            while not self.at_punct("}"):
                if self.peek().kind == "eof":
                    self.error("не закрыт блок '}'")
                stmts.append(self.parse_stmt())
            self.advance()
            return A.Block(stmts, (t.line, t.col))
        if self.at_kw("assert") or self.at_kw("assume"):
            kw = self.advance()
            pred = self.parse_expr()
            self.eat_punct(";")
            cls = A.Assert if kw.text == "assert" else A.Assume
            return cls(pred, (kw.line, kw.col))
        if t.kind == "ident":
            # присваивания: x = e;  |  x[i] = e;  |  x, y = f(...);
            name_tok = self.advance()
            if self.at_punct("["):
                self.advance()
                idx = self.parse_expr()
                self.eat_punct("]")
                self.eat_punct("=")
                val = self.parse_expr()
                self.eat_punct(";")
                return A.ArrayAssign(name_tok.text, idx, val,
                                     (name_tok.line, name_tok.col))
            names = [name_tok.text]
            while self.at_punct(","):
                self.advance()
                names.append(self.eat_ident().text)
            self.eat_punct("=")
            if len(names) == 1:
                val = self.parse_expr()
                self.eat_punct(";")
                # одиночное присваивание (в т.ч. результата вызова) — обычное;
                # проверку «функция возвращает ровно одно значение» делает sema
                return A.ScalarAssign(names[0], val, (name_tok.line, name_tok.col))
            # кортежное присваивание: справа обязан быть вызов функции
            rhs_tok = self.peek()
            if rhs_tok.kind != "ident":
                self.error("справа от кортежного присваивания должен быть вызов функции")
            callee = self.advance().text
            self.eat_punct("(")
            args = self.parse_args()
            self.eat_punct(")")
            self.eat_punct(";")
            return A.TupleAssign(names, callee, args, (name_tok.line, name_tok.col))
        self.error("ожидалась инструкция (присваивание, if, while, блок, assert/assume)")

    def parse_args(self):
        args = []
        if self.at_punct(")"):
            return args
        while True:
            args.append(self.parse_expr())
            if self.at_punct(","):
                self.advance()
                continue
            break
        return args

    # ----- выражения/предикаты -----
    def parse_expr(self):
        return self.parse_imp()

    def parse_imp(self):
        """Импликация -> : правоассоциативная, самый низкий приоритет."""
        left = self.parse_or()
        t = self.peek()
        if t.kind == "punct" and t.text in ("->", "→"):
            self.advance()
            right = self.parse_imp()   # правоассоциативность
            return A.Imp(left, right, (t.line, t.col))
        return left

    def parse_or(self):
        left = self.parse_and()
        while self.at_kw("or"):
            tok = self.advance()
            right = self.parse_and()
            left = A.Or(left, right, (tok.line, tok.col))
        return left

    def parse_and(self):
        left = self.parse_not()
        while self.at_kw("and"):
            tok = self.advance()
            right = self.parse_not()
            left = A.And(left, right, (tok.line, tok.col))
        return left

    def parse_not(self):
        if self.at_kw("not"):
            tok = self.advance()
            return A.Not(self.parse_not(), (tok.line, tok.col))
        return self.parse_cmp()

    def parse_cmp(self):
        left = self.parse_add()
        t = self.peek()
        if t.kind == "punct" and t.text in _CMP_OPS:
            self.advance()
            right = self.parse_add()
            return A.Cmp(t.text, left, right, (t.line, t.col))
        return left

    def parse_add(self):
        left = self.parse_mul()
        while self.peek().kind == "punct" and self.peek().text in ("+", "-"):
            tok = self.advance()
            right = self.parse_mul()
            left = A.BinOp(tok.text, left, right, (tok.line, tok.col))
        return left

    def parse_mul(self):
        left = self.parse_unary()
        while self.peek().kind == "punct" and self.peek().text in ("*", "/"):
            tok = self.advance()
            right = self.parse_unary()
            left = A.BinOp(tok.text, left, right, (tok.line, tok.col))
        return left

    def parse_unary(self):
        if self.at_punct("-"):
            tok = self.advance()
            return A.UnOp("neg", self.parse_unary(), (tok.line, tok.col))
        return self.parse_postfix()

    def parse_postfix(self):
        e = self.parse_atom()
        # arrayAccess = varName "[" expr "]" — только по переменной
        while self.at_punct("["):
            if not isinstance(e, A.Var):
                self.error("индексация разрешена только для переменной-массива")
            tok = self.advance()
            idx = self.parse_expr()
            self.eat_punct("]")
            e = A.Select(e.name, idx, (tok.line, tok.col))
        return e

    def parse_atom(self):
        t = self.peek()
        if t.kind == "num":
            self.advance()
            return A.Num(int(t.text), (t.line, t.col))
        if t.kind == "kw" and t.text in ("true", "false"):
            self.advance()
            return A.BoolLit(t.text == "true", (t.line, t.col))
        if t.kind == "kw" and t.text in ("forall", "exists"):
            self.advance()
            self.eat_punct("(")
            name = self.eat_ident().text
            self.eat_punct(":")
            ty = self.parse_type()
            self.eat_punct("|")
            body = self.parse_expr()
            self.eat_punct(")")
            return A.Quant(t.text, name, ty, body, (t.line, t.col))
        if t.kind == "ident":
            self.advance()
            if t.text == "length" and self.at_punct("("):
                self.advance()
                arg = self.parse_expr()
                self.eat_punct(")")
                return A.Length(arg, (t.line, t.col))
            if self.at_punct("("):
                self.advance()
                args = self.parse_args()
                self.eat_punct(")")
                return A.Call(t.text, args, (t.line, t.col))
            return A.Var(t.text, (t.line, t.col))
        if self.at_punct("("):
            self.advance()
            e = self.parse_expr()
            self.eat_punct(")")
            return e
        self.error("ожидалось выражение")


def parse_source(src: str) -> A.Module:
    return Parser(tokenize(src)).parse_module()
