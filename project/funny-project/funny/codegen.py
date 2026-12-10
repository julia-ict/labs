"""Кодогенерация: TAC -> байт-код JVM; модуль -> public final класс.

Отображение TAC на байт-код (все значения — в локальных слотах):
  Const -> iconst/istore;  Copy -> load/store;  Bin -> load,load,op,store
  Get -> aload,get,store;  Set -> aload,load,load,with,astore
  Call -> args, invokestatic <module>.<f>, store
  TupleRead -> aload,push k,iaload,store (распаковка кортежа int[])
  CmpBr -> load,load,if_icmp<отрицание> на if_false (падение = if_true,
           инвариант TAC-генератора: сразу за CmpBr стоит метка if_true)
  Ret -> 1 значение: ireturn/areturn; >=2: сборка int[] + areturn

Драйвер запуска (build_driver) генерирует класс Main с main(String[]):
строит аргументы, вызывает функцию и печатает результат.
"""

from __future__ import annotations

from .errors import FunnyRuntimeError
from .ir import (Bin, Call, Const, Copy, CmpBr, Get, GotoBr, Label, Length,
                 Neg, Ret, Set, TupleBuild, TupleRead, gen_function)
from .jvm import (ACC_PUBLIC, ACC_STATIC, RT_CLASS, CpWriter, MethodCode,
                  build_class)

ARR_DESC = "LImmutableIntArray;"

_ICMP_NEG = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}


def method_descriptor(f) -> str:
    params = "".join("I" if t == "int" else ARR_DESC for _, t in f.params)
    rets = [t for _, t in f.returns]
    if len(rets) == 1:
        ret = "I" if rets[0] == "int" else ARR_DESC
    else:
        ret = "[I"      # кортеж как int[] фиксированной длины
    return f"({params}){ret}"


class FuncCompiler:
    def __init__(self, cp: CpWriter, class_name: str, f, funcs: dict):
        self.cp = cp
        self.cls = class_name
        self.f = f
        self.funcs = funcs
        self.mc = MethodCode(cp, nparams=len(f.params))
        self.types = dict(f.sema_env)      # программные переменные
        # порядок слотов: параметры, затем остальные (вставка в sema_env)
        for n, _ in f.params:
            self.mc.slot(n)                # закрепляем слоты 0..k-1 за параметрами

    # ----- типизация и слоты темпов -----
    def _set_temp_type(self, name: str, ty: str):
        if name in self.types:
            assert self.types[name] == ty, f"тип слота {name} противоречив"
        else:
            self.types[name] = ty

    def slot(self, name: str) -> int:
        if name not in self.types:
            raise FunnyRuntimeError("Internal", f"слот без типа: {name}")
        return self.mc.slot(name)

    def load(self, op: tuple):
        if op[0] == "c":
            self.mc.iconst(op[1])
            return
        name = op[1]
        s = self.slot(name)
        if self.types[name] == "int":
            self.mc.load_int(s)
        else:
            self.mc.load_ref(s)

    def store(self, name: str):
        s = self.slot(name)
        if self.types[name] == "int":
            self.mc.store_int(s)
        else:
            self.mc.store_ref(s)

    # ----- пролог: инициализация локальных/возвратов -----
    def emit_prologue(self):
        for name, kind in self.f.sema_kinds.items():
            if kind == "param":
                continue
            if self.types[name] == "int[]":
                self.mc.iconst(0)
                self.mc.newarray_int()
                self.mc.invokestatic(RT_CLASS, "of", "([I)LImmutableIntArray;")
                self.mc.store_ref(self.slot(name))
            else:
                # значение до присваивания «неопределено»; выбираем 0
                # (детерминированное доопределение — см. README)
                self.mc.iconst(0)
                self.mc.store_int(self.slot(name))

    # ----- инструкции TAC -----
    def emit_instr(self, ins):
        mc = self.mc
        if isinstance(ins, Const):
            self._set_temp_type(ins.target, "int")
            mc.iconst(ins.val)
            self.store(ins.target)
        elif isinstance(ins, Copy):
            self.load(("v", ins.src))
            self.store(ins.target)
        elif isinstance(ins, Bin):
            self._set_temp_type(ins.target, "int")
            self.load(ins.lhs)
            self.load(ins.rhs)
            mc.bin_arith(ins.op)          # idiv: ArithmeticException на нуле
            self.store(ins.target)
        elif isinstance(ins, Neg):
            self._set_temp_type(ins.target, "int")
            self.load(ins.src)
            mc.ineg()
            self.store(ins.target)
        elif isinstance(ins, Length):
            self._set_temp_type(ins.target, "int")
            mc.load_ref(self.slot(ins.arr))
            mc.invokevirtual(RT_CLASS, "length", "()I")
            self.store(ins.target)
        elif isinstance(ins, Get):
            self._set_temp_type(ins.target, "int")
            mc.load_ref(self.slot(ins.arr))
            self.load(ins.idx)
            mc.invokevirtual(RT_CLASS, "get", "(I)I")
            self.store(ins.target)
        elif isinstance(ins, Set):
            mc.load_ref(self.slot(ins.arr))
            self.load(ins.idx)
            self.load(ins.val)
            mc.invokevirtual(RT_CLASS, "with", "(II)LImmutableIntArray;")
            self.store(ins.target)
        elif isinstance(ins, Call):
            callee = self.funcs[ins.fname]
            rets = [t for _, t in callee.returns]
            self._set_temp_type(ins.target, rets[0] if len(rets) == 1 else "int[]")
            for a in ins.args:
                self.load(a)
            mc.invokestatic(self.cls, ins.fname, method_descriptor(callee))
            self.store(ins.target)
        elif isinstance(ins, TupleRead):
            self._set_temp_type(ins.target, "int")
            mc.load_ref(self.slot(ins.src))
            mc.iconst(ins.k)
            mc.iaload()
            self.store(ins.target)
        elif isinstance(ins, TupleBuild):
            self._set_temp_type(ins.target, "int[]")
            mc.iconst(len(ins.items))
            mc.newarray_int()
            for k, item in enumerate(ins.items):
                mc.dup()
                mc.iconst(k)
                self.load(item)
                mc.iastore()
            self.store(ins.target)
        elif isinstance(ins, CmpBr):
            # явные оба перехода: if_icmp -> if_true, затем goto if_false
            self.load(ins.lhs)
            self.load(ins.rhs)
            mc.if_icmp(ins.op, ins.if_true)
            mc.goto(ins.if_false)
        elif isinstance(ins, GotoBr):
            mc.goto(ins.label)
        elif isinstance(ins, Label):
            mc.place_label(ins.name)
        elif isinstance(ins, Ret):
            self.emit_return(ins)
        else:
            raise FunnyRuntimeError("Internal", f"инструкция {type(ins).__name__}")

    # ----- возврат результата -----
    def emit_return(self, ins: Ret):
        mc = self.mc
        rets = [t for _, t in self.f.returns]
        if len(rets) == 1:
            self.load(ins.items[0])
            if rets[0] == "int":
                mc.ireturn()
            else:
                mc.areturn()
            return
        # мульти-возврат: int[] фиксированной длины, порядок = порядок returns
        mc.iconst(len(rets))
        mc.newarray_int()
        for k, item in enumerate(ins.items):
            mc.dup()
            mc.iconst(k)
            self.load(item)
            mc.iastore()
        mc.areturn()

    def compile(self, instrs) -> tuple:
        self.emit_prologue()
        for ins in instrs:
            self.emit_instr(ins)
        code, max_stack, max_locals = self.mc.finish()
        return (ACC_PUBLIC | ACC_STATIC, self.f.name, method_descriptor(self.f),
                code, max_stack, max_locals)


def compile_module(sema, class_name: str) -> bytes:
    """Модуль Funny -> байт-код одного public final класса."""
    cp = CpWriter()
    methods = []
    for f in sema.funcs.values():
        instrs = gen_function(f)
        methods.append(FuncCompiler(cp, class_name, f, sema.funcs).compile(instrs))
    return build_class(class_name, methods, source_file=class_name + ".funny",
                       cp=cp)


# ---------- драйвер запуска ----------

def build_driver(driver_class: str, module_class: str, f, args) -> bytes:
    """Класс Main с main(String[]): построить аргументы, вызвать f, напечатать.

    args: список ('int', значение) | ('array', [элементы]) — уже сверенные
    с сигнатурой функции в CLI.
    Печать: int -> println(I); мульти-возврат -> Arrays.toString(int[]);
    одиночный int[] -> копирование ImmutableIntArray -> int[] -> печать.
    Внимание: в main(String[]) слот 0 занят параметром args,
    локальные драйвера — слоты 1..4.
    """
    cp = CpWriter()
    mc = MethodCode(cp, nparams=1)         # main(String[] args): слот 0 = args
    mc.slot("args")                        # закрепляем слот 0 за параметром
    rets = [t for _, t in f.returns]
    desc = method_descriptor(f)
    multi = len(rets) > 1

    def build_args():
        # построение аргументов вызова (кладутся на вершину стека)
        for spec in args:
            kind, val = spec
            if kind == "int":
                mc.iconst(val)
            else:
                mc.iconst(len(val))
                mc.newarray_int()
                for k, v in enumerate(val):
                    mc.dup()
                    mc.iconst(k)
                    mc.iconst(v)
                    mc.iastore()
                mc.invokestatic(RT_CLASS, "of", "([I)LImmutableIntArray;")

    if len(rets) == 1 and rets[0] == "int":
        # out, затем аргументы: invokestatic снимает аргументы сверху,
        # оставляя out, и кладёт результат: [out, int] -> println(int)
        mc.getstatic("java/lang/System", "out", "Ljava/io/PrintStream;")
        build_args()
        mc.invokestatic(module_class, f.name, desc)
        mc.invokevirtual("java/io/PrintStream", "println", "(I)V")
    elif len(rets) == 1 and rets[0] == "int[]":
        # ImmutableIntArray -> динамическое копирование в JVM int[] -> печать
        build_args()
        s_imm = mc.slot("drv%imm")         # результат
        s_n = mc.slot("drv%n")
        s_arr = mc.slot("drv%arr")
        s_i = mc.slot("drv%i")
        mc.invokestatic(module_class, f.name, desc)      # [imm]
        mc.store_ref(s_imm)
        mc.load_ref(s_imm)
        mc.invokevirtual(RT_CLASS, "length", "()I")
        mc.store_int(s_n)
        mc.load_int(s_n)
        mc.newarray_int()
        mc.store_ref(s_arr)
        mc.iconst(0)
        mc.store_int(s_i)
        l_loop, l_end = "drv%loop", "drv%end"
        mc.place_label(l_loop)
        mc.load_int(s_i)
        mc.load_int(s_n)
        mc.if_icmp(">=", l_end)
        mc.load_ref(s_arr)
        mc.load_int(s_i)
        mc.load_ref(s_imm)
        mc.load_int(s_i)
        mc.invokevirtual(RT_CLASS, "get", "(I)I")
        mc.iastore()
        mc.iinc(s_i, 1)
        mc.goto(l_loop)
        mc.place_label(l_end)
        mc.getstatic("java/lang/System", "out", "Ljava/io/PrintStream;")
        mc.load_ref(s_arr)
        mc.invokestatic("java/util/Arrays", "toString", "([I)Ljava/lang/String;")
        mc.invokevirtual("java/io/PrintStream", "println", "(Ljava/lang/String;)V")
    else:
        # мульти-возврат: метод возвращает JVM int[] — печатаем напрямую
        mc.getstatic("java/lang/System", "out", "Ljava/io/PrintStream;")
        build_args()
        mc.invokestatic(module_class, f.name, desc)
        mc.invokestatic("java/util/Arrays", "toString", "([I)Ljava/lang/String;")
        mc.invokevirtual("java/io/PrintStream", "println", "(Ljava/lang/String;)V")
    mc._b(0xB1)                                           # return
    mc._pop(0)
    code, max_stack, max_locals = mc.finish()
    return build_class(driver_class, [
        (ACC_PUBLIC | ACC_STATIC, "main", "([Ljava/lang/String;)V",
         code, max_stack, max_locals),
    ], source_file="driver", cp=cp)
