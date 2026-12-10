"""Эмиттер JVM class-файлов на чистом Python (без внешних зависимостей).

Решения ABI (по project_spec.md):
  * один модуль Funny -> один public final класс; функция -> public static метод
    с тем же именем;
  * int -> JVM int; int[] -> рантайм-класс ImmutableIntArray (дескриптор
    LImmutableIntArray;); мульти-возврат -> int[] (порядок = порядок returns);
  * версия class-файла 49.0 (Java 5): не требуется StackMapTable, работает
    старый верификатор вывода типов — JVM 8..21+ загружает такие классы;
  * assert/assume в байт-код не попадают (верификационные аннотации);
  * исключения времени исполнения отдаём JVM: idiv -> ArithmeticException,
    ImmutableIntArray.get/with -> ArrayIndexOutOfBoundsException.
"""

from __future__ import annotations

import struct

ACC_PUBLIC = 0x0001
ACC_FINAL = 0x0010
ACC_SUPER = 0x0020
ACC_STATIC = 0x0008

MAJOR = 49   # Java 5 — без StackMapTable
MINOR = 0

RT_CLASS = "ImmutableIntArray"


class CpWriter:
    """Пул констант с дедупликацией (Long/Double не используются)."""

    def __init__(self):
        self.entries = []
        self.index = {}

    def _add(self, key, tag, payload: bytes) -> int:
        if key in self.index:
            return self.index[key]
        idx = len(self.entries) + 1
        self.entries.append(bytes([tag]) + payload)
        self.index[key] = idx
        return idx

    def utf8(self, s: str) -> int:
        b = s.encode("utf-8")
        assert len(b) <= 0xFFFF
        return self._add(("u", s), 1, struct.pack(">H", len(b)) + b)

    def integer(self, v: int) -> int:
        return self._add(("i", v), 3, struct.pack(">i", v))

    def klass(self, name: str) -> int:
        ni = self.utf8(name)
        return self._add(("c", name), 7, struct.pack(">H", ni))

    def _nat(self, name: str, desc: str) -> int:
        ni, di = self.utf8(name), self.utf8(desc)
        return self._add(("n", name, desc), 12, struct.pack(">HH", ni, di))

    def methodref(self, cls: str, name: str, desc: str) -> int:
        ci, nti = self.klass(cls), self._nat(name, desc)
        return self._add(("m", cls, name, desc), 10, struct.pack(">HH", ci, nti))

    def fieldref(self, cls: str, name: str, desc: str) -> int:
        ci, nti = self.klass(cls), self._nat(name, desc)
        return self._add(("f", cls, name, desc), 9, struct.pack(">HH", ci, nti))

    def serialize(self) -> bytes:
        return struct.pack(">H", len(self.entries) + 1) + b"".join(self.entries)


def _descriptor_nargs(desc: str) -> int:
    """Число аргументов по дескриптору (только I/ссылочные — без long/double)."""
    i = 1
    n = 0
    while desc[i] != ")":
        if desc[i] == "I":
            n += 1
            i += 1
        elif desc[i] == "[":
            n += 1
            i += 1
            while desc[i] == "[":
                i += 1
            if desc[i] == "L":
                while desc[i] != ";":
                    i += 1
            i += 1
        elif desc[i] == "L":
            n += 1
            while desc[i] != ";":
                i += 1
            i += 1
        else:
            raise ValueError(f"неподдерживаемый дескриптор: {desc}")
    return n


def _descriptor_ret(desc: str) -> str:
    return desc[desc.index(")") + 1:]


class MethodCode:
    """Построение байт-кода одного метода с контролем стека и слотов."""

    def __init__(self, cp: CpWriter, nparams: int = 0):
        self.cp = cp
        self.code = bytearray()
        self.slots = {}
        self.nslots = 0
        self.nparams = nparams    # для max_locals (слоты параметров назначает вызывающий)
        self.depth = 0
        self.max_depth = 0
        self.fixups = []          # (позиция операнда-офсета, метка)
        self.labels = {}

    # ----- служебное -----
    def slot(self, name: str) -> int:
        if name not in self.slots:
            self.slots[name] = self.nslots
            self.nslots += 1
        return self.slots[name]

    def _b(self, *vals):
        for v in vals:
            self.code.append(v & 0xFF)

    def _u2(self, v):
        self.code.append((v >> 8) & 0xFF)
        self.code.append(v & 0xFF)

    def _push(self, n):
        self.depth += n
        self.max_depth = max(self.max_depth, self.depth)

    def _pop(self, n):
        self.depth -= n
        assert self.depth >= 0, "стек ушёл в минус — внутренняя ошибка кодогенерации"

    # ----- константы -----
    def iconst(self, v: int):
        if v == -1:
            self._b(0x02)                          # iconst_m1
        elif 0 <= v <= 5:
            self._b(0x03 + v)                      # iconst_0..iconst_5
        elif -128 <= v <= 127:
            self._b(0x10, v)                       # bipush
        elif -32768 <= v <= 32767:
            self._b(0x11)                          # sipush
            self._u2(v & 0xFFFF)
        else:
            self._b(0x13)                          # ldc_w
            self._u2(self.cp.integer(v))
        self._push(1)

    # ----- загрузка/сохранение слотов -----
    def load_int(self, s: int):
        if s <= 3:
            self._b(0x1A + s)                      # iload_0..3
        elif s <= 255:
            self._b(0x15, s)                       # iload
        else:
            self._b(0xC4, 0x15)                    # wide iload
            self._u2(s)
        self._push(1)

    def store_int(self, s: int):
        if s <= 3:
            self._b(0x3B + s)                      # istore_0..3
        elif s <= 255:
            self._b(0x36, s)
        else:
            self._b(0xC4, 0x36)
            self._u2(s)
        self._pop(1)

    def load_ref(self, s: int):
        if s <= 3:
            self._b(0x2A + s)                      # aload_0..3
        elif s <= 255:
            self._b(0x19, s)
        else:
            self._b(0xC4, 0x19)
            self._u2(s)
        self._push(1)

    def store_ref(self, s: int):
        if s <= 3:
            self._b(0x4B + s)                      # astore_0..3
        elif s <= 255:
            self._b(0x3A, s)
        else:
            self._b(0xC4, 0x3A)
            self._u2(s)
        self._pop(1)

    # ----- арифметика/массивы -----
    def bin_arith(self, op: str):
        codes = {"+": 0x60, "-": 0x64, "*": 0x68, "/": 0x6C}
        self._b(codes[op])
        self._pop(2)
        self._push(1)

    def ineg(self):
        self._b(0x74)

    def newarray_int(self):
        self._b(0xBC, 0x0A)     # newarray, atype = 10 (int); 0xBE — arraylength!
        self._pop(1)            # со стека снимается счётчик
        self._push(1)           # массив

    def iaload(self):
        self._b(0x2E)
        self._pop(2)
        self._push(1)

    def iastore(self):
        self._b(0x4F)
        self._pop(3)          # arrayref, index, value

    def dup(self):
        self._b(0x59)
        self._push(1)

    # ----- возвраты -----
    def ireturn(self):
        self._b(0xAC)
        self._pop(1)

    def areturn(self):
        self._b(0xB0)
        self._pop(1)

    def iinc(self, s: int, by: int):
        assert 0 <= s <= 255
        self._b(0x84, s, by & 0xFF)

    # ----- вызовы и поля -----
    def invokestatic(self, cls: str, name: str, desc: str):
        idx = self.cp.methodref(cls, name, desc)
        self._b(0xB8)
        self._u2(idx)
        nargs = _descriptor_nargs(desc)
        ret = _descriptor_ret(desc)
        self._pop(nargs)
        self._push(0 if ret == "V" else 1)

    def invokevirtual(self, cls: str, name: str, desc: str):
        idx = self.cp.methodref(cls, name, desc)
        self._b(0xB6)
        self._u2(idx)
        nargs = _descriptor_nargs(desc) + 1    # + this
        ret = _descriptor_ret(desc)
        self._pop(nargs)
        self._push(0 if ret == "V" else 1)

    def getstatic(self, cls: str, name: str, desc: str):
        idx = self.cp.fieldref(cls, name, desc)
        self._b(0xB2)
        self._u2(idx)
        self._push(1)

    # ----- переходы -----
    def branch(self, opcode: int, label: str):
        # смещение считается от АДРЕСА ОПКОДА (JVMS)
        fixpos = len(self.code)
        self._b(opcode)
        self.fixups.append((fixpos, label))
        self._u2(0)

    def goto(self, label: str):
        self.branch(0xA7, label)

    def if_icmp(self, op: str, label: str):
        codes = {"==": 0x9F, "!=": 0xA0, "<": 0xA1, ">=": 0xA2, ">": 0xA3, "<=": 0xA4}
        self.branch(codes[op], label)
        self._pop(2)

    def place_label(self, label: str):
        if label in self.labels:
            raise ValueError(f"метка {label} уже размещена")
        self.labels[label] = len(self.code)
        assert self.depth == 0, f"небаланс стека перед меткой {label}: {self.depth}"

    def finish(self):
        for pos, label in self.fixups:
            if label not in self.labels:
                raise ValueError(f"метка {label} не определена")
            rel = self.labels[label] - pos          # от адреса опкода
            assert -32768 <= rel <= 32767, "слишком дальний переход"
            self.code[pos + 1] = (rel >> 8) & 0xFF   # операнд — на байт дальше
            self.code[pos + 2] = rel & 0xFF
        assert self.depth == 0, "небаланс стека в конце метода"
        return bytes(self.code), self.max_depth, max(self.nslots, self.nparams)


def build_class(class_name: str, methods: list, source_file: str = None,
                cp: CpWriter = None) -> bytes:
    """Собирает class-файл.

    methods: [(access, name, desc, code_bytes, max_stack, max_locals)]
    ВАЖНО: байт-код методов ссылается на индексы пула, в который он
    генерировался, — передавайте тот же cp (иначе ссылки будут битые).
    """
    if cp is None:
        cp = CpWriter()
    this_idx = cp.klass(class_name)
    super_idx = cp.klass("java/lang/Object")
    code_attr = cp.utf8("Code")
    for _, name, desc, _, _, _ in methods:
        cp.utf8(name)
        cp.utf8(desc)
    if source_file:
        cp.utf8("SourceFile")
        src_idx = cp.utf8(source_file)
        sf_attr = cp.index[("u", "SourceFile")]

    out = bytearray()
    out += struct.pack(">IHH", 0xCAFEBABE, MINOR, MAJOR)
    out += cp.serialize()
    out += struct.pack(">HHH", ACC_PUBLIC | ACC_FINAL | ACC_SUPER, this_idx, super_idx)
    out += struct.pack(">HHH", 0, 0, len(methods))   # интерфейсы, поля, методы
    for access, name, desc, code, max_stack, max_locals in methods:
        out += struct.pack(">HHHH", access, cp.index[("u", name)],
                           cp.index[("u", desc)], 1)
        attr_len = 2 + 2 + 4 + len(code) + 2 + 2
        out += struct.pack(">HI", code_attr, attr_len)
        out += struct.pack(">HHI", max_stack, max_locals, len(code))
        out += code
        out += struct.pack(">HH", 0, 0)              # таблица исключений, атрибуты
    if source_file:
        # attrs_count, имя атрибута, длина (u4), содержимое (u2 — индекс Utf8)
        out += struct.pack(">HHIH", 1, sf_attr, 2, src_idx)
    else:
        out += struct.pack(">H", 0)
    return bytes(out)
