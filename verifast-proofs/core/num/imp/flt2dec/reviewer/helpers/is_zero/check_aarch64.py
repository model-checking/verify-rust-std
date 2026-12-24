"""Fail-closed symbolic check of the actual selected AArch64 leaf.

One abstract unsigned interval handles all oversized sizes. For normal sizes
the bound is the Big64x20 representation capacity, never a caller bound. Each
load of a fresh limb partitions every u64 value into zero/nonzero; this is
exact for the supported instruction uses. This is a leaf proof, not a proof of
the compiler, Rust's general aliasing model, or a VeriFast spec linkage.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import sha256
import re
from struct import pack


MASK64 = (1 << 64) - 1
SYMBOL = "_RNvMs2_NtNtNtCs5ZhkG3cinP0_4core3num3imp6bignumNtB5_8Big64x207is_zero"
FAIL = "_RNvNtNtCs5ZhkG3cinP0_4core5slice5index16slice_index_fail"
TEXT_SHA = "9a17e19d65bf6fbdd785efcbe291cd1b1b4cca7c1bb33a3ee2eee1eb58046f17"
CORE_ARCHIVE_SHA = "c27d7ee2b166ba90a42535415e04125271f6f7b8ce51f47663642971e8a0d2ed"
CORE_OBJECT_SHA = "836df99b55ff2b29f11f6dfac5212fa869f7d815c524d2591c28db94f7a8891d"


def need(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Ptr:
    """Pointer into the input allocation: only an offset, never fabricated."""
    offset: int


@dataclass(frozen=True)
class UIntRange:
    lo: int
    hi: int


@dataclass(frozen=True)
class NonzeroLimb:
    """The exact equivalence class u64 != 0, not the representative 1."""
    index: int


@dataclass
class State:
    pc: int = 0
    regs: dict = field(default_factory=lambda: {0: Ptr(0)})
    flags: tuple[bool | None, bool | None] | None = None  # EQ, unsigned HS
    reads: tuple[int, ...] = ()
    nz: int | None = None
    allocated_stack_frame: bool = False
    initialized_fp: bool = False
    steps: int = 0

    def clone(self):
        return State(self.pc, dict(self.regs), self.flags, self.reads, self.nz,
                     self.allocated_stack_frame, self.initialized_fp, self.steps)


def register(state, n):
    # XZR in these decoded forms. Stack-only forms are handled separately.
    if n == 31:
        return 0
    need(n in state.regs, f"Uninitialized register x{n} at 0x{state.pc:x}")
    return state.regs[n]


def sint(x, width):
    return x - (1 << width) if x & (1 << (width - 1)) else x


def comparison(x, y):
    if type(x) is int:
        return x == y, x >= y
    if isinstance(x, NonzeroLimb) and y == 0:
        return False, True
    if isinstance(x, UIntRange):
        eq = True if x.lo == x.hi == y else False if y < x.lo or y > x.hi else None
        hs = True if x.lo >= y else False if x.hi < y else None
        return eq, hs
    raise ValueError(f"Unsupported exact abstract compare {x!r}, {y!r}")


def relocation_checks(text):
    need(f"<" + SYMBOL + ">:" in text, "Wrong AArch64 symbol")
    kinds = re.findall(r"^\s*([0-9a-f]{16}):\s+(R_AARCH64_\w+)\s+(\S+)", text, re.M)
    need(len(kinds) == 3, "Unexpected number of relocations in selected function")
    a, b, call = kinds
    need(a[:2] == ("0000000000000058", "R_AARCH64_ADR_PREL_PG_HI21") and
         b[:2] == ("000000000000005c", "R_AARCH64_ADD_ABS_LO12_NC") and
         a[2] == b[2] and a[2].startswith(".data.rel.ro."), "Source-location relocation drift")
    need(call == ("0000000000000068", "R_AARCH64_CALL26", FAIL), "Wrong failure callee")
    return a[2]


def execute(words, size, source_location):
    pending = [State()]
    terminals = []
    visited = set()
    while pending:
        s = pending.pop()
        while True:
            need(s.pc % 4 == 0 and s.pc // 4 < len(words) and s.pc >= 0, "Jump outside selected symbol")
            need(s.steps < 512, "Exploration budget exceeded; not a pass")
            pc = s.pc
            visited.add(pc)
            w = words[pc // 4]
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            s.pc += 4
            s.steps += 1

            # Recognized stack frame. These stores target ABI stack only.
            if w == 0xa9bf7bfd and pc == 0:  # stp x29,x30,[sp,#-16]!
                need(not s.allocated_stack_frame, "Stack frame initialized twice")
                s.allocated_stack_frame = True
            elif w == 0x910003fd and pc == 4:  # mov x29,sp
                need(s.allocated_stack_frame, "Frame pointer without live stack")
                s.initialized_fp = True
            elif w == 0xa8c17bfd and pc in (0x40, 0x50):  # ldp x29,x30,[sp],#16
                need(s.allocated_stack_frame and s.initialized_fp, "Invalid ABI frame restore")
                s.allocated_stack_frame = s.initialized_fp = False
            elif w == 0xd65f03c0:  # ret x30
                result = register(s, 0)
                need(not s.allocated_stack_frame and not s.initialized_fp and result in (0, 1), "Wrong ABI result/frame")
                terminals.append(("return", result, s.reads, s.nz)); break
            elif w & 0xFFC00000 == 0xF9400000:  # ldr Xt,[Xn,#imm12*8]
                base = register(s, rn); offset = ((w >> 10) & 0xfff) * 8
                need(isinstance(base, Ptr) and base.offset + offset == 160 and not s.reads,
                     "Only one aligned metadata read is expected at offset 160")
                s.regs[rd] = size; s.reads += (160,)
            elif w & 0xFFE00C00 == 0xF8400400:  # ldr Xt,[Xn],#signed imm9
                base = register(s, rn); advance = sint((w >> 12) & 0x1ff, 9)
                need(type(size) is int and isinstance(base, Ptr) and advance == 8 and
                     p_in_active(base.offset, size) and s.reads and s.nz is None,
                     "Read must be exactly an aligned active limb after bounds guard")
                need(base.offset == 8 * (len(s.reads) - 1), "Read frontier is not the next active prefix cell")
                # Path partition: both branches cover all 64-bit limb values.
                # The only legal uses for NonzeroLimb are compare-to-zero and cbnz.
                s.reads += (base.offset,)
                s.regs[rn] = Ptr(base.offset + advance)
                q = s.clone(); q.nz = base.offset // 8; q.regs[rd] = NonzeroLimb(q.nz)
                pending.append(q)
                s.regs[rd] = 0
            elif w & 0xFFC0001F == 0xF100001F:  # cmp Xn,#imm12 (subs XZR,...)
                s.flags = comparison(register(s, rn), (w >> 10) & 0xfff)
            elif w & 0xFF000010 == 0x54000000 and w & 15 == 2:  # b.hs (unsigned >=)
                need(s.flags is not None and type(s.flags[1]) is bool, "Unsigned branch requires a uniform comparison outcome")
                if s.flags[1]: s.pc = pc + sint((w >> 5) & 0x7ffff, 19) * 4
            elif w & 0xFE000000 == 0xB4000000:  # cbz/cbnz Xt,#imm19; 64-bit only
                x = register(s, rd)
                need(type(x) is int or isinstance(x, NonzeroLimb), "Unmodeled operand on zero branch")
                nonzero = isinstance(x, NonzeroLimb) or x != 0
                expects_nz = bool(w & 0x1000000)
                if nonzero == expects_nz: s.pc = pc + sint((w >> 5) & 0x7ffff, 19) * 4
            elif w & 0xFFC00000 == 0xD3400000:  # lsl alias of ubfm Xd,Xn
                immr, imms = (w >> 16) & 63, (w >> 10) & 63
                x = register(s, rn)
                need(type(x) is int and imms + 1 == immr, "Unmodeled bitfield operation")
                s.regs[rd] = (x << (64 - immr)) & MASK64
            elif w & 0xFFC00000 == 0xD1000000:  # sub Xd,Xn,#imm12
                x = register(s, rn)
                need(type(x) is int and rd != 31 and rn != 31, "Unmodeled subtraction")
                s.regs[rd] = (x - ((w >> 10) & 0xfff)) & MASK64
            elif w & 0xFFFFffe0 == 0x1a9f17e0:  # cset Wd,eq
                need(s.flags is not None and type(s.flags[0]) is bool, "Conditional result requires a uniform comparison outcome")
                s.regs[rd] = int(s.flags[0])
            elif w & 0xFFE0FFE0 in (0xAA0003E0, 0x2A0003E0):  # mov Xd/Xm or Wd/Wm: orr ZR,...
                x = register(s, rm)
                need(type(x) is int, "Move must be an ordinary known scalar")
                s.regs[rd] = x if w >> 31 else x & ((1 << 32) - 1)
            elif w & 0xFF800000 == 0x52800000:  # movz Wd,#imm16[,lsl #16]
                shift = ((w >> 21) & 3) * 16
                need(shift < 32, "Invalid immediate width")
                s.regs[rd] = ((w >> 5) & 0xffff) << shift
            elif w == 0x90000003 and pc == 0x58:  # adrp of immutable caller-location constant
                s.regs[3] = ("page", source_location)
            elif w == 0x91000063 and pc == 0x5c:  # add low12 relocated against same constant
                need(register(s, 3) == ("page", source_location), "Failure location not evaluated")
                s.regs[3] = ("location", source_location)
            elif w == 0x94000000 and pc == 0x68:  # relocated bl slice_index_fail
                need(isinstance(size, UIntRange) and register(s, 0) == 0 and register(s, 1) == size and
                     register(s, 2) == 20 and register(s, 3) == ("location", source_location) and
                     s.reads == (160,) and s.allocated_stack_frame, "Incorrect checked failure ABI")
                terminals.append(("range_panic_call", None, s.reads, s.nz)); break
            else:
                raise ValueError(f"Unmodeled AArch64 word 0x{w:08x} at pc=0x{pc:x}")
    return terminals, visited


def p_in_active(offset, size):
    return 0 <= size <= 20 and 0 <= offset and offset % 8 == 0 and offset + 8 <= 8 * size


def disassembly_words(disasm):
    disasm_ops = [(int(addr, 16), int(word, 16)) for addr, word in re.findall(r'^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+\S+', disasm, re.M)]
    need(len(disasm_ops) == 27 and [a for a, _ in disasm_ops] == list(range(0,108,4)),
         "Expected exactly 27 consecutive instruction addresses")
    raw = b''.join(pack('<I', w) for _, w in disasm_ops)
    need(sha256(raw).hexdigest() == TEXT_SHA, "Word bytes drifted")
    return raw, [w for _, w in disasm_ops]


def check_native(root):
    disasm = (root / 'exact_disassembly.txt').read_text(encoding='utf-8')
    text, words = disassembly_words(disasm)
    loc = relocation_checks(disasm)
    embedded = (root / 'is_zero.exact.ll').read_text(encoding='utf-8')
    need(embedded.startswith('define noundef zeroext i1 @'+SYMBOL+'(') and
         'getelementptr inbounds nuw i8, ptr %0, i64 160' in embedded and
         f'@{FAIL}(i64 noundef 0, i64 noundef %3, i64 noundef 20,' in embedded,
         'Compiler bitcode disagrees with object metadata or fail arguments')
    layout = (root / 'layouts.txt').read_text(encoding='utf-8').splitlines()
    need(layout == ['print-type-size type: `core::num::imp::bignum::Big64x20`: 168 bytes, alignment: 8 bytes',
                    'print-type-size     field `.base`: 160 bytes', 'print-type-size     field `.size`: 8 bytes'],
         f"Wrong actual Big64x20 layout {layout!r}")
    attrs = (root / 'fail.attributes.txt').read_text(encoding='utf-8')
    need('attributes #20 = { cold noinline noreturn ' in attrs and 'attributes #51 = { noreturn }' in attrs,
         'Pinned fail path is not a noreturn boundary')
    visited = set(); n_classes = 0
    for n in range(21):
        outcomes, hits = execute(words, n, loc); visited |= hits
        expected = [("return", 0, (160,) + tuple(range(0, 8 * (i + 1), 8)), i) for i in range(n)]
        expected.append(("return", 1, (160,) + tuple(range(0, 8 * n, 8)), None))
        need(len(outcomes) == len(expected) and set(outcomes) == set(expected),
             f"Wrong abstract path partition for size {n}")
        n_classes += len(outcomes)
    outcomes, hits = execute(words, UIntRange(21, MASK64), loc); visited |= hits
    need(outcomes == [("range_panic_call", None, (160,), None)], "Oversized range did not exclusively fail before digit access")
    need(visited == set(range(0, len(text), 4)), "Unmodeled instruction was not reached by the exhaustive partition")
    return {
        'status': 'PASS_SELECTED_LIBCORE_IS_ZERO_AARCH64_EXHAUSTIVE_SYMBOLIC_LEAF',
        'normal_classes': n_classes, 'oversize_unsigned_interval': [21, MASK64],
        'normal_sizes': [0,20], 'opaque_input_limbs': 20, 'bytes_per_limb': 8,
        'subject_text_sha256': TEXT_SHA, 'official_core_rlib_sha256_reference': CORE_ARCHIVE_SHA,
        'object_sha256_reference': CORE_OBJECT_SHA, 'instructions_checked': len(visited),
        'normal_contract': 'Return is true iff all active limbs are zero; read only the metadata and the active prefix until the first nonzero; no object writes.',
        'oversize_contract': 'Delegate (0,size,20,location) to selected noreturn slice_index_fail before any limb read or object write.',
        'boundaries': 'Assumes the selected ABI, aligned live typed input and disjoint valid stack. Checks this instruction/relocation leaf, not arbitrary panic hooks or Rust aliasing.',
    }
