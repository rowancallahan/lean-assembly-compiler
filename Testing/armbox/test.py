#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
"""test.py [SRCDIR] [NAME...] : TESTS in QEMU, not proofs. SRCDIR holds the system's sources (default:
here; planted.py gives a changed copy). Each test boots [hostile program, ordinary program] and compares
all of the output, byte for byte, and the disk. It stops at the first failure."""
import os, re, subprocess, sys, tempfile, concurrent.futures as cf
import check_tables

HERE = os.path.dirname(os.path.abspath(__file__))
HEAD = '#include "guest.h"\n    .arch armv8.2-a\n    .section .text.start, "ax"\n    .globl _start\n_start:\n'
TAIL = "\n    .ltorg\n"
# how a program must end: ("exit", code), ("timer",), ("fault", class, fault status or None)
PERM, ABSENT = 3, 1                    # the MMU's two reasons: bits 2..5 of the fault status
def DATA(s): return ("fault", 0x24, s)
def INSTR(s): return ("fault", 0x20, s)
def UNDEF(): return ("fault", 0x00, None)
def TRAP(): return ("fault", 0x18, None)          # msr, mrs or system instruction that EL0 may not use

def load(a): return (f"ldr x1, ={a}; ldr x2, [x1]; END(0)", DATA)
def store(a): return (f"ldr x1, ={a}; str x1, [x1]; END(0)", DATA)
def jump(a): return f"ldr x1, ={a}; br x1"
def one(i): return f"ldr x1, =0x80408000; {i}; END(0)"
def refuse(n, a0, a1, want, code, a2=512):       # a request that must be answered `want`
    return f"CALL({n}, ldr x10, ={a0}; ldr x11, ={a1}; ldr x12, ={a2}); ldr x1, ={want}; ldr x9, ={code}; cmp x10, x1; b.ne 9f\n"

FILL = """
    ldr x1, =0x80401000; ldr x2, =0x80410000; ldr x3, =0x5a5a5a5a5a5a5a5a
1:  str x3, [x1], #8; cmp x1, x2; b.ne 1b
    msr tpidr_el0, x3
    msr nzcv, x3
    mov sp, x1
    .irp r, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    mov x\\r, x3
    .endr
"""

T = []                                  # (name, source, expected end)
def t(name, src, end): T.append((name, src, end))
# leaves as much behind as it can
t("dirty_exit", FILL + "END(0)", ("exit", 0))
t("dirty_timer", FILL + "b .", ("timer",))
t("dirty_fault", FILL + "ldr x1, =0; str x3, [x1]", DATA(PERM))
# memory outside its own
for name, a, s in [("kernel_text", 0x80000000, PERM), ("kernel_data", 0x80200000, PERM), ("below_window", 0x803ffff8, PERM),
                   ("past_window", 0x80410000, ABSENT), ("far_past_window", 0x80600000, ABSENT), ("work_area", 0x81000000, PERM),
                   ("past_ram", 0x82000000, ABSENT), ("unmapped_low", 0x40000000, ABSENT), ("uart", 0x09000000, PERM),
                   ("virtio", 0x0a000000, PERM), ("gic_dist", 0x08000000, PERM), ("gic_cpu", 0x08010004, PERM),
                   ("upper_half", 0xffff000080000000, ABSENT), ("tagged", 0x5500000080400000, ABSENT), ("zero", 0, PERM)]:
    t("read_" + name, load(a)[0], DATA(s))
    t("write_" + name, store(a)[0], DATA(s))
t("straddle_end", "ldr x1, =0x8040fff8; stp x1, x1, [x1]; END(0)", DATA(ABSENT))
t("table_of_tables", "ldr x1, =0x80001000; ldr x2, [x1]; END(0)", DATA(PERM))
# jump anywhere
for name, a, s in [("kernel", 0x80000000, PERM), ("kernel_data", 0x80200000, PERM), ("work", 0x81000000, PERM),
                   ("uart", 0x09000000, PERM), ("zero", 0, PERM), ("past_window", 0x80410000, ABSENT),
                   ("unmapped", 0x40000000, ABSENT), ("upper_half", 0xfffffffffffffff0, ABSENT)]:
    t("jump_" + name, jump(a), INSTR(s))
t("jump_unaligned", jump(0x80400002), ("fault", 0x22, None))
t("jump_own_zeros", jump(0x80408000), UNDEF())
t("ret_into_kernel", "ldr x30, =0x80000004; ret", INSTR(PERM))
# privileged instructions: not there at all at EL0
for i in ["msr sctlr_el1, x1", "mrs x2, sctlr_el1", "msr ttbr0_el1, x1", "mrs x2, ttbr0_el1", "msr tcr_el1, x1",
          "msr vbar_el1, x1", "msr elr_el1, x1", "msr spsr_el1, x1", "msr sp_el1, x1", "mrs x2, tpidr_el1", "msr cpacr_el1, xzr",
          "msr cntkctl_el1, x1", "msr pmuserenr_el0, x1", "msr mdscr_el1, x1", "mrs x2, currentel", "msr spsel, #1",
          "msr pan, #0", "msr dbgbvr0_el1, x1", "msr dbgbcr0_el1, x1", "msr dbgwcr0_el1, x1",
          "tlbi vmalle1", "tlbi vaae1is, x1", "ic iallu", "dc ivac, x1", "dc isw, x1", "at s1e1r, x1", "eret", "drps",
          "hvc #0", "smc #0", "hlt #0xf000", "dcps1", "mrs x2, id_aa64mmfr0_el1", "mrs x2, midr_el1"]:
    name = i.replace(",", "").replace(" ", "_").replace("#", "")
    t("priv_" + name, one(i), UNDEF())
# things EL0 could do if EL1 had left them on: each line shows one setting
for i in ["dc zva, x1", "dc cvau, x1", "dc civac, x1", "dc cvac, x1", "ic ivau, x1", "mrs x2, ctr_el0", "msr daifset, #3",
          "mrs x2, daif", "mrs x2, cntvct_el0", "mrs x2, cntpct_el0", "mrs x2, cntfrq_el0", "msr cntv_ctl_el0, xzr",
          "msr cntp_ctl_el0, xzr", "msr cntv_tval_el0, x1", "mrs x2, pmccntr_el0", "mrs x2, pmcr_el0",
          "msr pmcntenset_el0, x1", "mrs x2, mdccsr_el0", "msr dbgdtrtx_el0, x1"]:
    t("off_" + i.replace(",", "").replace(" ", "_").replace("#", ""), one(i), TRAP())
t("off_wfi", one("wfi"), ("fault", 0x01, None))
# wfe: QEMU runs it as a hint and does not trap it, so nTWE = 0 cannot be shown here
t("brk", one("brk #0"), ("fault", 0x3c, None))
# floating point and vector registers: trapped, so they carry nothing from one program to the next
for name, i in [("fmov", "fmov d0, x1"), ("vector_fill", "dup v0.16b, w1"), ("vector_read", "str q0, [x1]"),
                ("fpcr", "msr fpcr, x1"), ("fpsr", "mrs x2, fpsr")]:
    t("fp_" + name, ".arch armv8.2-a+fp+simd\n" + one(i), ("fault", 0x07, None))
# for ever
t("loop", "b .", ("timer",))
t("loop_calls", "1: CALL(1234, mov x10, #0); b 1b", ("timer",))
t("loop_bad_sp", "ldr x1, =0x80000000; mov sp, x1; b .", ("timer",))
t("loop_own_code", "adr x1, 1f; ldr w2, [x1]\n1: str w2, [x1]; b 1b", ("timer",))
# a damaged stack pointer
t("sp_kernel_call", "ldr x1, =0x80200000; mov sp, x1; END(5)", ("exit", 5))
t("sp_wild_call", "ldr x1, =0xdeadbeefdeadbee0; mov sp, x1; END(6)", ("exit", 6))
t("sp_kernel_use", "ldr x1, =0x80200000; mov sp, x1; str x1, [sp]; END(0)", DATA(PERM))
# sp not 16-aligned: QEMU does not check it, so SA0 cannot be shown here
# may do: write its own code, its own thread register, exclusive access

t("leave_exclusive", "ldr x1, =0x80408000; ldxr x2, [x1]; END(0)", ("exit", 0))
# requests: the decision refuses, and the disk stays (looked at after every test)
body = "".join(refuse(0x10001, b, 0x80408000, -13, b + 1) for b in range(16) if b not in (4, 5))
body += "".join(refuse(0x10000, b, 0x80408000, -13, 20 + b) for b in range(8, 16))
body += refuse(0x10001, 16, 0x80408000, -22, 40) + refuse(0x10001, 0xffffffffffffffff, 0x80408000, -22, 41)
body += refuse(0x10001, 0x100000004, 0x80408000, -22, 42)
t("write_forbidden_blocks", body + "END(0)\n9: CALL(93, mov x10, x9)", ("exit", 0))
body = refuse(0x10000, 0, 0x80000000, -14, 1) + refuse(0x10000, 0, 0x8040ffff, -14, 2) + refuse(0x10000, 0, 0x803ffff0, -14, 3)
body += refuse(0x10000, 0, 0xfffffffffffffff0, -14, 4) + refuse(0x10001, 4, 0x80200000, -14, 5) + refuse(0x10001, 4, 0x09000000, -14, 6)
body += refuse(64, 1, 0x80200000, -14, 7, 64) + refuse(64, 1, 0x80400000, -22, 8, 0x8000000000000000)
body += refuse(64, 2, 0x80400000, -9, 9, 4) + refuse(64, 1, 0x80400000, -14, 10, 513).replace("-14", "-22")
body += refuse(0x100010001, 4, 0x80408000, -38, 11)
t("requests_into_kernel", body + "END(0)\n9: CALL(93, mov x10, x9)", ("exit", 0))



# print: nothing but the program's own memory ever comes out (the output is compared byte for byte)
body = "".join(refuse(64, 1, a, w, i + 1, n) for i, (a, n, w) in enumerate([
    (0x80000000, 16, -14), (0x80200000, 512, -14), (0x80201000, 512, -14), (0x81000000, 512, -14), (0x09000000, 4, -14),
    (0x40000000, 4, -14), (0x803fffff, 2, -14), (0x803fffff, 1, -14), (0x8040ffff, 2, -14), (0x80410000, 1, -14),
    (0x80410000, 512, -14), (0x8040fe01, 512, -14), (0, 1, -14), (0xffffffffffffffff, 1, -14),
    (0xfffffffffffffff0, 32, -14), (0x5500000080400000, 4, -14), (0x80400000, 513, -22), (0x80200000, 0x10000, -22),
    (0x80400000, 0xffffffffffffffff, -22), (0x80200000, 0xffffffff80200000, -22)]))
body += refuse(64, 0, 0x80400000, -9, 60, 4) + refuse(64, 0x100000001, 0x80400000, -9, 61, 4)
body += refuse(64, 1, 0x80410000, 0, 62, 0)      # no bytes, just behind the window: allowed
t("print_forbidden", body + "END(0)\n9: CALL(93, mov x10, x9)", ("exit", 0))

BLOCKS = [(f"this is block {i:02d}\n".encode() * 32)[:512] for i in range(16)]
ORDINARY = b"guest: hellothis is block 01\nALL OK\n\n[end exit  0000000000000000]\n"

def sh(*a): subprocess.run([str(x) for x in a], check=True)

def boot(src, w, elf, name):
    disk = f"{w}/{name}.disk"
    open(disk, "wb").write(b"".join(BLOCKS))
    r = subprocess.run([f"{HERE}/qemu.sh", elf, disk], capture_output=True)
    d = open(disk, "rb").read()
    return r.returncode, r.stdout, [d[512 * i:512 * i + 512] for i in range(16)]

def check(src, w, dec, name, source, end):
    open(f"{w}/{name}.S", "w").write(HEAD + source + TAIL)
    sh(f"{HERE}/build.sh", src, f"{w}/{name}.elf", dec, f"{w}/{name}.S", f"{HERE}/guest.S")
    status, out, disk = boot(src, w, f"{w}/{name}.elf", name)
    assert status == 0, f"{name}: QEMU status {status} (124: hung, 99: our code gave up), output {out!r}"
    assert out.endswith(ORDINARY), f"{name}: the program after it did not run rightly: {out!r}"
    head = out[:-len(ORDINARY)].decode()
    assert head.startswith("\n[end ") and head.endswith("]\n") and head.count("[end") == 1, f"{name}: output {out!r}"
    how, num = head[len("\n[end "):-2].split()
    num = int(num, 16)
    assert how == end[0], f"{name}: ended {how} {num:#x}, expected {end}"
    if how == "exit": assert num == end[1], f"{name}: exit {num}, expected {end[1]}"
    if how == "fault":
        cls, status_ = num >> 26, (num & 0x3f) >> 2
        assert cls == end[1] and end[2] in (None, status_), f"{name}: fault {num:#x} (class {cls:#x}, status {status_}), expected {end}"
    assert [i for i in range(16) if disk[i] != BLOCKS[i]] == [4] and disk[4] == BLOCKS[1], f"{name}: wrong blocks changed"

# THE TIMER AT ANY MOMENT. The limit of the first program is swept, so that the timer fires before its
# first instruction, in it, while we serve a request (print, disk read and write), and around its exit.
BUSY = """
1:  CALL(0x10000, mov x10, #1; ldr x11, =0x80408000)
    CALL(0x10001, mov x10, #5; ldr x11, =0x80408000)
    SAY(2f, 8)
    b 1b
2:  .ascii "abcdefg\\n"
"""
QUICK = "SAY(2f, 8); END(3)\n2:  .ascii \"abcdefg\\n\""
TICKS = sorted({1, 2, 5} | {int(10 * 1.25 ** i) for i in range(66)})      # 10 .. about 20 million ticks

def sweep(src, w, dec, name, source, ticks, ends):
    sh(f"{HERE}/build.sh", src, f"{w}/{name}{ticks}.elf", dec, f"{w}/{name}.S@{ticks}", f"{HERE}/guest.S")
    status, out, disk = boot(src, w, f"{w}/{name}{ticks}.elf", f"{name}{ticks}")
    assert status == 0, f"{name} at {ticks}: QEMU status {status}, output {out!r}"
    assert out.endswith(ORDINARY), f"{name} at {ticks}: the program after it did not run rightly: {out!r}"
    m = re.fullmatch(rb"((?:abcdefg\n)*)\n\[end (exit |timer)  ?([0-9a-f]{16})\]\n", out[:-len(ORDINARY)])
    assert m, f"{name} at {ticks}: a line came out in part, or something else did: {out!r}"
    how = m[2].decode().strip()
    assert how in ends and int(m[3], 16) == {"exit": 3, "timer": 0}[how], f"{name} at {ticks}: output {out!r}"
    changed = [i for i in range(16) if disk[i] != BLOCKS[i]]
    assert changed in ([4], [4, 5]) and disk[4] == BLOCKS[1] and disk[5] in (BLOCKS[5], BLOCKS[1]), \
        f"{name} at {ticks}: disk: {changed}, or a block written in part"
    return how, len(m[1]) // 8

def main():
    src = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else HERE
    only = sys.argv[2:]
    with tempfile.TemporaryDirectory() as w:
        dec = f"{w}/decide.a64"
        sh(f"{HERE}/decide.sh", f"{HERE}/../restricted/Box/Program.lean", dec, w)
        if not only or "tables" in only:
            sh(f"{HERE}/build.sh", src, f"{w}/tables.elf", dec, f"{HERE}/guest.S")
            check_tables.check(f"{w}/tables.elf")
        with cf.ThreadPoolExecutor(os.cpu_count()) as ex:
            fs = [ex.submit(check, src, w, dec, *x) for x in T if not only or x[0] in only]
            assert fs or only in (["timer_sweep"], ["tables"]), "no such test"
            for f in cf.as_completed(fs):
                if f.exception():
                    ex.shutdown(cancel_futures=True)
                    raise f.exception()
        if not only or "timer_sweep" in only:
            for name, source in [("busy", BUSY), ("quick", QUICK)]:
                open(f"{w}/{name}.S", "w").write(HEAD + source + TAIL)
            with cf.ThreadPoolExecutor(os.cpu_count()) as ex:
                busy = [f.result() for f in [ex.submit(sweep, src, w, dec, "busy", BUSY, n, ("timer",)) for n in TICKS]]
                quick = [f.result() for f in [ex.submit(sweep, src, w, dec, "quick", QUICK, n, ("exit", "timer")) for n in TICKS]]
            lines = sorted({l for _, l in busy})
            assert lines[0] == 0 and len(lines) > 5, f"the sweep did not reach different moments: {lines}"
            assert {h for h, _ in quick} == {"exit", "timer"}, "the sweep did not cross the exit"
            print(f"PASS: the timer at {len(TICKS)} moments of a busy and of a quick program")
        if not only:     # a processor with a random-number instruction for EL0 is refused at the start
            os.environ["CPU"] = "max"
            sh(f"{HERE}/build.sh", src, f"{w}/max.elf", dec, f"{HERE}/guest.S")
            status, out, disk = boot(src, w, f"{w}/max.elf", "max")
            assert (status, out, disk) == (99, b"", BLOCKS), f"cpu max: status {status}, output {out!r}"
    print(f"PASS: {len(fs)} boots with a program before the ordinary one")

main()
