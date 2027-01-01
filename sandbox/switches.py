#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""switches.py: `begin` of around.S, as a program of Linux, with the answers of several processors. `cpuid`, `rdmsr`, `wrmsr`, cr4 and `str` are played here from a list; to touch a register that this processor does not have ends the test.
So it is tested which switch is written, when, and with what; not that a real processor then does it: for that the processor must be there."""
import os, re, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(prefix="switches")
t = open(H + "/around.S").read(); t = re.sub(r"/\*.*?\*/", "", t[t.index("\nbegin:"):t.index("\nnote:")], flags=re.S); n = {k: len(re.findall(rf"\b{k}\b", t)) for k in ("cpuid", "rdmsr", "wrmsr")}
for a, b in (("str ax", "xor eax, eax"), ("mov r9, cr4", "mov r9d, 0x40668"), ("cpuid", "call play_cpuid"), ("rdmsr", "call play_rdmsr"), ("wrmsr", "call play_wrmsr")): assert re.search(rf"\b{a}\b", t), a; t = re.sub(rf"\b{a}\b", b, t)
assert not re.search(r"\b(cr\d|in|out|cli|sti|lgdt|lidt|ltr|xsetbv)\b", t), t
open(D + "/t.S", "w").write(f""".intel_syntax noprefix
.globl run
run: push rbx; push rbp; push rdi; push rsi; push r12; push r13; push r14; push r15
  lea r15, [rip + 7777f]
  jmp begin
7777: pop r15; pop r14; pop r13; pop r12; pop rsi; pop rdi; pop rbp; pop rbx; ret
{t}
.irp f, cpuid, rdmsr, wrmsr
play_\\f: push rsi; push rdi; push rbp; push r8; push r9; push r10; push r11; push r15
  push rbx; push rdx; push rcx; push rax
  mov rdi, rsp; mov rbp, rsp; and rsp, -16; call c_\\f; mov rsp, rbp
  pop rax; pop rcx; pop rdx; pop rbx
  pop r15; pop r11; pop r10; pop r9; pop r8; pop rbp; pop rdi; pop rsi; ret
.endr
.data
from: .quad 0
cr4_seen: .quad 0
cr4_new: .quad 0
.section .note.GNU-stack,"",@progbits
""")
open(D + "/t.c", "w").write("""#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32; u64 run(void); int ac; char **av;
static char *find(char k, u32 a, u32 c) { char s[40]; if (k == 'c') sprintf(s, "c%x.%x=", a, c); else sprintf(s, "m%x=", c); for (int i = 1; i < ac; i++) { char *p = av[i], *q = s; while (*q && *p == *q) p++, q++; if (!*q) return p; } return 0; }
void c_cpuid(u64 *r) { char *p = find('c', r[0], (u32)r[0] == 7 ? r[1] : 0); u32 v[4] = {0}; if (p) sscanf(p, "%x,%x,%x,%x", v, v + 1, v + 2, v + 3); r[0] = v[0]; r[3] = v[1]; r[1] = v[2]; r[2] = v[3]; }
void c_rdmsr(u64 *r) { char *p = find('m', 0, r[1]); if (!p) { printf("FAULT read %x\\n", (u32)r[1]); exit(1); } u64 v = strtoull(p, 0, 16); r[0] = (u32)v; r[2] = v >> 32; }
void c_wrmsr(u64 *r) { if (!find('m', 0, r[1])) { printf("FAULT write %x\\n", (u32)r[1]); exit(1); } printf("%x=%llx ", (u32)r[1], (unsigned long long)(r[2] << 32 | (u32)r[0])); }
int main(int c, char **v) { ac = c; av = v; u64 x = run(); puts(x ? "" : "REFUSED"); return 0; }
""")
subprocess.run(["gcc", "-O1", "-no-pie", D + "/t.S", D + "/t.c", "-o", D + "/t"], check=True)
INTEL, AMD = "0=16,756e6547,6c65746e,49656e69", "0=10,68747541,444d4163,69746e65"; ALL = ["c80000001.0=0,0,0,100000", "mc0000080=d01", "m174=10"]; BASE = "c0000080=d00 174=0"
def case(name, want, *a):
    r = subprocess.run([D + "/t", *ALL, *(x if x[0] == "m" else "c" + x for x in a)], capture_output=True, text=True); got = r.stdout.strip(); ok = got == (BASE + " " + want).strip(); print("ok  " if ok else "FAIL", name, "" if ok else f": wanted {want!r}, got {got!r}"); return ok
I = lambda *a: [x.replace("0=16", "0.0=16").replace("0=10", "0.0=10") for x in a]
good = [
    case("QEMU's own: none of them", "", *I(AMD), "1.0=663,0,80000000,0", "7.0=0,0,0,0", "80000000.0=8000000a,0,0,0"),
    case("T480, Kaby Lake R, new microcode: force abort, cpuid", "10f=3 140=1", *I(INTEL), "1.0=806ea,0,0,0", "7.0=0,0,0,2000", "m10f=2", "mce=80000000", "m140=0"),
    case("the same with the list of capabilities, without IA32_TSX_CTRL", "10f=1 140=5", *I(INTEL), "1.0=806ec,0,0,0", "7.0=0,0,0,20002000", "m10a=2b", "m10f=0", "mce=80000000", "m140=4"),
    case("a Kaby Lake that cannot make cpuid a fault", "", *I(INTEL), "1.0=906e9,0,0,0", "7.0=0,0,0,0", "mce=0"),
    case("Comet Lake with IA32_TSX_CTRL", "122=3 140=1", *I(INTEL), "1.0=806ec,0,0,0", "7.0=0,0,0,20000000", "m10a=ab", "m122=0", "mce=80000000", "m140=0"),
    case("Alder Lake: umwait; a model of which we do not know", "e1=5", *I(INTEL), "1.0=906a3,0,0,0", "7.0=0,0,20,20000000", "m10a=2b", "me1=186a0"),
    case("Sapphire Rapids: transactions and umwait", "122=3 e1=5", *I(INTEL), "1.0=806f8,0,0,0", "7.0=0,0,20,20000000", "m10a=ab", "m122=0", "me1=0"),
    case("Kaby Lake, in a virtual machine: cpuid stays", "", *I(INTEL), "1.0=806ea,0,80000000,0", "7.0=0,0,0,0"),
    case("AMD Zen 4: cpuid, the other bits stay", "c0010015=909000011", *I(AMD), "1.0=a60f12,0,0,0", "7.0=0,0,0,0", "80000000.0=80000028,0,0,0", "80000021.0=62fcf,0,0,0", "mc0010015=109000011"),
    case("AMD Zen 2: no such bit", "", *I(AMD), "1.0=870f10,0,0,0", "7.0=0,0,0,0", "80000000.0=80000020,0,0,0")]
print(f"{sum(good)} of {len(good)}"); sys.exit(not all(good))
