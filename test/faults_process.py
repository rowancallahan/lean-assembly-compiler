#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults_process.py CHECKED OUT [WORD ..]: mistakes planted in files/process/run.S and rounds.lean, at least one for each kind of record; crash.py must notice each, by the requests that the processes make; with a third text only with this operation. After files_host.sh, files/process/build.sh and OUT/p/host. UNPROVEN test glue."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C, O = map(os.path.abspath, sys.argv[1:3]); D = H + "/../files/process/"; text, rounds = open(D + "run.S").read(), open(D + "rounds.lean").read(); of = lambda f: rounds if isinstance(f, R) else text
class R(tuple):
    def __new__(c, *a): return super().__new__(c, a)
faults = {      # R: in rounds.lean, else in run.S
  "nothing": ("start:\n", "start:\n"),
  "1 read: the next answer in the same place": R(".lea 12 12 512, ", ""),
  "1 read: the block before": R(".mov 6 12, .num 2 1", ".mov 6 12, .lea 8 8 minus1, .num 2 1"),
  "2 write: its bytes are not skipped": R(".mov 6 5, .mov 5 1, .num 2 2", ".mov 6 5, .num 2 2"),
  "3 content: always from the beginning": R(".mov 11 9, .num 10 0", ".num 11 0, .num 10 0"),
  "3 content: no zeros behind the end": R(".jcc atLeast 28, ", ""),
  "4 flush: forgotten": R(".jcc equal flush", ".jcc equal record"),
  "5 end: the reason after this one": ("[rdx + 4 * r8 - 4]", "[rdx + 4 * r8]"),
  "6 both: one byte more of the old block": R(".add 7 10, .num 1 512", ".add 7 10, .lea 7 7 1, .num 1 512"),
  "6 both: the content not from its beginning": R(".mov 8 9, .num 11 0]", ".mov 8 9, .mov 11 10]"),
  "6 both: the old block is not read": R(".num 2 1, .adr 13 26, .jmp ask, ", ""),
  "the state one byte too short": R(".ld 1 5 0], low 1, [", ".ld 1 5 0], low 1, [.lea 1 1 minus1, "),
  "blocks from the start of the disk": R(".ld 7 3 0, .add 7 8", ".mov 7 8"),
  "the first state: one block less": R(".jcc unequal long, .shl 0 32", ".jcc unequal long, .lea 0 0 minus1, .shl 0 32"),
  "the first state: the content one byte longer": R(".ld 0 3 16, .mov 1 0", ".ld 0 3 16, .lea 0 0 1, .mov 1 0"),
  "the first state: no new name": R(".lea 1 1 11, ", "", "rename"),
  "mv: the new name is the old one": ("  mov edi, mNames + 4096 + 1\n  add rdi, rdx\n", "  mov edi, mNames + 4096 + 1\n"),
  "mv: from another directory": ("  repe cmpsb\n  jne elsewhere\n", "  add rsi, rcx\n", "rename"),
  "add as save": ("  mov eax, 1\n#else", "  xor eax, eax\n#else"),
  "cp: a cluster too few": ("  jae 3f\n  mov edi, [rbp]\n", "  jae 3f\n  add rbp, 4\n  mov edi, [rbp]\n"),
  "a disk without flush is written": ("  jnz noflush\n", ""),
  "no question before the first write": ("  mov eax, 5                        /* before", "  mov eax, 99                        /* before"),
  "cat: equal names": ("  mov edx, mOut\n  cmp byte ptr [rdx], 1\n  jne nothing\n  inc", "  mov edx, mOut\n  inc"),
  "an error of a write is not looked at": R(".cmpi 0 0, .jcc unequal no, .jr 13", ".cmpi 2 2, .jcc equal 33, .cmpi 0 0, .jcc unequal no, .lab 33, .jr 13"),
  "an error of a read is not looked at": R(".cmpi 0 0, .jcc unequal no, .jr 13", ".cmpi 2 1, .jcc equal 33, .cmpi 0 0, .jcc unequal no, .lab 33, .jr 13"),
  "an error of a later flush is not looked at": R(".jcc equal record, .jmp no", ".jmp record"),
  "an error in the middle: `nothing changed`": R(".num 1 1, .st 3 64 1, ", ""),
  "an error of the first write: `nothing changed`": ("  jmp unsure                        /* nobody", "  jmp diskbad                        /* nobody"),
  "touch: an old file becomes empty": ("  mov eax, 1                        /* add nothing", "  xor eax, eax                      /* add nothing"),
  "touch: no second try": ("  mov qword ptr [rbx + vOp], 0\n  jmp rounds\n", "  jmp 1f\n"),
  "touch: tried again for each reason": ("  cmp r8, 3                         /* no such file: it is a new one */\n  jne 1f\n", ""),
  "no new line": ("  mov al, 10\n", "  mov al, 32\n"),
}
faults = {n: f for n, f in faults.items() if not sys.argv[3:] or n == "nothing" or any(w in n for w in sys.argv[3:])}; bad = [(n, of(f).count(f[0])) for n, f in faults.items() if of(f).count(f[0]) != 1]; assert not bad, bad
def one(a):
    i, (n, z) = a; x, y, *ops = z; f = f"{O}/fault{i}" + (".lean" if isinstance(z, R) else ".S"); open(f, "w").write(of(z).replace(x, y)); r = subprocess.run([H + "/../files/process/build.sh", O, *([D + "run.S", f"q{i}", f] if isinstance(z, R) else [f, f"q{i}"])], capture_output=True, text=True); assert r.returncode == 0, (n, r.stderr[-500:])
    r = subprocess.run([H + "/crash.py", C + "/files_run", "600", "1"], capture_output=True, text=True, env=os.environ | {"JOBS": "1", "ONLY": "1", "PROC": f"{O}/p/host {O}/q{i}"} | ({"OPS": ops[0]} if ops else {})); w = [l for l in r.stdout.splitlines() if l.startswith("FAIL")] or r.stderr.splitlines()[-1:]; return n, r.returncode, w[0][:130] if w else ""
rs = []
with ThreadPoolExecutor(4) as x:
    for n, c, w in x.map(one, enumerate(faults.items())): rs.append(bool(c) != (n == "nothing")); print("noticed " if c else "passes  " if n == "nothing" else "MISSED  ", n, "|", w, flush=True)
assert all(rs); print(len(rs) - 1, "planted mistakes noticed")
