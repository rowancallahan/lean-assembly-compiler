#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults_process.py CHECKED OUT [WORD ..]: mistakes planted in files/process/run.S, at least one for each kind of record; crash.py must notice each, by the requests that the processes make; with a third text only with this operation. After files_host.sh, files/process/build.sh and OUT/p/host. UNPROVEN test glue."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); C, O = map(os.path.abspath, sys.argv[1:3]); text = open(H + "/../files/process/run.S").read()
faults = {
  "nothing": ("start:\n", "start:\n"),
  "1 read: the next answer in the same place": ("  add r12, 512\n", ""),
  "1 read: the block before": ("  mov rdi, r8\n  mov rsi, r12\n", "  lea rdi, [r8 - 1]\n  mov rsi, r12\n"),
  "2 write: its bytes are not skipped": ("  add rbp, 512\n", ""),
  "3 content: always from the beginning": ("  mov r11, r9\n", "  xor r11d, r11d\n"),
  "3 content: no zeros behind the end": ("  jae 2f\n  mov al, [rdx + r11]", "  mov al, [rdx + r11]"),
  "4 flush: forgotten": ("  je flush\n", "  je record\n"),
  "5 end: the reason after this one": ("[rdx + 4 * r8 - 4]", "[rdx + 4 * r8]"),
  "6 both: one byte more of the old block": ("  add rdi, r10\n", "  lea rdi, [rdi + r10 + 1]\n"),
  "6 both: the content not from its beginning": ("  call get\n  xor r11d, r11d\n", "  call get\n  mov r11, r10\n"),
  "6 both: the old block is not read": ("  mov esi, mOne\n  call get\n", "  mov esi, mOne\n"),
  "the state one byte too short": ("  mov ecx, [rbp]                    /*", "  mov ecx, [rbp]\n  dec ecx                    /*"),
  "blocks from the start of the disk": ("  add rdi, [rbx + vFirst]\n", ""),
  "mv: the new name is the old one": ("  mov edi, mNames + 4096 + 1\n  add rdi, rdx\n", "  mov edi, mNames + 4096 + 1\n"),
  "mv: from another directory": ("  repe cmpsb\n  jne elsewhere\n", "  add rsi, rcx\n", "rename"),
  "add as save": ("  mov eax, 1\n#else", "  xor eax, eax\n#else"),
  "cp: a cluster too few": ("  jae 3f\n  mov edi, [rbp]\n", "  jae 3f\n  add rbp, 4\n  mov edi, [rbp]\n"),
  "a disk without flush is written": ("  jnz noflush\n", ""),
  "no question before the first write": ("  mov eax, 5                        /* before", "  mov eax, 99                        /* before"),
  "cat: equal names": ("  mov edx, mOut\n  cmp byte ptr [rdx], 1\n  jne nothing\n  inc", "  mov edx, mOut\n  inc"),
  "an error of a write is not looked at": ("  block 2\n  jnz 1f\n", "  block 2\n"),
  "an error of a read is not looked at": ("  block 1\n  jnz 1f\n", "  block 1\n"),
  "an error of a later flush is not looked at": ("  jnz unsure\n  jmp record\n", "  jmp record\n"),
  "an error in the middle: `nothing changed`": ("  mov qword ptr [rbx + vWrote], 1\n", ""),
  "an error of the first write: `nothing changed`": ("  jmp unsure                        /* nobody", "  jmp diskbad                        /* nobody"),
  "touch: an old file becomes empty": ("  mov eax, 1                        /* add nothing", "  xor eax, eax                      /* add nothing"),
  "touch: no second try": ("  jmp begin\n", "  jmp 1f\n"),
  "touch: tried again for each reason": ("  cmp r8d, 3                        /* no such file: it is a new one */\n  jne 1f\n", ""),
  "no new line": ("  mov al, 10\n", "  mov al, 32\n"),
}
faults = {n: f for n, f in faults.items() if not sys.argv[3:] or n == "nothing" or any(w in n for w in sys.argv[3:])}; bad = [(n, text.count(x)) for n, (x, *_) in faults.items() if text.count(x) != 1]; assert not bad, bad
def one(a):
    i, (n, (x, y, *ops)) = a; f = f"{O}/fault{i}.S"; open(f, "w").write(text.replace(x, y)); r = subprocess.run([H + "/../files/process/build.sh", O, f, f"q{i}"], capture_output=True, text=True); assert r.returncode == 0, (n, r.stderr[-500:])
    r = subprocess.run([H + "/crash.py", C + "/files_run", "600", "1"], capture_output=True, text=True, env=os.environ | {"JOBS": "1", "ONLY": "1", "PROC": f"{O}/p/host {O}/q{i}"} | ({"OPS": ops[0]} if ops else {})); w = [l for l in r.stdout.splitlines() if l.startswith("FAIL")] or r.stderr.splitlines()[-1:]; return n, r.returncode, w[0][:130] if w else ""
rs = []
with ThreadPoolExecutor(4) as x:
    for n, c, w in x.map(one, enumerate(faults.items())): rs.append(bool(c) != (n == "nothing")); print("noticed " if c else "passes  " if n == "nothing" else "MISSED  ", n, "|", w, flush=True)
assert all(rs); print(len(rs) - 1, "planted mistakes noticed")
