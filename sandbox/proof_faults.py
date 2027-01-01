#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""proof_faults.py LEANDIR WORK: after check.sh LEANDIR: a mistake is planted in a copy of what Lean checks, one at a time, and a proof must break.
A mistake in the machine code of the base is planted in the proof's own text of that piece, too: else only the line would break that says `this is the code` (at_.., open_..), and that says nothing about the reasoning. So a mistake counts as noticed only if another theorem breaks."""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
O, W = (os.path.abspath(a) for a in sys.argv[1:3]); B, S = "SandCode", "ProgramSys"
# name; then for each place: file, old, new
L = [("base: another block (its two halves changed places)", (B, ".ld 8 11 184, .ld 1 11 192, .ld 2 11 200]", ".ld 8 11 184, .ld 1 11 200, .ld 2 11 192]")),
  ("base: another block (the high half is lost)", (B, ".shl 8 32, .or 8 1, .ld 1 3 0", ".shl 8 33, .or 8 1, .ld 1 3 0")),
  ("base: another disk (the table of disks is read with a wrong step)", (B, ".jcc atLeast stop, .shl 8 6, .num 3 DEV", ".jcc atLeast stop, .shl 8 5, .num 3 DEV")),
  ("base: a disk is used without a look whether it is still the same", (B, "there 267, itself, again", "there 267, good, again"), (B, "there 268, itself, again", "there 268, good, again"), ("Disks", "[Code.vars, Code.itself, Code.again,", "[Code.vars, Code.good, Code.again,")),
  ("base: a partition is used like a whole disk", (B, ".cmpi 0 0, .jcc unequal stop, .ld 0 3 0, .ld 1 11 X", ".ld 0 3 0, .ld 1 11 X")),
  ("base: a write goes to the function that reads", (B, "device, [.ld 0 3 24], gate 209", "device, [.ld 0 3 16], gate 209"), ("Disks", "itselfCode 24 209", "itselfCode 16 209")),
  ("base: the block that is written is another part of the memory", (B, ".num 12 (W + 0x1320000), .num 13 BUF", ".num 12 (W + 0x1320200), .num 13 BUF"), ("Disks", ".num 12 (Code.W + 0x1320000), .num 13 Code.BUF", ".num 12 (Code.W + 0x1320200), .num 13 Code.BUF")),
  ("base: an error of a write is called good", (B, "gate 209, sure, [.jmp glad]", "gate 209, [.jmp glad]"), ("Disks", "def code209 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.sad, .jmp", "def code209 : List Ins := List.flatten [Code.vars, [.jmp")),
  ("base: a record is left out", (B, ".shr 9 32, .lea 3 3 16", ".shr 9 32, .lea 3 3 32"), ("Does", ".shr 9 32, .lea 3 3 16", ".shr 9 32, .lea 3 3 32")),
  ("base: one record more, behind the last one", (B, ".lea 9 3 16, .ld 0 11 216", ".lea 9 3 0, .ld 0 11 216"), ("Does", ".lea 9 3 16, .ld 0 11 216", ".lea 9 3 0, .ld 0 11 216")),
  ("base: no stop at the end of the records", (B, ".cmp 0 9, .jcc below stop, .ld 8 3 0", ".cmp 0 9, .ld 8 3 0"), ("Does", ".cmp 0 9, .jcc below Code.stop, .ld 8 3 0", ".cmp 0 9, .ld 8 3 0")),
  ("base: no stop for a number that is written outside", (B, "[.lab poke, .cmpi 8 (SIZE - 8 + 1), .jcc atLeast stop,", "[.lab poke,"), ("Does", "[.cmpi 8 (Code.SIZE - 8 + 1), .jcc atLeast Code.stop,", "[")),
  ("base: that stop is one byte too late", (B, ".cmpi 8 (SIZE - 8 + 1)", ".cmpi 8 (SIZE - 8 + 2)"), ("Does", ".cmpi 8 (Code.SIZE - 8 + 1)", ".cmpi 8 (Code.SIZE - 8 + 2)")),
  ("base: no stop for a disk that is not there", (B, "def device : List Ins := [.ld 0 11 136, .cmp 8 0, .jcc atLeast stop,", "def device : List Ins := [.ld 0 11 136,")),
  ("base: no stop after a program that did not end well", (B, "[.lab 204, .cmpi 7 0, .jcc unequal stop,", "[.lab 204,"), ("Called", "def code204 : List Ins := [.cmpi 7 0, .jcc unequal Code.stop,", "def code204 : List Ins := [")),
  # not here: `enter` without its stops for places outside; no proof breaks, for sys never gives such a record (`orders` in proofs/Neat.lean)
  ("base: around.S gets the page tables at their address in the window, not at the real one", (B, ".mov 2 1, .add 2 0, .ld 0 11 16, .add 2 0, .mov 1 8", ".mov 2 1, .add 2 0, .ld 0 11 16, .mov 1 8"), ("Rings", ".mov 2 1, .add 2 0, .ld 0 11 16, .add 2 0, .mov 1 8", ".mov 2 1, .add 2 0, .ld 0 11 16, .mov 1 8")),
  ("base: the marks of the processor stay in the page tables", (B, "0xFFFFFFFFFFFFFF9F", "0xFFFFFFFFFFFFFFFF"), ("Rings", ".num 1 0xFFFFFFFFFFFFFF9F, .lab 225", ".num 1 0xFFFFFFFFFFFFFFFF, .lab 225")),
  ("base, start: the first record asks for more than the zeros at 0", (B, ".num 0 (512 * 4294967296), .st 3 0 0", ".num 0 (1024 * 4294967296), .st 3 0 0"), ("Began", ".num 0 (512 * 4294967296), .st 3 0 0", ".num 0 (1024 * 4294967296), .st 3 0 0")),
  ("base: STOP goes to another function of the firmware", (B, "[.lab 234, .ld 1 11 88, .ld 0 11 80]", "[.lab 234, .ld 1 11 88, .ld 0 11 48]"), ("Stops", ".ld 1 11 88, .ld 0 11 80", ".ld 1 11 88, .ld 0 11 48")),
  ("base: after STOP it goes on with the records", (B, "[.lab 223, .jmp 223]", "[.lab 223, .jmp loop]"), ("Stops", "behind 223 = [.jmp 223]", "behind 223 = [.jmp Code.loop]")),
  ("sys: a write without a look at the rights", (S, "p != 0 && may 9 x 848 (l8 x 712) a == 1", "p != 0")),
  ("sys: a write is looked at with the rights to read", (S, "may 9 x 848 (l8 x 712) a == 1", "may 9 x 720 (l8 x 704) a == 1")),
  ("sys: the block behind the one that was asked for", (S, "told x (store x a (", "told x (store x (a + 1) (")),
  ("sys: a command begins without a second look at the limits", (S, " && alike 34 x 1296 1792 == 1", "")),
  ("sys: a command begins without a second look at the mark", (S, "l8 x 768 == 0x20584F42444E4153 && l4 x 776 == 0x4B534944 && l4 x 1222", "l4 x 1222")),
  ("sys: another disk", (S, "rcd x 6 (g x 9) s", "rcd x 6 (g x 11) s")),
  ("sys: typed rights beyond the limits", (S, " && part 9 x 928 (l8 x 792) 656 (l8 x 520) == 1", "")),
  ("sys: limits on partition 1", (S, "part 9 x 1040 1 672", "part 9 x 1024 1 672")),
  ("sys: a process gives more rights than it has", (S, " && part 9 x 848 (l8 x 712) 1160 (l8 x 1024) == 1", "")),
  ("sys: a process runs with the page tables of the next one", (S, "rcd x 9 (pRC x i) (tAB x i) 0 o", "rcd x 9 (pRC x i) (tAB x (i + 1)) 0 o")),
  ("sys: one record more, behind the order to run `sys`", (S, "run x 0 (512 + n) (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o)))", "cp x a 512 n (run x 0 (512 + n) (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o))))")),
  ("sys: zeros whose length is no multiple of 8", (S, "zer x 0x1308000 0x30110", "zer x 0x1308000 0x3010F")),
  ("sys: 13 goes beyond the window of BOSS", (S, "0x9000 4096", "0x9000 8192")),
  ("letters: `8-20` is one block too short", (S, "then ends x p - a + 1 else 0", "then ends x p - a else 0")),
  ("letters: `20-8` is not refused", (S, " && a ≤ ends x p && ends x p ≤ g x 10", " && ends x p ≤ g x 10")),
  ("letters: a range beyond the end of the disk", (S, " && ends x p ≤ g x 10 then", " then")),
  ("letters: a partition beyond the end of the disk", (S, " && a + l4 x (pt x (rd x p - 48) + 12) ≤ g x 10 + 1 then", " then")),
  ("letters: a ninth right", (S, "z == 0 || k == 8 then", "z == 0 || k == 9 then")),
  ("letters: a deleted partition counts", (S, " && rd x (pt x (rd x p - 48) + 4) != 0", "")),
  ("keys: Backspace takes two letters away", (S, "ce x 12 (n - 1)", "ce x 12 (n - 2)")),
  ("keys: a letter lands one place too far", (S, "(pk x (lIN x + n) k o)", "(pk x (lIN x + n + 1) k o)")),
  ("keys: the 201st letter counts", (S, "k ≤ 126 && n < 200", "k ≤ 126 && n < 201")),
  ("sys: a read without a look at the rights", (S, "p != 0 && may 9 x 720 (l8 x 704) a == 1", "p != 0")),
  ("load: the file lands 512 bytes too far", (S, "(file 8192 x 518 0 0 (mEM x 0) (mEM x 0 + b4 x 514)", "(file 8192 x 518 0 0 (mEM x 0 + 512) (mEM x 0 + b4 x 514 + 512)")),
  ("load: the last block of the file comes whole", (S, "(if e - a < 512 then e - a else 512)", "512")),
  ("load: the second block of a cluster again and again", (S, "file n x p (s + 1) (j - 1)", "file n x p s (j - 1)")),
  ("load: a cluster has one block more", (S, "file n x (p + 4) (b4 x p) (rd x 513) a e o", "file n x (p + 4) (b4 x p) (rd x 513 + 1) a e o")),
  ("load: the first cluster is left out", (S, "(file 8192 x 518 0 0", "(file 8192 x 522 0 0")),
  ("load: blocks are counted from the begin of the disk", (S, "(load x (g x 17 + s) o)", "(load x s o)")),
  ("load: no zeros where no byte of the file is", (S, "(zer x (mEM x 0) 0x4000000 (early x o))", "(early x o)")),
  ("load: the typed words lie 8 bytes too far", (S, "(mEM x 0 + 0x200000) (g x 19)", "(mEM x 0 + 0x200008) (g x 19)")),
  ("load: the program begins at its second byte", (S, "(reg x i 16 0x80000000", "(reg x i 16 0x80000001")),
  ("load: the program does not see all of its rights", (S, "(mEM x i + 0x1FF100) 272", "(mEM x i + 0x1FF100) 264")),
  ("load: a file over 1 MiB", (S, "if 1048576 < b4 x 514 then bad x 5 o else ", "")),
  ("load: a file that is not there", (S, "if k == 0 then bad x 4 o else", "if k == 0 then nxt x 9 (oUT x) (g x 1) o else")),
  ("load: an empty file is started", (S, "if b4 x 514 == 0 then bad x 23 o else\n  ", "")),
  ("load: `fat` may want a sector behind partition 1", (S, " || g x 22 ≤ b4 x 513 then", " then")),
  ("load: a volume may be larger than its partition", (S, "if g x 21 == 0 && g x 22 < l4 x 512 then bad x 4 o else\n  ", "")),
  ("load: by one sector", (S, "g x 22 < l4 x 512", "g x 22 + 1 < l4 x 512")),
  ("load: the size of partition 1 is that of partition 2", (S, "l4 x (pt x 1 + 12)", "l4 x (pt x 2 + 12)")),
  ("load: after Enter block 2 is read, not block 1", (S, "(load x 1 (ce x 13 (g x 1 - 1)", "(load x 2 (ce x 13 (g x 1 - 1)")),
  ("load: `fat` gets another block than the one it asked for", (S, "(load x (g x 17 + b4 x 513) (ce x 21", "(load x (g x 17 + b4 x 513 + 1) (ce x 21")),
  ("time: a new command goes on with the time of the last one", (S, "(ce x 16 0 (ce x 15 0 (cp", "(ce x 16 0 (ce x 16 0 (cp")),
  ("time: the first request notes another time", (S, "if s == 0 then ce x 15 t (ce x 16 t o)", "if s == 0 then ce x 15 (t + 1) (ce x 16 t o)")),
  ("time: each request begins it anew", (S, "if s == 0 then ce x 15 t (ce x 16 t o)", "if s != t then ce x 15 t (ce x 16 t o)")),
  ("time: the first request makes the unit 0", (S, "if s == 0 then ce x 15 t (ce x 16 t o)", "if s == 0 then ce x 6 0 (ce x 15 t (ce x 16 t o))")),
  ("share: a start with rights, but without `share:`", (S, "if l8 x 976 / 2 % 2 == 1 then (if", "if 1 == 1 then (if")),
  ("share: `keys:` passed on by one that has none", (S, "(if l8 x 1288 % 2 ≤ l8 x 976 % 2 then 1 else 0)", "1")),
  ("share: a word above 3", (S, "if 3 < l8 x 1288 then 0 else\n  ", "")),
  ("share: the new word goes into the parent's place, too", (S, "(pk x (pRC x (i + 1) + 1296) (l8 x 1288) (cp x", "(pk x (pRC x i + 1296) (l8 x 1288) (pk x (pRC x (i + 1) + 1296) (l8 x 1288) (cp x"), (S, "0x4000000 o)))))\n  else answer x (if c", "0x4000000 o))))))\n  else answer x (if c")),
  ("share: the child gets its parent's word", (S, "(l8 x 1288) (cp x (pRC x i + 1336)", "(l8 x 976) (cp x (pRC x i + 1336)")),
  ("share: the word of the request is not looked at as memory of its own", (S, "let p := spot x i a 312 0;", "let p := spot x i a 304 0;")),
  ("keys: a key for one without `keys:`", (S, "if l8 x 976 % 2 == 0 then answer x (0 - 13) o else\n  ", "")),
  ("keys: a wait that never ends", (S, "if rg x 7 ≤ 50 * g x 40 then answer x 0 (ce x 15 0 o) else\n  ", "")),
  ("keys: a kept key handed over twice", (S, "(ce x p 0 (ce x 31", "(ce x p (g x p) (ce x 31")),
  ("keys: Ctrl+C handed over", (S, "(if g x 2 / 65536 == 3 then quit x 9 [] else if rg", "(if rg")),
  ("keys: the base takes the code for keys without a letter", (B, ".ld 1 11 104, .shl 1 32, .shr 1 48", ".ld 1 11 104, .shl 1 48, .shr 1 48"), ("Pressed", ".ld 1 11 104, .shl 1 32, .shr 1 48", ".ld 1 11 104, .shl 1 48, .shr 1 48"))]
def place(s, name, f, old, new):
    assert s.count(old) == 1, (name, f, s.count(old)); return s.replace(old, new)
def one(i):
    name, *places = L[i]; d = f"{W}/fault{i}"; shutil.copytree(O, d)
    for f, old, new in places:
        s = place(open(f"{d}/{f}.lean").read(), name, f, old, new); open(f"{d}/{f}.lean", "w").write(s)
    r = subprocess.run(["make", "-s", "-k", "-j1"], cwd=d, capture_output=True, text=True); t = r.stdout + r.stderr; hit = []
    for m in re.finditer(r"^(\w+)\.ax\.lean:(\d+):\d+: error", t, re.M):
        above = open(f"{d}/{m[1]}.lean").read().split("\n")[:int(m[2])]; n = next((q[1] for l in reversed(above) if (q := re.match(r"(?:private )?(?:theorem|def|instance|macro) ([\w.']+)", l))), "?"); hit.append(f"{m[1]}.{n}")
    shutil.rmtree(d); assert (r.returncode != 0) == bool(hit), (name, r.returncode, t[-3000:])
    real = [h for h in dict.fromkeys(hit) if not re.match(r"\w+\.(at_|open_)", h)]
    return bool(real), f"{'ok   noticed' if real else 'BAD  NOT NOTICED'}: {name}   {', '.join(real[:4]) if real else 'only: ' + ', '.join(hit[:4])}"
if __name__ == "__main__":
    assert O != W and os.path.exists(O + "/Letters.olean"), "check.sh LEANDIR first"; os.makedirs(W)
    for name, *places in L:      # each has its place, before the first one runs
        for f, old, new in places: place(open(f"{O}/{f}.lean").read(), name, f, old, new)
    only = [int(a) for a in sys.argv[3:]] or range(len(L)); bad = 0
    with ThreadPoolExecutor(2) as pool:
        for good, line in pool.map(one, only): print(line, flush=True); bad += not good
    print(f"{len(only) - bad} of {len(only)} noticed"); assert bad == 0
