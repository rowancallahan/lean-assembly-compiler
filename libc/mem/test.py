#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT SOCKDIR LUASRC [TEXDIR]: files in the program's memory (memfiles.c).
OUT: sandbox/build.sh's. SOCKDIR: net/sockets.sh's (its objects make a program of Linux out of one of the box). LUASRC: DIR/src/lua/src of libc/build.sh. TEXDIR: mem/tex.sh's.
Random file operations against a folder of Linux; a full memory; Lua; plain TeX against this Linux's TeX, on Linux and in the sandbox with --keep; the same operations in the sandbox in QEMU."""
import glob, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, S, LUA = map(os.path.abspath, sys.argv[1:4]); TEX = os.path.abspath(sys.argv[4]) if len(sys.argv) > 4 else None
H = os.path.dirname(os.path.abspath(__file__)); L = os.path.dirname(H); MUSL = os.environ.get("MUSL") or sys.exit("MUSL: the built musl tree")
bad = 0
def check(ok, what, shown=""):
    global bad
    if not ok: bad += 1
    print("ok  " if ok else "BAD ", what, "" if ok else "| " + repr(shown)[-400:])
T = tempfile.mkdtemp()
def sh(*a, **k): return subprocess.run(a, check=True, capture_output=True, **k)
def linked(out, objects):      # a program of the box as a program of Linux
    sh("ld", "-static", "-nostdlib", "--gc-sections", "-z", "noexecstack", "-e", "_start", *objects, MUSL + "/lib/libc.a", subprocess.check_output(["gcc", "-print-libgcc-file-name"], text=True).strip(), "-o", out); return out
OURS = glob.glob(S + "/o/*.o")
def compiled(source, name, *flags): sh(L + "/leanbox-cc", *flags, "-c", source, "-o", f"{T}/{name}.o"); return f"{T}/{name}.o"
def run(words, cwd=None, disk=None, made=None, ours=True):
    """-> (what it prints, its status, the files it made in memory)"""
    line = " ".join(f"'{w}'" for w in words) + (" 3<>/dev/null" if ours else "") + (f" 4<{disk}" if disk else "") + (f" 5>{made}" if made else "")
    r = subprocess.run(line, shell=True, cwd=cwd, capture_output=True, timeout=60, env={"PATH": "/usr/bin:/bin"})
    files = {}
    if made:
        b = open(made, "rb").read()
        while b: name, n, b = b.split(b"\0", 2); files[name.decode()] = b[:int(n)]; b = b[int(n):]
    return r.stdout + r.stderr, r.returncode, files

# 1. random operations
ops = linked(T + "/ops", [compiled(H + "/ops.c", "ops")] + OURS); sh("musl-gcc", "-static", "-O2", "-w", "-o", T + "/ops.linux", H + "/ops.c")
def differ(program, seed):
    with tempfile.TemporaryDirectory() as d: a = run([T + "/ops.linux", str(seed), "300"], cwd=d, ours=False)[:2]
    return a != run([program, str(seed), "300"])[:2]
with ThreadPoolExecutor(4) as p: wrong = [s for s, d in enumerate(p.map(lambda s: differ(ops, s), range(400))) if d]
check(not wrong, "400 times 300 random operations: every answer, errno and the tree at the end as on Linux", wrong[:10])
# planted: what is cut off a file is not made zero
shutil.copytree(L, T + "/planted", ignore=shutil.ignore_patterns("net", "term", "mem", "mp")); c = open(T + "/planted/memfiles.c").read(); old = "if (b) zero(S.mem + b * (long)MF_BLOCK + size % MF_BLOCK,"; assert c.count(old) == 1
open(T + "/planted/memfiles.c", "w").write(c.replace(old, "if (0) zero(S.mem + b * (long)MF_BLOCK + size % MF_BLOCK,"))
table = compiled(T + "/planted/table.c", "table", "-I" + L, "-I" + L + "/net", "-ffreestanding", "-fno-builtin", "-fno-tree-loop-distribute-patterns", "-mgeneral-regs-only")
planted = linked(T + "/planted.ops", [T + "/ops.o", table] + [o for o in OURS if not o.endswith("/table.o")])
check(any(differ(planted, s) for s in range(100)), "a planted mistake (old bytes come back when a file grows again) is seen")
# 2. full
open(T + "/full.c", "w").write(r'''#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
int main(void) { static char b[65536]; memset(b, 'x', sizeof b); int f = open("a", O_RDWR | O_CREAT, 0644); long all = 0, r; while ((r = write(f, b, sizeof b)) > 0) all += r; while ((r = write(f, b, 4096)) > 0) all += r;
  printf("%ld MiB, then %ld %d; ", all >> 20, r, errno == ENOSPC); int g = open("b", O_WRONLY | O_CREAT, 0644); printf("%ld; ", (long)write(g, b, 1)); printf("%d %d; ", unlink("a"), close(f)); printf("%ld\n", (long)write(g, b, sizeof b));
  int n = 0; char name[16]; for (;; n++) { sprintf(name, "f%d", n); int h = open(name, O_WRONLY | O_CREAT, 0644); if (h < 0) break; close(h); } printf("%d files, %d\n", n + 1, errno == ENOSPC); return 0; }''')
out = run([linked(T + "/full", [compiled(T + "/full.c", "full")] + OURS)])[:2]
check(out == (b"14 MiB, then -1 1; -1; 0 0; 65536\n255 files, 1\n", 0), "full: ENOSPC, and room again when a file is removed and closed", out)
# 3. Lua
SCRIPT = '''local f = assert(io.open("a.txt", "w")) f:write("first line\\nsecond\\n") f:close()
assert(os.rename("a.txt", "b.txt")) local g = assert(io.open("b.txt", "a")) g:write("third ", 3, "\\n") g:close()
for l in io.lines("b.txt") do print(l) end
local h = assert(io.open("b.txt", "r+")) h:seek("set", 6) h:write("LINE") h:seek("set", 0) print(h:read("a")) print(h:seek("end")) h:close()
local t = assert(io.tmpfile()) t:write("kept in memory") t:seek("set") print(t:read("a")) t:close()
print(os.remove("b.txt")) print(io.open("b.txt")) print(os.remove("b.txt")) print(os.rename("nothing", "c"))'''
open(T + "/s.lua", "w").write(SCRIPT); src = [p for p in glob.glob(LUA + "/*.c") if not p.endswith(("/luac.c",))]
sh("musl-gcc", "-static", "-O2", "-w", "-o", T + "/lua.linux", "-Dluai_makeseed(L)=0", *src)
lua = linked(T + "/lua", [compiled(p, "lua_" + os.path.basename(p)[:-2], "-Dluai_makeseed(L)=0") for p in src] + OURS)
with tempfile.TemporaryDirectory() as d: shutil.copy(T + "/s.lua", d); want = run([T + "/lua.linux", "s.lua"], cwd=d, ours=False)[:2]
sh("truncate", "-s", "40M", T + "/lua.img"); sh("mkfs.vfat", "-F", "32", T + "/lua.img"); sh("mcopy", "-i", T + "/lua.img", T + "/s.lua", "::/s.lua")
got = run([lua, "s.lua"], disk=T + "/lua.img")[:2]
check(got == want and got[1] == 0, "Lua writes, renames, changes, reads and removes files as on Linux; the script is read from the volume", (got, want))
# 4. TeX
if TEX:
    W = TEX + "/obj/texk/web2c"
    tex = linked(T + "/tex", [W + "/tex-texextra.o", W + "/tex-texini.o", W + "/tex-tex0.o", W + "/tex-tex-pool.o"] + OURS + [W + "/lib/lib.a", TEX + "/obj/texk/kpathsea/.libs/libkpathsea.a", TEX + "/z/libz.a"])
    PAGE = "One page of plain \\TeX, with a formula: $$\\int_0^\\infty e^{-x^2}\\,dx={\\sqrt\\pi\\over2}.$$\\bye\n"
    os.makedirs(T + "/vol/texmf/web2c"); open(T + "/vol/p.tex", "w").write(PAGE); open(T + "/vol/tex", "w").write("kpathsea looks for the program's own name\n"); shutil.copy(TEX + "/plain.fmt", T + "/vol/tex.fmt")
    open(T + "/vol/texmf/web2c/texmf.cnf", "w").write("TEXFORMATS = .\nTEXINPUTS = .\nTFMFONTS = .\nTEXPOOL = .\n")
    sh("truncate", "-s", "40M", T + "/tex.img"); sh("mkfs.vfat", "-F", "32", T + "/tex.img"); sh("sh", "-c", f"mcopy -s -i {T}/tex.img {T}/vol/* ::/")
    out, code, made = run(["./tex", "-interaction=batchmode", "p.tex"], cwd=T, disk=T + "/tex.img", made=T + "/made")      # as in the box: the program is called "tex"
    with tempfile.TemporaryDirectory() as d:
        open(d + "/p.tex", "w").write(PAGE); run(["tex", "-interaction=batchmode", "p.tex"], cwd=d, ours=False); dvi = open(d + "/p.dvi", "rb").read(); log = open(d + "/p.log").read()
    dated = lambda b: re.sub(rb"TeX output \d{4}\.\d\d\.\d\d:\d{4}", b"TeX output (date)", b)      # the box has no clock
    check(code == 0 and dated(made.get("p.dvi", b"")) == dated(dvi), f"plain TeX: p.dvi is this Linux's TeX's byte for byte, {len(dvi)} bytes, the date apart", (out, sorted(made)))
    tail = lambda s: s[s.index("**p.tex"):]      # the first lines say when and from where the format was read
    mine = made.get("p.log", b"").decode(); check(tail(mine).split() == tail(log).split(), "and p.log from the input line on", (tail(mine), tail(log)))
# 5. in the sandbox
sys.path[:0] = [L + "/../gnu", L + "/../sandbox"]
import disk, run as box
from machine import Machine
if TEX:      # plain TeX from the text on the volume to p.dvi in a space of w:
    sh(L + "/leanbox-cc", "--memfiles", W + "/tex-texextra.o", W + "/tex-texini.o", W + "/tex-tex0.o", W + "/tex-tex-pool.o", W + "/lib/lib.a", TEX + "/obj/texk/kpathsea/.libs/libkpathsea.a", TEX + "/z/libz.a", "-o", T + "/TEX")
    img = T + "/d.img"; disk.make(img, O + "/sandbox.efi", {"TEX": open(T + "/TEX", "rb").read()})
    disk.volume(img, 2, L + "/../files/workspace.py", {"long.tex": b"A line of text.\\par\n" * 400 + b"\\bye\n", **{n: open(f"{T}/vol/{n}", "rb").read() for n in ("p.tex", "tex", "tex.fmt")}})      # long.tex: a DVI of more than the 4096 bytes of w:
    at = f"{img}@@{disk.P[1][0] * 512}"; sh("mmd", "-i", at, "::/texmf", "::/texmf/web2c"); sh("mcopy", "-i", at, T + "/vol/texmf/web2c/texmf.cnf", "::/texmf/web2c/texmf.cnf")
    w_at, w_n = disk.P[3]
    def space(): return open(img, "rb").read()[w_at * 512:(w_at + w_n) * 512]
    before = space(); m = Machine(img); m.until("\n$ ", 120); RUN = " -interaction=batchmode "
    for rights, keep, doc, said, what in (("r:2", "--keep=p.dvi=/w0", "p.tex", "no such space of w:", "no w:"), ("r:2 w:4", "--keep=long.dvi=/w0", "long.tex", "too small", "a w: too small for the file"), ("r:2 w:4", "--keep=q.dvi=/w0", "p.tex", "made no such file", "a name that is not made")):
        g = m.do(f"{rights} tex {keep}{RUN}{doc}", 60); check(said in g and "nothing written" in g and "status 1" in g and space() == before, f"--keep, {what}: one sentence, a status, the disk as it was", g)
    g = m.do("r:2 w:4 tex --keep=p.dvi=/w0" + RUN + "p.tex", 60); m.stop(); after = space()
    check(dated(after[:len(dvi)]) == dated(dvi) and after[len(dvi):(len(dvi) + 511) // 512 * 512] == bytes(-len(dvi) % 512), f"plain TeX in the sandbox: p.dvi in w: is this Linux's TeX's, {len(dvi)} bytes, the date apart", (g, after[:80]))
sh(L + "/leanbox-cc", "--memfiles", H + "/ops.c", "-o", T + "/OPS")
cases = [{"tool": "ops", "label": str(s), "prog": "OPS", "exe": None, "words": [str(s), "60"], "files": {}, "stdin": b""} for s in range(8)]
got = [g for g, _ in box.box(O, {"OPS": open(T + "/OPS", "rb").read()}, cases)]
want = []
for s in range(8):
    with tempfile.TemporaryDirectory() as d: want.append(box.screen(run([T + "/ops.linux", str(s), "60"], cwd=d, ours=False)[0]))
check(got == want, "8 times 60 random operations in the sandbox, as on Linux", next(((g[-300:], w[-300:]) for g, w in zip(got, want) if g != w), ""))
shutil.rmtree(T)
print("ok  " if not bad else "BAD ", "all of mem/test.py"); sys.exit(bool(bad))
