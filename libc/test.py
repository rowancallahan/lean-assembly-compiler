#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR: ordinary C programs with musl in the sandbox in QEMU, after sandbox/build.sh OUT NANO and libc/build.sh DIR. The right answer comes from the same sources on Linux (DIR/linux). After each command the whole disk is compared with what it must be.
Then two planted mistakes in the table, which the comparison must notice. Only disk images. UNPROVEN test glue. The screen shows a byte that is not ASCII as \\xNN, on purpose."""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O, D = map(os.path.abspath, sys.argv[1:3]); sys.path.insert(0, H + "/../sandbox"); import disk
from machine import Machine
V, T, W = disk.P[1], disk.P[2], disk.P[3]      # partition 2: a FAT32 volume with files; 3: a text, as /r0 and standard input; 4: 8 blocks to write into
text = lambda l: "".join(x + "\n" for x in l).encode()
FILES = {"a.txt": text(["pear 3", "apple 1", "plum 2", "apple 1", "fig 10", "kiwi 7"]), "b.txt": text(["apple 1", "banana 4", "fig 10", "plum 2"]),
    "s.txt": text(["apple", "banana", "cherry", "fig"]), "u.txt": text(["banana", "date", "fig"]), "nums": text(str(i * 7919 % 1000) for i in range(200)),
    "long.txt": text(f"line {i}: the quick brown fox jumps over the lazy dog" for i in range(300)), "pairs": text(["a b", "b c", "a c", "d a"]), "tabs": b"a\tb\tc\n1\t2\t3\n", "wide": b"one two three four five six seven eight nine ten eleven twelve\n",
    "t.lua": b"""local t = {} for i = 1, 20 do t[#t+1] = (i * 37) % 23 end table.sort(t) print(table.concat(t, ' '))
print(math.pi, math.sqrt(2), 10 // 3, 10 / 4, 2^10, string.format('%.5f %05d %x', 1/3, 42, 255))
local function fib(n) if n < 2 then return n end return fib(n-1) + fib(n-2) end print(fib(22))
local s = {} for w in string.gmatch('to be or not to be', '%a+') do s[w] = (s[w] or 0) + 1 end print(s.to, s.be, s['or'], s['not'])
for l in io.lines('a.txt') do io.write(l:upper(), ';') end print()
local f = io.open('long.txt') print(f:seek('end')) f:seek('set', 100) print(f:read(20)) f:close()
local c = coroutine.wrap(function(a) while true do a = coroutine.yield(a * 2) end end) print(c(1), c(2), c(3))
print(pcall(error, 'x')) print(select('#', table.unpack({1,2,3}))) print(io.open('nothing'))
""",
    "t.sql": b"""create table t(a integer primary key, b text, c real);
with recursive n(i) as (select 1 union all select i+1 from n where i < 500) insert into t select i, 'name' || (i % 7), i / 3.0 from n;
create index ib on t(b);
select b, count(*), round(sum(c), 3), max(a) from t group by b order by 2 desc, 1;
select a, b, c from t where b = 'name3' order by a desc limit 5;
begin; delete from t where a % 2 = 0; rollback; select count(*) from t;
select json_object('x', 1, 'y', json_array(2, 3)), upper('abc'), 1.5e10, -7 / 2, -7 % 3;
"""}
DEEP = {"sub/c.txt": text(["c"]), "sub/deeper/x.txt": text(["deep x"]), "sub/deeper/Long-name-of-a-file.txt": text(["one two", "three"]), "sub/deeper/ünï-with-a-long-name.txt": text(["u"]), "Notes-of-2026.text": text(["a long name"]), "sub/UPPER.TXT": text(["u"])}
def tree(dir):      # the same files for Linux
    for n, b in {**FILES, **DEEP}.items(): os.makedirs(os.path.dirname(f"{dir}/{n}") or dir, exist_ok=True); open(f"{dir}/{n}", "wb").write(b); os.chmod(f"{dir}/{n}", 0o444)
def volume(img):
    disk.volume(img, 2, H + "/../files/workspace.py", FILES); at = f"{img}@@{V[0] * 512}"
    subprocess.run(["mmd", "-i", at, "::/sub", "::/sub/deeper"], check=True)
    for n, b in DEEP.items(): subprocess.run(["mcopy", "-i", at, "-", "::/" + n], input=b, check=True, env={**os.environ, "LC_ALL": "C.UTF-8"})
STDIN = "".join(f"line {i}: the quick brown fox\n" for i in range(60)).encode() + "the last line, ü, has no end".encode()
# (NAME, words.., or a file's name) : the same on both sides. Each word without blanks: the sandbox's line knows no quotes
ON_FILES = """HELLO a bc|ECHO hello from linux source|ECHO -n x|CAT a.txt|CAT a.txt b.txt|WC a.txt|WC -l -w nums long.txt|GREP apple a.txt|GREP -n -v a a.txt b.txt|GREP zebra a.txt|HEAD -n 3 long.txt|TAIL -n 2 long.txt|TAIL -c 70 long.txt
SORT a.txt|SORT -u a.txt|SORT -n nums|UNIQ -c s.txt|CUT -d : -f 1 a.txt|CUT -c 1-4 a.txt|SED -n 2,3p a.txt|SED s/apple/APPLE/g a.txt|SEQ 1 3 20|EXPR 6 * 7|EXPR 1 = 2|PRINTF %05d|%s\\n 42 x|CKSUM long.txt|SHA256 long.txt a.txt|SHA1SUM long.txt|MD5SUM long.txt
NL a.txt|FOLD -w 20 wide|PASTE a.txt b.txt|COMM s.txt u.txt|JOIN b.txt b.txt|TSORT pairs|OD -c tabs|OD -A d -t x1 -j 600 -N 40 long.txt|REV a.txt|CMP a.txt b.txt|CMP a.txt a.txt|EXPAND tabs|UNEXPAND -a wide|BASENAME /x/y.c .c|DIRNAME /x/y.c|STRINGS tabs|UUENCODE a.txt a.txt|TRUE|FALSE|EDGE long.txt
LS|LS sub|LS -a sub|FIND sub|FIND . -name x.txt|CAT sub/deeper/x.txt sub/../a.txt|CAT Notes-of-2026.text|WC sub/deeper/Long-name-of-a-file.txt|CAT sub|CAT a.txt/x|CAT nothing|GREP x nothing|LUA t.lua|CJSON|SQLITE -init t.sql :memory: .quit""".replace("\n", "|").replace("%05d|%s", "%05d:%s").split("|")
# the same with standard input: the text of partition 3
ON_STDIN = "CAT|WC|WC -w -m|TR a-z A-Z|TR -d aeiou|GREP quick|SORT -r|HEAD -n 2|TAIL -n 1|SHA256|OD -c|REV|UNIQ|SED 3q|CAT /r0|HEAD -n 1 /r0".split("|")
def shown(b): return "".join("\\\\" if c == 92 else chr(c) if c == 10 or 32 <= c < 127 else f"\\x{c:02x}" for c in b)
def linux(d, dir, words, inp=b""):
    p = subprocess.run([f"{D}/linux/{words[0]}", *words[1:]], input=inp, capture_output=True, cwd=dir, env={"LC_ALL": "C"}, executable=f"{D}/linux/{words[0]}")
    return p.stdout, p.stderr, p.returncode
def right(dir, words, inp):      # what the screen must show; argv[0] is the program's name in the box
    p = subprocess.run([words[0].lower(), *words[1:]], executable=f"{D}/linux/{words[0]}", input=inp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=dir, env={"LC_ALL": "C"})
    return shown(p.stdout) + (f"status {p.returncode}\n" if p.returncode else "")
def lines(s): return sorted(s.rstrip("\n").split("\n"))      # only where standard output and error come in another order through a pipe
class Box:
    def __init__(self, t, name, progs):
        self.img = f"{t}/{name}"; disk.make(self.img, O + "/sandbox.efi", {n: open(f"{D}/box/{n}", "rb").read() for n in progs}); volume(self.img)
        with open(self.img, "r+b") as f: f.seek(T[0] * 512); f.write(STDIN + b"\0")
        self.want = bytearray(open(self.img, "rb").read()); self.m = Machine(self.img); self.m.until("\n$ ", 120); self.bad = 0
    def do(self, line, want, same=lambda a, b: a.rstrip("\n") == b.rstrip("\n")):
        got = self.m.do(line, 240); ok = same(got, want); self.bad += not ok
        print("ok  " if ok else "BAD ", line, "|", repr(got[-100:]), "" if ok else "\n     got    " + repr(got[:600]) + "\n     wanted " + repr(want[:600]), flush=True)
        assert open(self.img, "rb").read() == self.want, (line, "the disk is not what it must be")
        return ok
def named(c): return c.split(" ")[0]
def on_files(t, dir, k, n):
    mine = ON_FILES[k::n]; b = Box(t, f"f{k}", {named(c) for c in mine})
    try:
        for c in mine:
            w = c.replace("%05d:%s", "%05d|%s").split(" "); want = right(dir, w, b"")
            if w[0] == "FIND": want = "table: there is no clock, call 228\nfind: clock_gettime() failed: Operation not permitted\n" + want      # sbase find wants the time even if no test asks for it
            if w[0] == "LUA": want = "table: there is no clock, call 228\n" + want      # Lua asks for the time, and there is none: it must be seen, once
            b.do("r:2 " + " ".join(w), want, (lambda a, b: lines(a) == lines(b)) if w[0] in ("EDGE", "FIND") else (lambda a, b: a.rstrip("\n") == b.rstrip("\n")))
    finally: b.m.stop()
    return b.bad, len(mine)
def on_stdin(t, dir):
    b = Box(t, "in", {named(c) for c in ON_STDIN})
    try:
        dir = t + "/stdin"; os.mkdir(dir); open(dir + "/r0", "wb").write(STDIN)
        for c in ON_STDIN: w = c.split(" "); b.do("r:3 " + c, right(dir, [x.replace("/r0", "r0") for x in w], STDIN).replace("==> r0", "==> /r0"))
    finally: b.m.stop()
    return b.bad, len(ON_STDIN)
def on_rights(t, dir):      # what no right is given for, what is not there, and writing
    b = Box(t, "w", ["CAT", "TEE", "EDGE", "HEAD", "LS", "MAY"]); n = 0
    def do(line, want): nonlocal n; n += 1; b.do(line, want)
    try:
        do(f"r:2 cat /block/{T[0]}", f"cat: open /block/{T[0]}: Permission denied\nstatus 1\n"); do("cat /block/0", "cat: open /block/0: Permission denied\nstatus 1\n"); do("cat a.txt", "cat: open a.txt: Permission denied\nstatus 1\n")
        do("r:2 cat NOTES-of-2026.TEXT", "a long name\n")      # FAT does not tell capitals from small letters; Linux does
        do("r:2 r:3 cat a.txt -", shown(FILES["a.txt"] + STDIN) + "\n"); do("r:2 r:3 head -n 1", "line 0: the quick brown fox\n")      # files and standard input
        do("ls /block/0", "/block/0\n")      # stat works without the right to read
        do("r:2 may /block/0 /block/%d /r0 /r1 a.txt" % V[0], "raw\n/block/0 -\n/block/%d r\n/r0 r\n/r1 -\na.txt r\n" % V[0])      # access(): what is typed is what may be read
        do("r:3 cat /etc/passwd", "cat: open /etc/passwd: No such file or directory\nstatus 1\n")
        out = STDIN + b"\0"; out = out.ljust(-(-len(out) // 512) * 512, b"\0"); assert len(out) <= W[1] * 512
        b.want[W[0] * 512:W[0] * 512 + len(out)] = out; do("r:3 w:4 tee /w0", shown(STDIN))
        do("r:3 w:4 cat /w0", "cat: open /w0: No such file or directory\nstatus 1\n")
        do(f"r:3 tee /block/{W[0]}", shown(b"tee: open /block/%d: Permission denied\n" % W[0] + STDIN) + "status 1\n")
    finally: b.m.stop()
    return b.bad, n
def folder(t, dir):      # a folder with a Makefile, CC=leanbox-cc; the disk is made by image.py
    env = {**os.environ, "MUSL": D + "/src/musl", "GUEST": H + "/../guest"}; shutil.copytree(H + "/example", t + "/box_make"); shutil.copytree(H + "/example", t + "/linux_make")
    subprocess.run(["make", "-s", f"CC={H}/leanbox-cc"], cwd=t + "/box_make", env=env, check=True, capture_output=True); subprocess.run(["make", "-s", "CC=gcc"], cwd=t + "/linux_make", check=True)
    subprocess.run([H + "/image.py", t + "/make.img", O, t + "/box_make/COUNT", "--", dir + "/long.txt"], check=True, capture_output=True); m = Machine(t + "/make.img"); bad = 0
    try:
        m.until("\n$ ", 120)
        for a in ("long.txt", "nothing"):
            want = subprocess.run(["count", a], executable=t + "/linux_make/COUNT", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=dir); want = shown(want.stdout) + (f"status {want.returncode}\n" if want.returncode else "")
            got = m.do("r:2 count " + a, 240); ok = got.rstrip("\n") == want.rstrip("\n"); bad += not ok; print("ok  " if ok else "BAD ", "make CC=leanbox-cc:", a, "|", repr(got))
    finally: m.stop()
    return bad, 2
def refused(t):      # leanbox-cc must refuse a program that keeps the instruction `syscall`
    open(t + "/s.c", "w").write('int main(void) { __asm__ volatile("syscall"); return 0; }\n')
    p = subprocess.run([H + "/leanbox-cc", "-o", t + "/S", t + "/s.c"], env={**os.environ, "MUSL": D + "/src/musl", "GUEST": H + "/../guest"}, capture_output=True, text=True)
    ok = p.returncode != 0 and "syscall instruction" in p.stderr and not os.path.exists(t + "/S"); print("ok  " if ok else "BAD ", "a program with `syscall` is refused |", repr(p.stderr)); return 1 - ok, 1
def randoms(t):      # the numbers of random.c: all lengths; different each time; and with a bad generator, or none, an error and no numbers
    env = {**os.environ, "MUSL": D + "/src/musl", "GUEST": H + "/../guest"}; asm = '__asm__ volatile("rdrand %0; setc %1" : "=r"(*r), "=qm"(ok) : : "cc");'
    plants = {"RND": None, "NOCARRY": "ok = 0; *r = 7 * i + 1;", "STUCK": "ok = 1; *r = 0x1234567812345678;", "ONES": "ok = 1; *r = ~0ull;", "DRIES": "static uint64_t k; ok = k < 30; *r = ++k * 0x9E3779B97F4A7C15ull;"}
    for name, fake in plants.items():
        p = f"{t}/{name}"; shutil.copytree(H, p); c = open(p + "/random.c").read(); assert c.count(asm) == 1
        if fake: open(p + "/random.c", "w").write(c.replace(asm, fake))
        subprocess.run([p + "/leanbox-cc", "-o", f"{t}/{name}.box", H + "/rnd.c"], check=True, env=env, capture_output=True)
    img = t + "/rnd.img"; disk.make(img, O + "/sandbox.efi", {n: open(f"{t}/{n}.box", "rb").read() for n in plants}); bad = 0; n = 0
    def check(name, ok, got):
        nonlocal bad, n; n += 1; bad += not ok; print("ok  " if ok else "BAD ", name, "|", repr(got[-200:]))
    m = Machine(img)
    try:
        m.until("\n$ ", 120); a = m.do("rnd", 240); b = m.do("rnd", 240); w = "MUST FIX BEFORE SHIPPING: random numbers from one source only, not for real keys\n"
        check("rnd: every length, said once that it is one source", a.startswith(w) and a.count(w) == 1 and a.count(": all") == 6 and "now:" in a and "status" not in a, a); check("rnd: two programs, other bytes", a.split("now:")[1] != b.split("now:")[1], b)
        for name in ("NOCARRY", "STUCK", "ONES", "DRIES"):
            g = m.do(name.lower(), 240); check(name + ": an error, no numbers", "generator is broken" in g and "error 5" in g and "now:" not in g, g)
    finally: m.stop()
    m = Machine(img, cpu="max,-rdrand")
    try: m.until("\n$ ", 120); g = m.do("rnd", 240); check("no rdrand: the program is stopped", g == "stopped: no such instruction\n", g)
    finally: m.stop()
    return bad, n
def planted(t, dir):      # a table with one wrong answer: the comparison must see it
    seen = 0
    for name, old, new in (("read", "data_block + here % 512, k)", "data_block + (here + 1) % 512, k)"), ("lseek", "c == 2 ? o->n.size + b", "c == 2 ? o->n.size + b + 1")):
        p = f"{t}/{name}"; shutil.copytree(H, p + "/libc"); s = open(p + "/libc/table.c").read(); assert s.count(old) == 1, old; open(p + "/libc/table.c", "w").write(s.replace(old, new))
        prog = "CAT" if name == "read" else "EDGE"; src = [f"{D}/src/sbase/cat.c", f"{D}/src/libutil.a", f"-I{D}/src/sbase"] if prog == "CAT" else [H + "/edge.c"]
        os.mkdir(p + "/box"); subprocess.run([p + "/libc/leanbox-cc", "-o", f"{p}/box/{prog}", *src], check=True, env={**os.environ, "MUSL": D + "/src/musl", "GUEST": H + "/../guest"}, stderr=subprocess.DEVNULL)
        img = p + "/d"; disk.make(img, O + "/sandbox.efi", {prog: open(f"{p}/box/{prog}", "rb").read()}); disk.volume(img, 2, H + "/../files/workspace.py", FILES); m = Machine(img)
        try: m.until("\n$ ", 120); w = [prog, "a.txt" if prog == "CAT" else "long.txt"]; got = m.do("r:2 " + " ".join(w), 240); caught = lines(got) != lines(right(dir, w, b"")); print("ok  " if caught else "BAD ", "planted wrong answer in", name, "is noticed"); seen += caught
        finally: m.stop()
    return 2 - seen, 2
with tempfile.TemporaryDirectory() as t:
    dir = t + "/linux"; os.mkdir(dir)
    tree(dir)      # read only, as in the box
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        jobs = [pool.submit(on_files, t, dir, k, 3) for k in range(3)] + [pool.submit(on_stdin, t, dir), pool.submit(on_rights, t, dir), pool.submit(planted, t, dir), pool.submit(folder, t, dir), pool.submit(refused, t), pool.submit(randoms, t)]
        bad, n = map(sum, zip(*(j.result() for j in jobs)))
print(n - bad, "of", n); sys.exit(bad != 0)
