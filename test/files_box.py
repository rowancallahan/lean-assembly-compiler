#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""files_box.py OUT CHECKED [CUTS [SEED]]: the commands on files in the sandbox, in QEMU. OUT: with sandbox.efi (sandbox/build.sh) and the programs of files/process/build.sh; CHECKED: with files_run. Only disk images, never a disk.
1. `shown`: a session typed by hand, what must be shown stands here; a screenshot OUT/files.png.
2. `logged`: QEMU writes down each block and each flush that the disk gets: on NVMe, SATA and USB they must be the orders of files/Change.lean, one by one, and nothing else is written; then the power goes: any of the writes since the last flush are there, others not: old tree or new?
3. `broken`: the disk reports an error (blkdebug): at a read: nothing is written, and the user reads why; at a write or a flush in the middle: nothing more is written, the user reads that it was not finished, and it is the old tree or the new one. QEMU does not pass on a flush if nothing was written since the last one, so on a disk that refuses every flush the first command learns it behind its first group; the next one learns it at its first question, and writes nothing.
4. `cut`: QEMU is killed (kill -9) at a random moment, CUTS times, with a disk that is made slow for writes: the image must be the old one with the first k orders, for some k; old tree or new; and some of these disks are started again from the firmware, and `ls` and `cat` show the same tree.
The machines of 3 and 4, and of 2 with SATA, begin with the state of one that waits for its first command. UNPROVEN test glue."""
import collections, os, random, shutil, signal, socket, struct, subprocess, sys, tempfile, time
from concurrent.futures import ProcessPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O, C = map(os.path.abspath, sys.argv[1:3]); CUTS = int(sys.argv[3]) if len(sys.argv) > 3 else 60; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
sys.path[:0] = [H, H + "/../sandbox", os.path.join(H, "../../nano/Testing/programs/drivers")]
import crash, disk
import machine
from machine import Machine
from vm import png
FIRST, COUNT = disk.P[2]; HERE = "r:3 w:3 "
BIG = "".join("%05d\n" % i for i in range(5000)).encode()
def sh(*a, **k): return subprocess.run(a, check=True, capture_output=True, **k).stdout
def workspace(T):      # a small FAT32 disk made by mkfs.fat and mtools, with long names
    f = T + "/w"; open(f, "wb").write(crash.base(1, COUNT // 2))
    sh("mmd", "-i", f, "::SUB", "::EMPTY")
    for n, b in {"A.TXT": b"first\n" * 200, "BIG.TXT": BIG, "a rather long name for one file.txt": b"long\n", "SUB/B.TXT": b"b" * 600}.items(): sh("mcopy", "-i", f, "-", "::" + n, input=b)
    b = open(f, "rb").read(); assert not crash.Fat(b).why; return b
def put(img, w): f = open(img, "r+b"); f.seek(FIRST * 512); f.write(w); f.close()
def get(img): f = open(img, "rb"); f.seek(FIRST * 512); return f.read(COUNT * 512)
OPS = [      # what is typed, and the same for files_run
  ("save NEW.TXT some words", "write", "NEW.TXT", b"some words\n"), ("save A.TXT other words", "write", "A.TXT", b"other words\n"), ("cp BIG.TXT A.TXT", "write", "A.TXT", BIG), ("cp BIG.TXT SUB/COPY.TXT", "write", "SUB/COPY.TXT", BIG),
  ("add A.TXT more", "append", "A.TXT", b"more\n"), ("add BIG.TXT more", "append", "BIG.TXT", b"more\n"), ("rm BIG.TXT", "delete", "BIG.TXT", None), ("rm ARATHE~1.TXT", "delete", "ARATHE~1.TXT", None),
  ("mv BIG.TXT B.TXT", "rename", "BIG.TXT", "B.TXT"), ("mv SUB DIR", "rename", "SUB", "DIR"), ("mkdir SUB/NEW", "mkdir", "SUB/NEW", None), ("rmdir EMPTY", "rmdir", "EMPTY", None)]
def orders(w, op, T):      # by files/Change.lean: a list of groups between two flushes
    open(T + "/x", "wb").write(w); arg = op[3] if isinstance(op[3], str) else "-"
    if isinstance(op[3], bytes): arg = T + "/y"; open(arg, "wb").write(op[3])
    r = subprocess.run([C + "/files_run"], input=f"{op[1]} {T}/x {op[2]} {arg} {T}/o\n", capture_output=True, text=True); assert r.stdout == "ok\n", (op, r); o = open(T + "/o", "rb").read(); l = []; i = 0
    while i < len(o):
        if o[i]: l.append((int.from_bytes(o[i + 1:i + 5], "little"), o[i + 5:i + 517])); i += 517
        else: l.append(None); i += 1
    return l
def after(w, l):
    w = bytearray(w)
    for x in l:
        if x: w[512 * x[0]:512 * x[0] + 512] = x[1]
    return bytes(w)
def tree(w): f = crash.Fat(w); assert not f.why, f.why; return f.tree
popen = subprocess.Popen; DEVICE = {"sata": (), "nvme": ("-device", "nvme,drive=d0,serial=1"), "virtio": ("-device", "virtio-blk-pci,drive=d0"), "usb": ("-device", "qemu-xhci", "-device", "usb-storage,drive=d0")}
def box(img, kind, state=None, log=None, more="", bug=None):      # Machine with another disk: `kind` sata, nvme, virtio or usb; `log`: where QEMU writes down what the disk gets; `bug`: rules for errors, a file
    d = "driver=raw,file.driver=blklogwrites,file.log-super-update-interval=1,file.file.driver=file,file.file.filename=" + img + ",file.log.driver=file,file.log.filename=" + log if log else "format=raw,file=" + (f"blkdebug:{bug}:" if bug else "") + img + more
    def start(a, **k): assert a.count("format=raw,file=" + img) == 1; return popen([("if=none,id=d0," if DEVICE[kind] else "") + d if x == "format=raw,file=" + img else x for x in a], **k)
    machine.subprocess.Popen = start
    try: m = Machine(img, DEVICE[kind] + (("-incoming", "exec:cat " + state + "." + kind) if state else ()))
    finally: machine.subprocess.Popen = popen
    if state:
        try: until_running(m)
        except BaseException: m.stop(); raise      # no machine is left behind
    return m
def until_running(self):
    t = time.time()
    while True:      # QEMU listens a little after the file for the text is there
        assert time.time() - t < 10
        try:
            with socket.socket(socket.AF_UNIX) as s: s.connect(self.d + "/monitor"); break
        except (FileNotFoundError, ConnectionRefusedError): time.sleep(.01)
    while "running" not in self.monitor("info status"):
        assert time.time() - t < 30
        if "completed" in self.monitor("info migrate"): self.monitor("cont")
        time.sleep(.02)
def prepare(T):      # the disk, the workspace, and the state of a machine that waits
    names = "save add touch rm mv mkdir rmdir cp cat ls".split(); img = T + "/disk"; disk.make(img, O + "/sandbox.efi", {n: open(f"{O}/p/{n}", "rb").read() for n in names}, ([(FIRST, COUNT)], [(FIRST, COUNT)])); w = workspace(T); put(img, w)
    for kind in "sata", "virtio":      # QEMU cannot save a machine with NVMe
        m = box(img, kind)
        try: m.until("$ "); m.monitor("stop"); m.monitor(f'migrate "exec:cat > {T}/state.{kind}"'); assert "completed" in m.monitor("info migrate")
        finally: m.stop()
    assert get(img) == w; return w
def shown(T):
    img = T + "/shown"; shutil.copy(T + "/disk", img); put(img, crash.base(1, COUNT // 2)); m = Machine(img, ("-device", "VGA")); no = "status 1\n"; bad = "nothing changed: no such file or directory, or not possible with it\n" + no
    try:
        m.until("$ ")
        for line, want in [(HERE + "save note.txt hello from the sandbox", ""), ("r:3 cat note.txt", "hello from the sandbox\n"), (HERE + "add note.txt a second line", ""), (HERE + "mkdir sub", ""), (HERE + "cp note.txt sub/copy.txt", ""), (HERE + "mv note.txt n.txt", ""), ("r:3 ls", "37 N.TXT\ndir SUB/\n"),
            ("r:3 cat sub/copy.txt", "hello from the sandbox\na second line\n"), (HERE + "rmdir sub", bad), (HERE + "rm sub/copy.txt", ""), (HERE + "rmdir sub/", ""), (HERE + "rm n.txt", ""), ("r:3 ls", ""), (HERE + "rm n.txt", bad), (HERE + "save a.b.c x", "this cannot be a name here: up to 8 letters, perhaps a dot and up to 3\n" + no),
            (HERE + "mkdir d", ""), (HERE + "save x y", ""), (HERE + "rm x d", "more words than names\n" + no), (HERE + "mv x y z", "more words than names\n" + no), (HERE + "rm", "a name is missing\n" + no), (HERE + "cp x", "a name is missing\n" + no), (HERE + "rm x" + "/a" * 40 + " ", "nothing changed: no such file or directory, or not possible with it\n" + no), ("r:3 cat x", "y\n"), (HERE + "mv x d/x", "a file gets another name only in its directory; else: cp, then rm\n" + no), ("w:3 save x z", "the system refused: the workspace must be in r: and in w:\n" + no), ("save x z", "no workspace: type r:3 w:3 in front, for example\n" + no), ("r:3 cat x", "y\n"), (HERE + "save", "a name is missing\n" + no), (HERE + "touch empty", ""), ("r:3 cat empty", ""), (HERE + "touch x", ""), ("r:3 cat x", "y\n"), (HERE + "touch d", bad)]:
            got = m.do(line); assert got == want, (line, got, want)
            if line.endswith("rm sub/copy.txt"): m.monitor(f"screendump {T}/s.ppm"); time.sleep(.3); _, wh, _, b = open(T + "/s.ppm", "rb").read().split(b"\n", 3); png(O + "/files.png", *map(int, wh.split()), b)
    finally: m.stop()
    assert tree(get(img)) == {(): None, (crash.raw("D"),): None, (crash.raw("X"),): b"y\n", (crash.raw("EMPTY"),): b""}; return "ok   a session of 32 commands; OUT/files.png"
def ide(T):      # a disk in the old IDE mode: the sandbox answers 2 to each write and flush
    img = T + "/ide"; shutil.copy(T + "/disk", img); b = open(img, "rb").read(); m = Machine(img, board="pc", drive=["-blockdev", "driver=file,node-name=l,filename=" + img, "-device", "ide-hd,drive=l"])
    try:
        m.until("$ ")
        for c in "save A.TXT x", "touch NEW", "rm A.TXT": got = m.do(HERE + c); assert got == "nothing changed: this disk does not say when a block is really written. A power cut could cost the old file and the new one\nstatus 1\n", (c, got)
        assert m.do("r:3 cat A.TXT") == "first\n" * 200
    finally: m.stop()
    assert open(img, "rb").read() == b; return "ok   the old IDE mode: nothing is written, and the user reads why"
def odd(T):      # names that the library does not work with: such a file is read, and never changed
    img = T + "/odd"; w = T + "/oddw"; open(w, "wb").write(crash.base(1, COUNT // 2)); sh("mcopy", "-i", w, "-", "::MQLLER.TXT", input=b"beer\n"); b = open(w, "rb").read(); assert b.count(b"MQLLER  TXT") == 1; b = b.replace(b"MQLLER  TXT", b"M\x9aLLER  TXT")
    sh("mcopy", "-i", w, "-", "::PQQ.TXT", input=b"plus\n"); b = open(w, "rb").read().replace(b"MQLLER  TXT", b"M\x9aLLER  TXT"); assert b.count(b"PQQ     TXT") == 1; b = b.replace(b"PQQ     TXT", b"P+Q     TXT")
    shutil.copy(T + "/disk", img); put(img, b); m = Machine(img); no = "nothing changed: no such file or directory, or not possible with it\nstatus 1\n"
    try:
        m.until("$ "); assert m.do("r:3 ls") == "5 M\\\\x9aLLER.TXT\n5 P+Q.TXT\n" and m.do("r:3 cat P+Q.TXT") == "plus\n" and m.do("r:3 cat M\\x9aLLER.TXT") == "beer\n"      # the screen of the sandbox shows each \\ twice
        for c in "save M\\x9aLLER.TXT x", "add M\\x9aLLER.TXT x", "rm M\\x9aLLER.TXT", "mv M\\x9aLLER.TXT A.TXT", "save \\xe5 x", "mkdir \\x00", "save a\\x2fb text", "save a\\x3ab text", "save a+b text", "mkdir a[b", "rm P+Q.TXT", "save SUB+X/a text": got = m.do(HERE + c); assert got == no, (c, got)
    finally: m.stop()
    assert get(img) == b; return "ok   names with a mark or a letter that FAT forbids: such a file is read, and each change is refused; nothing is written"
def entries(log):      # the log of blklogwrites, as Linux's dm-log-writes has it
    b = open(log, "rb").read(); magic, version, n, z = struct.unpack_from("<QQQI", b); assert magic == 0x6A736677736872 and version == 1 and z == 512; at = z; l = []
    for _ in range(n):
        s, k, flags, _ = struct.unpack_from("<QQQQ", b, at); at += z; assert not flags & ~3
        if flags & 1: l.append(None)
        if k: assert at + k * 512 <= len(b); l += [(s + i, b[at + i * 512:at + i * 512 + 512]) for i in range(k)]; at += k * 512
        if flags & 2: l.append(None)
    return l
def logged(T, w, i, seed, kind):
    R = random.Random(seed); op = OPS[i]; D = tempfile.mkdtemp(dir=T); img, log = D + "/disk", D + "/log"; shutil.copy(T + "/disk", img); open(log, "wb").close(); m = box(img, kind, T + "/state" if kind == "sata" else None, log)
    try: kind == "sata" or m.until("$ "); assert m.do(HERE + op[0]) == "", op; m.p.kill()      #  not stopped in peace: then QEMU would flush
    finally: m.stop()
    l = [x and (x[0] - FIRST, x[1]) for x in entries(log)]
    if l[0] is None: l.pop(0)      # the program asks once before it writes; QEMU may leave it out, as there is nothing to flush
    want = orders(w, op, D); assert all(0 <= x[0] < COUNT for x in l if x), "a block outside of the workspace"
    assert l == want, (op[0], kind, "not the orders of Lean", [x and x[0] for x in l], [x and x[0] for x in want]); assert get(img) == after(w, want); old, new = tree(w), tree(after(w, want)); n = neither = start = 0
    for e in [k for k, x in enumerate(l) if x is None] or [len(l)]:
        g = l[start:e]
        for _ in range(12):
            f = crash.Fat(after(w, l[:start] + R.sample(g, R.randrange(len(g) + 1)))); n += 1; neither += bool(f.why) or f.tree not in (old, new)
        start = e + 1
    assert not neither, "neither the old tree nor the new one"; return f"ok   {op[0]}, {kind}: {sum(x is not None for x in l)} writes and {l.count(None)} flushes, the orders of Lean; {n} subsets: old or new"
def broken(T, w, i, seed, kind):      # an error of the disk at each flush, at a read, at a write in the middle, at the second flush
    R = random.Random(seed); op = OPS[i]; D = tempfile.mkdtemp(dir=T); img = D + "/disk"; f = D + "/rules"; want = orders(w, op, D); writes = [x for x in want if x]; n = R.randrange(1, len(writes)) if len(writes) > 1 else 0; n = next(k for k, x in enumerate(writes) if x[0] == writes[n][0]); no = "status 1\n"; done = []; ends = [k for k, x in enumerate(want) if x is None]; upto = lambda e: sum(x is not None for x in want[:e]); never = "nothing changed: this disk does not say when a block is really written. A power cut could cost the old file and the new one\n" + no
    unsure = "not finished: the disk reports an error. What was there before is there, or what was wanted, nothing in between\n" + no; rule = lambda **k: "".join(f'{a} = "{b}"\n' for a, b in k.items())
    for name, rules, said, k in [("each flush", "[inject-error]\n" + rule(event="none", iotype="flush", errno=5), unsure, upto(ends[0])),
        ("a read", "[inject-error]\n" + rule(event="none", iotype="read", errno=5, sector=FIRST + crash.Fat(w).table), "nothing changed: the disk reports an error\n" + no, 0),
        (f"write {n + 1} of {len(writes)}", "[inject-error]\n" + rule(event="none", iotype="write", errno=5, sector=FIRST + writes[n][0]), unsure, n)] + [
        ("the second flush", "[set-state]\n" + rule(event="flush_to_disk", state=1, new_state=2) + "[inject-error]\n" + rule(event="flush_to_disk", iotype="flush", state=2, errno=5), unsure, upto(ends[-1] if len(ends) < 2 else ends[1]))] * (len(ends) > 1):
        shutil.copy(T + "/disk", img); open(f, "w").write(rules); m = box(img, kind, T + "/state", bug=f)
        still = "the disk did not say that all is written: a power cut may still damage it\n" if "flush" in name else ""      # the system's own flush at the end of each command is refused, too
        try:
            got = m.do(HERE + op[0]); assert got == said + still, (op[0], kind, name, got); x = get(img); assert x == after(w, writes[:k]), (op[0], name, "other blocks were written"); t = tree(x); assert t in (tree(w), tree(after(w, want))), (op[0], name, "neither")
            if name == "each flush": assert m.do(HERE + "save Q x") == never + still and get(img) == x, "written without flush"
            if name == "a read": assert m.do("r:3 cat A.TXT") == "the disk reports an error\n" + no
            else: assert m.do("r:3 cat A.TXT") == t[(crash.raw("A.TXT"),)].decode() + still, "the machine does not go on"
        finally: m.stop()
        done.append(name)
    return f"ok   {op[0]}, {kind}, the disk reports an error at " + ", ".join(done) + ": the right sentence, no block more, old or new"
def cut(T, w, seeds):
    say = collections.Counter(); D = tempfile.mkdtemp(dir=T); img = D + "/disk"; again = []
    for seed in seeds:
        R = random.Random(seed); op = OPS[seed % len(OPS)]; want = orders(w, op, D); writes = [x for x in want if x]; shutil.copy(T + "/disk", img); speed = max(25, len(writes)); kind = R.choice(["sata", "virtio"]); m = box(img, kind, T + "/state", None, f",throttling.iops-write={speed}")
        try:
            line = HERE + op[0]
            for i in range(0, len(line), 8): m.send(line[i:i + 8]); m.until(line[i:i + 8])
            m.send("\r"); t = time.time(); time.sleep(.2)
            while get(img) == w and time.time() - t < 5: time.sleep(.004)      # the first write has come; then a random moment
            time.sleep(R.random() * 1.1 * len(writes) / speed); os.kill(m.p.pid, signal.SIGKILL)
        finally: m.stop()
        x = get(img); steps = [w]
        for o in writes: steps.append(after(steps[-1], [o]))
        k = max((i for i, s in enumerate(steps) if s == x), default=None); assert k is not None, (seed, op[0], "not the first k orders")
        old, new, t = tree(w), tree(steps[-1]), tree(x); assert t in (old, new), (seed, op[0], "neither"); say["old" if t == old else "new"] += 1; say["in the middle"] += 0 < k < len(writes); say["cuts"] += 1; say["writes done"] += k
        if len(again) < 1 and 0 < k < len(writes): again.append((op[0], t)); m = Machine(img)      # start it again, from the firmware
        else: continue
        try:
            m.until("$ ")
            for q, b in t.items():
                if b is not None and len(b) < 3000: assert m.do("r:3 cat " + crash.typed(q)) == b.decode(), q; say["files read after a new start"] += 1
                if b is None and q: rows = [l for l in m.do("r:3 ls " + crash.typed(q)).splitlines()]; assert len([r for r in rows if "x2e" not in r.split(" long ")[0]]) == sum(a[:-1] == q for a in t if a), rows
            assert m.do(HERE + "save AFTER.TXT it goes on") == "" and m.do("r:3 cat AFTER.TXT") == "it goes on\n"; say["started again"] += 1
        finally: m.stop()
    return say
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as T:
        w = prepare(T); say = collections.Counter(); bad = 0; n = 0
        with ProcessPoolExecutor(3) as x:
            jobs = [x.submit(shown, T), x.submit(ide, T), x.submit(odd, T)] + [x.submit(logged, T, w, i, SEED, "nvme") for i in range(len(OPS))] + [x.submit(logged, T, w, i, SEED, k) for k, l in (("sata", range(len(OPS))), ("usb", (1, 4))) for i in l] + [x.submit(broken, T, w, i, SEED + i, k) for i, k in ((1, "sata"), (2, "virtio"), (4, "sata"), (8, "virtio"), (10, "sata"))]; cuts = [x.submit(cut, T, w, range(SEED + i, SEED + CUTS, 6)) for i in range(6)]
            for j in jobs:
                try: r = j.result(); print(r, flush=True)
                except AssertionError as e: bad += 1; print("BAD ", str(e)[:600], flush=True)
            for j in cuts:
                try: say += j.result()
                except AssertionError as e: bad += 1; print("BAD ", str(e)[:600], flush=True)
        print("kill -9:", ", ".join(f"{k} {v}" for k, v in sorted(say.items()))); sys.exit(bool(bad))
