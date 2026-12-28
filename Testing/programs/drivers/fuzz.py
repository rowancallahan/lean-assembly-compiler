#!/usr/bin/env python3
"""fuzz.py OUTDIR [N [NAME ..]]: the compiled programs of nano/ under Linux against models written separately in Python; random inputs, all cores. UNPROVEN test glue."""
import os, random, struct, subprocess, sys, tempfile
import box_model, mem_model
from screen_model import ask, picture
from fat_model import host, model, name83, entries, scatter_all, wild
O = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 400
def run(name, data):
    r = subprocess.run([f"{O}/{name}"], input=data, capture_output=True); assert r.returncode == 0, (name, r.returncode, r.stderr); return r.stdout
def screen(R, i):
    c, r, cw, ch = (255, 255, 3, 5) if i == 0 else (171, 45, 11, 24) if i < 3 else (R.choice([1, 2, 5, 80]), R.choice([1, 2, 3, 25]), R.randrange(1, 12), R.randrange(1, 20)); cell = cw, ch, bytes(R.choices([0, 255, *R.randbytes(9)], k=256 * cw * ch)); cl = [tuple(R.randbytes(3)) for _ in range(17)]
    n = R.choice([0, 1, c - 1, c, c + 1, 2 * c, 2 * c + 1, R.randrange(3000), c * r + R.randrange(-2, 3)]) % 99999; text = [(10, 0)] * 400000 if i == 1 else list(zip(R.choices([10, 65, 0, 255, 98], [R.choice([0, 1, 5]), 9, 1, 1, 9], k=n), R.randbytes(n)))
    y = R.choice([0, R.randrange(r * ch)]); n = min(r * ch - y, 2 ** 21 // (4 * c * cw), R.choice([9999, 1, 30])); want = b"".join(picture(c, r, cell, cl, text)[y:y + n]); got = run("screen", ask(c, r, cell, cl, text, y, n))
    assert got == want, f"{c} x {r} of {cw} x {ch}, text {text[:20]!r}: first difference at byte {next((k for k, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))}"
def keyboard(st, codes):      # a dictionary of what is held, instead of bits; the layout by rows
    rows = {2: ("1234567890-=", "!@#$%^&*()_+"), 16: ("qwertyuiop[]", "QWERTYUIOP{}"), 30: ("asdfghjkl;'`", 'ASDFGHJKL:"~'), 43: ("\\zxcvbnm,./", "|ZXCVBNM<>?"), 71: ("789-456+1230.",) * 2, 86: ("\\", "|"), 1: ("\x1b",) * 2, 14: ("\b\t",) * 2, 28: ("\r",) * 2, 55: ("*",) * 2, 57: (" ",) * 2}
    keys = {a + i: (x, y) for a, (p, q) in rows.items() for i, (x, y) in enumerate(zip(p, q))}
    held = {n for b, n in enumerate(["42", "54", "29", "e29", "caps", "58"]) if st >> b & 1}; pre = st >> 6; o = b""
    for c in codes:
        if pre >= 2: pre = (pre + 1) % 4; continue
        k = ("e" if pre else "") + str(c & 127)
        if not pre and c in (0xE0, 0xE1): pre = c - 0xDF; continue
        if k in ("42", "54", "29", "e29", "58"):
            if k == "58" and c < 128 and k not in held: held ^= {"caps"}
            held = held | {k} if c < 128 else held - {k}
        elif c < 128:
            x, y = {"e28": ("\r",) * 2, "e53": ("/",) * 2}.get(k) or (keys.get(c) if not pre else None) or ("", ""); up = bool(held & {"42", "54"})
            if x.isalpha(): x = chr(ord(x) - 96) if held & {"29", "e29"} else x.upper() if up != ("caps" in held) else x
            elif up: x = y
            o += x.encode()
        pre = 0
    return o + bytes([sum(1 << b for b, n in enumerate(["42", "54", "29", "e29", "caps", "58"]) if n in held) | pre << 6])
def keys(R, i):      # the first 256 cases: every state with a quarter of the codes, or with every code if ALL=1 (20 s); then long sequences
    if i < 256: cases = [bytes([i, c]) for c in range(0 if "ALL" in os.environ else i % 4, 256, 1 if "ALL" in os.environ else 4)]
    else: cases = [bytes([R.randrange(256)]) + bytes(R.choice([0xE0, 0xE1, 0x2A, 0xAA, 0x1D, 0x9D, 0x3A, 0xBA, R.randrange(256), R.randrange(128), R.randrange(128)]) for _ in range(R.randrange(3000)))]
    for x in cases: got, want = run("keys", x), keyboard(x[0], x[1:]); assert got == want, f"{x[:20].hex(' ')}: {got[:40]!r}, not {want[:40]!r}"
def fat(R, i):       # a random disk made by mtools: the files as written and as mtools reads them; then the same disk damaged, against the model
    with tempfile.TemporaryDirectory() as d:
        sh = lambda *c: subprocess.run(c, check=True, capture_output=True, env={**os.environ, "MTOOLS_SKIP_CHECK": "1"}).stdout; f = d + "/img"; per = R.choice([1, 1, 2, 4, 8, 64])
        sectors = R.randrange(300, 3000) * per + 100; open(f, "wb").truncate(sectors * 512); sh("mformat", "-F", "-i", f, "-T", str(sectors), "-h", "16", "-s", "63", "-c", str(per), "::")
        with open(f, "r+b") as h: h.seek(19); h.write(b"\0\0"); h.seek(32); h.write(sectors.to_bytes(4, "little"))      # mtools puts a number below 65536 where only FAT12 and FAT16 have it
        files = {}; dirs = [""]
        for k in range(R.randrange(1, 14)):
            if R.random() < .3: n = R.choice(dirs) + f"/dir{k}"; sh("mmd", "-i", f, "::" + n); dirs.append(n); continue
            if files and R.random() < .3: n = R.choice(list(files)); del files[n]; sh("mdel", "-i", f, "::" + n); continue      # leaves holes, so that later files lie in pieces
            n = R.choice(dirs) + "/" + R.choice([f"f{k}.txt", f"LONG{k:03}X.B", f"a{k}", f"a long name {k}.text"]); b = R.randbytes(R.choice([0, 1, 511, 512, 513, 512 * per, 512 * per + 1, R.randrange(100000)]))
            if sum(map(len, files.values())) + len(b) > sectors * 300: continue
            open(d + "/x", "wb").write(b); sh("mcopy", "-i", f, d + "/x", "::" + n); files[n] = b
        img = bytearray(open(f, "rb").read()); scatter_all(img, R); open(f, "wb").write(img); short = lambda n: [name83(p) for p in n.strip("/").split("/")]; go = lambda path: host(lambda q: run("fat", q), img, path)[0]
        for n, b in files.items():
            if " " in n: continue
            assert sh("mtype", "-i", f, "::" + n) == b == model(img, short(n)) == go(short(n)), f"file {n}, {len(b)} bytes, {per} sectors per cluster"
        paths = [short(n) for n in files if " " not in n] + [short(n) for n in dirs[1:]] + [p[:-1] + [p[-1][:10] + b"~"] for p in map(short, [n for n in files if " " not in n])] + [[b"NOTTHERE   "], [b"NOTTHERE   "] * 2]; assert all(go(p) is None for p in paths[-2:])
        rsv, tab = int.from_bytes(img[14:16], "little"), int.from_bytes(img[36:40], "little"); root = (rsv + img[16] * tab) * 512
        for _ in range(12):
            keep = bytes(img)
            for _ in range(R.choice([1, 1, 3])):
                a = R.choice([R.choice([11, 13, 14, 16, 17, 22, 32, 33, 34, 36, 37, 44, 45, 510]), rsv * 512 + R.randrange(400) * 4 + R.choice([0, 1, 3]), root + R.randrange(12) * 32 + R.choice([0, 11, 20, 26, 27, 28, 29, 30, 31])]); img[a % len(img)] = R.choice([0, 1, 2, 3, 8, 16, 229, 255, R.randrange(256)])
            if R.random() < .3: c = R.randrange(2, 40); img[rsv * 512 + c * 4:rsv * 512 + c * 4 + 4] = R.randrange(2, 40).to_bytes(4, "little")      # often a circle
            p = R.choice(paths)
            if R.random() < .2 and (big := [e for e in entries(keep) if not e[2] & 16 and int.from_bytes(keep[e[0] + 28:e[0] + 32], "little") > per * 512]): img[:] = keep; e = R.choice(big); wild(img, e[3]); p = [e[1]]
            want, got = model(img, p), go(p); assert got == want, f"damaged disk, {p}: {got and len(got)} bytes, not {want and len(want)}"
            img[:] = keep
def mem(R, i):      # maps as a firmware makes them (in a row), with holes, overlaps, any order, and entries that run over the end
    d = R.choice([32, 40, 48, 49, 300]); wild = R.random() < .5; p = 0; raw = b""
    for _ in range(R.choice([0, 1, 2, 10, 150])):
        n = R.choice([0, 1, 2, 160, R.randrange(100000)]); p += R.choice([0, 0, 0, 1, 500]); a = R.randrange(300) if wild else p; p += n
        if wild and R.random() < .05: a, n = R.choice([2 ** 52 - 1, 2 ** 52 - 100, 7]), R.choice([1, 200, 2 ** 52, 2 ** 64 - 1])
        raw += struct.pack("<I4xQ8xQ", R.choice([7, 7, 7, 0, 2, 4, 11, 263]), a * 4096 + (R.randrange(4096) if wild else 0), n if not wild or n > 2 ** 40 else n % 50).ljust(d, b"\xaa")
    raw += b"\x07" * R.randrange(d) * wild; got, want = mem_model.ranges(run("mem", struct.pack("<H", d) + raw)), mem_model.free(d, raw); assert got == want, f"entries of {d} bytes: {got[:4]}, not {want[:4]}"
def boxtables(R, i):      # good places, and places with one thing wrong; then the walk for addresses at every edge, in every gigabyte that has a table, and anywhere
    m2 = 2 << 20; pages = R.choice([0, 1, 32, 447, 448, R.randrange(449)]); at = [R.randrange(1, 1 << 29) * m2 for _ in range(4)] if R.random() < .5 else [(R.randrange(1024, 5000) + k * R.choice([448, 460])) * m2 for k in range(4)]
    boss = R.choice([0, 1, 511, 512, 1023, R.randrange(1024)]) * m2; p = [R.choice([boss + 65536, R.randrange(1 << 30) * 4096]), boss] + at
    if R.random() < .4:
        k = R.randrange(6); w = R.randrange(4)
        if w == 0: p[k] += R.choice([1, 4096, 1 << 20, 2048])
        elif w == 1: p[k] = R.choice([1 << 31, 1 << 51, (1 << 51) - m2, 2 ** 64 - m2, (1 << 31) - m2])
        elif w == 2: p[k] = p[R.randrange(6)] + R.choice([0, 0, m2, -m2, 7 * m2, 8 * m2, pages * m2, (pages - 1) * m2, 16384 if k == 0 else 0])
        else: pages = R.choice([449, 512, 65535])
        p = [a % 2 ** 64 for a in p]
    got = run("boxtables", b"".join(a.to_bytes(8, "big") for a in p) + pages.to_bytes(2, "big")); assert len(got) == (16384 if box_model.good(p, pages) else 0), f"{[hex(a) for a in p]}, {pages} pages: {len(got)} bytes"
    if got:
        edges = [e + d for _, n, at, *_ in box_model.areas(p, pages) for e in (at, at + (n << 21)) for d in (-1, 0, 1, 4095)] + [k << 21 for k in range(2048)] + [(k << 30) + R.randrange(1 << 30) for k in range(8)] + [R.randrange(2 ** 64) >> R.randrange(50) for _ in range(300)] + [0x80000000 + (1 << k) for k in range(31, 64)] + [2 ** 64 - 1, 1 << 47, (1 << 47) - 1, 2 ** 64 - (1 << 47)]
        for va in edges: a, b = box_model.walk(got, p[0], va % 2 ** 64), box_model.allowed(p, pages, va % 2 ** 64); assert a == b, f"{[hex(a) for a in p]}, {pages} pages, address {va:#x}: {a}, not {b}"
def boxend(R, i):
    for _ in range(20): t = [R.choice([128, 128, 128, R.randrange(256), 32, 14, 13, 6, 0, 384]), R.choice([0, R.randrange(64), R.randrange(2 ** 64)]), R.choice([35, 35, 35, 8, 32, R.randrange(2 ** 64)]), R.choice([0, 1, 255, 256, 2 ** 32, R.randrange(2 ** 64)]), 0, R.choice([15 << 20, 0, 2 ** 32 - 1, 2 ** 32])]; t[4] = R.choice([0, t[5], t[5] + 1, t[5] - 1, 2 ** 32 + 5, R.randrange(t[5] + 1), R.randrange(2 ** 64)]) % 2 ** 64; got, want = run("boxend", b"".join(a.to_bytes(8, "big") for a in t)), box_model.end(*t); assert got == want, f"{t}: {got.hex()}, not {want.hex()}"
def boxgates(R, i):
    for _ in range(5): t = [R.randrange(2 ** 64) >> R.randrange(60) for _ in range(3)]; t[2] %= 2 ** 64 - 4096; got, want = run("boxgates", b"".join(a.to_bytes(8, "big") for a in t)), box_model.gates(*t); assert got == want, f"{[hex(a) for a in t]}: first difference at byte {next((k for k, (a, b) in enumerate(zip(got, want)) if a != b), len(got))}"
ALL = {"screen": screen, "keys": keys, "fat": fat, "mem": mem, "boxtables": boxtables, "boxend": boxend, "boxgates": boxgates}
def one(a):
    name, i = a
    try: ALL[name](random.Random(f"{name} {i}"), i)
    except AssertionError as e: return f"BAD {name}, case {i}: {e}"
def main():
    names = sys.argv[3:] or list(ALL); jobs = [(n, i) for n in names for i in range(N)]
    with __import__("multiprocessing").Pool() as p: bad = [r for r in p.imap_unordered(one, jobs, 8) if r]
    print("\n".join(bad[:5])); [print(f"{n}: {N} cases, {sum(b.startswith('BAD ' + n + ',') for b in bad)} bad") for n in names]; sys.exit(bool(bad))
if __name__ == "__main__": main()
