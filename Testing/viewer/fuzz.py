#!/usr/bin/env python3
"""fuzz.py VIEWER N SEED FILE...  -- damaged copies of the files must not crash
the viewer (build it with `make asan`).  Exit status 0/1/2 is an answer; a
signal or a sanitizer report is a failure, and the input is kept."""
import os, random, subprocess, sys, tempfile, zlib, re, shutil
from concurrent.futures import ThreadPoolExecutor

def damage(data, rng):
    d = bytearray(data)
    kind = rng.randrange(4)
    if kind == 3:                      # damage the inside of one Flate stream
        streams = [m for m in re.finditer(rb"stream\r?\n(.*?)endstream", data, re.S)]
        if streams:
            m = rng.choice(streams)
            try:
                raw = bytearray(zlib.decompressobj().decompress(m.group(1)))
            except zlib.error:
                raw = bytearray()
            if raw:
                for _ in range(rng.choice([1, 4, 32, 256])):
                    raw[rng.randrange(len(raw))] = rng.randrange(256)
                packed = zlib.compress(bytes(raw))
                return bytes(data[:m.start(1)]) + packed + b"\n" + bytes(data[m.end(1):])
    for _ in range(rng.choice([1, 3, 10, 100])):
        i = rng.randrange(len(d))
        if kind == 1 and d[i:i+1].isdigit():
            d[i:i+1] = rng.choice([b"0", b"-1", b"999999999", b"65535"])
        elif kind == 2:
            del d[i:i + rng.randrange(1, 200)]
        else:
            d[i] = rng.randrange(256)
        if not d:
            d = bytearray(b"%PDF-")
    return bytes(d)

def main():
    viewer, n, seed, files = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:]
    assert files
    work = tempfile.mkdtemp(prefix="fuzz-")
    def one(i):
        rng = random.Random(seed * 1000003 + i)
        src = files[i % len(files)]
        path = os.path.join(work, f"c{i}.pdf")
        with open(path, "wb") as f:
            f.write(damage(open(src, "rb").read(), rng))
        try:
            r = subprocess.run([viewer, path, "1", "425", "550"], capture_output=True, timeout=60)
            bad = r.returncode not in (0, 1, 2) or b"Sanitizer" in r.stderr or b"runtime error" in r.stderr
            why = r.stderr.decode(errors="replace")[:1500]
        except subprocess.TimeoutExpired:
            bad, why = True, "timeout"
        for name in os.listdir(work):
            if name.startswith(f"c{i}.pdf.") or (name == f"c{i}.pdf" and not bad):
                os.remove(os.path.join(work, name))
        return (path, src, why) if bad else None
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        bad = [x for x in pool.map(one, range(n)) if x]
    for path, src, why in bad[:5]:
        print("FAIL", path, "from", src, "\n", why)
    print(f"{len(bad)} failures in {n} damaged files")
    if not bad:
        shutil.rmtree(work)
    sys.exit(1 if bad else 0)

main()
