#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""files_cost.py SERVER [FILES [MIB]]: what the look at the whole tree costs before each operation: a workspace of 1 GiB, or MIB, with clusters of 4 KiB and 10,000 files, 0 to 160 KB, or less if they would not fit, in 100 directories, their clusters one behind the other, or anywhere. Counted: the sectors that are needed; measured: the time of the program made by Lean's own compiler, without the disk; with NANO="HOST CODE" also the nano program's, with a write of 900000 bytes. UNPROVEN test glue."""
import os, random, struct, subprocess, sys, tempfile
R = random.Random(1); n = int(sys.argv[2]) if len(sys.argv) > 2 else 10000; mib = int(sys.argv[3]) if len(sys.argv) > 3 else 1024; big = min(160000, mib * 157)
with tempfile.TemporaryDirectory() as T:
    subprocess.run(["mkfs.fat", "-F", "32", "-s", "8", "-C", T + "/b", str(mib << 10)], check=True, capture_output=True)
    for mixed in False, True:
        f = open(T + "/b", "r+b"); b = f.read(512); u = lambda a, k: int.from_bytes(b[a:a + k], "little"); per, first, long = b[13], u(14, 2), u(36, 4); data = first + 2 * long; top = min((u(32, 4) - data) // per + 2, long * 128)
        table = [0] * top; table[0], table[1] = 0x0FFFFFF8, 0x0FFFFFFF; pool = list(range(top - 1, 2, -1)); mixed and R.shuffle(pool); reads = set()
        def link(cs):
            for c, d in zip(cs, cs[1:] + [0x0FFFFFFF]): table[c] = d
        def put(cs, es):
            x = b"".join(es).ljust(len(cs) * per * 512, b"\0"); assert len(x) == len(cs) * per * 512; link(cs)
            for i, c in enumerate(cs): f.seek((data + (c - 2) * per) * 512); f.write(x[i * per * 512:][:per * 512])
            for i in range(0, len(x), 512): reads.add(data + (cs[i // (per * 512)] - 2) * per + i // 512 % per)
        def entry(a, mark, c, size): return a.ljust(11).encode() + bytes([mark, 0, 0]) + struct.pack("<HHHHHHHI", 0, 0x21, 0x21, c >> 16, 0, 0x21, c & 65535, size)
        root = []; used = 0
        for d in range(100):
            es = []; c0 = pool.pop(); root.append(entry(f"D{d}", 16, c0, 0)); es += [entry(".", 16, c0, 0), entry("..", 16, 0, 0)]
            for i in range(n // 100):
                size = R.randrange(big); cs = [pool.pop() for _ in range(-(-size // (per * 512)))]; used += len(cs)
                if cs: link(cs)
                es.append(entry(f"F{i}", 32, cs[0] if cs else 0, size))
            more = -(-32 * len(es) // (per * 512)) - 1; put([c0] + [pool.pop() for _ in range(more)], es)
        put([2] + [pool.pop() for _ in range(-(-32 * len(root) // (per * 512)) - 1)], root); t = struct.pack(f"<{top}I", *table)
        for k in 0, 1: f.seek((first + k * long) * 512); f.write(t)
        f.seek(1000); f.write(b"\xff" * 8); f.close(); assert subprocess.run(["fsck.fat", "-n", T + "/b"], capture_output=True).returncode == 0
        tab = {c // 128 for c, a in enumerate(table) if a and c > 1}; print("clusters anywhere:" if mixed else "clusters in order:", f"cluster {per * 512} bytes, {n} files, {used} clusters in them; to read: {len(tab)} sectors of the table (it has {long}) + {len(reads)} of directories = {(len(tab) + len(reads)) / 2048:.2f} MiB", flush=True)
        r = subprocess.run([sys.argv[1]], input=f"cost {T}/b\n", capture_output=True, text=True); assert r.returncode == 0 and "sound true" in r.stdout, r; print("   Lean:", r.stdout.strip(), flush=True)
        if "NANO" in os.environ and mib <= 256:
            open(T + "/d", "wb").write(b"x" * 900000); r = subprocess.run(os.environ["NANO"].split(), input=f"time-write {T}/b NEW.TXT {T}/d {T}/o\ntime-write {T}/b D7/F3 {T}/d {T}/o\n", capture_output=True, text=True); assert r.returncode == 0 and r.stdout.count("ok") == 2, r; print("   nano, a new file: " + "   nano, an old file: ".join(r.stdout.splitlines(True)), end="")
