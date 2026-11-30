# Run the nano reader (ndr.lean compiled by B2) over an ndjson file of any size, in line-aligned chunks that keep
# every input <= 2^20 bytes (the proven bound).  Input of a chunk: three LE u32 counts (names, levels, exprs), the
# three hash tables (u32 each) the previous chunk dumped, then the chunk's text.  Output of a chunk: its declaration
# rows, then the tables, then the three counts.  UNPROVEN glue (it only moves bytes; it computes no hash).
# usage: run_chunks.py CODE.bin NANORUN IN.ndjson OUT.bin TMPDIR      (QEMU=1: run on qemu-system-riscv64 via
# Testing/nano/v2self/selfrun.py instead of nanorun; NANORUN is then ignored)
import os, struct, subprocess, sys
code, nr, inp, out, T = sys.argv[1:6]
data = open(inp, "rb").read()
st = struct.pack("<III", 1, 1, 0) + struct.pack("<II", 1723, 1)   # anonymous name, level zero
rows = b""; pos = 0; k = 0
while pos < len(data):
    room = (1 << 20) - len(st)
    assert room > 100000, "state too large for the 2^20 input bound"
    end = data.rfind(b"\n", pos, pos + room) + 1 if pos + room < len(data) else len(data)
    assert end > pos
    open(f"{T}/c.in", "wb").write(st + data[pos:end])
    if os.environ.get("QEMU"):
        b = open(code, "rb").read()
        open(f"{T}/P.words", "w").write("P code\n" + " ".join(f"{int.from_bytes(b[i:i+4], 'little'):08x}" for i in range(0, len(b), 4)) + "\n")
        os.replace(f"{T}/c.in", f"{T}/src.txt")
        if os.path.exists(f"{T}/O.bin"): os.remove(f"{T}/O.bin")
        r = subprocess.run(["python3", os.path.dirname(os.path.abspath(__file__)) + "/../nano/v2self/selfrun.py", T, "512", "2048"], capture_output=True, text=True)
        assert "a0 = 0" in r.stdout, r.stdout + r.stderr
        r.stderr = r.stdout.strip()
        o = open(f"{T}/O.bin", "rb").read()
    else:
        r = subprocess.run([nr, code, f"{T}/c.in", f"{T}/c.out"], capture_output=True, text=True)
        assert "a0 = 0" in r.stderr, r.stderr
        o = open(f"{T}/c.out", "rb").read()
    nN, nL, nE = struct.unpack("<III", o[-12:])
    tl = 4 * (nN + nL + nE)
    rows += o[:len(o) - 12 - tl]
    st = o[-12:] + o[len(o) - 12 - tl:-12]
    st = struct.pack("<III", nN, nL, nE) + st[12:]
    k += 1; print(f"chunk {k}: bytes {pos}..{end}, names {nN} levels {nL} exprs {nE}, {r.stderr.split(',')[-1].strip()}")
    pos = end
open(out, "wb").write(rows)
print("rows bytes", len(rows))
