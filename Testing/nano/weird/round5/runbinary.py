#!/usr/bin/env python3
"""runbinary.py B2 NANORUN DIR : for every program in weird5.T that nano's front-end rule (check) accepts,
compile it with the real compiler (B2.bin, run by NANORUN) and run the resulting machine code on every
input of weird5.INPUTS, comparing the COMPILED BINARY's actual output to real Lean's own #eval answer for
the same input (via harness.lean). This is the final link: front-end says accept + a value -> does the
real compiled B2.bin machine code, executed by the RV64IM interpreter, actually produce the same bytes.
UNPROVEN test glue, round5."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, HERE + "/../round5fuzz")
import harness
import weird5


def lst_bytes(vals):
    return bytes(v & 0xFF for v in vals)


def main():
    B2, RUN, D = sys.argv[1], sys.argv[2], os.path.abspath(sys.argv[3])
    os.makedirs(D, exist_ok=True)
    T, INPUTS = weird5.T, weird5.INPUTS
    bad = []
    n_checked = 0
    for idx, (tag, pattern, text) in enumerate(T):
        # Lean's own answer, via the same route harness.job uses (one program at a time here, simple)
        src = f"{D}/p{idx}.lean"
        open(src, "w").write(text)
        body = harness.PRE + "\n" + text + "\nexample : List UInt8 -> List UInt8 := m\n"
        for i, inp in enumerate(INPUTS):
            body += f'#eval IO.println s!"V {i} ' + "{m " + harness.lst(inp) + "}\"\n"
        out = harness.lean(f"{D}/p{idx}v.lean", body)
        er = re.findall(r"\.lean:(\d+):\d+: error", out)
        if er:
            continue  # Lean itself refuses this one; nothing to compare the binary against
        lean_vals = {}
        for i, v in re.findall(r"^V (\d+) (.*)$", out, re.M):
            lean_vals[int(i)] = re.sub(r"[\[\],]", "", v)
        # compile with the real compiler
        comp = subprocess.run([RUN, B2, src, f"{D}/p{idx}.bin", "1900"], capture_output=True, text=True)
        compiled_ok = "status 0 " in comp.stderr
        if not compiled_ok:
            if "nano: program refused" in comp.stderr:
                continue  # front end (check) and the real compiler agree: refused
            bad.append((idx, pattern, "COMPILE FAILED (neither accepted nor the documented refusal message)", comp.stderr[:300]))
            continue
        n_checked += 1
        for i, inp in enumerate(INPUTS):
            open(f"{D}/p{idx}.in", "wb").write(lst_bytes(inp))
            r = subprocess.run([RUN, f"{D}/p{idx}.bin", f"{D}/p{idx}.in", f"{D}/p{idx}.out"], capture_output=True, text=True)
            m = re.search(r"status (-?\d+)", r.stderr)
            status = m.group(1) if m else "?"
            if status != "0":
                bad.append((idx, pattern, f"input {inp}: compiled binary status {status}, expected 0", r.stderr[:300]))
                continue
            got = " ".join(str(b) for b in open(f"{D}/p{idx}.out", "rb").read())
            want = lean_vals.get(i)
            if want is not None and got != want:
                bad.append((idx, pattern, f"input {inp}: COMPILED BINARY GIVES {got!r}, REAL LEAN GIVES {want!r}", ""))
    print(f"runbinary: {n_checked} accepted programs actually compiled and run against real Lean's answers; {len(bad)} mismatches")
    for b in bad:
        print("  BAD", b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
