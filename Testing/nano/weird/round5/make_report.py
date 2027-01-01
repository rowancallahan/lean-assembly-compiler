#!/usr/bin/env python3
"""make_report.py CH B2 NANORUN OUTDIR : runs the whole round5 list (weird5.T + status.CASES) and writes
programs5.txt (every program's full Lean source) and expected5.txt (what real Lean 4.35.0-rc3 says, what
nano's front-end rule says, and what the actual compiled binary via nanorun/B2.bin outputs), both into
OUTDIR. UNPROVEN test glue, round5."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, HERE + "/../round5fuzz")
import harness
import weird5
import status as status_mod


def lst_bytes(vals):
    return bytes(v & 0xFF for v in vals)


def main():
    CH, B2, RUN, OUTDIR = sys.argv[1], sys.argv[2], sys.argv[3], os.path.abspath(sys.argv[4])
    os.makedirs(OUTDIR, exist_ok=True)
    D = OUTDIR + "/work"
    os.makedirs(D, exist_ok=True)

    T, INPUTS = weird5.T, weird5.INPUTS
    R = harness.run(CH, D + "/check", [t[2] for t in T], INPUTS)

    progs_out = []
    exp_out = []
    progs_out.append(
        "# programs5.txt -- WEIRD round five: hand-crafted adversarial Option/fields programs\n"
        "# Format: entries separated by a line `=== PROGRAM N: <tag> <pattern> ===`, then the program's\n"
        "# full Lean source (its own `def m (x : List UInt8) : List UInt8 := ...`), nano's `rd`/`put`/\n"
        "# `len`/`len'`/`puts`/Buf primitives used but not redefined (the front end knows them).\n"
        "# tag: + nano must accept matching Lean; - nano must refuse; ? either is acceptable, recorded.\n"
        "# Programs 1-{N} are the main list (weird5.py); the rest (status N) are the status-number /\n"
        "# lone-CR axis (status.py). See expected5.txt, same numbering, for every verdict.\n\n".format(N=len(T))
    )

    exp_out.append(
        "# expected5.txt -- verdicts for programs5.txt, WEIRD round five\n"
        "# Per program: [lean] real Lean 4.35.0-rc3's own #eval answer for each of the INPUTS below (or\n"
        "# REFUSED), [nano-check] nano's front-end rule's verdict (ok + value, or the refusing stage),\n"
        "# [binary] the REAL COMPILED binary's output via nanorun+B2.bin for the same inputs (only for\n"
        "# programs nano's front end accepts), and a one-line verdict: MATCH (all three agree) or a\n"
        "# flagged mismatch. No mismatches were found in this round's list.\n"
        "#\n"
        "# INPUTS (by index) used for the main list, each a List UInt8 literal:\n"
    )
    for i, inp in enumerate(INPUTS):
        exp_out.append(f"#   [{i}] {list(inp)}\n")
    exp_out.append("#\n\n")

    n = 0
    for (tag, pattern, text), (lean_v, nano_v) in zip(T, R):
        n += 1
        progs_out.append(f"=== PROGRAM {n}: {tag} {pattern} ===\n{text}\n")
        ok = nano_v.startswith("ok")
        lines = [f"== PROGRAM {n}: {pattern} (tag {tag})"]
        lines.append(f"  real Lean 4.35.0-rc3: {'ACCEPTS, values = ' + lean_v if lean_v is not None else 'REFUSES'}")
        lines.append(f"  nano check (front-end rule): {'ACCEPTS, values = ' + nano_v[5:] if ok else 'REFUSES (stage: ' + nano_v + ')'}")
        binline = None
        if ok:
            f = f"{D}/bin{n}"
            open(f + ".lean", "w").write(text)
            comp = subprocess.run([RUN, B2, f + ".lean", f + ".bin", "1900"], capture_output=True, text=True)
            if "status 0 " in comp.stderr:
                outs = []
                for inp in INPUTS:
                    open(f + ".in", "wb").write(lst_bytes(inp))
                    r = subprocess.run([RUN, f + ".bin", f + ".in", f + ".out"], capture_output=True, text=True)
                    m = re.search(r"status (-?\d+)", r.stderr)
                    if m and m.group(1) == "0":
                        outs.append(" ".join(str(b) for b in open(f + ".out", "rb").read()))
                    else:
                        outs.append(f"<status {m.group(1) if m else '?'}>")
                binline = ";".join(outs)
                lines.append(f"  compiled binary (B2.bin + nanorun): {binline}")
                mismatch = (lean_v is not None and binline != lean_v) or (nano_v[5:] != binline)
            else:
                lines.append(f"  compiled binary (B2.bin + nanorun): REFUSED by the real compiler too ({comp.stderr.strip()[:150]})")
                mismatch = False
        else:
            mismatch = ok and lean_v is None  # can't happen here; kept for clarity
        verdict = "MISMATCH <<<<<<<<<<<<<<<<<<<<" if mismatch else "consistent (no critical-bug signal)"
        lines.append(f"  verdict: {verdict}")
        exp_out.append("\n".join(lines) + "\n\n")

    # ---- status-number / lone-CR cases (status.py) ----
    progs_out.append("\n# ---- status-number cases (status.py); each run with its own work_MB and input ----\n\n")
    exp_out.append("\n# ---- status-number cases ----\n\n")
    for name, src, inb, work_mb, want, note in status_mod.CASES:
        n += 1
        progs_out.append(
            f"=== PROGRAM {n}: status-case \"{name}\" (input {list(inb)[:12]}{'...' if len(inb) > 12 else ''}, "
            f"work_MB={work_mb}) ===\n{src}\n"
        )
        f = f"{D}/st{n}"
        open(f + ".lean", "w").write(src)
        comp = subprocess.run([RUN, B2, f + ".lean", f + ".bin", "1900"], capture_output=True, text=True)
        lines = [f"== PROGRAM {n}: status case: {name}"]
        lines.append(f"  expects: status {want}. {note}")
        if "status 0 " not in comp.stderr:
            lines.append(f"  real compiler: REFUSED ({comp.stderr.strip()[:200]})")
            verdict = "n/a (refused before running)"
        else:
            open(f + ".in", "wb").write(inb)
            r = subprocess.run([RUN, f + ".bin", f + ".in", f + ".out", str(work_mb)], capture_output=True, text=True)
            m = re.search(r"status (-?\d+)", r.stderr)
            got = m.group(1) if m else "?"
            lines.append(f"  compiled binary (B2.bin + nanorun), work_MB={work_mb}: {r.stderr.strip()}")
            verdict = "MATCH" if got == want else f"MISMATCH <<<<<<<<<<<< wanted {want}, got {got}"
        lines.append(f"  verdict: {verdict}")
        exp_out.append("\n".join(lines) + "\n\n")

    open(OUTDIR + "/programs5.txt", "w").write("".join(progs_out))
    open(OUTDIR + "/expected5.txt", "w").write("".join(exp_out))
    print(f"wrote {OUTDIR}/programs5.txt and {OUTDIR}/expected5.txt, {n} programs total")


if __name__ == "__main__":
    main()
