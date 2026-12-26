#!/usr/bin/env python3
"""struct_check.py [WORKDIR]: the structure prototype (Nano/Parser/StructSpec.lean) against Lean 4.35.0-rc3.
nano side: Lower.lean (StructSpec.lower, then the unchanged ExprSpec.emitXs on the lowered text).
Lean side: the ORIGINAL text and the LOWERED text, each in its own namespace after nano's prelude.
FAIL if: an ACCEPT case is rejected by nano or by Lean, or `m` differs between original and lowered on an input;
the RISC-V code that the self-compiled compiler B2.bin (Testing/nano/v2self, run on the interpreter run/nanorun.c)
makes from the lowered text gives another output than Lean's `m` on the ORIGINAL text;
a PROBE case is accepted by nano but rejected by Lean (nano must stay a subset of Lean), or has a pinned verdict nano
does not give.  Run from the repo root after `cd Main && lake build Nano.Parser.StructSpec Nano.Expr.ExprSpec`.
UNPROVEN test glue."""
import os, subprocess, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cases import ACCEPT, PROBE
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
PRE = open(f"{ROOT}/Nano/Main/Prelude.lean").read().split("-/", 1)[1]

def lean(fn):
    p = subprocess.run(["lake", "env", "lean", fn], cwd=f"{ROOT}/Main", capture_output=True, text=True, timeout=600)
    return p.stdout + p.stderr

def lean_case(c):
    name, src, inputs = c
    low = f"{W}/{name}.low"
    body = PRE + "\nnamespace Orig\n" + src + "\nend Orig\n"
    if os.path.exists(low) and inputs is not None:
        body += "namespace Low\n" + open(low).read() + "\nend Low\n"
        for i in inputs:
            body += f"#eval s!\"EQ {{decide (Orig.m {i} = Low.m {i})}} {{Orig.m {i}}}\"\n"
    fn = f"{W}/{name}.lean"; open(fn, "w").write(body)
    return name, lean(fn)

V = f"{ROOT}/Testing/nano/v2self"
def machine(name, inputs):
    """outputs of B2's code for the lowered text on each input (None: no code)"""
    subprocess.run([f"{W}/nanorun", f"{V}/B2.bin", f"{W}/{name}.low", f"{W}/{name}.bin", "1024"], capture_output=True, timeout=600)  # 1 GiB work: the match desugar stage allocates
    if not os.path.exists(f"{W}/{name}.bin") or os.path.getsize(f"{W}/{name}.bin") == 0: return None
    outs = []
    for k, i in enumerate(inputs):
        open(f"{W}/{name}.in", "wb").write(bytes(i))
        subprocess.run([f"{W}/nanorun", f"{W}/{name}.bin", f"{W}/{name}.in", f"{W}/{name}.out"], capture_output=True, timeout=600)
        outs.append(list(open(f"{W}/{name}.out", "rb").read()))
    return outs

def main():
    for f in os.listdir(W):
        if f.endswith((".low", ".src", ".bin", ".out")): os.remove(f"{W}/{f}")
    subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{W}/nanorun"], check=True)
    for name, src, *_ in ACCEPT + PROBE: open(f"{W}/{name}.src", "w").write(src)
    out = subprocess.run(["lake", "env", "lean", "--run", f"{ROOT}/Testing/nano/struct/Lower.lean", W], cwd=f"{ROOT}/Main",
                         capture_output=True, text=True, timeout=3600)
    nano = dict(l.split(" ", 1) for l in out.stdout.strip().split("\n") if " " in l)
    assert len(nano) == len(ACCEPT) + len(PROBE), out.stdout + out.stderr
    jobs = [(n, s, i) for n, s, i in ACCEPT] + [(n, s, None) for n, s, _ in PROBE]
    with Pool(4) as pool: lean_out = dict(pool.map(lean_case, jobs))
    fail = 0
    for name, src, inputs in ACCEPT:
        o = lean_out[name]; eqs = [l for l in o.split("\n") if l.startswith('"EQ ')]
        ok = nano[name] == "ACCEPT" and "error" not in o and len(eqs) == len(inputs) and all(l.startswith('"EQ true') for l in eqs)
        want = [eval(l.split(" ", 2)[2].rstrip('"')) for l in eqs]
        got = machine(name, inputs) if ok else None
        ok = ok and got == want
        print(f"{'ok  ' if ok else 'FAIL'} accept {name}: nano {nano[name]}; lean {'ok' if 'error' not in o else 'ERROR'}; {sum(l.startswith(chr(34) + 'EQ true') for l in eqs)}/{len(inputs)} inputs equal (original = lowered in Lean); B2 code on nanorun {'= Lean' if got == want else 'DIFFERS: ' + str(got)}")
        if not ok: fail += 1; print(o[:1500])
    na = lr = 0
    for name, src, must in PROBE:
        o = lean_out[name]; la = "error" not in o; a = nano[name] == "ACCEPT"
        bad = (a and not la) or (must == "R" and a)
        na += a; lr += (not a and la)
        print(f"{'FAIL' if bad else 'ok  '} probe {name}: nano {nano[name]}; lean {'accepts' if la else 'rejects'}" + ("" if la or a else "") + ("  [nano stricter]" if la and not a else ""))
        if bad: fail += 1; print(o[:800])
    print(f"{len(ACCEPT)} accept cases, {len(PROBE)} probes ({na} accepted by nano, {lr} rejected by nano but accepted by Lean), {fail} FAIL")
    sys.exit(1 if fail else 0)

if __name__ == "__main__": main()
