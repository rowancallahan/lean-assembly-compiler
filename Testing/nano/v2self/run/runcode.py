#!/usr/bin/env python3
"""runcode.py: run nano machine code and tell ACCEPT, REJECT and CRASH apart.  UNPROVEN test glue, used by every test that asks "does nano accept this text?".
A compiler that refuses a text and one that crashed, was killed, ran out of memory or does not exist all leave an EMPTY output.  A refusal is only: the runner
says `nano: program refused`, no status, and exits with 4 (run/accepted.h: all runners).  Here its status is the word REFUSED.  Anything else raises Crash.
  compiled(cmd, src)            cmd = [qemu, shim, compiler code]: the code, or None if the compiler refuses src
  output(cmd, inp)              the output bytes of a program; it must end with status 0
  run(cmd, inp)                 (status, bytes) of a program that may stop (-12 out of memory, -105 capacity)
  nanorun(exe, code, i, o)      the same as run, for the interpreter with files; nanorun_compiled(exe, code, src file, out file) as compiled
  native(exe, src)              as compiled, for a compiler built by Lean or cc (no status line): exit code 0
Command line, for shell scripts: `runcode.py CMD.. < SRC > CODE` prints accept or reject on stderr, exit 0; a crash is exit 1.
`runcode.py --selftest` plants crashes.  Run in the gate's step regress."""
import os, re, subprocess, sys
class Crash(Exception): pass
REFUSED = "refused"
def is_refused(err): return "nano: program refused" in err.splitlines()
def run(cmd, inp, timeout=600):
    """[runner.., code file] on the input bytes"""
    cmd = [str(c) for c in cmd]
    if not (os.path.isfile(cmd[-1]) and os.path.getsize(cmd[-1]) > 0): raise Crash(f"no machine code in {cmd[-1]}")
    try: p = subprocess.run(cmd, input=inp, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired: raise Crash(f"no answer after {timeout} s: {cmd}") from None
    err = p.stderr.decode(errors="replace"); m = re.search(r"^shim_\w+: status (-?\d+), (-?\d+) output bytes$", err, re.M)
    if is_refused(err) and not m and p.returncode == 4 and not p.stdout: return REFUSED, b""
    if not m: raise Crash(f"exit {p.returncode}, no status line: {cmd}: {err[-300:]}")
    st, n = int(m[1]), int(m[2]); ended = st == 0
    if p.returncode != (0 if ended else 1) or (ended and n != len(p.stdout)): raise Crash(f"exit {p.returncode}, status {st}, {n} bytes, {len(p.stdout)} read: {cmd}")
    return st, p.stdout if ended else b""
def verdict(st, code, what):
    if st == 0 and code: return code
    if st == REFUSED and not code: return None
    raise Crash(f"the compiler stopped with status {st}, {len(code)} bytes: {what}")
def compiled(cmd, src, timeout=600): return verdict(*run(cmd, src, timeout), cmd)
def ga_stopped(good, ga):
    """the code of the unproved generator GenArm ends with status -12 or -105 and no output where nano's proved code goes on: GenArm gives every list one block of 16 MB"""
    return good[0] == 0 and ga[0] in (-12, -105) and ga[1] == b""
def ga_few(stopped, accepted):
    """so that such stops cannot hide everything: at most one, or 5 % of the accepted programs"""
    assert stopped <= max(1, accepted // 20), f"GenArm's code stopped in {stopped} of {accepted} accepted programs"
def output(cmd, inp, timeout=600):
    st, o = run(cmd, inp, timeout)
    if st != 0: raise Crash(f"the program stopped with status {st}: {cmd}")
    return o
def nanorun(exe, code, i, o, mb=1024, timeout=600):
    if os.path.exists(o): os.remove(o)
    for f in (code, i):
        if not os.path.isfile(f): raise Crash(f"no file {f}")
    try: p = subprocess.run([exe, code, i, o, str(mb)], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired: raise Crash(f"no answer after {timeout} s: {code} {i}") from None
    m = re.search(r"^nanorun: status (-?\d+) .*, (\d+) output bytes", p.stderr, re.M)
    if is_refused(p.stderr) and not m and p.returncode == 4 and os.path.getsize(o) == 0: return REFUSED, b""
    if not m: raise Crash(f"exit {p.returncode}, no status line: {code} {i}: {p.stderr[-300:]}")
    st = int(m[1]); out = open(o, "rb").read() if os.path.exists(o) else b""; ended = st == 0
    if p.returncode != (0 if ended else 1) or (ended and int(m[2]) != len(out)): raise Crash(f"exit {p.returncode}, status {st}, {m[2]} bytes, {len(out)} read: {code} {i}")
    return st, out if ended else b""
def nanorun_compiled(exe, code, i, o, mb=1024, timeout=600): return verdict(*nanorun(exe, code, i, o, mb, timeout), (code, i))
def native(exe, src, timeout=600):
    p = subprocess.run([exe] if isinstance(exe, str) else exe, input=src, capture_output=True, timeout=timeout)
    if p.returncode: raise Crash(f"exit {p.returncode}: {exe}: {p.stderr[-300:]}")
    return p.stdout or None
def selftest():
    import tempfile
    V = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); T = tempfile.mkdtemp(); B2 = f"{V}/B2.bin"; n = 0
    subprocess.run(["riscv64-linux-gnu-gcc", "-O2", "-static", f"{V}/run/shim/shim_rv.c", "-o", f"{T}/shim"], check=True)
    subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{T}/nanorun"], check=True)
    Q = ["qemu-riscv64", f"{T}/shim"]; OK = b"def m (x : List UInt8) : List UInt8 := put [] 7\n"; NO = b"def m (x : List UInt8) : List UInt8 := put [] y\n"
    def file(name, b): open(f"{T}/{name}", "wb").write(b); return f"{T}/{name}"
    def crash(what, f):
        nonlocal n; n += 1
        try: r = f()
        except Crash as e: print(f"ok    {what}: {str(e)[:150]}"); return
        raise SystemExit(f"FAIL  {what}: taken for {'a refusal' if r is None else 'an answer'}")
    code = compiled(Q + [B2], OK); assert code and compiled(Q + [B2], NO) is None and output(Q + [file("p", code)], b"x") == b"\7"
    ok, no = file("ok", OK), file("no", NO)
    assert nanorun_compiled(f"{T}/nanorun", B2, ok, f"{T}/o") == code and nanorun_compiled(f"{T}/nanorun", B2, no, f"{T}/o") is None
    b = open(B2, "rb").read()
    for k in (4, 400, 40000, len(b) // 2, len(b) - 40000):
        t = file(f"cut{k}", b[:k]); crash(f"compiler cut to {k} bytes", lambda: compiled(Q + [t], NO)); crash(f"the same, nanorun", lambda: nanorun_compiled(f"{T}/nanorun", t, no, f"{T}/o"))
    crash("empty compiler", lambda: compiled(Q + [file("empty", b"")], NO)); crash("no compiler", lambda: compiled(Q + [f"{T}/none"], NO)); crash("a compiler called 1", lambda: compiled(Q + ["1"], NO))
    crash("no compiler, nanorun", lambda: nanorun_compiled(f"{T}/nanorun", f"{T}/none", no, f"{T}/o")); crash("no shim", lambda: compiled(["qemu-riscv64", f"{T}/none", B2], NO))
    crash("out of memory", lambda: nanorun_compiled(f"{T}/nanorun", B2, no, f"{T}/o", 1)); crash("no answer", lambda: compiled(Q + [B2], open(f"{V}/self_S_input.txt", "rb").read(), 0.2))
    big = open(f"{V}/self_S_input.txt", "rb").read(); crash("killed qemu", lambda: compiled(["timeout", "-s", "KILL", "0.2"] + Q + [B2], big)); crash("a native compiler that fails", lambda: native("false", NO))
    r = subprocess.run([sys.executable, os.path.abspath(__file__), *Q, B2], input=NO, capture_output=True); assert (r.returncode, r.stdout, r.stderr) == (0, b"", b"reject\n"), r
    r = subprocess.run([sys.executable, os.path.abspath(__file__), *Q, B2], input=OK, capture_output=True); assert (r.returncode, r.stdout, r.stderr) == (0, code, b"accept\n"), r
    r = subprocess.run([sys.executable, os.path.abspath(__file__), *Q, f"{T}/cut400"], input=NO, capture_output=True); assert r.returncode == 1 and b"Crash" in r.stderr, r
    print(f"runcode: {n} planted crashes, all seen; accept and reject right on qemu, nanorun and the command line")
if __name__ == "__main__":
    if sys.argv[1:2] == ["--selftest"]: selftest(); sys.exit(0)
    assert len(sys.argv) > 1, __doc__
    c = compiled(sys.argv[1:], sys.stdin.buffer.read()); sys.stdout.buffer.write(c or b""); sys.stdout.flush(); print("accept" if c else "reject", file=sys.stderr)
