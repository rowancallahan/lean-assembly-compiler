"""Shared glue: compile + run a nano program (nanorun / qemu RV / qemu ARM). UNPROVEN test glue."""
import os, subprocess, tempfile
E = os.environ
V = os.path.abspath(os.path.join(os.path.dirname(__file__), "../nano/v2self"))
NR = E.get("NR", "/tmp/claude-0/nr/nanorun")
B2 = E.get("B2", V + "/B2.bin")
MB = E.get("MB", "1024")
def sh(cmd, **k): return subprocess.run(cmd, capture_output=True, **k)
def compile_rv(src, t):
    """returns code path or None (rejected). src has no comments."""
    open(f"{t}/p.src", "w").write(src)
    sh([NR, B2, f"{t}/p.src", f"{t}/p.bin", MB], timeout=300)
    return f"{t}/p.bin" if os.path.exists(f"{t}/p.bin") and os.path.getsize(f"{t}/p.bin") else None
def run_rv(code, inp, t):
    """nanorun: returns (status a0, output bytes)."""
    open(f"{t}/in", "wb").write(inp)
    r = sh([NR, code, f"{t}/in", f"{t}/out", E.get("RUNMB", "256")], timeout=300, text=True)
    st = int(r.stderr.split("a0 =")[1].split()[0]) if "a0 =" in r.stderr else None
    return st, (open(f"{t}/out", "rb").read() if os.path.exists(f"{t}/out") else b"")
SHIM_RV = "/tmp/claude-0/shim_rv"
def run_qemu_rv(code, inp, t):
    """real qemu-riscv64 + shim_rv.c: returns (rc, output)"""
    r = sh(["qemu-riscv64", SHIM_RV, code], input=inp, timeout=300)
    return r.returncode, r.stdout
