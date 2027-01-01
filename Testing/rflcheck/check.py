#!/usr/bin/env python3
"""check.py FILE [OUTDIR]: one program, one page (OUTDIR/page.txt): its text, how each def was checked, the theorem on RISC-V and its axioms.
Proof of the program, the first that works: plain `rfl`; `rfl` after rewriting; the proof of Testing/trialexport.
Status 0 and a line in CHECKED.md only if everything was checked; else the page says NOT CHECKED and the status is 1.
Needs `lake build` in this folder and in ../trialexport/join/riscv (the Sail model: see its lakefile.toml)."""
import hashlib, os, re, subprocess, sys

H = os.path.dirname(os.path.abspath(__file__))
R = os.path.dirname(os.path.dirname(H))
J = R + "/Testing/trialexport/join/riscv"
B2 = R + "/Testing/nano/v2self/B2.bin"
TABLE = H + "/CHECKED.md"

def sha(b):
    return hashlib.sha256(b).hexdigest()

def files_of(f):
    """the files nano compiles for the program `f` (`-- lib:` lines)"""
    libs = []
    for l in open(f).read().split("\n"):
        if l.startswith("-- lib: "):
            libs += l[8:].split()
    return [R + "/Nano/Lib/Math.lean" if l == "math" else os.path.dirname(f) + f"/../lib/{l}.lean" for l in libs] + [f]

def code_of(text_file, out):
    """RISC-V code, made by running nano (B2.bin) on the C interpreter; None if nano refuses the text"""
    subprocess.run(["cc", "-O2", R + "/Testing/nano/v2self/run/nanorun.c", "-o", out + "/nanorun"], check=True)
    if os.path.exists(out + "/code.bin"):
        os.remove(out + "/code.bin")
    p = subprocess.run([out + "/nanorun", B2, text_file, out + "/code.bin", "1024"], capture_output=True, timeout=600)
    if p.returncode != 0 or not os.path.exists(out + "/code.bin") or os.path.getsize(out + "/code.bin") == 0:
        return None
    return open(out + "/code.bin", "rb").read()

def lean_path(*first):
    deps = [R + "/../deps/sail-riscv-lean-435/.lake/build/lib/lean", J + "/.lake/packages/Sail/.lake/build/lib/lean"]
    root = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True, cwd=H).stdout.strip()
    return ":".join([*first, J + "/.lake/build/lib/lean", *deps, H + "/.lake/build/lib/lean", root + "/lib/lean"])

def lean(file, path, olean=None):
    a = ["lean", "--tstack=400000", "-DmaxRecDepth=100000", *(["-o", olean] if olean else []), file]
    p = subprocess.run(a, cwd=os.path.dirname(file), env=dict(os.environ, LEAN_PATH=path), capture_output=True, text=True, timeout=3600)
    return p.returncode, p.stdout + p.stderr

def prove_rfl(files, out):
    """(label, def lines, proof module, its folder, the text's constant, Lean's m, the theorem) or None"""
    p = subprocess.run([H + "/rflcheck.py", "--text-in-kernel", out] + files, capture_output=True, text=True)
    open(out + "/rflcheck.log", "w").write(p.stdout + p.stderr)
    res = re.search(r"^RESULT (\S+)", p.stdout, re.M)
    if not res or res[1] not in ("rfl", "unfold", "split"):
        return None
    defs = [l.split() for l in p.stdout.split("\n") if l.startswith("  ")]
    lines = [f"  {d[0]:20} {'rfl' if d[2] == 'rfl' else 'rfl after rewriting'}" for d in defs]
    label = "PROVED BY RFL" if res[1] == "rfl" else "PROVED AFTER REWRITING"
    return label, lines, "Check", out, "User.src", "User.m", "User.full"

def prove_export(text_file, out):
    """the fallback: ../trialexport's proof, with its text step in the kernel"""
    os.makedirs(out, exist_ok=True)
    env = dict(os.environ, NANOTEXT=text_file, PGLIB=lean_path(), SECS="1800")
    p = subprocess.run([R + "/Testing/trialexport/prove.sh", "check", out + "/../user.lean", out], capture_output=True, text=True, env=env)
    open(out + "/export.log", "w").write(p.stdout + p.stderr)
    if p.returncode != 0 or "nano_prove ok: NanoUser.nano.correct;" not in p.stdout:
        return None
    lines = ["  (the whole program)  Testing/trialexport's proof (rewriting)"]
    return "PROVED AFTER REWRITING", lines, "P_user", out, "NanoUser.nano.src", "NanoUser.m", "NanoUser.nano.correct"

# The two theorems of the page. `exact`: says how much memory is enough. `safe`: no reading rule of nano stands in it.
THEOREMS = """theorem exact (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk {src}) = some code)
    (started : StartCorrect riscv start call code.code input)
    (memory : memoryNeeded code input ≤ call.workLength)
    (fits : ({m} input).length ≤ call.outputLength) :
    ∃ finish, Finishes riscv start call ({m} input) finish :=
  Trial.on_riscv {thm} code input start call compiled started memory
    (never_full_rv {src} code input start call ⟨compiled, started, trivial, memory⟩) fits

theorem safe (input : List UInt8) (start : riscv.State) (call : Call)
    (accepted : mC {src} ≠ [])
    (started : StartCorrect riscv start call (mC {src}) input)
    (fits : ({m} input).length ≤ call.outputLength) :
    (∃ finish, StopsWith riscv oomFlag start call finish) ∨ (∃ finish, Finishes riscv start call ({m} input) finish) := by
  have compiled : compileC (SrcC.mk {src}) = some ⟨mC {src}, 1, fun inp => [.alloc (spaceC {src} inp)]⟩ := by
    have small : {src}.length ≤ 2 ^ 20 := by decide
    unfold compileC; exact if_pos ⟨accepted, small⟩
  by_cases h : memoryNeeded ⟨mC {src}, 1, fun inp => [.alloc (spaceC {src} inp)]⟩ input ≤ call.workLength
  · exact .inr (exact _ input start call compiled started h fits)
  · exact .inl ((C_outcomeO {src} _ input start call ⟨compiled, started, trivial⟩).1 (Nat.lt_of_not_le h))
"""

def processor(proof, out):
    """(the statements, their axioms) or None"""
    _, _, module, folder, src, m, thm = proof
    if not os.path.exists(J + "/.lake/build/lib/lean/RiscvJoin.olean"):
        return None
    path = lean_path(folder)
    rc, log = lean(f"{folder}/{module}.lean", path, f"{folder}/{module}.olean")
    assert rc == 0, log[-3000:]
    body = THEOREMS.format(src=src, m=m, thm=thm)
    text = (f"import {module}\nimport RiscvJoin\nopen ExprSpec NanoMain Proven.Top Proven.Top.Alloc\nnamespace Page\n\n{body}\n"
            "#print axioms exact\n#print axioms safe\n#print axioms NanoMain.C_correctLO\n#print axioms NanoMain.C_outcomeO\nend Page\n")
    open(folder + "/Final.lean", "w").write(text)
    rc, log = lean(folder + "/Final.lean", path)
    assert rc == 0, log[-3000:]
    ax = [set(x.replace("\n", "").replace(" ", "").split(",")) for x in re.findall(r"depends on axioms: \[(.*?)\]", log, re.S)]
    assert len(ax) == 4, log
    allowed = ax[2] | ax[3] | {"propext", "Classical.choice", "Quot.sound"}
    assert "sorryAx" not in ax[0] | ax[1] and ax[0] | ax[1] <= allowed, (ax[0] | ax[1]) - allowed
    statements = re.sub(r" :=( by)?\n(  .*\n?)+", "\n", body)
    return statements, sorted(ax[0] | ax[1])

def main(program, out):
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    program = os.path.abspath(program)
    name = os.path.relpath(program, R)
    files = files_of(program)
    text = b"".join(open(f, "rb").read() for f in files)
    open(out + "/text.nano", "wb").write(text)
    open(out + "/user.lean", "w").write("import Nano.Main.Prelude\nset_option autoImplicit false\n" + text.decode())
    code = code_of(out + "/text.nano", out)
    proof = prove_rfl(files, out + "/rfl") or prove_export(out + "/text.nano", out + "/export")
    top = processor(proof, out) if proof and code else None
    ok = bool(proof and code and top)
    version = sha(open(B2, "rb").read())
    page = [f"PROGRAM  {name}", f"text     sha256 {sha(text)}  ({len(text)} bytes: {', '.join(os.path.relpath(f, R) for f in files)})",
            f"code     riscv sha256 {sha(code)}  ({len(code)} bytes, B2.bin {version[:12]})" if code else "code     NOT CHECKED: nano refuses the text",
            "", text.decode().rstrip(), "", "DEFS: nano's = Lean's"]
    page += proof[1] if proof else ["  NOT CHECKED: neither rfl, nor rfl after rewriting, nor Testing/trialexport proves the text (see the logs)"]
    page += ["", "THEOREM, in Lean's kernel, for the text above"]
    if top:
        page += [top[0].rstrip(), "", "axioms: " + ", ".join(top[1])]
    else:
        page += ["  NOT CHECKED: no theorem on the processor" + ("" if proof and code else " (see above)")]
        if proof and code:
            page += ["  (no build in Testing/trialexport/join/riscv)"]
    page += ["", "NOT PROVED here: that the code file is `mC` of the text (it was made by running nano; the self-compilation theorem is about that)."]
    page += ["", "RESULT: " + (proof[0] if ok else "NOT CHECKED")]
    page = "\n".join(page) + "\n"
    open(out + "/page.txt", "w").write(page)
    print(page)
    if ok:
        rows = [l for l in open(TABLE).read().split("\n") if l.startswith("| ") and not l.startswith("| program")] if os.path.exists(TABLE) else []
        rows = [l for l in rows if l.split(" | ")[0] != "| " + name] + [f"| {name} | {sha(text)} | {sha(code)} | riscv | {proof[0]} | {version} |"]
        import checked
        open(TABLE, "w").write(checked.HEAD + "\n".join(sorted(rows)) + "\n")
    return 0 if ok else 1

if __name__ == "__main__":
    a = sys.argv[1:]
    sys.exit(main(a[0], a[1] if len(a) > 1 else os.path.basename(a[0]) + ".check"))
