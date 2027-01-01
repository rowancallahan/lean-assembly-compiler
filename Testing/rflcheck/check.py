#!/usr/bin/env python3
"""check.py FILE [OUTDIR]: one program, one page (OUTDIR/page.txt): its text, how each def was checked, the last theorem on RISC-V (Last.lean), its axioms, one test run.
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
    a = ["lean", "--tstack=400000", "-DmaxRecDepth=100000", "-DmaxHeartbeats=2000000", *(["-o", olean] if olean else []), file]
    p = subprocess.run(a, cwd=os.path.dirname(file), env=dict(os.environ, LEAN_PATH=path), capture_output=True, text=True, timeout=3600)
    return p.returncode, p.stdout + p.stderr

def prove_rfl(files, out):
    """(label, def lines, proof module, its folder, the text's constant, Lean's m) or None"""
    p = subprocess.run([H + "/rflcheck.py", out] + files, capture_output=True, text=True)
    open(out + "/rflcheck.log", "w").write(p.stdout + p.stderr)
    res = re.search(r"^RESULT (\S+)", p.stdout, re.M)
    if not res or res[1] not in ("rfl", "unfold", "split"):
        return None
    defs = [l.split() for l in p.stdout.split("\n") if l.startswith("  ")]
    lines = [f"  {d[0]:20} {'rfl' if d[2] == 'rfl' else 'rfl after rewriting'}" for d in defs]
    label = "PROVED BY RFL" if res[1] == "rfl" else "PROVED AFTER REWRITING"
    return label, lines, "Check", out, "User.src", "User.m"

def prove_export(text_file, out):
    """the fallback: ../trialexport's proof, with its text step in the kernel"""
    os.makedirs(out, exist_ok=True)
    env = dict(os.environ, NANOTEXT=text_file, PGLIB=lean_path(), SECS="1800")
    p = subprocess.run([R + "/Testing/trialexport/prove.sh", "check", out + "/../user.lean", out], capture_output=True, text=True, env=env)
    open(out + "/export.log", "w").write(p.stdout + p.stderr)
    if p.returncode != 0 or "nano_prove ok: NanoUser.nano.correct;" not in p.stdout:
        return None
    lines = ["  (the whole program)  Testing/trialexport's proof (rewriting)"]
    return "PROVED AFTER REWRITING", lines, "P_user", out, "NanoUser.nano.src", "NanoUser.m"

# riscv: the compiler as bytes -> bytes, its two theorems, the machine. arm and x86: as in Testing/trialexport/join, not written yet.
def processor(proof, out):
    """(the statement, its axioms) or None"""
    _, _, module, folder, src, m = proof
    if not os.path.exists(J + "/.lake/build/lib/lean/RiscvJoin.olean"):
        return None
    path = lean_path(folder)
    for file, olean in ((f"{folder}/{module}.lean", f"{folder}/{module}.olean"), (H + "/Last.lean", f"{folder}/Last.olean")):
        rc, log = lean(file, path, olean)
        assert rc == 0, log[-3000:]
    statement = f"theorem answer : Rfl.AnswerOrError riscv (fun _ _ _ _ => True) mC {src} {m} :="
    text = (f"import {module}\nimport Last\nimport Nano.Main.RvTop\nopen ExprSpec NanoMain Proven.Top Proven.Top.Alloc\nnamespace Page\n\n{statement}\n"
            f"  Rfl.answerOrError C_outcomeO never_full_rv {module_reads(module)} {module_computes(module)} (by decide)\n"
            "#print axioms answer\n#print axioms NanoMain.C_outcomeO\nend Page\n")
    open(folder + "/Final.lean", "w").write(text)
    rc, log = lean(folder + "/Final.lean", path)
    assert rc == 0, log[-3000:]
    ax = [set(x.replace("\n", "").replace(" ", "").split(",")) for x in re.findall(r"depends on axioms: \[(.*?)\]", log, re.S)]
    assert len(ax) == 2, log
    allowed = ax[1] | {"propext", "Classical.choice", "Quot.sound"}
    assert "sorryAx" not in ax[0] and ax[0] <= allowed, ax[0] - allowed
    rc, log = lean(folder + "/Final.lean", path, folder + "/Final.olean")
    assert rc == 0, log[-3000:]
    body = "\n".join(l for l in open(R + "/Testing/scripts/trust_closure.lean").read().split("\n") if l != "import Lean")
    open(folder + "/Trust.lean", "w").write("import Lean\nimport Final\n" + body)
    os.environ.update(TC_ROOTS="Page.answer", TC_STOP=f"NanoMain.mC {src} {m}", TC_OUT=folder + "/trust.tsv")
    rc, log = lean(folder + "/Trust.lean", path)
    assert rc == 0, log[-3000:]
    definition = re.search(r"^/-- \*\*answer or a named error.*?(?=\n\ntheorem)", open(H + "/Last.lean").read(), re.M | re.S)[0]
    return definition + "\n\n" + statement.removesuffix(" :="), sorted(ax[0]), trust(folder + "/trust.tsv")

def trust(tsv):
    """the closure of the statement (not past mC), per module: what a reader reads"""
    lines, names = {}, {}
    for row in open(tsv).read().split("\n"):
        if row:
            n, _, mod, a, b, _, _ = row.split("\t")
            if mod.split(".")[0] not in ("Init", "Std", "Lean"):
                names[mod] = names.get(mod, 0) + 1
                lines.setdefault(mod, set()).update(range(int(a), int(b) + 1) if a != "0" else ())
    model = [m for m in names if m.split(".")[0] in ("LeanRV64D", "Sail")]
    row = lambda what, ms: f"  {what:44} {sum(names[m] for m in ms):5} constants {sum(len(lines[m]) for m in ms):6} lines"
    return [row(m, [m]) for m in sorted(names) if m not in model] + [
        row(f"the processor model (LeanRV64D, Sail; {len(model)} files)", model), row("total, the compiler mC not opened", list(names))]

def axioms(names):
    lean = [a for a in names if a in ("propext", "Classical.choice", "Quot.sound")]
    return f"axioms: {', '.join(lean)}; and {len(names) - len(lean)} functions that the Sail model declares without a definition (floating point, " \
        "reservations, terminal output, random bits), all among the axioms of nano's own theorem (rfl/Final.lean lists them)"

def module_reads(module):
    return "User.reads" if module == "Check" else "NanoUser.nano.reads"

def module_computes(module):
    return "User.computes" if module == "Check" else "(fun input _ => NanoUser.nano.computes input)"

def memory(out):
    """measured: the least work memory (a power of two, MB) at which nanorun's code gives an answer"""
    row = []
    for what, inp in (("16 bytes", b"hello world\nb a\n"), ("64 KiB", b"hello world\nb a\n" * 4096)):
        open(out + "/in", "wb").write(inp)
        need = "more than 1024 MB, or it does not end in 300 s"
        for mb in (2 ** k for k in range(11)):
            try:
                p = subprocess.run([out + "/nanorun", out + "/code.bin", out + "/in", out + "/answer", str(mb)], capture_output=True, text=True, timeout=300)
            except subprocess.TimeoutExpired:
                break
            status = int(re.search(r"status (-?\d+)", p.stderr)[1])
            assert status in (0, -12), p.stderr
            if status == 0:
                need = f"{mb} MB"
                break
        row.append(f"an input of {what}: {need}")
    return "memory (least power of two): " + "; ".join(row)

def test_run(m, out):
    """a concrete run, as a TEST: nano's code on the C interpreter against Lean's `m`"""
    inp = list(b"hello world\nb a\n")
    open(out + "/in", "wb").write(bytes(inp))
    open(out + "/Run.lean", "w").write(open(out + "/user.lean").read() + f'#eval IO.println s!"OUT {{{m} {inp}}}"\n')
    rc, log = lean(out + "/Run.lean", lean_path())
    assert rc == 0, log[-3000:]
    want = bytes(eval(re.search(r"^OUT (\[.*\])$", log, re.M)[1]))
    p = subprocess.run([out + "/nanorun", out + "/code.bin", out + "/in", out + "/answer", "16"], capture_output=True, text=True, timeout=300)
    status = int(re.search(r"status (-?\d+)", p.stderr)[1])
    assert status == 0 and open(out + "/answer", "rb").read() == want, (status, want, p.stderr)
    return f"TEST (one run, not a theorem): input {bytes(inp)!r}, 16 MB: status {status}, answer {want[:60]!r}" + (" ..." if len(want) > 60 else "")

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
    assert code_of(out + "/text.nano", out) == code, "two runs of nano give different code"
    proof = prove_rfl(files, out + "/rfl") or prove_export(out + "/text.nano", out + "/export")
    top = processor(proof, out) if proof and code else None
    ok = bool(proof and code and top)
    version = sha(open(B2, "rb").read())
    label = proof[0] if ok else "ONLY TESTED" if code else "NOT CHECKED"
    headline = "If the processor is as Sail says and this file is what nano made of this text, every run ends with Lean's answer or a named error." \
        if ok else "NOT PROVED: nothing below says what this file does on every input."
    page = [headline, "", f"PROGRAM  {name}", f"LABEL    {label}" + ("" if ok else "  (NOT CHECKED: no theorem)"),
            f"text     sha256 {sha(text)}  ({len(text)} bytes: {', '.join(os.path.relpath(f, R) for f in files)})",
            f"code     riscv sha256 {sha(code)}  ({len(code)} bytes; nano: B2.bin {version[:12]})" if code else "code     NOT CHECKED: nano refuses the text",
            "", "THE TEXT", text.decode().rstrip(), "", "PROVED, in Lean's kernel", "", "1. nano reads each def of the text as Lean does:"]
    page += proof[1] if proof else ["  NOT CHECKED: neither rfl, nor rfl after rewriting, nor Testing/trialexport proves the text (see the logs)"]
    page += ["", "2. Every run of the code ends with the answer or a named error:"]
    if top:
        page += [top[0].rstrip(), "", axioms(top[1]), "",
                 "To trust what it says, read the definitions of the statement (closure of the finished theorem, mC not opened):", *top[2]]
    else:
        page += ["  NOT CHECKED: no theorem on the processor" + ("" if proof and code else " (see above)")]
        if proof and code:
            page += ["  (no build in Testing/trialexport/join/riscv)"]
    page += ["", "BELIEVED, not proved here",
             "* the processor model (Sail's RISC-V model, as Spec/Riscv uses it) is the processor;",
             "* the file's bytes are `mC` of the text. Checked only by running nano (B2.bin on the C interpreter nanorun) twice and",
             "  comparing, which catches a run that is not deterministic, not a wrong compiler.",
             "  On x86-64 this link is proved in the kernel for four programs (branch keep_round1_sixtexts, texts/made/TREE.md; not rerun here)."]
    if code and proof:
        page += ["", "WHICH RUNS GET THE ANSWER is not said by the theorem (a program that always ran out of memory would meet it). Measured, not proved:",
                 test_run(proof[5].removeprefix("User.").removeprefix("NanoUser."), out), memory(out)]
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
