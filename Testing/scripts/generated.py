#!/usr/bin/env python3
"""Committed GENERATED files: what generates them, from what, and a cheap staleness check (owner F7, 2026-12-04).

These files are generated data, not proof to maintain: never edit them by hand, regenerate them. Each group lists its
outputs, the generator command and the inputs. Testing/scripts/generated.sha256 records the sha256 of every input and
output as of the last regeneration.
  Testing/scripts/generated.py --check   exit 1 if an output differs from the record (hand edit or partial regeneration)
                                         or an input differs (outputs are STALE: regenerate, then --write)
  Testing/scripts/generated.py --write   re-record (only right after regenerating, with the gates passing)
  Testing/scripts/generated.py --list    print the groups
The full regeneration check (regenerate, compare byte for byte) is selfhost_gate.sh's `gen` step and main_checks'
`frontend` step; this check is the cheap one (hashes only, no Lean run)."""
import glob, hashlib, os, sys

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
V = "Testing/nano/v2self"
GROUPS = [
    dict(name="cert",
         what="meaning certificate of C's source (Cert.sem_C, a headline theorem of REVIEW.lean)",
         outputs=["Nano/SelfHost/Cert/All.lean", "Nano/SelfHost/Cert/PC.lean", "Nano/SelfHost/Cert/Specs.lean",
                  "Nano/SelfHost/Cert/Defs*.lean", "Nano/SelfHost/Cert/Num*.lean"],
         cmd=f"Testing/scripts/lean_run.sh {V}/cert/dump_pc.lean {V}/self_S_input.txt > /tmp/pcdump && "
             f"python3 {V}/cert/gen_cert.py /tmp/pcdump",
         inputs=[f"{V}/self_S_input.txt", f"{V}/cert/dump_pc.lean", f"{V}/cert/gen_cert.py"]),
    dict(name="srclink",
         what="source link: C's Lean defs = the parse of its own source text (REVIEW.lean's self_correct_C path)",
         outputs=["Nano/SelfHost/SrcLink/Data*.lean", "Nano/SelfHost/SrcLink/Chk*.lean",
                  "Nano/SelfHost/SrcLink/Chain.lean", "Nano/SelfHost/SrcLink/Top.lean"],
         cmd=f"Testing/scripts/lean_run.sh {V}/srclink/gen.lean {V}/self_S_input.txt Nano/SelfHost/SrcLink 800",
         inputs=[f"{V}/self_S_input.txt", f"{V}/srclink/gen.lean"]),
    dict(name="certarm-src",
         what="the ARM translator rv2arm as Lean defs (imported by Nano/Run/ArmRA, DeepMind ARM path)",
         outputs=["Nano/SelfHost/CertArm/Src.lean"],
         cmd=f"grep -v '^--' {V}/arm/rv2arm.lean > /tmp/rv2arm.src && "
             f"Testing/scripts/lean_run.sh {V}/cert/dump_pc.lean /tmp/rv2arm.src > /tmp/pc_arm.txt && "
             f"python3 {V}/cert/gen_cert.py /tmp/pc_arm.txt arm   (writes all of CertArm; keep Src.lean only)",
         inputs=[f"{V}/arm/rv2arm.lean", f"{V}/cert/gen_cert.py"]),
    dict(name="names",
         what="Lean's root names (the names a nano def may not have): NameSpec.rootNames, its hash table in nano source, the table proof",
         outputs=[f"{V}/names/root_names.txt", f"{V}/names/lean.version", "Nano/Lexer/NameData.lean", "Nano/Lexer/NameTab.lean",
                  "Nano/Lexer/NameTabP.lean"],
         cmd=f"{V}/names/gen_names.sh   (`{V}/names/gen_names.sh check`: the pinned toolchain still gives these files)",
         inputs=[f"{V}/names/dump_root.lean", f"{V}/names/gen_names.py", f"{V}/names/gen_names.sh", "lean-toolchain"]),
    dict(name="self-s",
         what="C as one nano source file (the fixpoint's input; self_S_input.txt is its stripped text)",
         outputs=[f"{V}/self_S.lean", f"{V}/self_S_input.txt"],
         cmd=f"python3 {V}/build_self_S.py && {V}/boot/fixpoint.sh WORKDIR   (fixpoint.sh writes self_S_input.txt)",
         inputs=["Nano/Main/Chain.lean", "Nano/Lexer/Lex2.lean", "Nano/Lexer/Lay.lean", "Nano/Lexer/NameTab.lean", "Nano/Lexer/NameC.lean",
                 "Nano/Lexer/Dsg.lean", "Nano/Lexer/Sml.lean", "Nano/Lexer/Dsm.lean", "Nano/Lexer/Byt.lean", "Nano/Lexer/Str.lean", "Nano/Lexer/Typ.lean", "Nano/Parser/Par1.lean",
                 "Nano/Parser/NumC.lean", "Nano/Ownership/Own.lean", "Nano/Ownership/Erase.lean", "Nano/Ownership/Drop.lean", "Nano/Codegen/Gen.lean", f"{V}/build_self_S.py"]),
    dict(name="kwres",
         what="Lean's reserved words (KwRes.resWords, lexer spec) and C's keyword table s83/s85-s88 in Nano/Lexer/Lex2.lean",
         outputs=["Nano/Lexer/KwRes.lean"],
         cmd="python3 Testing/scripts/kwres_gen.py   (prints both blocks; paste; --check compares; main_checks generated step)",
         inputs=["Testing/scripts/kwres_gen.py"]),
    dict(name="expr-cdata",
         what="C's def headers / Nat slots as Lean data (Nano.Expr.CExpr, Testing/denotes_real drivers)",
         outputs=["Nano/Expr/CData.lean"],
         cmd=f"Testing/scripts/lean_run.sh Testing/nano/expr/gen_cdata.lean {V}/self_S_input.txt ExprC > Nano/Expr/CData.lean",
         inputs=[f"{V}/self_S_input.txt", "Testing/nano/expr/gen_cdata.lean"]),
    dict(name="expr-leanc",
         what="Lean's elaborated Expr of every def of C (Nano.Expr.CLean, main_checks frontend step)",
         outputs=["Nano/Expr/LeanC.lean"],
         cmd="Testing/nano/expr/lean_side.sh (XOUT=true) then python3 Testing/nano/expr/gen_leanc.py LEAN_S.x Nano/Expr/LeanC.lean",
         inputs=[f"{V}/self_S.lean", "Testing/nano/expr/lean_side.sh", "Testing/nano/expr/lean_expr.lean",
                 "Testing/nano/expr/gen_leanc.py"]),
    dict(name="rv2arm-bin",
         what="the ARM translator rv2arm as machine code, RISC-V and ARM (main_checks' generated step builds both again and compares)",
         outputs=[f"{V}/arm/rv2arm_rv.bin", f"{V}/arm/rv2arm_arm.bin"],
         cmd=f"{V}/arm/README.md, 'bootstrap'; then `sha256sum` into {V}/arm/SHA256SUMS",
         inputs=[f"{V}/arm/rv2arm.lean", f"{V}/arm/rv2arm.sh", f"{V}/B2.bin"]),
    dict(name="expr-tables",
         what="phrase tables of the nano emitter E and decoder D (Testing/nano/expr checks)",
         outputs=["Nano/Expr/EmitStr.lean", "Nano/Expr/DecStr.lean"],
         cmd="python3 Testing/nano/expr/gen_emitstr.py && python3 Testing/nano/expr/gen_decstr.py",
         inputs=["Testing/nano/expr/gen_emitstr.py", "Testing/nano/expr/gen_decstr.py"]),
]
MANIFEST = os.path.join(R, "Testing/scripts/generated.sha256")


def files(pats):
    out = []
    for p in pats:
        m = sorted(glob.glob(os.path.join(R, p)))
        assert m, f"no file matches {p}"
        out += [os.path.relpath(f, R) for f in m]
    return out


def sha(f):
    return hashlib.sha256(open(os.path.join(R, f), "rb").read()).hexdigest()


def current():
    rows = []
    for g in GROUPS:
        rows += [f"{sha(f)}  {g['name']}:in  {f}" for f in g["inputs"]]
        rows += [f"{sha(f)}  {g['name']}:out  {f}" for f in files(g["outputs"])]
    return rows


mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
assert mode in ("--check", "--write", "--list"), __doc__
if mode == "--list":
    for g in GROUPS:
        print(f"{g['name']}: {g['what']}\n  outputs: {' '.join(g['outputs'])}\n  regenerate: {g['cmd']}\n  inputs: {' '.join(g['inputs'])}")
    sys.exit(0)
if mode == "--write":
    open(MANIFEST, "w").write("\n".join(current()) + "\n")
    print(f"recorded {len(current())} files")
    sys.exit(0)
old = set(open(MANIFEST).read().split("\n")) - {""}
new = set(current())
bad = sorted(old ^ new, key=lambda l: l.split("  ")[2])
if not bad:
    print(f"generated files: {len(new)} inputs/outputs as recorded")
    sys.exit(0)
for l in bad:
    print(("recorded " if l in old else "now      ") + l)
groups = sorted({l.split("  ")[1] for l in bad})
print(f"GENERATED CHECK FAILED for {', '.join(groups)}: ':in' = an input changed (outputs stale: regenerate), "
      "':out' = an output differs from its record (hand edit?). Regenerate (--list), then --write.")
sys.exit(1)
