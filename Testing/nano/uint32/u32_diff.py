#!/usr/bin/env python3
"""u32_diff.py [WORKDIR]: UInt32 under the reference grammar (ParSpec) and Sem  vs  Lean's own UInt32.
One list of defs is written twice: as a nano program (run through lexAll, DsSpec.ds, refParse, NumSpec, Sem) and as
plain Lean defs (toU32 := UInt64.toUInt32, toU64 := UInt32.toUInt64).  Every def is run on every pair of the edge
values below; any difference is a Lean error (nonzero exit).  Needs Main/ built (`lake build Joint`)."""
import os, random, subprocess, sys, tempfile
R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
OPS = [  # name, body over (p q : UInt32)
    ("add", "p + q"), ("sub", "p - q"), ("mul", "p * q"), ("div", "p / q"), ("rem", "p % q"),
    ("band", "p &&& q"), ("bor", "p ||| q"), ("bxor", "p ^^^ q"),
    ("shl0", "p <<< 0"), ("shl1", "p <<< 1"), ("shl31", "p <<< 31"), ("shl32", "p <<< 32"), ("shl33", "p <<< 33"),
    ("shl63", "p <<< 63"), ("shl64", "p <<< 64"), ("shl65", "p <<< 65"),
    ("shr0", "p >>> 0"), ("shr1", "p >>> 1"), ("shr31", "p >>> 31"), ("shr32", "p >>> 32"), ("shr33", "p >>> 33"),
    ("shr63", "p >>> 63"), ("shr64", "p >>> 64"), ("shr65", "p >>> 65"),
    # (`toU32 1` is refused by NumSpec today: a literal under the conversion's shift; see Testing/notes/UINT32.md)
    ("lt", "if p < q then p - p + 1 else p - p"), ("eq", "if p == q then p - p + 1 else p - p"),
    ("ltk", "if p < 4294967295 then q else p"), ("eqk", "if 0 == p then q else p"),
    ("addk", "p + 4294967295"), ("subk", "0 - p"), ("mulk", "p * 4294967295"), ("divk", "4294967295 / p"),
    ("mix", "(p * q + 7) / (q - p) % 5"), ("mix2", "((p - 1) * (q + 1)) ^^^ (p / q) + (p % q)"), ("mix3", "(p <<< 3) + (q >>> 2) * p"),
    ("wide", "toU32 (toU64 p * toU64 q + 4294967296)"), ("back", "toU32 (toU64 p + toU64 q)"),
]
assert len(set(n for n, _ in OPS)) == len(OPS)
defs = "\n".join(f"def {n} (p q : UInt32) : UInt32 := {b}" for n, b in OPS)
io = """def in4 (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24)
"""
main = "def m (x : List UInt8) : List UInt8 :=\n  let p := toU32 (in4 x 0);\n  let q := toU32 (in4 x 4);\n"
acc = "[]"
for i, (n, _) in enumerate(OPS):
    main += f"  let r{i} := toU64 ({n} p q);\n"
    acc = f"put (put (put (put ({acc}) r{i}) (r{i} >>> 8)) (r{i} >>> 16)) (r{i} >>> 24)"
nano = defs + "\n" + io + main + "  " + acc + "\n"
open(os.path.join(W, "u32.nano"), "w").write(nano)
random.seed(20261226)
E = [0, 1, 2, 3, 5, 7, 31, 32, 33, 255, 256, 65535, 65536, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 2, 2**32 - 1]
E += [random.randrange(2**32) for _ in range(6)]
lean = f"""import Nano.Main.Sem
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec
open ParSpec NanoMain
namespace L
def toU32 (a : UInt64) : UInt32 := a.toUInt32
def toU64 (a : UInt32) : UInt64 := a.toUInt64
{defs}
def all (p q : UInt32) : List UInt32 := [{", ".join(f"{n} p q" for n, _ in OPS)}]
end L
def names : List String := [{", ".join(f'"{n}"' for n, _ in OPS)}]
def le4 (a : Nat) : List UInt8 := [0, 8, 16, 24].map fun s => UInt8.ofNat (a >>> s)
def de4 : List UInt8 → List Nat
  | a :: b :: c :: d :: r => (a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216) :: de4 r
  | _ => []
def run : IO Unit := do
  let src ← IO.FS.readBinFile "{os.path.join(W, "u32.nano")}"
  let some ws := lexAll (src.size + 1) src.toList | throw (IO.userError "u32: LEX REJECT")
  let some ts := DsSpec.ds ws | throw (IO.userError "u32: DESUGAR REJECT")
  let some prog := refParse ts | throw (IO.userError "u32: PARSE REJECT")
  if !NumSpec.numOkP prog then throw (IO.userError "u32: NUM REJECT")
  let es : List Nat := {E}
  let mut n := 0
  for p in es do
    for q in es do
      match Sem κC prog (le4 p ++ le4 q) with
      | .ok out =>
        let got := de4 out
        let want := (L.all (UInt32.ofNat p) (UInt32.ofNat q)).map UInt32.toNat
        if got.length != names.length then throw (IO.userError s!"u32: {{got.length}} results for p={{p}} q={{q}}")
        for (nm, g, w) in names.zip (got.zip want) do
          if g != w then throw (IO.userError s!"u32: {{nm}} p={{p}} q={{q}}: Sem {{g}}, Lean {{w}}")
          n := n + 1
      | .error _ => throw (IO.userError s!"u32: Sem stopped for p={{p}} q={{q}}")
  IO.println s!"u32_diff: {{names.length}} defs x {{es.length * es.length}} input pairs, {{n}} results, Sem = Lean"
#eval run
"""
open(os.path.join(W, "u32_check.lean"), "w").write(lean)
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
r = subprocess.run(["lake", "env", "lean", os.path.join(W, "u32_check.lean")], cwd=os.path.join(R, "Main"), env=env,
                   capture_output=True, text=True)
print(r.stdout + r.stderr, end="")
assert r.returncode == 0 and "Sem = Lean" in r.stdout and "error" not in r.stdout
