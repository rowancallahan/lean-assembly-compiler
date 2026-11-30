/- CLOSE-B-LOOPS: the Bool hypotheses of `Close.loop_def_step` / `loop_eqs_step` (`loopCkB`) and of
`Close.succTyped_fold` (`succCkB`, at the table of the loop's position) on emitted fuel-loop programs, by #eval (NOT a proof).
`loopl` and `loopi` have aux defs in the succ body that call the loop (a `let`, an `ite`).
Run from bridge/: `lake env lean ../Testing/denotes_real/LoopE2E.lean`. -/
import Bridge.Close.LoopDemo
open Bridge.Close Bridge.GenNorm

def srcsL : List (String × String × String) :=
  [("loop", "lr", "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"),
   ("loopl", "lq", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
   ("loopi", "lw", "def lw : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => if a < 5 then lw n (a + 1) else a\ndef m (x : List UInt8) : List UInt8 := put [] (lw 9 (rd x 0))\n")]

def mainL : IO Unit := do
  for (tag, nS, src) in srcsL do
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => IO.println s!"[{tag}] emit failed"
    | .ok o =>
      IO.println s!"[{tag}] {nS}: succ-body aux records {succAuxCount 1000 o nS}; loopCkB {loopCkB 1000 o nS}; succCkB {succCkB 100000 1000 o nS}"
#eval mainL
