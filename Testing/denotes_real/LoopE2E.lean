/- CLOSE-B-LOOPS: the Bool checks of the two loop groups (`Close.ldB`, `Close.leB`) on emitted fuel-loop programs, at
the tables of the groups' positions in CLOSE-B's fold, by #eval (NOT a proof). `loopl` and `loopi` have aux defs in
the succ body that call the loop (a `let`, an `ite`). Also `LoopDemo.loopDemoB` (the generator identities).
Run from bridge/: `lake env lean ../Testing/denotes_real/LoopE2E.lean`. -/
import Bridge.Close.LoopKinds
import Bridge.Close.LoopDemo
open ConLeche Bridge.Close Bridge.GenNorm Bridge.Real Bridge.Real.Engine Bridge.Real.VType ExprSpec ParSpec

def srcsL : List (String × String × String) :=
  [("loop", "lr", "def lr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => lr n x (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (lr 3 x (rd x 0))\n"),
   ("loopl", "lq", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
   ("loopi", "lw", "def lw : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => if a < 5 then lw n (a + 1) else a\ndef m (x : List UInt8) : List UInt8 := put [] (lw 9 (rd x 0))\n")]

def K : Nat := 100000
def kf : Nat := 1000

def auxKinds (o : List (String × X × X)) (Γ : List Sh) (e : X) : List RK :=
  dedupRK ((auxEqs (sigOf o) kf Γ e).filterMap itRK ++ (auxEqs (sigOf o) kf Γ e).reverse.filterMap thmRK)

def ckLoop (o : List (String × X × X)) (nS : String) : String :=
  match o.lookup nS with
  | some (ty, val) =>
    match sigTy ty with
    | some (.nt :: rest, res) =>
      match strip (rest.length + 1) val with
      | some (.app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) z) (.lam _ s)) =>
        let full := closeTab (Bridge.Gen.progHeadsF kf o)
        let Lz := auxKinds o (Sh.nt :: rest).reverse z
        let Ls := auxKinds o (Sh.nt :: (Sh.nt :: rest).reverse) s
        let gd := ldG nS rest res z s (.regular 1)
        let ge := leG nS rest res z s
        let after := (o.dropWhile (·.1 != nS)).drop 1
        let later := recNames ((after.flatMap (defRecs (sigOf o) kf)).map RK.toG)
        let L0 := Lz.map RK.toG ++ [gd] ++ Ls.map RK.toG ++ [ge]
        -- the fold's tables: at the def group, for the succ body's aux records, at the equations group
        let tabD := tabOff full fun m => (recNames ([gd] ++ Ls.map RK.toG ++ [ge]) ++ later).contains m
        let tabS := tabOff full fun m => (recNames [ge] ++ later).contains m
        let tabE := tabS
        s!"z-aux {Lz.length}, s-aux {Ls.length}; ldB {ldB tabS tabD Bridge.Gen.fragEqs K (sigOf o) kf L0 nS rest res z s Ls}; leB {leB tabE Bridge.Gen.fragEqs K (sigOf o) kf L0 nS rest res z s}; z-aux allSuf {allSuf (tabOff full fun m => (recNames ([gd] ++ Ls.map RK.toG ++ [ge]) ++ later).contains m) Bridge.Gen.fragEqs K (sigOf o) kf L0 Lz}"
      | _ => "not a loop"
    | _ => "not a loop"
  | none => "no def"

def mainL : IO Unit := do
  for (tag, nS, src) in srcsL do
    match ExprSpec.emitXs src.toUTF8.toList with
    | .error _ => IO.println s!"[{tag}] emit failed"
    | .ok o => IO.println s!"[{tag}] {nS}: loopDemoB {loopDemoB 1000 o nS}; {ckLoop o nS}"
#eval mainL
