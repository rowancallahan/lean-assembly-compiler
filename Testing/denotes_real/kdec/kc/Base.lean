/- Bridge.KC.Base: the per-unit predicates for the chunked kernel check of `progOnlyB` on C's table `oC`. -/
import Bridge.KC.Heads
import Bridge.Gen.KProg
import Bridge.Gen.KChunk
import Nano.Expr.CExpr

namespace Bridge.KC
open ConLeche ExprSpec Bridge.Gen Bridge.GenNorm Bridge.Real Bridge.Real.Engine Bridge.Real.VType

def G : String × X × X → List Thm := defEqs (sigOf oC) 100000
/-- `kbOkB`'s per-equation test -/
def kbP (tab : Tab) (t : Thm) : Bool := match t.n with
  | .str n "eq" => !GenIte.isKb n || tab n == some ⟨[], t.Ts, t.S⟩
  | _ => true
/-- an equation's two checks against the literal head table `L` -/
def P (t : Thm) : Bool := t.ok (fragTab L) fragEqs 100000 && kbP (fragTab L) t
/-- the equations of the defs `[a, b)` -/
def R (a b : Nat) : List Thm := ((oC.drop a).take (b - a)).flatMap G

/-- `progHeadsF`'s def heads -/
def defHs (o : List (String × X × X)) : List (Name × Head) :=
  o.filterMap (fun e => (sigTy e.2.1).map fun (ps, res) => (trName e.1, ⟨[], ps.map trS, trS res⟩))
theorem progHeadsF_split (kf : Nat) (o : List (String × X × X)) :
    progHeadsF kf o = defHs o ++ (allEqs kf o).filterMap auxHead := rfl

open Bridge.Gen.KChunk in
theorem range_ok (a b : Nat) {cs : List Nat} (h : RangesAll (R a b) P 0 cs) :
    ((oC.drop a).take (b - a)).all (fun e => (G e).all P) = true := by
  have := ranges_all h; rw [List.drop_zero, R, List.all_flatMap] at this; exact this

open Bridge.Gen.KChunk in
theorem range_heads (a b : Nat) {cs : List Nat} {Hs : List (List (Name × Head))} (h : RangesFM (R a b) auxHead 0 cs Hs) :
    ((oC.drop a).take (b - a)).flatMap (fun e => (G e).filterMap auxHead) = Hs.flatten := by
  have := ranges_fm h; rw [List.drop_zero, R, List.filterMap_flatMap] at this; exact this

end Bridge.KC
