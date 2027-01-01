/- Nano/Expr/EvSem: **the value of the emitted Expr IS the program's meaning** (entry point step 2, EXPR.md §9).
For a text that denotes the AST `p` and an `emitAll` output `o` of `p`: if `Ev` gives `m` on `inp` the value
`.l v`, then `Sem` gives `v`, or stops at the capacity or at a Nat of 2^64 or more. Parts: `eval_emit` (Sem's result is an `Ev` value),
`Ev_det` (`Ev` has one value), and progress for parsed programs (`refParse_ty` + `sem_ok`: never stuck). -/
import Nano.Expr.EvDet
import Nano.Expr.MachExpr
import Nano.Parser.MainTyP
namespace ExprSpec
open NanoMain ParSpec

/-- what `pOf` returns parses -/
theorem pOf_parses {x : List UInt8} {p : List DefA} (h : pOf x = some p) : ∃ ts, ParsesProgram ts p := by
  unfold pOf at h
  split at h
  · rename_i hx; cases h; obtain ⟨ts, -, hp, -⟩ := Classical.choose_spec hx; exact ⟨ts, hp⟩
  · cases h

/-- a parsed program's meaning never gets stuck -/
theorem sem_not_stuck {x : List UInt8} {p : List DefA} (h : pOf x = some p) (κ : Nat) (inp : List UInt8) :
    Sem κ p inp ≠ .error .stuck := by
  obtain ⟨ts, hp⟩ := pOf_parses h
  obtain ⟨sigs, ht⟩ := refParse_ty hp
  exact sem_ok κ p sigs ht inp

/-- **`Ev` of the emitted Expr = `Sem`** (up to the two stops: a full list, a Nat of 2^64 or more) -/
theorem ev_sem {x : List UInt8} {p : List DefA} {ds : List DefI} {st : Sd} {o : List (String × X × X)} {dm : DefI}
    {κ : Nat} {inp v : List UInt8} (hp : pOf x = some p)
    (he : emitAll ds 0 p st = some o) (hnd : (o.map (·.1)).Nodup)
    (hnames : NamesOK (progOf o)) (hm : ds[p.length - 1]? = some dm) (hmn : dm.name = [109])
    (hmp : dm.params = [.inp]) (hmr : dm.res = .ls) (hin : inp.length < 2 ^ 64) (hκ : κ < 2 ^ 64)
    (hev : Ev (progOf o) [.l inp] mainX (.l v)) : Sem κ p inp = .ok v ∨ Sem κ p inp = .error .cap ∨ Sem κ p inp = .error .big := by
  rcases hs : Sem κ p inp with e | out
  · cases e
    · exact .inr (.inl rfl)
    · exact absurd hs (sem_not_stuck hp κ inp)
    · exact .inr (.inr rfl)
  · have h := Ev_det hnames hev (eval_emit he hnd hin hm hmn hmp hmr hs hκ) rfl
    cases h; exact Or.inl rfl

end ExprSpec
