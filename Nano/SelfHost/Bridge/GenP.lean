/- Nano/SelfHost/Bridge/GenP: **what the proof about the generated code asks of a program**: it is well-kinded, `free`s included, and its self-calls are the
allowed ones.  Every program of the parser is one (`genp`), and it means the same with and without `free` in the language (`parsed_sem`). -/
import Nano.SelfHost.Bridge.TyFree
import Nano.Parser.MainTyP
import Nano.Parser.SelfOKP
namespace NanoMain
open ParSpec

structure GenP (p : List DefA) : Prop where
  ty : ∃ sigs G, TyGProg p sigs G
  self : ∀ (i : Nat) (d : DefA), p[i]? = some d → SelfOK i d = true

theorem GenP.not_stuck {p : List DefA} (h : GenP p) (κ : Nat) (inp : List UInt8) : SemF κ p inp ≠ .error .stuck := by
  obtain ⟨sigs, G, ht⟩ := h.ty; rw [SemF_un ht]; exact sem_ok κ _ sigs ht.un inp

theorem genp {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) : GenP p := by
  obtain ⟨sigs, ht⟩ := refParse_ty h; exact ⟨⟨sigs, _, ht.g.1⟩, refParse_selfOK h⟩
theorem parsed_sem {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) (κ : Nat) (inp : List UInt8) : SemF κ p inp = Sem κ p inp := by
  obtain ⟨sigs, ht⟩ := refParse_ty h; exact SemF_ty ht κ inp

/-- the example: main makes a list, frees it and gives back another one -/
theorem exF_genp : GenP [⟨0, 0, 2, 0, 1, exF⟩] :=
  ⟨⟨[([], [.b])], fun _ => True, rfl, fun i d sg hd hs => by
      cases i with
      | zero => cases hd; cases hs; exact ⟨rfl, by decide, rfl, .plain exF_ty⟩
      | succ i => simp at hd, rfl, trivial⟩, fun i d hd => by
      cases i with
      | zero => cases hd; rfl
      | succ i => simp at hd⟩
end NanoMain
