/- Nano/Expr/EntryC: the slice is not empty: C's own emitted Expr table is in it, with C's source text. -/
import Nano.Expr.Entry
import Nano.Expr.CNat
import Nano.Expr.SelfSrc
namespace ExprSpec
open NanoMain ParSpec

theorem lookup_mem : ∀ (P : Prog) (n : String) (b : X), P.lookup n = some b → n ∈ P.map (·.1)
  | [], _, _, h => by simp [List.lookup] at h
  | (k, x) :: P, n, b, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk; simp at hk; simp [hk]
    · exact List.mem_cons_of_mem _ (lookup_mem P n b h)

theorem namesOK_C : NamesOK (progOf oC) := by
  intro n b hl
  have hm : n ∈ oC.map (·.1) := by
    have := lookup_mem _ n b hl
    simpa [progOf] using this
  have h : ∀ n ∈ oC.map (·.1), n ∉ fragNames := by decide +kernel
  exact h n hm

theorem slice_C : InSlice oC SrcGen.X0 := by
  obtain ⟨dm, hm, h1, h2, h3⟩ := mainC
  exact ⟨Cert.PC.all, ExprC.ds, ExprC.st, dm, pOf_C, emitC_spec, oC_nodup, namesOK_C, hm, h1, h2, h3⟩

end ExprSpec
