/- Bridge.Close.Mono (CLOSE-B): the engine's hypotheses survive a `Model.extend` step, so the step can be
iterated over a generated stream.

* `natLit_ext`: `natLitSupported` survives a fresh push.
* `den_back`: a term that does not mention the new name (`noC`) denotes in the extension only what it denoted
  before.
* `headSem_ext` / `tabOk_ext`: heads survive; `eqsOk_ext`: type equations whose left sides avoid the new name
  survive. -/
import Bridge.Close.AuxEq

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem found_ne {c : ConstantInfo} (hfresh : env.find? c.name = none) {n : Name}
    (h : env.find? n ≠ none) : n ≠ c.name := by
  rintro rfl; exact h hfresh

theorem natLit_ext {c : ConstantInfo} (hfresh : env.find? c.name = none) (hnat : natLitSupported env = true) :
    natLitSupported (ext env c) = true := by
  unfold natLitSupported at hnat ⊢
  simp only [Bool.and_eq_true] at hnat
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnat
  have n1 : env.find? natName ≠ none := fun h => by rw [h] at h1; cases h1
  have n2 : env.find? natZeroName ≠ none := fun h => by rw [h] at h2; cases h2
  have n3 : env.find? natSuccName ≠ none := fun h => by rw [h] at h3; cases h3
  rw [find_ext_ne (found_ne hfresh n1), find_ext_ne (found_ne hfresh n2), find_ext_ne (found_ne hfresh n3)]
  simp [h1, h2, h3]

/-- `e` mentions no constant named `n` (and no string literal) -/
def noC (n : Name) : Expr → Bool
  | .const m _ => m != n
  | .app f a => noC n f && noC n a
  | .lam t b _ => noC n t && noC n b
  | .forallE t b _ => noC n t && noC n b
  | .proj _ _ e => noC n e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

/-- **backward transport**: in the extension, a term avoiding the new name denotes what it denoted before -/
theorem den_back {cval : Name → (LevelParam → Nat) → V} {c : ConstantInfo}
    (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl) (hnat : natLitSupported env = true)
    (X : (LevelParam → Nat) → V) {φ : LevelParam → Nat} {ρ : BVarIdx → V} {e : Expr} {v : V}
    (h : Denotes (upd cval c.name X) (ext env c) φ ρ e v) (hn : noC c.name e = true) :
    Denotes cval env φ ρ e v := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci hf hlen =>
    have hne : n ≠ c.name := by simpa [noC] using hn
    have hb : (n == c.name) = false := by simpa [beq_iff_eq] using hne
    simp only [upd, hb, Bool.false_eq_true, ite_false]
    exact .const (by rw [← find_ext_ne hne]; exact hf) hlen
  | app _ _ ihf iha =>
    simp only [noC, Bool.and_eq_true] at hn; exact .app (ihf hn.1) (iha hn.2)
  | lam _ _ hP ihA ihF =>
    simp only [noC, Bool.and_eq_true] at hn; exact .lam (ihA hn.1) (fun x hx => ihF x hx hn.2) hP
  | pi _ _ hP ihA ihB =>
    simp only [noC, Bool.and_eq_true] at hn; exact .pi (ihA hn.1) (fun x hx => ihB x hx hn.2) hP
  | proj_table ht _ ih => exact .proj_table (by rw [← findProj_ext hfresh hnp]; exact ht) (ih hn)
  | proj_fst ht _ ih => exact .proj_fst (by rw [← findProj_ext hfresh hnp]; exact ht) (ih hn)
  | proj_snd ht _ ih => exact .proj_snd (by rw [← findProj_ext hfresh hnp]; exact ht) (ih hn)
  | @natLit ρ k X' _ ih =>
    refine .natLit (ih ?_)
    unfold natLitSupported at hnat
    simp only [Bool.and_eq_true] at hnat
    obtain ⟨⟨-, h2⟩, h3⟩ := hnat
    cases k with
    | zero =>
      have n2 : env.find? natZeroName ≠ none := fun h => by rw [h] at h2; cases h2
      simpa [natLitToConstructor, noC] using found_ne hfresh n2
    | succ k =>
      have n3 : env.find? natSuccName ≠ none := fun h => by rw [h] at h3; cases h3
      simpa [natLitToConstructor, noC] using found_ne hfresh n3
  | strLit => simp [noC] at hn

theorem const_found {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {n : Name} {us : List Level} {v : V} (h : Denotes cval env φ ρ (.const n us) v) : env.find? n ≠ none := by
  cases h with | const hf _ => simp [hf]

section
variable (M : Model V env) (c : ConstantInfo) (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl)
  (hF : c.name ≠ falseName) (hE : c.name ≠ eqName) (X : (LevelParam → Nat) → V)
  (hX : ∀ φ ρ, ∃ T, Denotes (upd M.cval c.name X) (ext env c) φ ρ c.toConstantVal.type T ∧ X φ ∈ˢ T)

/-- heads survive -/
theorem headSem_ext {n : Name} {h : Head} (hs : HeadSem M n h) :
    HeadSem (Model.extend M c hfresh hnp hF hE X hX) n h := by
  have d0 := hs.den (fun _ => 0) (fun _ => empty) (List.replicate h.ps.length .zero) (by simp)
  have hne : n ≠ c.name := found_ne hfresh (const_found d0)
  have hb : (n == c.name) = false := by simpa [beq_iff_eq] using hne
  have hv : ∀ ψ, (Model.extend M c hfresh hnp hF hE X hX).cval n ψ = M.cval n ψ := fun ψ => by
    simp [Model.extend_cval, upd, hb]
  refine ⟨fun φ ρ us hus => ?_, fun ψ ρ => ?_, hs.scT, hs.scB⟩
  · rw [hv]; exact den_ext hfresh hnp X (hs.den φ ρ us hus)
  · obtain ⟨ms, P, hl, hP, hm⟩ := hs.mem ψ ρ
    exact ⟨ms, P, hl, den_ext hfresh hnp X hP, by rw [hv]; exact hm⟩

theorem tabOk_ext {tab : Tab} (ht : TabOk M tab) : TabOk (Model.extend M c hfresh hnp hF hE X hX) tab :=
  fun n h hn => headSem_ext M c hfresh hnp hF hE X hX (ht n h hn)

/-- type equations survive when their left sides avoid the new name -/
theorem eqsOk_ext (hnat : natLitSupported env = true) {eqs : List (Expr × Expr)} (he : EqsOk M eqs)
    (hn : ∀ p ∈ eqs, noC c.name p.1 = true) : EqsOk (Model.extend M c hfresh hnp hF hE X hX) eqs := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := he p hp
  exact ⟨h1, h2, fun φ ρ Y hY => den_ext hfresh hnp X (h3 φ ρ Y (den_back hfresh hnp hnat X hY (hn p hp)))⟩

end

end Bridge.Close
