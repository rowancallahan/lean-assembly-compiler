import Nano.Main.Prelude

/-! DEPFREE: the generic bottom-up tabulation loop, as a proof device.

Each `nk` tabulation (a fuel loop over the arena, 3 words per node, pushing one result word per node) is shown
equal to an instance of `tab`; `tab_good` then gives its partial refinement from a one-node step lemma. -/

namespace Depfree

/-- the loop: node `o.length` sits at word `p`; `F o p` is its result -/
def tab (s : Buf) (F : Buf → UInt64 → UInt64) : Nat → Buf → UInt64 → Buf
  | 0, o, _ => o
  | n + 1, o, p => if p < bsize s then tab s F n (bpush o (F o p)) (p + 3) else o

/-- every present entry satisfies `P` -/
def Good (P : Nat → UInt64 → Prop) (o : Buf) : Prop := ∀ k, k < o.length → P k (o.getD k 0)

theorem getD_push_lt {r : Buf} {v : UInt64} {k : Nat} (h : k < r.length) : (r ++ [v]).getD k 0 = r.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_push_eq {r : Buf} {v : UInt64} : (r ++ [v]).getD r.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem lt_bsize {s : Buf} (hs : s.length + 3 < 2 ^ 64) {p : UInt64} (h : p < bsize s) : p.toNat < s.length := by
  simpa [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt (by omega : s.length < 2 ^ 64)] using h

theorem toNat_add3 {p : UInt64} {m : Nat} (hp : p.toNat = 3 * m) (h : 3 * m + 3 < 2 ^ 64) :
    (p + 3).toNat = 3 * (m + 1) := by
  simp [UInt64.toNat_add, hp, Nat.mod_eq_of_lt h]; omega

theorem good_nil {P : Nat → UInt64 → Prop} : Good P bnew := by intro k h; simp [bnew] at h

/-- partial refinement of the loop, from the one-node step -/
theorem tab_good {s : Buf} {F : Buf → UInt64 → UInt64} {P : Nat → UInt64 → Prop} (hs : s.length + 3 < 2 ^ 64)
    (step : ∀ o p, Good P o → p.toNat = 3 * o.length → p.toNat < s.length → P o.length (F o p)) :
    ∀ n o p, Good P o → p.toNat = 3 * o.length → Good P (tab s F n o p) := by
  intro n
  induction n with
  | zero => intro o p g _; exact g
  | succ n ih =>
    intro o p g hp
    simp only [tab]
    split
    · rename_i hlt
      have hlt' := lt_bsize hs hlt
      apply ih
      · intro k hk
        simp only [bpush, List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · rw [bpush, getD_push_lt hk]; exact g k hk
        · subst hk; rw [bpush, getD_push_eq]; exact step o p g hp hlt'
      · simpa [bpush] using toNat_add3 hp (by omega)
    · exact g

theorem tab_len {s : Buf} {F : Buf → UInt64 → UInt64} (hs : s.length + 3 < 2 ^ 64) :
    ∀ n o p, p.toNat = 3 * o.length → (tab s F n o p).length ≤ max o.length s.length := by
  intro n
  induction n with
  | zero => intro o p _; exact Nat.le_max_left _ _
  | succ n ih =>
    intro o p hp
    simp only [tab]
    split
    · rename_i hlt
      have hlt' := lt_bsize hs hlt
      refine Nat.le_trans (ih _ _ (by simpa [bpush] using toNat_add3 hp (by omega))) ?_
      simp [bpush]; omega
    · omega

/-- the headline form: entry `k` of a full run from empty satisfies `P` -/
theorem tab_sound {s : Buf} {F : Buf → UInt64 → UInt64} {P : Nat → UInt64 → Prop} (hs : s.length + 3 < 2 ^ 64)
    (step : ∀ o p, Good P o → p.toNat = 3 * o.length → p.toNat < s.length → P o.length (F o p))
    (n k : Nat) (hk : k < (tab s F n bnew 0).length) : P k (bget (tab s F n bnew 0) (UInt64.ofNat k)) := by
  have g := tab_good hs step n bnew 0 good_nil (by simp [bnew])
  have : k < 2 ^ 64 := by
    have := tab_len (F := F) hs n bnew 0 (by simp [bnew]); simp only [bnew] at this hk; simp at this; omega
  simpa [bget, Nat.mod_eq_of_lt this] using g k hk

end Depfree

namespace Depfree

/-- the loop with a general state (several output buffers and counters) -/
def tabS {σ : Type} (s : Buf) (F : σ → UInt64 → σ) : Nat → σ → UInt64 → σ
  | 0, st, _ => st
  | n + 1, st, p => if p < bsize s then tabS s F n (F st p) (p + 3) else st

/-- an invariant indexed by the number of nodes done is preserved by the loop -/
theorem tabS_inv {σ : Type} {s : Buf} {F : σ → UInt64 → σ} {I : Nat → σ → Prop} (hs : s.length + 3 < 2 ^ 64)
    (step : ∀ k st p, I k st → p.toNat = 3 * k → p.toNat < s.length → I (k + 1) (F st p)) :
    ∀ n st p k, I k st → p.toNat = 3 * k → ∃ k', I k' (tabS s F n st p) := by
  intro n
  induction n with
  | zero => intro st p k h _; exact ⟨k, h⟩
  | succ n ih =>
    intro st p k h hp
    simp only [tabS]
    split
    · rename_i hlt
      have hlt' := lt_bsize hs hlt
      exact ih _ _ (k + 1) (step k st p h hp hlt') (toNat_add3 hp (by omega))
    · exact ⟨k, h⟩

end Depfree
