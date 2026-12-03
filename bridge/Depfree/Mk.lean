import Depfree.Intern

/-! DEPFREE M3a, step 4 (base): the full arena invariant `AJ` that every interning builder keeps, and `mk_ok`, the
one lemma each build site of the ported machines uses.

`AJ` = `ArI` (arena + table agree, so `HC`) + `Ord` (pointer fields point below the node) + `Pad` + `Srt`.
`Ord` is needed because a table HIT returns an OLD node, and `ExAt` asks for children below the node; for a fresh
node it holds because the children exist already. A build site states the tag-local facts `Fit`, `PadT`, `SrtT`
for its triple; `mk_ok` returns `AJ` for the result, the prefix property and the triple at the returned id. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

/-- tags whose word 1 / word 2 is a node pointer (see `ExAt`, `LvAt`, `LsAt`, `NlAt`) -/
def Pp1 (t : Nat) : Prop := t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 7 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨
  t = 16 ∨ t = 18
def Pp2 (t : Nat) : Prop := t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 8 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨
  t = 16 ∨ t = 18 ∨ t = 21

def Fit (t a b k : Nat) : Prop := (Pp1 t → a < k) ∧ (Pp2 t → b < k)

/-- every node's pointer fields point below it -/
def Ord (s : Buf) (N : Nat) : Prop := ∀ k, k < N → Fit (w s (3 * k)) (w s (3 * k + 1)) (w s (3 * k + 2)) k

/-- `Pad`, for one triple -/
def PadT (t a b : Nat) : Prop :=
  (t = 0 ∨ t = 9 ∨ t = 20 ∨ t = 22 → a = 0 ∧ b = 0) ∧ (t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 17 → b = 0)

/-- `Srt`, for one triple in arena `s` -/
def SrtT (s : Buf) (t a b : Nat) : Prop := t = 21 → w s (3 * b) = 21 → a < w s (3 * b + 1)

structure AJ (c : UInt64) (N : Nat) (s ht : Buf) (na : UInt64) : Prop where
  ar : ArI c N s ht na
  od : Ord s na.toNat
  pd : Pad s na.toNat
  sr : Srt s na.toNat

theorem AJ.hc {c : UInt64} {N : Nat} {s ht : Buf} {na : UInt64} (h : AJ c N s ht na) : HC s na.toNat := h.ar.hc

theorem AJ.len {c : UInt64} {N : Nat} {s ht : Buf} {na : UInt64} (h : AJ c N s ht na) :
    s.length = 3 * na.toNat ∧ na.toNat ≤ 1099511627777 := h.ar.ai

/-- the shape of `m32`'s result, without invariants -/
theorem m32_shape {s ht : Buf} {na c t a b : UInt64} {r : Buf × Buf × UInt64 × UInt64}
    (hr : m32 s ht na c t a b = r) :
    (r.1 = s ∧ r.2.2.1 = na) ∨ (r.1 = s ++ [t, a, b] ∧ r.2.2.1 = na + 1 ∧ r.2.2.2 = na) := by
  generalize hj : y31 4294967296 ht t a b (h31 c t a b) = j at hr
  simp only [m32, hj] at hr
  split at hr
  · subst hr; exact .inl ⟨rfl, rfl⟩
  · split at hr
    · split at hr
      · subst hr; exact .inr ⟨by simp [a20, bpush], rfl, rfl⟩
      · subst hr; exact .inl ⟨rfl, rfl⟩
    · subst hr; exact .inl ⟨rfl, rfl⟩

theorem tri3_w {s : Buf} {v : Nat} {t a b : UInt64} (h : tri3 s v = (t, a, b)) :
    w s (3 * v) = t.toNat ∧ w s (3 * v + 1) = a.toNat ∧ w s (3 * v + 2) = b.toNat := by
  simp only [tri3, Prod.mk.injEq] at h; unfold w; rw [h.1, h.2.1, h.2.2]; exact ⟨rfl, rfl, rfl⟩

/-- **one interning build**: keeps `AJ`; the arena only grows; the returned node has triple `(t, a, b)` -/
theorem mk_ok {c : UInt64} {N : Nat} {s ht : Buf} {na t a b : UInt64} (hJ : AJ c N s ht na)
    (ht0 : t ≠ 18446744073709551615) (hF : Fit t.toNat a.toNat b.toNat na.toNat) (hP : PadT t.toNat a.toNat b.toNat)
    (hS : SrtT s t.toNat a.toNat b.toNat) {r : Buf × Buf × UInt64 × UInt64} (hr : m32 s ht na c t a b = r)
    (hv : r.2.2.2 ≠ 18446744073709551615) :
    AJ c N r.1 r.2.1 r.2.2.1 ∧ (∃ L, r.1 = s ++ L) ∧ r.2.2.2.toNat < r.2.2.1.toNat ∧
      w r.1 (3 * r.2.2.2.toNat) = t.toNat ∧ w r.1 (3 * r.2.2.2.toNat + 1) = a.toNat ∧
      w r.1 (3 * r.2.2.2.toNat + 2) = b.toNat := by
  obtain ⟨hI, hpre, hlt, htri⟩ := m32_ok hJ.ar ht0 hr hv
  refine ⟨⟨hI, ?_, ?_, ?_⟩, hpre, hlt, tri3_w htri⟩
  all_goals rcases m32_shape hr with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2]; exact hJ.od
  · have hl := hJ.len.1
    have hn : r.2.2.1.toNat = na.toNat + 1 := by
      have := hI.ai.1; rw [e1] at this; simp at this; omega
    intro k hk
    rw [hn] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [e1, w_append (by omega), w_append (by omega), w_append (by omega)]; exact hJ.od k hk
    · have W := w_new hl t a b; rw [e1, W.1, W.2.1, W.2.2]; exact hF
  · rw [e1, e2]; exact hJ.pd
  · have hl := hJ.len.1
    have hn : r.2.2.1.toNat = na.toNat + 1 := by
      have := hI.ai.1; rw [e1] at this; simp at this; omega
    intro k hk
    rw [hn] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [e1, w_append (by omega), w_append (by omega), w_append (by omega)]; exact hJ.pd k hk
    · have W := w_new hl t a b; rw [e1, W.1, W.2.1, W.2.2]; exact ⟨hP.1, hP.2⟩
  · rw [e1, e2]; exact hJ.sr
  · have hl := hJ.len.1
    have hn : r.2.2.1.toNat = na.toNat + 1 := by
      have := hI.ai.1; rw [e1] at this; simp at this; omega
    intro k hk h21 h21'
    rw [hn] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [e1] at h21 h21' ⊢
      have q0 : w (s ++ [t, a, b]) (3 * k) = w s (3 * k) := w_append (by omega)
      have q1 : w (s ++ [t, a, b]) (3 * k + 1) = w s (3 * k + 1) := w_append (by omega)
      have q2 : w (s ++ [t, a, b]) (3 * k + 2) = w s (3 * k + 2) := w_append (by omega)
      rw [q0] at h21; rw [q2] at h21' ⊢; rw [q1]
      have hb : w s (3 * k + 2) < k := (hJ.od k hk).2 (by unfold Pp2; omega)
      have q3 : w (s ++ [t, a, b]) (3 * w s (3 * k + 2)) = w s (3 * w s (3 * k + 2)) := w_append (by omega)
      have q4 : w (s ++ [t, a, b]) (3 * w s (3 * k + 2) + 1) = w s (3 * w s (3 * k + 2) + 1) :=
        w_append (by omega)
      rw [q3] at h21'; rw [q4]
      exact hJ.sr k hk h21 h21'
    · have W := w_new hl t a b
      rw [e1, W.1] at h21
      rw [e1, W.2.2] at h21' ⊢
      rw [W.2.1]
      have hb : b.toNat < s.length / 3 := by have := hF.2 (by unfold Pp2; omega); omega
      rw [w_append (by omega)] at h21'
      rw [w_append (by omega)]
      exact hS h21 h21'

end Depfree
