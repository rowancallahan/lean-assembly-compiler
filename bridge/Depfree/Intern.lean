import Depfree.HCons

/-! DEPFREE M3a, step 3: `m32`, the interning node constructor. The arena `s` (`na` nodes) and the table `ht`
(`c` home slots) together keep `ArI`: the table maps each node's triple to the node's id and nothing else. So a node
is appended only when its triple is new, and `HC` (unique triples) is a corollary (`ArI.hc`). -/

set_option linter.unusedVariables false

-- nk:begin
def m32 (s ht : Buf) (na c t a b : UInt64) : Buf × Buf × UInt64 × UInt64 :=
  let j := y31 4294967296 ht t a b (h31 c t a b);
  if j == 18446744073709551615 then (s, ht, na, 18446744073709551615)
  else if bget ht (4 * j) == 0 then
    (if na < 1099511627776 then (a20 s t a b, w31 ht j t a b na, na + 1, na)
    else (s, ht, na, 18446744073709551615))
  else (s, ht, na, bget ht (4 * j + 3))
-- nk:end

namespace Depfree

/-- node `v`'s triple, as a table key -/
def tri3 (s : Buf) (v : Nat) : K3 := (s.getD (3 * v) 0, s.getD (3 * v + 1) 0, s.getD (3 * v + 2) 0)

/-- the arena and its interning table agree -/
structure ArI (c : UInt64) (N : Nat) (s ht : Buf) (na : UInt64) : Prop where
  ai : AI s na
  N4 : 4 * N + 3 < 2 ^ 64
  c0 : 0 < c.toNat
  cN : c.toNat ≤ N
  tab : ∃ M, Inv (hc31 c) ht N M ∧ (∀ v, v < na.toNat → M (tri3 s v) = some (UInt64.ofNat v)) ∧
    (∀ key v, M key = some v → v.toNat < na.toNat ∧ tri3 s v.toNat = key)

theorem tri3_Tri {s : Buf} {k k' : Nat} (h : tri3 s k = tri3 s k') : Tri s k = Tri s k' := by
  simp only [tri3, Prod.mk.injEq] at h; simp only [Tri, w, h.1, h.2.1, h.2.2]

theorem Tri_tri3 {s : Buf} {k k' : Nat} (h : Tri s k = Tri s k') : tri3 s k = tri3 s k' := by
  simp only [Tri, w, Prod.mk.injEq] at h
  simp only [tri3, Prod.mk.injEq]
  exact ⟨UInt64.toNat_inj.mp h.1, UInt64.toNat_inj.mp h.2.1, UInt64.toNat_inj.mp h.2.2⟩

/-- unique triples, from the table -/
theorem ArI.hc {c : UInt64} {N : Nat} {s ht : Buf} {na : UInt64} (h : ArI c N s ht na) : HC s na.toNat := by
  intro k k' hk hk' he
  obtain ⟨M, _, h1, _⟩ := h.tab
  have e := (h1 k hk).symm.trans ((Tri_tri3 he) ▸ h1 k' hk')
  have hb := h.ai.2
  have := congrArg UInt64.toNat (Option.some.inj e)
  simp [UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega), UInt64.toNat_ofNat_of_lt' (show k' < 2 ^ 64 by omega)] at this
  exact this

theorem tri3_append {s : Buf} (L : Buf) {v : Nat} (h : 3 * v + 3 ≤ s.length) : tri3 (s ++ L) v = tri3 s v := by
  simp only [tri3, List.getD_eq_getElem?_getD, List.getElem?_append_left (show 3 * v < s.length by omega),
    List.getElem?_append_left (show 3 * v + 1 < s.length by omega),
    List.getElem?_append_left (show 3 * v + 2 < s.length by omega)]

theorem tri3_new (s : Buf) (t a b : UInt64) : tri3 (s ++ [t, a, b]) (s.length / 3) = (t, a, b) ∨ s.length % 3 ≠ 0 := by
  by_cases h : s.length % 3 = 0
  · left
    have e : 3 * (s.length / 3) = s.length := by omega
    simp only [tri3, List.getD_eq_getElem?_getD, e, List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (show s.length ≤ s.length + 1 by omega),
      List.getElem?_append_right (show s.length ≤ s.length + 2 by omega)]
    simp
  · exact .inr h

/-- **`m32`**: unless it gives up, the result is a node of the grown arena whose triple is `(t, a, b)`; the old arena
is a prefix; `ArI` is kept -/
theorem m32_ok {c : UInt64} {N : Nat} {s ht : Buf} {na t a b : UInt64} (hI : ArI c N s ht na)
    (ht0 : t ≠ 18446744073709551615) {r : Buf × Buf × UInt64 × UInt64} (hr : m32 s ht na c t a b = r)
    (hv : r.2.2.2 ≠ 18446744073709551615) :
    ArI c N r.1 r.2.1 r.2.2.1 ∧ (∃ L, r.1 = s ++ L) ∧ r.2.2.2.toNat < r.2.2.1.toNat ∧ tri3 r.1 r.2.2.2.toNat = (t, a, b) := by
  obtain ⟨M, hInv, h1, h2⟩ := hI.tab
  have hF := y31_find hInv hI.N4 hI.c0 hI.cN 4294967296 t a b
  generalize hj : y31 4294967296 ht t a b (h31 c t a b) = j at hF
  simp only [m32, hj] at hr
  have hA := hI.ai
  rcases hF with hU | ⟨hjN, hrun, ⟨ho, hM⟩ | ⟨ho, hM⟩⟩
  · subst hU; simp at hr; subst hr; exact absurd rfl hv
  · -- hit
    have hne : (j == 18446744073709551615) = false := by
      simp; intro e; subst e; simp at hjN; have := hI.N4; omega
    have hb : (bget ht (4 * j) == 0) = false := by
      have : bget ht (4 * j) = wd ht (4 * j.toNat) := by simp only [bget, wd]; rw [tn4 (by have := hI.N4; omega)]
      rw [this]; simpa [Occ] using ho
    simp only [hne, hb, Bool.false_eq_true, ↓reduceIte] at hr
    have hval : bget ht (4 * j + 3) = valAt ht j.toNat := by
      simp only [bget, valAt, wd]; rw [show (4 * j + 3).toNat = 4 * j.toNat + 3 from tn4a (a := 3) (by omega)
        (by have := hI.N4; omega)]
    obtain ⟨hlt, htri⟩ := h2 _ _ hM
    subst hr; simp only [hval]
    exact ⟨hI, ⟨[], by simp⟩, hlt, htri⟩
  · -- miss
    have hne : (j == 18446744073709551615) = false := by
      simp; intro e; subst e; simp at hjN; have := hI.N4; omega
    have hb : (bget ht (4 * j) == 0) = true := by
      have : bget ht (4 * j) = wd ht (4 * j.toNat) := by simp only [bget, wd]; rw [tn4 (by have := hI.N4; omega)]
      rw [this]; simp only [Occ, Classical.not_not] at ho; simp [ho]
    simp only [hne, hb, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hna : na < 1099511627776
    · simp only [hna, ↓reduceIte] at hr
      have hn40 : na.toNat < 2 ^ 40 := by simpa [UInt64.lt_iff_toNat_lt] using hna
      have hn1 : (na + 1).toNat = na.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hs : a20 s t a b = s ++ [t, a, b] := by simp [a20, bpush]
      have hlen := hA.1
      have hnew : tri3 (s ++ [t, a, b]) na.toNat = (t, a, b) := by
        rcases tri3_new s t a b with h | h
        · rwa [show s.length / 3 = na.toNat by omega] at h
        · omega
      subst hr; simp only [hs]
      refine ⟨⟨⟨by simp; omega, by omega⟩, hI.N4, hI.c0, hI.cN, ⟨upd M (t, a, b) na,
        w31_inv hInv hI.N4 ht0 hjN hrun ho, ?_, ?_⟩⟩, ⟨[t, a, b], rfl⟩, by omega, hnew⟩
      · intro v hv
        rw [hn1] at hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · rw [tri3_append _ (by omega)]
          have hneq : tri3 s v ≠ (t, a, b) := by intro e; have := h1 v hv; rw [e, hM] at this; cases this
          simp [upd, hneq, h1 v hv]
        · subst hv; rw [hnew]; simp [upd, UInt64.ofNat_toNat]
      · intro key v hk
        by_cases e : key = (t, a, b)
        · subst e; simp [upd] at hk; subst hk; exact ⟨by omega, hnew⟩
        · have hk' : M key = some v := by simpa [upd, e] using hk
          obtain ⟨hlt, htri⟩ := h2 _ _ hk'
          exact ⟨by omega, by rw [tri3_append _ (by omega)]; exact htri⟩
    · simp only [hna, ↓reduceIte] at hr; subst hr; exact absurd rfl hv

end Depfree
