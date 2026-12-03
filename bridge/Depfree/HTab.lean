import Depfree.ExprPredPf

/-! DEPFREE M3a, step 1: one finite map in a `Buf`, open addressing with linear probing and NO wrap-around.

Slot `j` = words `4j … 4j+3` = `[k0 + 1, k1, k2, v]`; a first word 0 means empty. Keys are word triples
(`k0 ≠ 2^64 − 1`). `h31 c k` (`c` a power of two) picks the home slot `< c`; the table has `N ≥ c` slots, the
slots `c … N−1` are overflow room. `y31` returns the slot where the key sits or the first empty slot of its probe
run (the caller reads word `4j`: 0 = miss, insert there with `w31`), or `U` if the probe ran off the end.

Spec: a partial function `M : K → Option UInt64` and the invariant `Inv` (every occupied slot holds an `M` entry,
reached from its home slot through occupied slots only; every `M` entry occupies a slot). Lookup is sound AND
complete (`y31_hit`, `y31_miss`), and `w31` at a miss keeps `Inv` for `M[k ↦ v]` (`w31_inv`). Completeness is what
the memo mirroring of M3 needs: a missed hit would desynchronise nk's memo from con-leche's. -/

set_option linter.unusedVariables false

-- nk:begin
def h31 (c k0 k1 k2 : UInt64) : UInt64 :=
  ((((k0 * 1000003 + k1) * 1000003 + k2) * 11400714819323198485) >>> 24) &&& (c - 1)

def y31 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, ht, k0, k1, k2, i => 18446744073709551615
  | n + 1, ht, k0, k1, k2, i =>
    if 4 * i + 3 < bsize ht then
      (if bget ht (4 * i) == 0 then i
      else if bget ht (4 * i) == k0 + 1 then
        (if bget ht (4 * i + 1) == k1 then
          (if bget ht (4 * i + 2) == k2 then i else y31 n ht k0 k1 k2 (i + 1))
        else y31 n ht k0 k1 k2 (i + 1))
      else y31 n ht k0 k1 k2 (i + 1))
    else 18446744073709551615

def w31 (ht : Buf) (j k0 k1 k2 v : UInt64) : Buf :=
  bset (bset (bset (bset ht (4 * j) (k0 + 1)) (4 * j + 1) k1) (4 * j + 2) k2) (4 * j + 3) v
-- nk:end

namespace Depfree

abbrev K3 := UInt64 × UInt64 × UInt64

/-- word `i` of a table -/
def wd (ht : Buf) (i : Nat) : UInt64 := ht.getD i 0

def Occ (ht : Buf) (j : Nat) : Prop := wd ht (4 * j) ≠ 0

def keyAt (ht : Buf) (j : Nat) : K3 := (wd ht (4 * j) - 1, wd ht (4 * j + 1), wd ht (4 * j + 2))

def valAt (ht : Buf) (j : Nat) : UInt64 := wd ht (4 * j + 3)

/-- the table invariant, for home-slot function `hf` and abstract map `M` -/
structure Inv (hf : K3 → Nat) (ht : Buf) (N : Nat) (M : K3 → Option UInt64) : Prop where
  len : ht.length = 4 * N
  occ : ∀ j, j < N → Occ ht j →
    M (keyAt ht j) = some (valAt ht j) ∧ hf (keyAt ht j) ≤ j ∧ ∀ i, hf (keyAt ht j) ≤ i → i < j → Occ ht i
  cmp : ∀ k v, M k = some v → ∃ j, j < N ∧ Occ ht j ∧ keyAt ht j = k

def upd (M : K3 → Option UInt64) (k : K3) (v : UInt64) : K3 → Option UInt64 := fun k' => if k' = k then some v else M k'

theorem inv_empty (hf : K3 → Nat) (N : Nat) : Inv hf (List.replicate (4 * N) 0) N (fun _ => none) := by
  refine ⟨by simp, fun j hj ho => absurd ?_ ho, fun k v h => by simp at h⟩
  simp [wd, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

section Look
variable {hf : K3 → Nat} {ht : Buf} {N : Nat} {M : K3 → Option UInt64}

/-- the probe run from the home slot to `i` holds other keys only -/
def Run (hf : K3 → Nat) (ht : Buf) (k : K3) (i : Nat) : Prop :=
  hf k ≤ i ∧ ∀ i', hf k ≤ i' → i' < i → Occ ht i' ∧ keyAt ht i' ≠ k

theorem tn4 {i : UInt64} (h : 4 * i.toNat + 3 < 2 ^ 64) : (4 * i).toNat = 4 * i.toNat := by
  rw [UInt64.toNat_mul]; simp; omega

theorem tn4a {i : UInt64} {a : Nat} (ha : a < 4) (h : 4 * i.toNat + 3 < 2 ^ 64) :
    (4 * i + UInt64.ofNat a).toNat = 4 * i.toNat + a := by
  rw [UInt64.toNat_add, tn4 h]; simp; omega

theorem key_ne {ht : Buf} {j : Nat} {k : K3} (h : ¬ (wd ht (4 * j) = k.1 + 1 ∧ wd ht (4 * j + 1) = k.2.1 ∧
    wd ht (4 * j + 2) = k.2.2)) : keyAt ht j ≠ k := by
  intro e; apply h; obtain ⟨a, b, c⟩ := k; simp only [keyAt, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e; refine ⟨?_, e2, e3⟩; rw [← e1]; simp

/-- what `y31` returns: `U`, or a slot `j` ending the probe run of `k` (empty, or holding `k`) -/
theorem y31_ok (hI : Inv hf ht N M) (hN : 4 * N + 3 < 2 ^ 64) {k0 k1 k2 : UInt64} :
    ∀ n (i : UInt64), i.toNat ≤ N → Run hf ht (k0, k1, k2) i.toNat →
      y31 n ht k0 k1 k2 i = 18446744073709551615 ∨
      ((y31 n ht k0 k1 k2 i).toNat < N ∧ Run hf ht (k0, k1, k2) (y31 n ht k0 k1 k2 i).toNat ∧
        (¬ Occ ht (y31 n ht k0 k1 k2 i).toNat ∨ keyAt ht (y31 n ht k0 k1 k2 i).toNat = (k0, k1, k2))) := by
  intro n
  induction n with
  | zero => intro i _ _; left; rfl
  | succ n ih =>
    intro i hiN0 hr
    simp only [y31]
    split
    · rename_i hlt
      have hl : 4 * i.toNat + 3 < ht.length := by
        have := hI.len
        have h3 : (4 * i + 3).toNat < ht.length := by
          simpa [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt (by omega : ht.length < 2 ^ 64)] using hlt
        have e3 : (4 * i + 3).toNat = 4 * i.toNat + 3 := tn4a (a := 3) (by omega) (by omega)
        omega
      have hiN : i.toNat < N := by have := hI.len; omega
      have q0 : (4 * i).toNat = 4 * i.toNat := tn4 (by omega)
      have q1 : (4 * i + 1).toNat = 4 * i.toNat + 1 := tn4a (a := 1) (by omega) (by omega)
      have q2 : (4 * i + 2).toNat = 4 * i.toNat + 2 := tn4a (a := 2) (by omega) (by omega)
      have r0 : bget ht (4 * i) = wd ht (4 * i.toNat) := by simp only [bget, wd]; rw [q0]
      have r1 : bget ht (4 * i + 1) = wd ht (4 * i.toNat + 1) := by simp only [bget, wd]; rw [q1]
      have r2 : bget ht (4 * i + 2) = wd ht (4 * i.toNat + 2) := by simp only [bget, wd]; rw [q2]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      -- the next probe keeps the run, when slot i is occupied by another key
      have nxt : Occ ht i.toNat → keyAt ht i.toNat ≠ (k0, k1, k2) → Run hf ht (k0, k1, k2) (i + 1).toNat := by
        intro ho hk; rw [hi1]
        refine ⟨by have := hr.1; omega, fun i' h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
        · exact hr.2 i' h1 h2
        · subst h2; exact ⟨ho, hk⟩
      rw [r0, r1, r2]
      by_cases e0 : wd ht (4 * i.toNat) = 0
      · simp only [e0, beq_self_eq_true, ↓reduceIte]; right; exact ⟨hiN, hr, Or.inl (fun h => h e0)⟩
      · have ho : Occ ht i.toNat := e0
        have e0' : (wd ht (4 * i.toNat) == 0) = false := by simpa using e0
        simp only [e0', Bool.false_eq_true, ↓reduceIte]
        by_cases ek : wd ht (4 * i.toNat) = k0 + 1 ∧ wd ht (4 * i.toNat + 1) = k1 ∧ wd ht (4 * i.toNat + 2) = k2
        · obtain ⟨a, b, c⟩ := ek
          simp only [a, b, c, beq_self_eq_true, ↓reduceIte]
          right; refine ⟨hiN, hr, Or.inr ?_⟩
          simp [keyAt, a, b, c]
        · have hk := key_ne (k := (k0, k1, k2)) ek
          have hn := ih (i + 1) (by rw [hi1]; omega) (nxt ho hk)
          by_cases a : wd ht (4 * i.toNat) = k0 + 1
          · by_cases b : wd ht (4 * i.toNat + 1) = k1
            · have c : ¬ wd ht (4 * i.toNat + 2) = k2 := fun c => ek ⟨a, b, c⟩
              have c' : (wd ht (4 * i.toNat + 2) == k2) = false := by simpa using c
              simp only [a, b, c', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hn
            · have b' : (wd ht (4 * i.toNat + 1) == k1) = false := by simpa using b
              simp only [a, b', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hn
          · have a' : (wd ht (4 * i.toNat) == k0 + 1) = false := by simpa using a
            simp only [a', Bool.false_eq_true, ↓reduceIte]; exact hn
    · left; rfl

/-- a hit: the slot holds `k`, and its value is `M k` -/
theorem y31_hit (hI : Inv hf ht N M) {j : Nat} {k : K3} (hj : j < N) (ho : Occ ht j) (hk : keyAt ht j = k) :
    M k = some (valAt ht j) := by
  rw [← hk]; exact (hI.occ j hj ho).1

/-- a miss: `k` is absent -/
theorem y31_miss (hI : Inv hf ht N M) {j : Nat} {k : K3} (hr : Run hf ht k j) (ho : ¬ Occ ht j) : M k = none := by
  cases hM : M k with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨j', hj', ho', hk'⟩ := hI.cmp k v hM
    have hh := (hI.occ j' hj' ho').2
    rw [hk'] at hh
    rcases Nat.lt_trichotomy j' j with h | h | h
    · exact (hr.2 j' hh.1 h).2 hk'
    · subst h; exact ho ho'
    · exact ho (hh.2 j hr.1 h)

end Look

/-! ## Insertion at a miss -/

section Ins
variable {hf : K3 → Nat} {ht : Buf} {N : Nat} {M : K3 → Option UInt64}

theorem wd_set (b : Buf) (i j : Nat) (v : UInt64) : wd (b.set i v) j = if i = j ∧ i < b.length then v else wd b j := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases h2 : i < b.length <;> simp [h2]
  · simp [h]

theorem w31_eq (ht : Buf) (j : UInt64) (k0 k1 k2 v : UInt64) (h : 4 * j.toNat + 3 < 2 ^ 64) :
    w31 ht j k0 k1 k2 v =
      (((ht.set (4 * j.toNat) (k0 + 1)).set (4 * j.toNat + 1) k1).set (4 * j.toNat + 2) k2).set (4 * j.toNat + 3) v := by
  have q0 : (4 * j).toNat = 4 * j.toNat := tn4 h
  have q1 : (4 * j + 1).toNat = 4 * j.toNat + 1 := tn4a (a := 1) (by omega) h
  have q2 : (4 * j + 2).toNat = 4 * j.toNat + 2 := tn4a (a := 2) (by omega) h
  have q3 : (4 * j + 3).toNat = 4 * j.toNat + 3 := tn4a (a := 3) (by omega) h
  simp only [w31, bset, q0, q1, q2, q3]

/-- the words of the table after a write at slot `j` -/
theorem wd_w31 (ht : Buf) (j : UInt64) (k0 k1 k2 v : UInt64) (h : 4 * j.toNat + 3 < ht.length) (hs : ht.length < 2 ^ 64)
    (i : Nat) : wd (w31 ht j k0 k1 k2 v) i =
      if i = 4 * j.toNat then k0 + 1 else if i = 4 * j.toNat + 1 then k1 else if i = 4 * j.toNat + 2 then k2
      else if i = 4 * j.toNat + 3 then v else wd ht i := by
  rw [w31_eq _ _ _ _ _ _ (by omega)]
  simp only [wd_set, List.length_set]
  repeat' split
  all_goals first | rfl | omega

theorem w31_len (ht : Buf) (j : UInt64) (k0 k1 k2 v : UInt64) (h : 4 * j.toNat + 3 < 2 ^ 64) :
    (w31 ht j k0 k1 k2 v).length = ht.length := by
  rw [w31_eq _ _ _ _ _ _ h]; simp

/-- inserting `k ↦ v` at the empty slot ending `k`'s probe run keeps the invariant -/
theorem w31_inv (hI : Inv hf ht N M) (hN : 4 * N + 3 < 2 ^ 64) {j : UInt64} {k0 k1 k2 v : UInt64}
    (hk0 : k0 ≠ 18446744073709551615) (hj : j.toNat < N) (hr : Run hf ht (k0, k1, k2) j.toNat)
    (ho : ¬ Occ ht j.toNat) : Inv hf (w31 ht j k0 k1 k2 v) N (upd M (k0, k1, k2) v) := by
  have hl := hI.len
  have W := wd_w31 ht j k0 k1 k2 v (by omega) (by omega)
  have hmiss := y31_miss hI hr ho
  have k1ne : k0 + 1 ≠ 0 := by
    intro e; apply hk0; have : k0 = k0 + 1 - 1 := by simp
    rw [this, e]; rfl
  -- slot j' ≠ j reads the old words
  have old : ∀ j', j' ≠ j.toNat → (Occ (w31 ht j k0 k1 k2 v) j' ↔ Occ ht j') ∧
      keyAt (w31 ht j k0 k1 k2 v) j' = keyAt ht j' ∧ valAt (w31 ht j k0 k1 k2 v) j' = valAt ht j' := by
    intro j' hne
    simp only [Occ, keyAt, valAt, W]
    refine ⟨?_, ?_, ?_⟩ <;> simp (config := {decide := true}) only [show ¬ 4 * j' = 4 * j.toNat by omega,
      show ¬ 4 * j' + 1 = 4 * j.toNat by omega, show ¬ 4 * j' + 1 = 4 * j.toNat + 1 by omega,
      show ¬ 4 * j' + 1 = 4 * j.toNat + 2 by omega, show ¬ 4 * j' + 1 = 4 * j.toNat + 3 by omega,
      show ¬ 4 * j' = 4 * j.toNat + 1 by omega, show ¬ 4 * j' = 4 * j.toNat + 2 by omega,
      show ¬ 4 * j' = 4 * j.toNat + 3 by omega, show ¬ 4 * j' + 2 = 4 * j.toNat by omega,
      show ¬ 4 * j' + 2 = 4 * j.toNat + 1 by omega, show ¬ 4 * j' + 2 = 4 * j.toNat + 2 by omega,
      show ¬ 4 * j' + 2 = 4 * j.toNat + 3 by omega, show ¬ 4 * j' + 3 = 4 * j.toNat by omega,
      show ¬ 4 * j' + 3 = 4 * j.toNat + 1 by omega, show ¬ 4 * j' + 3 = 4 * j.toNat + 2 by omega,
      show ¬ 4 * j' + 3 = 4 * j.toNat + 3 by omega, ↓reduceIte]
  have new : Occ (w31 ht j k0 k1 k2 v) j.toNat ∧ keyAt (w31 ht j k0 k1 k2 v) j.toNat = (k0, k1, k2) ∧
      valAt (w31 ht j k0 k1 k2 v) j.toNat = v := by
    simp only [Occ, keyAt, valAt, W]; simp [k1ne]
  -- any slot occupied before stays occupied
  have mono : ∀ i, Occ ht i → Occ (w31 ht j k0 k1 k2 v) i := by
    intro i h
    by_cases hi : i = j.toNat
    · subst hi; exact absurd h ho
    · exact (old i hi).1.mpr h
  refine ⟨by rw [w31_len _ _ _ _ _ _ (by omega)]; exact hl, ?_, ?_⟩
  · intro j' hj' ho'
    by_cases hj'e : j' = j.toNat
    · subst hj'e
      rw [new.2.1, new.2.2]
      refine ⟨by simp [upd], hr.1, fun i h1 h2 => mono i (hr.2 i h1 h2).1⟩
    · have ⟨o1, o2, o3⟩ := old j' hj'e
      have ho2 := o1.mp ho'
      have ⟨m1, m2, m3⟩ := hI.occ j' hj' ho2
      have hne : keyAt ht j' ≠ (k0, k1, k2) := by
        intro e; rw [e, hmiss] at m1; cases m1
      rw [o2, o3]
      exact ⟨by simp [upd, hne, m1], m2, fun i h1 h2 => mono i (m3 i h1 h2)⟩
  · intro k' v' hk'
    by_cases e : k' = (k0, k1, k2)
    · subst e; exact ⟨j.toNat, hj, new.1, new.2.1⟩
    · have : M k' = some v' := by simpa [upd, e] using hk'
      obtain ⟨j', hj', ho', hk⟩ := hI.cmp k' v' this
      have hne : j' ≠ j.toNat := by intro h; subst h; exact ho ho'
      exact ⟨j', hj', (old j' hne).1.mpr ho', by rw [(old j' hne).2.1]; exact hk⟩

end Ins

/-! ## Lookup from the home slot -/

theorem h31_lt {c : UInt64} (hc : 0 < c.toNat) (k0 k1 k2 : UInt64) : (h31 c k0 k1 k2).toNat < c.toNat := by
  simp only [h31, UInt64.toNat_and]
  have h1 : (1 : UInt64) ≤ c := by simp [UInt64.le_iff_toNat_le]; omega
  have : (c - 1).toNat = c.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ h1]; rfl
  have := Nat.and_le_right (n := ((((k0 * 1000003 + k1) * 1000003 + k2) * 11400714819323198485) >>> 24).toNat)
    (m := (c - 1).toNat)
  omega

/-- the home-slot function of a table with `c` home slots -/
def hc31 (c : UInt64) (k : K3) : Nat := (h31 c k.1 k.2.1 k.2.2).toNat

/-- **the lookup**: `U`, or a hit with `M k`'s value, or a miss (`M k = none`) at an empty slot where `w31`
may insert -/
theorem y31_find {ht : Buf} {N : Nat} {M : K3 → Option UInt64} {c : UInt64} (hI : Inv (hc31 c) ht N M)
    (hN : 4 * N + 3 < 2 ^ 64) (hc : 0 < c.toNat) (hcN : c.toNat ≤ N) (n : Nat) (k0 k1 k2 : UInt64) :
    let j := y31 n ht k0 k1 k2 (h31 c k0 k1 k2)
    j = 18446744073709551615 ∨
      (j.toNat < N ∧ Run (hc31 c) ht (k0, k1, k2) j.toNat ∧
        ((Occ ht j.toNat ∧ M (k0, k1, k2) = some (valAt ht j.toNat)) ∨ (¬ Occ ht j.toNat ∧ M (k0, k1, k2) = none))) := by
  intro j
  have hh := h31_lt hc k0 k1 k2
  rcases y31_ok hI hN n (h31 c k0 k1 k2) (by omega) ⟨Nat.le_refl _, fun i h1 h2 => absurd h2 (by simp only [hc31] at h1; omega)⟩ with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨h1, h2, ?_⟩
    by_cases ho : Occ ht j.toNat
    · rcases h3 with h3 | h3
      · exact absurd ho h3
      · exact .inl ⟨ho, y31_hit hI h1 ho h3⟩
    · exact .inr ⟨ho, y31_miss hI h2 ho⟩

end Depfree
