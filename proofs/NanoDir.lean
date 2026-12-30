-- SPDX-License-Identifier: GPL-2.0-only
import NanoScan
/-! # nano = Lean, 22: what the numbers say after some places of a directory -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
def isA (D : Disk) (a : Name) (p : Nat × Nat) : Bool := decide (Dir.listed (row D p) ∧ (row D p).take 11 = a)
/-- how many pieces of the long name are at the end of `X` -/
def run' (D : Disk) (a : Name) (X : List (Nat × Nat)) : Nat := (X.reverse.takeWhile fun p => pieceB a (slotOf D p)).length
/-- how often the new name of a `rename` stands in `X` -/
def newOf (D : Disk) : Option Name → List (Nat × Nat) → Nat | none, _ => 0 | some c, X => (X.filter (isA D c)).length
/-- the last entry with the name `a` -/
def Last (D : Disk) (a : Name) (X : List (Nat × Nat)) (b : Buf) : Prop := ∀ X1 p X2, X = X1 ++ p :: X2 → isA D a p = true → X2.filter (isA D a) = [] → nb b 19 = p.1 ∧ nb b 20 = p.2 ∧ nb b 21 = cluster (row D p) ∧ nb b 22 = le (row D p) 28 4 ∧ nb b 23 = ((row D p).getD 11 0).toNat ∧
    nb b 49 = run' D a X1 ∧ ∀ h ≤ X1.length, Spots X1 p h (nb b 53) (nb b 54)
/-- what was seen of the name `a`, and of the new name `c` -/
structure Hits (D : Disk) (a : Name) (c : Option Name) (X : List (Nat × Nat)) (b : Buf) : Prop where
  often : nb b 18 = (X.filter (isA D a)).length
  other : nb b 55 = newOf D c X
  last : Last D a X b
/-- the first of the free places `C`, in four numbers from `i` on -/
def First (C : List (Slot × Option Slot)) (b : Buf) (i : Nat) : Prop := (C = [] → nb b i = 0) ∧ ∀ c t, C = c :: t → nb b i = 1 ∧ nb b (i + 1) = c.1.sector ∧ nb b (i + 2) = c.1.at' ∧ nb b (i + 3) = if e0 c.1 = 0 then 1 else 0
structure Rooms (a : Name) (C : List (Slot × Option Slot)) (b : Buf) : Prop where
  good : First (C.filter (goodB a)) b 24
  any : First C b 28
/-- so far no end -/
structure Live (D : Disk) (a : Name) (c : Option Name) (X : List (Nat × Nat)) (b : Buf) : Prop where
  lives : ∀ p ∈ X, e0 (slotOf D p) ≠ 0
  on : nb b 32 = 0 ∧ nb b 33 = 0
  count : nb b 37 = X.length
  piece : nb b 38 = if (X.getLast?.map fun p => pieceB a (slotOf D p)) = some true then 1 else 0
  runs : nb b 48 = run' D a X
  hits : Hits D a c X b
  rooms : Rooms a (cands (X.map (slotOf D))) b
/-- the end `z`, and `Y` behind it -/
structure Over (D : Disk) (a : Name) (c : Option Name) (X : List (Nat × Nat)) (z : Nat × Nat) (Y : List (Nat × Nat)) (b : Buf) : Prop where
  lives : ∀ p ∈ X, e0 (slotOf D p) ≠ 0
  zero : e0 (slotOf D z) = 0
  on : nb b 32 = 1
  hits : Hits D a c X b
  rooms : Rooms a (cands (X.map (slotOf D) ++ [slotOf D z])) b
  next : (Y = [] → nb b 33 = 0) ∧ ∀ q t, Y = q :: t → nb b 33 = 1 ∧ nb b 34 = q.1 ∧ nb b 35 = q.2 ∧ nb b 36 = (e0 (slotOf D q)).toNat
/-- after the places `P` -/
def Scan (D : Disk) (a : Name) (c : Option Name) (P : List (Nat × Nat)) (b : Buf) : Prop := Live D a c P b ∨ ∃ X z Y, P = X ++ z :: Y ∧ Over D a c X z Y b
/-- the numbers that change here -/
def moved : List Nat := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 48, 49, 53, 54, 55]
theorem nbs {b : Buf} (l : 64 ≤ b.length) {i : UInt64} (hi : i.toNat < 64) (v : UInt64) (j : Nat) : nb (bset b i v) j = if j = i.toNat then v.toNat else nb b j := nb_set _ _ _ _ (by omega)
theorem First.keep {C b b' i} (h : First C b i) (e : ∀ j < 4, nb b' (i + j) = nb b (i + j)) : First C b' i := by
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  rw [Nat.add_zero] at e0; unfold First; rw [e0, e1, e2, e3]; exact h
/-- one place more: is it free? -/
theorem room_says {a : Name} {C : List (Slot × Option Slot)} {b : Buf} (l : 64 ≤ b.length) (R : Rooms a C b) {s i w h : UInt64} {z : Slot} {q : Option Slot} (hs : s.toNat = z.sector) (hi : i.toNat = z.at') (hw : w.toNat = if e0 z = 0 then 1 else 0) (hh : h = 0 ↔ goodB a (z, q) = true) :
    Rooms a (C ++ [(z, q)]) (Change.room s i w h b) ∧ (Change.room s i w h b).length = b.length ∧ ∀ j, j ∉ [24, 25, 26, 27, 28, 29, 30, 31] → nb (Change.room s i w h b) j = nb b j := by
  obtain ⟨⟨g1, g2⟩, a1, a2⟩ := R
  unfold Change.room; dsimp only
  -- the first one of all
  generalize hc : (if bget b 28 == 0 then bset (bset (bset (bset b 28 1) 29 s) 30 i) 31 w else b) = c
  have cl : c.length = b.length := by rw [← hc]; split <;> simp only [set_len]
  have c24 : ∀ j, j ∉ [28, 29, 30, 31] → nb c j = nb b j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [← hc]; split
    · rw [nb_other _ (by simpa using hj.2.2.2), nb_other _ (by simpa using hj.2.2.1), nb_other _ (by simpa using hj.2.1), nb_other _ (by simpa using hj.1)]
    · rfl
  have cA : First (C ++ [(z, q)]) c 28 := by
    refine ⟨by simp, fun d t e => ?_⟩; rw [← hc]; cases C with
    | nil =>
      injection e with e _; subst e; rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact a1 rfl)]
      simp [nbs, set_len, l, hs, hi, hw]
    | cons d' t' => injection e with e _; subst e; rw [if_neg (by rw [beq_iff_eq, u64_nat, bget_nb]; have := (a2 _ _ rfl).1; simp only [UInt64.reduceToNat]; omega)]; exact a2 _ _ rfl
  have k24 := c24 24 (by decide)
  by_cases gd : goodB a (z, q) = true
  · have h0 := hh.2 gd; subst h0
    by_cases f0 : C.filter (goodB a) = []
    · rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨by rw [beq_iff_eq, u64_nat]; exact k24.trans (g1 f0), rfl⟩)]
      have k28 : ∀ j < 4, nb (bset (bset (bset (bset c 24 1) 25 s) 26 i) 27 w) (28 + j) = nb c (28 + j) := fun j hj => by
        rw [nb_other _ (by simp only [UInt64.reduceToNat]; omega), nb_other _ (by simp only [UInt64.reduceToNat]; omega), nb_other _ (by simp only [UInt64.reduceToNat]; omega), nb_other _ (by simp only [UInt64.reduceToNat]; omega)]
      refine ⟨⟨⟨by simp [List.filter_append, gd], fun d t e => ?_⟩, cA.keep k28⟩, by simp only [set_len, cl], fun j hj => ?_⟩
      · rw [List.filter_append, f0] at e; simp only [List.filter_cons, gd, if_true, List.filter_nil, List.nil_append, List.cons.injEq] at e; rw [← e.1]
        simp [nbs, set_len, cl, l, hs, hi, hw]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        rw [nb_other _ (by simpa using hj.2.2.2.1), nb_other _ (by simpa using hj.2.2.1), nb_other _ (by simpa using hj.2.1), nb_other _ (by simpa using hj.1)]; exact c24 j (by simp [hj])
    · obtain ⟨d', t', f1⟩ := List.exists_cons_of_ne_nil f0
      rw [if_neg (by rw [Bool.and_eq_true, beq_iff_eq, u64_nat, bget_nb]; have := (g2 _ _ f1).1; have k : nb c (UInt64.toNat 24) = nb b 24 := k24; rw [k, this]; simp)]
      refine ⟨⟨⟨by simp [List.filter_append, gd], fun d t e => ?_⟩, cA⟩, cl, fun j hj => c24 j fun m => hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega)⟩
      rw [List.filter_append, f1, List.cons_append] at e; injection e with e _; rw [← e, k24, c24 25 (by decide), c24 26 (by decide), c24 27 (by decide)]; exact g2 _ _ f1
  · have h0 : ¬ h = 0 := fun e => gd (hh.1 e)
    rw [if_neg (by rw [Bool.and_eq_true, beq_iff_eq (a := h)]; exact fun e => h0 e.2)]
    have f : (C ++ [(z, q)]).filter (goodB a) = C.filter (goodB a) := by rw [List.filter_append]; simp [gd]
    refine ⟨⟨?_, cA⟩, cl, fun j hj => c24 j fun m => hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega)⟩
    rw [f]; exact First.keep (b := b) ⟨g1, g2⟩ fun j hj => c24 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
theorem run_snoc (a : Name) (X : List (Nat × Nat)) (p : Nat × Nat) : run' D a (X ++ [p]) = if pieceB a (slotOf D p) then run' D a X + 1 else 0 := by
  unfold run'; rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; cases h : pieceB a (slotOf D p) <;> simp [h]
theorem Spots.next {X s i h u1 u2} (S : Spots X (s, i) (h - 1) u1 u2) (hh : 1 ≤ h ∨ h = 0) : Spots (X ++ [(s, i)]) (s, i + 1) h u1 u2 := by
  obtain ⟨R, e, c⟩ := S.back'; dsimp only at e c
  refine ⟨R, ?_, ?_⟩
  · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, e]; unfold back; rw [List.range_succ, List.map_append, List.reverse_append]; rfl
  · dsimp only; rcases c with c | ⟨R', c1, c2, c3⟩
    · exact .inl (by omega)
    · refine .inr ⟨R', c1, c2, ?_⟩; rcases c3 with c | c
      · exact .inl (by omega)
      · exact .inr c
/-- the hits stay if these numbers stay and the new places have not the names -/
theorem Hits.keep {a c X b b'} (H : Hits D a c X b) (e : ∀ j ∈ [18, 19, 20, 21, 22, 23, 49, 53, 54, 55], nb b' j = nb b j) : Hits D a c X b' := by
  refine ⟨by rw [e 18 (by decide)]; exact H.often, by rw [e 55 (by decide)]; exact H.other, ?_⟩
  unfold Last; rw [e 19 (by decide), e 20 (by decide), e 21 (by decide), e 22 (by decide), e 23 (by decide), e 49 (by decide), e 53 (by decide), e 54 (by decide)]; exact H.last
theorem Rooms.keep {a C b b'} (R : Rooms a C b) (e : ∀ j ∈ [24, 25, 26, 27, 28, 29, 30, 31], nb b' j = nb b j) : Rooms a C b' :=
  ⟨R.good.keep fun j h => e _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), R.any.keep fun j h => e _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
end Files
