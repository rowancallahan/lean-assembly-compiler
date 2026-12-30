-- SPDX-License-Identifier: GPL-2.0-only
import ProgramFat
/-! # What nano's `fat` answers, once more: how long the answer is
nano's `step_eq` says what each start of `fat` gives, but not that the list of clusters is as long as the size asks for. `sys` reads the list by the size, so it needs that. -/
set_option autoImplicit false
namespace Fat
variable {x : List UInt8} {b : UInt64}
theorem p4_app (x o : List UInt8) (a : UInt64) : ∃ (t : List UInt8), (p4 x o a = o ++ t) ∧ (t.length = 4) := ⟨be4 a.toNat, p4_eq x o a _ rfl, rfl⟩
theorem fin_shape (c : UInt64) (o : List UInt8) : (fin c x o = [0]) ∨ (fin c x o = o) := by
  unfold fin; split
  · exact .inl rfl
  · exact .inr rfl
/-- the list of the clusters: a refusal, a question, or one number for each of the `k` clusters -/
theorem fi_shape (n : Nat) : ∀ (c k : UInt64) (o : List UInt8), (fi n x b c k o = [0]) ∨ (∃ (r : UInt64), fi n x b c k o = p4 x (put [] 1) r) ∨ (∃ (t : List UInt8), (fi n x b c k o = o ++ t) ∧ (t.length = 4 * k.toNat) ∧ (k.toNat ≤ n)) := by
  induction n with
  | zero =>
    intro c k o; unfold fi; split
    · rename_i h; have h := eq_of_beq h; subst h; rcases fin_shape (x := x) c o with e | e
      · exact .inl e
      · exact .inr (.inr ⟨[], by rw [e, List.append_nil], rfl, by decide⟩)
    · exact .inl rfl
  | succ n ih =>
    intro c k o; unfold fi; split
    · rename_i h; have h := eq_of_beq h; subst h; rcases fin_shape (x := x) c o with e | e
      · exact .inl e
      · exact .inr (.inr ⟨[], by rw [e, List.append_nil], rfl, Nat.zero_le _⟩)
    · rename_i h; have k0 : k.toNat ≠ 0 := fun e => h (beq_iff_eq.2 (UInt64.toNat_inj.1 e))
      split
      · exact .inl rfl
      split
      · dsimp only; split
        · obtain ⟨t, e, l⟩ := p4_app x o (fst x b c)
          rcases ih (nx x b c >>> 2) (k - 1) (p4 x o (fst x b c)) with h | h | ⟨u, h, m1, m2⟩
          · exact .inl h
          · exact .inr (.inl h)
          · have kk : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; have := k.toNat_lt; omega
            exact .inr (.inr ⟨t ++ u, by rw [h, e, List.append_assoc], by rw [List.length_append, l, m1, kk]; omega, by omega⟩)
        · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inl rfl
/-- how many clusters of `per` sectors a file of `size` bytes has -/
def much (per size : Nat) : Nat := (size + per * 512 - 1) / (per * 512)
theorem m_shape (x : List UInt8) : (m x = [0]) ∨ (∃ (r : UInt64), m x = p4 x (put [] 1) r) ∨ (∃ (per size : UInt64) (t : List UInt8), (m x = p4 x (put (put [] 2) per) size ++ t) ∧ (t.length = 4 * much per.toNat size.toNat) ∧ (0 < per.toNat) ∧ (per.toNat < 256) ∧ (size.toNat < 2 ^ 32) ∧ (much per.toNat size.toNat ≤ 65536)) := by
  unfold m; dsimp only; split
  · exact .inr (.inl ⟨_, rfl⟩)
  split
  · exact .inl rfl
  · rename_i g; generalize sec x 0 = b at *
    have pl : (spc x b).toNat < 256 := rd_lt _ _
    have p0 : 0 < (spc x b).toNat := by
      refine Nat.pos_of_ne_zero fun e => g ?_; have e : spc x b = 0 := UInt64.toNat_inj.1 e
      unfold good; rw [e]; split <;> rfl
    split
    · generalize pa 256 x b 1 (l4 x (b + 44)) >>> 2 = p at *
      have sl : (l4 x (p + 28)).toNat < 2 ^ 32 := by rw [l4_nat, l2_nat, l2_nat]; have := rd_lt x (p + 28); have := rd_lt x (p + 28 + 1); have := rd_lt x (p + 28 + 2); have := rd_lt x (p + 28 + 2 + 1); omega
      split
      · rename_i z; have z := eq_of_beq z
        refine .inr (.inr ⟨spc x b, 0, [], by rw [List.append_nil], ?_, p0, pl, by decide, ?_⟩)
        · unfold much; simp only [UInt64.reduceToNat, List.length_nil]; rw [Nat.div_eq_of_lt (by omega)]
        · unfold much; simp only [UInt64.reduceToNat]; rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
      · have ek : ((l4 x (p + 28) + spc x b * 512 - 1) / (spc x b * 512)).toNat = much (spc x b).toNat (l4 x (p + 28)).toNat := by
          have e1 : (spc x b * 512).toNat = (spc x b).toNat * 512 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
          have e2 : (l4 x (p + 28) + spc x b * 512).toNat = (l4 x (p + 28)).toNat + (spc x b).toNat * 512 := by rw [UInt64.toNat_add, e1]; omega
          rw [UInt64.toNat_div, UInt64.toNat_sub, e2, e1]; simp only [UInt64.reduceToNat]; unfold much; congr 1; omega
        rcases fi_shape (x := x) (b := b) 65536 (clu x p) ((l4 x (p + 28) + spc x b * 512 - 1) / (spc x b * 512)) (p4 x (put (put [] 2) (spc x b)) (l4 x (p + 28))) with h | h | ⟨t, h, h1, h2⟩
        · exact .inl h
        · exact .inr (.inl h)
        · rw [ek] at h1 h2; exact .inr (.inr ⟨_, _, t, h, h1, p0, pl, sl, h2⟩)
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inl rfl
/-- an answer has at most 262150 bytes -/
theorem m_len (x : List UInt8) : (m x).length ≤ 262150 := by
  rcases m_shape x with h | ⟨r, h⟩ | ⟨per, size, t, h, h1, _, _, _, h2⟩
  · rw [h]; decide
  · rw [h]; obtain ⟨t, e, l⟩ := p4_app x (put [] 1) r; rw [e, List.length_append, l]; simp [put]
  · rw [h]; obtain ⟨u, e, l⟩ := p4_app x (put (put [] 2) per) size; rw [e]; simp only [List.length_append, l, h1, put, List.length_nil, List.length_cons]; omega
theorem flat_be4 (l : List Nat) : (l.flatMap be4).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [be4]; omega
theorem be4_inj {a c : Nat} {t u : List UInt8} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (h : be4 a ++ t = be4 c ++ u) : (a = c) ∧ (t = u) := by
  obtain ⟨e, r⟩ := List.append_inj h rfl; refine ⟨?_, r⟩
  simp only [be4, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat'] at e; omega
/-- **one start of `fat`**: it wants a new sector of the disk; or there is no such file; or it gives the file, and as many clusters as its size needs -/
theorem answer (D : Nat → List UInt8) (hD : ∀ (s : Nat), (D s).length = 512) (path : List (List UInt8)) (h0 : path ≠ []) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
    (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (hx : (ask D path read).length < 2 ^ 42) :
    (∃ (s : Nat), (m (ask D path read) = 1 :: be4 s) ∧ (s ∉ read) ∧ (s = 0 ∨ s < total D)) ∨ ((m (ask D path read) = [0]) ∧ (file D path = none)) ∨
    (∃ (per size : Nat) (l : List Nat), (m (ask D path read) = 2 :: .ofNat per :: (be4 size ++ l.flatMap be4)) ∧ (0 < per) ∧ (per ≤ 128) ∧ (size < 2 ^ 32) ∧ (∀ s ∈ l, s + per ≤ total D) ∧ (l.length = much per size) ∧
      (file D path = some ((l.flatMap fun s => (List.range' s per).flatMap D).take size))) := by
  rcases step_eq D hD path h0 hp hl read hr hx with h | h | ⟨per, size, l, h, h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨per, size, l, h, ?_⟩)
    rcases m_shape (ask D path read) with g | ⟨r, g⟩ | ⟨per', size', t, g, g1, g2, g3, g4, _⟩
    · rw [h] at g; simp at g
    · rw [h, p4_eq _ _ _ _ rfl] at g; exact absurd (List.cons.inj g).1 (by decide)
    · rw [h, p4_eq _ _ _ _ rfl] at g
      have g := (List.cons.inj g).2; have ep := (List.cons.inj g).1; have g := (List.cons.inj g).2
      simp only [List.nil_append, List.append_eq] at g
      have ep : per = per'.toNat := by have e : (UInt8.ofNat per).toNat = per'.toUInt8.toNat := congrArg _ ep; rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8] at e; omega
      obtain ⟨e1, e2⟩ := be4_inj h2 g4 g; have q := congrArg List.length e2; rw [flat_be4, g1, ← ep, ← e1] at q
      exact ⟨by omega, h1, h2, h3, by omega, h4⟩
/-- nothing was read yet: the first sector is wanted -/
theorem m_first (D : Nat → List UInt8) {a : List UInt8} (ha : a.length = 11) : m (ask D [a] []) = 1 :: be4 0 := by
  have e : ask D [a] [] = 1 :: a := by simp [ask]
  have h : hd (1 :: a) = 12 := by unfold hd rd; simp
  have z : sec (1 :: a) 0 = 0 := by
    have l : ¬ ((12 : UInt64) < len (1 :: a)) := by
      rw [UInt64.lt_iff_toNat_lt]; unfold len; simp [ha]
    unfold sec; rw [h]; generalize len' (1 :: a) = n
    cases n with
    | zero => rfl
    | succ n => unfold at'; exact if_neg l
  rw [e]; unfold m; dsimp only; rw [z]; rfl
/-- a volume without a sector has no file -/
theorem file_none {D : Nat → List UInt8} {path : List (List UInt8)} (h : total D = 0) : file D path = none := by
  unfold total at h
  have v : vol (D 0) = none := by unfold vol; dsimp only; rw [if_neg (by rw [h]; omega)]
  unfold file; rw [v]; rfl
end Fat
