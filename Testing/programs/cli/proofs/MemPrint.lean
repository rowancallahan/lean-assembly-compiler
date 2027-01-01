-- uses: MemTidy
/-! ### The output, and values that wait -/
theorem outAt_eq (l : List UInt8) : ∀ (n : Nat) (i e : UInt64) (h : Buf) (o : Bytes), Str h i e l → l.length ≤ n → outAt n h i e o = o ++ l := by
  induction l with
  | nil => intro n i e h o s _; cases n <;> simp [outAt, s.nil.2]
  | cons c l ih =>
    intro n i e h o s hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := s.cons
    rw [outAt, if_pos h1, h2, ih n _ _ _ _ h3 (by simpa using hn)]; simp [put]
theorem outNum_eq (n : Nat) : ∀ (k : UInt64) (o : Bytes), k.toNat < 10 ^ n → 0 < n → outNum n k o = o ++ digits k.toNat := by
  induction n with
  | zero => intro k o _ h; exact absurd h (by decide)
  | succ n ih =>
    intro k o hk _
    rw [outNum, digits]
    by_cases q : k < 10
    · have q' : k.toNat < 10 := by simpa [lt64] using q
      rw [if_pos q, if_pos q', put]
      congr 2; apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_add]; simp at q' ⊢ <;> omega
    · have q' : ¬ k.toNat < 10 := by simpa [lt64] using q
      have kd : (k / 10).toNat = k.toNat / 10 := by rw [UInt64.toNat_div]; rfl
      have n0 : 0 < n := by rcases Nat.eq_zero_or_pos n with z | z; subst z; omega; exact z
      rw [if_neg q, if_neg q', ih _ _ (by rw [kd]; exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hk; exact hk)) n0, kd, put, List.append_assoc]
      congr 3; apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mod]; simp <;> omega
theorem outVal_eq {c s k a b x} (L : Laid c s) (V : (k = 0 ∧ x = .none) ∨ IsV s k a b x) (o : Bytes) : outVal s.h k a b o = o ++ x.text := by
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have hs := L.hsize
  rw [outVal, hn]
  rcases V with ⟨rfl, rfl⟩ | V
  · rw [if_pos (by decide)]; exact (List.append_nil _).symm
  cases x with
  | none => rw [show k = 1 from V, if_pos (by decide)]; exact (List.append_nil _).symm
  | str w => obtain ⟨rfl, V, _⟩ := V; rw [if_neg (by decide), if_neg (by decide)]; exact outAt_eq w n a b s.h o V (by have := V.le; omega)
  | field w => obtain ⟨rfl, V, _⟩ := V; rw [if_neg (by decide), if_neg (by decide)]; exact outAt_eq w n a b s.h o V (by have := V.le; omega)
  | num k' =>
    obtain ⟨rfl, V⟩ := V
    have sz := size_eq V
    rw [if_neg (by decide), if_pos (by decide), neg_test V]
    rw [size53, neg_test V] at sz
    show _ = o ++ intText k'
    rw [intText]
    have lim : ∀ u : UInt64, u.toNat < 10 ^ 20 := fun u => Nat.lt_trans (UInt64.toNat_lt u) (by decide)
    by_cases q : k' < 0
    · rw [if_pos (by simpa using q)] at sz ⊢; rw [if_pos q, outNum_eq 20 _ _ (lim _) (by decide), sz]; simp [put]
    · rw [if_neg (by simpa using q)] at sz ⊢; rw [if_neg q, outNum_eq 20 _ _ (lim _) (by decide), sz]
theorem outName_eq {c s st} (S : State c s st) (i : UInt64) {x : Bytes} (i0 : 0 < i.toNat) (h : c.names[i.toNat]? = some x) (i12 : i.toNat < 12) (o : Bytes) : outName s.v s.h i o = o ++ (st.val x).text := by
  have L := S.laid
  have few := names_few L; have kl := (L.name h).1
  have c0 := name_cell kl few.1 0 (by decide); have c1 := name_cell kl few.1 1 (by decide); have c2 := name_cell kl few.1 2 (by decide)
  rw [show i * 3 + 12 + 0 = i * 3 + 12 by simp] at c0
  rw [outName]
  rw [bget_at' s _ _ c0, bget_at' s _ _ c1, bget_at' s _ _ c2]
  have k5 : s.at (12 + 3 * i.toNat) ≠ 5 := fun e => by have := (S.arrays.kinds _ _ i0 h).1; rw [S.plain h i12, e] at this; exact absurd this (by decide)
  exact outVal_eq L ((S.vars _ _ i0 h).imp (fun z => ⟨z.1.resolve_right k5, z.2⟩) id) o
/-- values that wait: four numbers each, the last one says where the next one is -/
def Wait (s : Mem) : List Val → UInt64 → Prop
  | [], j => j = 0
  | x :: xs, j => xs.length < j.toNat ∧ j.toNat + 4 ≤ s.p ∧ IsV s (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2)) x ∧ Wait s xs (bget s.h (j + 3))
theorem Wait.grow {c s s'} (L : Laid c s) (g : Grow s s') : ∀ (xs : List Val) (j : UInt64), Wait s xs j → Wait s' xs j
  | [], _, h => h
  | x :: xs, j, ⟨h0, h1, h2, h3⟩ => by
    have pl := L.p_le
    obtain ⟨j1, j2, j3⟩ := add3 (t := j) (by omega)
    refine ⟨h0, by have := g.up; omega, ?_, ?_⟩
    · rw [g.keep.get j (.inl (by omega)), g.keep.get (j + 1) (.inl (by omega)), g.keep.get (j + 2) (.inl (by omega))]; exact h2.grow L g
    · rw [g.keep.get (j + 3) (.inl (by omega))]; exact h3.grow L g
theorem outList_eq {c s st} (S : State c s st) (xs : List Val) : ∀ (n : Nat) (j : UInt64) (o : Bytes), Wait s xs j → xs.length < n → outList n s.v s.h j o = o ++ joined (st.val (txt "OFS")).text (xs.map Val.text) := by
  have nm := ofs_name
  induction xs with
  | nil =>
    intro n j o h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [outList, if_pos (by simpa using (show j = 0 from h))]; exact (List.append_nil _).symm
  | cons x xs ih =>
    intro n j o ⟨h0, h1, h2, h3⟩ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [outList, if_neg (by simp only [beq_iff_eq]; intro e; rw [e] at h0; exact absurd h0 (Nat.not_lt_zero _))]; dsimp only
    rw [outVal_eq S.laid (.inr h2)]
    cases xs with
    | nil => rw [if_pos (by simpa using (show bget s.h (j + 3) = 0 from h3))]; rfl
    | cons y ys =>
      rw [if_neg (by simp only [beq_iff_eq]; intro e; have := h3.1; rw [e] at this; exact absurd this (Nat.not_lt_zero _)), ih n _ _ h3 (by simpa using hn),
        outName_eq S 4 (by decide) (by rw [S.laid.names12 (by decide)]; exact nm.1) (by decide)]
      show _ = o ++ (x.text ++ _ ++ _); simp
theorem Wait.length {s} : ∀ (xs : List Val) (j : UInt64), Wait s xs j → xs.length ≤ s.p
  | [], _, _ => Nat.zero_le _
  | _ :: _, _, h => by have := h.1; have := h.2.1; simp only [List.length_cons]; omega
/-- one value more waits -/
theorem waitR_eq {c s st k a b x xs j} (S : State c s st) (V : IsV s k a b x) (W : Wait s xs j) : Sim c (waitR s k a b j) (.ok (x :: xs, st)) (fun s' _ a _ l => Grow s s' ∧ Wait s' l a) := by
  have L := S.laid; have hs := L.hsize; have tp := L.top; have low := L.low; have ll := L.low_le; have hf := L.half
  rw [waitR, hasRoom_eq L]
  by_cases rm : s.p + (4 : UInt64).toNat < (s.at 1).toNat
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Sim.full _
  rw [if_neg (by simpa using rm), bget_at' s 0 0 rfl]; dsimp only
  simp only [UInt64.reduceToNat] at rm; unfold Mem.p at rm hf
  obtain ⟨t1, t2, t3⟩ := add3 (t := s.at 0) (by omega)
  have t4 : (s.at 0 + 4).toNat = (s.at 0).toNat + 4 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  obtain ⟨k0, c0, c1, c2⟩ := put3_eq s.h (s.at 0) k a b (by omega) (by omega)
  have k3 := bset_keep (put3 s.h (s.at 0) k a b) (s.at 0 + 3) j
  have c3 := bset_get (put3 s.h (s.at 0) k a b) (s.at 0 + 3) j (by rw [k0.1]; omega)
  rw [t3] at k3
  have K : Keep s.h (bset (put3 s.h (s.at 0) k a b) (s.at 0 + 3) j) s.p 2000000 := (k0.trans k3).wide _ _ (by unfold Mem.p; omega) (by omega)
  obtain ⟨S1, g1⟩ := S.more K (t := s.at 0 + 4) (by unfold Mem.p; omega) (by omega)
  have len : xs.length < (s.at 0).toNat := by
    cases xs with
    | nil => simp; omega
    | cons y ys => have h1 := W.1; have h2 := W.2.1; unfold Mem.p at h2; simp only [List.length_cons]; omega
  refine Sim.ok rfl S1 ⟨g1, len, ?_, ?_, ?_⟩
  · have : (heapTo s.v (bset (put3 s.h (s.at 0) k a b) (s.at 0 + 3) j) s.o (s.at 0 + 4)).p = (s.at 0 + 4).toNat := by
      unfold Mem.p; rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; have := L.vsize; omega)]; rfl
    rw [this]; omega
  · show IsV _ (bget (bset _ _ _) _) (bget (bset _ _ _) _) (bget (bset _ _ _) _) x
    rw [k3.get _ (.inl (by omega)), k3.get _ (.inl (by omega)), k3.get _ (.inl (by omega))]
    unfold bget; rw [t1, t2, c0, c1, c2]; exact V.grow L g1
  · show Wait _ xs (bget (bset _ _ _) _); rw [c3]; exact W.grow L g1
/-- only the output changes -/
theorem State.print {c s st} (S : State c s st) (o : Bytes) : State c { v := s.v, h := s.h, o := s.o ++ o } { st with out := st.out ++ o } :=
  ⟨⟨S.laid.hsize, S.laid.cached, S.laid.few, S.laid.named, S.laid.low, S.laid.mid, S.laid.half, S.laid.flags, S.laid.consts, S.laid.zero⟩, S.vars, S.arrays.keep S.laid ⟨Keep.refl _ _ _, ⟨rfl, rfl, rfl⟩, Nat.le_refl _⟩ (fun _ _ _ => rfl), S.count, S.fields, S.line, by show s.o ++ o = st.out ++ o; rw [S.out], S.status, S.open'⟩
theorem doneR_eq {c s st o o'} (S : State c s st) (e : o' = s.o ++ o) : Sim c (doneR s.v s.h o') (.ok ((), { st with out := st.out ++ o })) (fun _ k _ _ _ => k = 0) := by subst e; exact tidyUp_eq (S.print o)
/-- only the exit status changes -/
theorem State.exit {c s st a n} (S : State c s st) (h : IsNum a n) : State c (setCell s 6 (a % 256)) { st with status := (n % 256).natAbs } := by
  have L := S.laid
  have vl : 12 ≤ s.v.length := by have := L.vsize; omega
  have A : ∀ j, (setCell s 6 (a % 256)).at j = if 6 = j then a % 256 else s.at j := fun j => by rw [setCell, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have hh : (setCell s 6 (a % 256)).h = s.h := rfl
  have g : Grow s (setCell s 6 (a % 256)) := ⟨Keep.refl _ _ _, ⟨by rw [A]; rfl, by rw [A]; rfl, by rw [A]; rfl⟩, by unfold Mem.p; rw [A]; exact Nat.le_refl _⟩
  have p2 : (setCell s 6 (a % 256)).p = s.p := by unfold Mem.p; rw [A]; rfl
  have a6 : (a % 256).toNat = (n % 256).natAbs := by rw [UInt64.toNat_mod]; obtain ⟨h1, h2⟩ := h; simp only [UInt64.reduceToNat]; omega
  refine ⟨⟨L.hsize, L.cached.set _ _ (by simp only [UInt64.reduceToNat]; omega), by rw [setCell, bset_len]; exact L.few, L.named, by rw [A]; exact L.low, by rw [A]; exact L.mid, by rw [g.lo, p2, A, A]; exact L.half, by rw [A]; exact L.flags, L.consts, by rw [A]; exact L.zero⟩,
    fun j z j0 hz => ?_, S.arrays.keep L g (fun k _ _ => by rw [A, if_neg (by omega)]), by rw [A, A, p2, g.lo]; exact S.count, fun j z hz => ?_, ?_, S.out, by rw [A]; exact ⟨a6, by show (n % 256).natAbs < 256; omega⟩, fun j hj => ?_⟩
  · rw [A, A, A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact (S.vars j z j0 hz).imp id fun V => V.grow L g
  · rw [hh, A 3, if_neg (by decide)]; exact (S.fields j z hz).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line; rw [hh, A, A, A, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact ⟨w, h1, h2, h3.grow g⟩
  · rw [A, if_neg (by omega)]; exact S.open' j hj
