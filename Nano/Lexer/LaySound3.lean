/- Nano/Lexer/LaySound3: C's layout state steps = `LaySpec`'s (part 3: words (`s3`, `l18`, `l19`, `l20`), an arm `|`
(`l17`), the depth and ok writes, and the bounds `Bnd` of the spec's steps). -/
import Nano.Lexer.LaySound2
namespace LaySpec
open C

theorem take5 (x : List UInt8) (i : Nat) (h : i + 5 ≤ x.length) :
    (x.drop i).take 5 = [x.getD i 0, x.getD (i + 1) 0, x.getD (i + 2) 0, x.getD (i + 3) 0, x.getD (i + 4) 0] := by
  rw [LexSpec.drop_cons (by omega), LexSpec.drop_cons (by omega), LexSpec.drop_cons (by omega),
    LexSpec.drop_cons (by omega), LexSpec.drop_cons (by omega)]
  simp

theorem take4 (x : List UInt8) (i : Nat) (h : i + 4 ≤ x.length) :
    (x.drop i).take 4 = [x.getD i 0, x.getD (i + 1) 0, x.getD (i + 2) 0, x.getD (i + 3) 0] := by
  rw [LexSpec.drop_cons (by omega), LexSpec.drop_cons (by omega), LexSpec.drop_cons (by omega),
    LexSpec.drop_cons (by omega)]
  simp

theorem inc4 {i : UInt64} (h : i.toNat + 4 < 2 ^ 64) : (i + 4).toNat = i.toNat + 4 := inc 4 h (by omega)

theorem eqb (a n : UInt8) : (a = n) ↔ a.toNat = n.toNat := UInt8.toNat_inj.symm

theorem len_w (x : List UInt8) (i j : Nat) (hj : j ≤ x.length) : ((x.drop i).take (j - i)).length = j - i := by
  simp; omega

/-- an `if` on a conjunction as nested `if`s (the shape of C's byte-by-byte word tests) -/
theorem if_and {α : Type} {p q : Prop} [Decidable p] [Decidable q] (a b : α) :
    (if p ∧ q then a else b) = if p then (if q then a else b) else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `l18`: `match` (1), `with` (2) -/
theorem l18_eq (x : List UInt8) (i j : Nat) (hx : x.length < 2 ^ 32) (hij : i ≤ j) (hj : j ≤ x.length) :
    l18 x i.toUInt64 j.toUInt64 = if (x.drop i).take (j - i) = [109, 97, 116, 99, 104] then 1
      else if (x.drop i).take (j - i) = [119, 105, 116, 104] then 2 else 0 := by
  have ii : i.toUInt64.toNat = i := u64_of i (by omega)
  have i1 : (i.toUInt64 + 1).toNat = i + 1 := by rw [inc1 (by omega), ii]
  have i2 : (i.toUInt64 + 2).toNat = i + 2 := by rw [inc2 (by omega), ii]
  have i3 : (i.toUInt64 + 3).toNat = i + 3 := by rw [inc3 (by omega), ii]
  have i4 : (i.toUInt64 + 4).toNat = i + 4 := by rw [inc4 (by omega), ii]
  have dd : (j.toUInt64 - i.toUInt64).toNat = j - i := by rw [usub (by rw [ii, u64_of j (by omega)]; omega), ii, u64_of j (by omega)]
  have lw := len_w x i j hj
  unfold l18
  simp only [rdb, ub (j.toUInt64 - i.toUInt64), dd, ii, i1, i2, i3, i4, UInt64.reduceToNat]
  by_cases d5 : j - i = 5
  · have hw : (x.drop i).take (j - i) = [x.getD i 0, x.getD (i + 1) 0, x.getD (i + 2) 0, x.getD (i + 3) 0, x.getD (i + 4) 0] := by
      rw [d5]; exact take5 x i (by omega)
    have n4 : (x.drop i).take (j - i) ≠ [119, 105, 116, 104] := fun e => by rw [← lw, e] at d5; exact absurd d5 (by decide)
    rw [ite_eq_right n4, hw]
    simp only [d5, beq_self_eq_true, ite_true, List.cons.injEq, eqb, and_true, byte, UInt8.reduceToNat, beq_iff_eq, if_and]
  · by_cases d4 : j - i = 4
    · have hw : (x.drop i).take (j - i) = [x.getD i 0, x.getD (i + 1) 0, x.getD (i + 2) 0, x.getD (i + 3) 0] := by
        rw [d4]; exact take4 x i (by omega)
      have n5 : (x.drop i).take (j - i) ≠ [109, 97, 116, 99, 104] := fun e => d5 (by rw [← lw, e]; rfl)
      rw [ite_eq_right n5, hw]
      simp only [d4, beq_iff_eq, show ¬ (4 = 5) by decide, ite_false, ite_true, List.cons.injEq, eqb, and_true, byte,
        UInt8.reduceToNat, if_and]
    · have n5 : (x.drop i).take (j - i) ≠ [109, 97, 116, 99, 104] := fun e => d5 (by rw [← lw, e]; rfl)
      have n4 : (x.drop i).take (j - i) ≠ [119, 105, 116, 104] := fun e => d4 (by rw [← lw, e]; rfl)
      simp [d5, d4, n5, n4]

/-- a keyword tag of `s3` (`LexSpec.kwX`) names exactly one word -/
theorem kw_tag (w key : List UInt8) (v : UInt64) (hv : v ≠ 14) (hu : ∀ e ∈ LexSpec.kwX, e.2 = v → e.1 = key)
    (hk : LexSpec.kwX.lookup key = some v) : ((LexSpec.kwX.lookup w).getD 14 == v) = decide (w = key) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    cases hl : LexSpec.kwX.lookup w with
    | none => rw [hl] at h; exact absurd h.symm hv
    | some k =>
      rw [hl] at h; simp at h; subst h
      obtain ⟨e, he, h1, h2⟩ := LexSpec.lookup_key LexSpec.kwX w k hl
      rw [← h1]; exact hu e he h2
  · intro h; subst h; rw [hk]; rfl

theorem s3_w (x : List UInt8) (i j : Nat) (hx : x.length < 2 ^ 32) (hij : i ≤ j) (hj : j ≤ x.length) :
    s3 x i.toUInt64 j.toUInt64 = (LexSpec.kwX.lookup ((x.drop i).take (j - i))).getD 14 := by
  rw [LexSpec.s3_eq x _ _ hx (by rw [u64_of j (by omega)]; exact hj) (by rw [u64_of j (by omega), u64_of i (by omega)]; exact hij),
    u64_of j (by omega), u64_of i (by omega)]

theorem t1 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 1) = decide (w = LexSpec.DEF) :=
  kw_tag w _ 1 (by decide) (by decide) (by decide)
theorem t93 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 93) = decide (w = LexSpec.PRIV) :=
  kw_tag w _ 93 (by decide) (by decide) (by decide)
theorem t97 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 97) = decide (w = LexSpec.END) :=
  kw_tag w _ 97 (by decide) (by decide) (by decide)
theorem t92 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 92) = decide (w = LexSpec.NS) :=
  kw_tag w _ 92 (by decide) (by decide) (by decide)
theorem t98 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 98) = decide (w = LexSpec.SEC) :=
  kw_tag w _ 98 (by decide) (by decide) (by decide)
/-- tag 2 names `let` and `have` -/
theorem t2 (w : List UInt8) :
    ((LexSpec.kwX.lookup w).getD 14 == 2) = decide ((w = [108, 101, 116]) ∨ (w = [104, 97, 118, 101])) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    cases hl : LexSpec.kwX.lookup w with
    | none => rw [hl] at h; exact absurd h.symm (by decide)
    | some k =>
      rw [hl] at h; simp at h; subst h
      obtain ⟨e, he, h1, h2⟩ := LexSpec.lookup_key LexSpec.kwX w _ hl
      rw [← h1]
      exact (show ∀ e ∈ LexSpec.kwX, e.2 = 2 → (e.1 = [108, 101, 116]) ∨ (e.1 = [104, 97, 118, 101]) by decide) e he h2
  · rintro (h | h) <;> subst h <;> rfl
theorem t32 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 32) = decide (w = [105, 102]) :=
  kw_tag w _ 32 (by decide) (by decide) (by decide)
theorem t33 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 33) = decide (w = [116, 104, 101, 110]) :=
  kw_tag w _ 33 (by decide) (by decide) (by decide)
theorem t34 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 34) = decide (w = [101, 108, 115, 101]) :=
  kw_tag w _ 34 (by decide) (by decide) (by decide)

theorem len_l13 (h : Buf) (a t c : UInt64) : (l13 h a t c).length = h.length := by simp [l13, BufL.length_bset]
theorem len_l14 (h : Buf) (c : UInt64) : (l14 h c).length = h.length := by simp [l14, BufL.length_bset]
theorem len_l15 (h : Buf) (c : UInt64) : (l15 h c).length = h.length := by simp [l15, BufL.length_bset]
theorem len_l16 (h : Buf) (k c : UInt64) : (l16 h k c).length = h.length := by simp [l16, BufL.length_bset]

/-! ### bounds of the spec's steps -/

theorem Bnd_tok {s : St} {B : Nat} (Bd : Bnd s B) (a t : Bool) {c : Nat} (hc : c ≤ B) : Bnd (tok s a t c) B :=
  ⟨Bd.B32, hc, by simp only [tok]; split <;> omega, Bd.dcol, Bd.depth, Bd.len, Bd.ps⟩
theorem Bnd_op {s : St} {B : Nat} (Bd : Bnd s B) {k c : Nat} (hk : k ≤ 2) (hc : c ≤ B) : Bnd (opTok s k c) B :=
  ⟨Bd.B32, hc, hk, Bd.dcol, Bd.depth, Bd.len, Bd.ps⟩
theorem Bnd_hdr {s : St} {B : Nat} (Bd : Bnd s B) {c : Nat} (hc : c ≤ B) : Bnd (hdrTok s c) B :=
  ⟨Bd.B32, hc, by simp [hdrTok], by have := Bd.col; have := Bd.dcol; simp only [hdrTok]; split <;> omega,
    by simp [hdrTok], by simp [hdrTok], by simp [hdrTok]⟩
theorem Bnd_scope {s : St} {B : Nat} (Bd : Bnd s B) {c : Nat} (hc : c ≤ B) : Bnd (scopeTok s c) B :=
  ⟨Bd.B32, hc, by simp [scopeTok], by simp [scopeTok], by simp [scopeTok], by simp [scopeTok], by simp [scopeTok]⟩
theorem Bnd_push {s : St} {B : Nat} (Bd : Bnd s B) {d k c : Nat} (hd : d ≤ B) (hk : k ≤ 2) (hc : c ≤ B)
    (hl : s.ps.length + 1 ≤ B) : Bnd { s with ps := (d, k, c) :: s.ps } B :=
  ⟨Bd.B32, Bd.col, Bd.pk, Bd.dcol, Bd.depth, by simp; omega,
    fun e he => by simp at he; rcases he with rfl | he; exact ⟨hd, hk, hc⟩; exact Bd.ps e he⟩

/-! ### a word -/

/-- `l19` is `word` -/
theorem l19_eq (x : List UInt8) (i j : Nat) (hx : x.length < 2 ^ 32) (hij : i < j) (hj : j ≤ x.length) {h : Buf}
    {s : St} (E : Enc h s) (Bd : Bnd s i) (hl : h.length ≤ 9 + 4 * i) :
    Enc (l19 x i.toUInt64 j.toUInt64 h) (word x i j s) ∧ (l19 x i.toUInt64 j.toUInt64 h).length ≤ 9 + 4 * j ∧
      Bnd (word x i j s) j := by
  have hB : j < 2 ^ 32 := by omega
  have Bj : Bnd s j := Bnd_mono Bd (by omega) hB
  have Bc := Bd.col; have Bl := Bd.len; have Bdp := Bd.depth
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p1 : bget h 1 = bv s.bol := E.bol
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have hc : s.col.toUInt64 + (j.toUInt64 - i.toUInt64) = (s.col + (j - i)).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [U64.toNat_add _ _ (by rw [usub (by rw [u64_of i (by omega), u64_of j (by omega)]; omega)]; simp; omega),
      usub (by rw [u64_of i (by omega), u64_of j (by omega)]; omega)]
    simp; omega
  have Bw : s.col + (j - i) ≤ j := by omega
  have q18 := l18_eq x i j hx (by omega) hj
  have k3 := s3_w x i j hx (by omega) hj
  generalize hw : (x.drop i).take (j - i) = w at q18 k3
  unfold l19 l20 word
  simp only [k3, q18, p0, p1, p6, hc, hw, t1, t93, t97, t92, t98, t2, t32, t33, t34, bvb1]
  -- the six outcomes
  have O_hdr : Enc (l14 h (s.col + (j - i)).toUInt64) (hdrTok s (s.col + (j - i))) ∧
      (l14 h (s.col + (j - i)).toUInt64).length ≤ 9 + 4 * j ∧ Bnd (hdrTok s (s.col + (j - i))) j :=
    ⟨l14_eq E Bj _, by rw [len_l14]; omega, Bnd_hdr Bj Bw⟩
  have O_sc : Enc (l15 h (s.col + (j - i)).toUInt64) (scopeTok s (s.col + (j - i))) ∧
      (l15 h (s.col + (j - i)).toUInt64).length ≤ 9 + 4 * j ∧ Bnd (scopeTok s (s.col + (j - i))) j :=
    ⟨l15_eq E _, by rw [len_l15]; omega, Bnd_scope Bj Bw⟩
  have O_kw : Enc (l13 h 0 0 (s.col + (j - i)).toUInt64) (tok s false false (s.col + (j - i))) ∧
      (l13 h 0 0 (s.col + (j - i)).toUInt64).length ≤ 9 + 4 * j ∧ Bnd (tok s false false (s.col + (j - i))) j :=
    ⟨l13_eq E Bj false false _, by rw [len_l13]; omega, Bnd_tok Bj false false Bw⟩
  have O_id : Enc (l13 h 1 1 (s.col + (j - i)).toUInt64) (tok s true true (s.col + (j - i))) ∧
      (l13 h 1 1 (s.col + (j - i)).toUInt64).length ≤ 9 + 4 * j ∧ Bnd (tok s true true (s.col + (j - i))) j :=
    ⟨l13_eq E Bj true true _, by rw [len_l13]; omega, Bnd_tok Bj true true Bw⟩
  have O_push : ∀ (k c : Nat), k ≤ 2 → c ≤ i →
      Enc (l6 (l13 h 0 0 (s.col + (j - i)).toUInt64) s.depth.toUInt64 k.toUInt64 c.toUInt64)
        { tok s false false (s.col + (j - i)) with ps := (s.depth, k, c) :: s.ps } ∧
      (l6 (l13 h 0 0 (s.col + (j - i)).toUInt64) s.depth.toUInt64 k.toUInt64 c.toUInt64).length ≤ 9 + 4 * j ∧
      Bnd { tok s false false (s.col + (j - i)) with ps := (s.depth, k, c) :: s.ps } j := by
    intro k c hk hc'
    have Et := l13_eq E Bj false false (s.col + (j - i))
    have Bt := Bnd_tok Bj false false Bw
    have tps : (tok s false false (s.col + (j - i))).ps = s.ps := rfl
    obtain ⟨E2, L2⟩ := l6_eq Et Bt (by rw [len_l13]; omega) s.depth k c (by omega) hk (by omega) (by rw [tps]; omega)
    exact ⟨E2, L2, Bnd_push Bt (by omega) hk (by omega) (by rw [tps]; omega)⟩
  have O_m := O_push 0 0 (by omega) (by omega)
  have O_l := O_push 2 s.col (by omega) Bc
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at O_m
  rw [show (2 : Nat).toUInt64 = 2 from rfl] at O_l
  -- case analysis on the word, in the spec's order
  by_cases a1 : w = LexSpec.DEF
  · subst a1; simpa using O_hdr
  by_cases a2 : w = LexSpec.PRIV
  · subst a2; simpa using O_hdr
  simp only [a1, a2, decide_false, Bool.false_eq_true, ite_false, false_or]
  by_cases bl : s.bol = true
  · simp only [bl, ite_true, true_and]
    by_cases b1 : w = LexSpec.END
    · subst b1; simpa using O_sc
    by_cases b2 : w = LexSpec.NS
    · subst b2; simpa using O_sc
    by_cases b3 : w = LexSpec.SEC
    · subst b3; simpa using O_sc
    simp only [b1, b2, b3, decide_false, Bool.false_eq_true, ite_false, or_self, ite_false]
    by_cases m1 : w = [109, 97, 116, 99, 104]
    · subst m1; simpa using O_m
    by_cases l1 : w = [108, 101, 116]
    · subst l1; simpa using O_l
    by_cases l2 : w = [104, 97, 118, 101]
    · subst l2; simpa using O_l
    by_cases f1 : w = [105, 102]
    · subst f1; simpa using O_kw
    by_cases f2 : w = [116, 104, 101, 110]
    · subst f2; simpa using O_kw
    by_cases f3 : w = [101, 108, 115, 101]
    · subst f3; simpa using O_kw
    by_cases f4 : w = [119, 105, 116, 104]
    · subst f4; simpa using O_kw
    simp only [m1, l1, l2, f1, f2, f3, f4, decide_false, Bool.false_eq_true, ite_false, or_self]
    simpa using O_id
  · simp only [bl, Bool.false_eq_true, false_and, ite_false]
    by_cases m1 : w = [109, 97, 116, 99, 104]
    · subst m1; simpa using O_m
    by_cases l1 : w = [108, 101, 116]
    · subst l1; simpa using O_l
    by_cases l2 : w = [104, 97, 118, 101]
    · subst l2; simpa using O_l
    by_cases f1 : w = [105, 102]
    · subst f1; simpa using O_kw
    by_cases f2 : w = [116, 104, 101, 110]
    · subst f2; simpa using O_kw
    by_cases f3 : w = [101, 108, 115, 101]
    · subst f3; simpa using O_kw
    by_cases f4 : w = [119, 105, 116, 104]
    · subst f4; simpa using O_kw
    simp only [m1, l1, l2, f1, f2, f3, f4, decide_false, Bool.false_eq_true, ite_false, or_self]
    simpa using O_id


/-! ### scalar writes -/

theorem Enc_ok0 {h : Buf} {s : St} (E : Enc h s) : Enc (bset h 7 0) { s with ok := false } := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e6 := E.depth; have e8 := E.sp
  apply Enc_of (s' := { s with ok := false }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

theorem Enc_depth {h : Buf} {s : St} (E : Enc h s) (v : Nat) : Enc (bset h 6 v.toUInt64) { s with depth := v } := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e7 := E.ok; have e8 := E.sp
  apply Enc_of (s' := { s with depth := v }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

/-- writes of the column, the line-start flag and `adj := false` (whitespace and comments) -/
theorem Enc_ws {h : Buf} {s : St} (E : Enc h s) (c : Nat) (b : Bool) :
    Enc (bset (bset (bset h 0 c.toUInt64) 1 (bv b)) 3 0) { s with col := c, bol := b, adj := false } := by
  have L := len9 E
  have e2 := E.pk; have e4 := E.hdr; have e5 := E.dcol; have e6 := E.depth; have e7 := E.ok; have e8 := E.sp
  apply Enc_of (s' := { s with col := c, bol := b, adj := false }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

theorem Enc_ws' {h : Buf} {s : St} (E : Enc h s) (c : Nat) (b : Bool) (v : UInt64) (hv : v = bv b) :
    Enc (bset (bset (bset h 0 c.toUInt64) 1 v) 3 0) { s with col := c, bol := b, adj := false } := by
  subst hv; exact Enc_ws E c b

theorem Enc_sp {h : Buf} {s : St} (E : Enc h s) (c : Nat) :
    Enc (bset (bset h 0 c.toUInt64) 3 0) { s with col := c, adj := false } := by
  have L := len9 E
  have e1 := E.bol; have e2 := E.pk; have e4 := E.hdr; have e5 := E.dcol; have e6 := E.depth; have e7 := E.ok
  have e8 := E.sp
  apply Enc_of (s' := { s with col := c, adj := false }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

theorem Enc_adj {h : Buf} {s : St} (E : Enc h s) : Enc (bset h 3 0) { s with adj := false } := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e4 := E.hdr; have e5 := E.dcol; have e6 := E.depth
  have e7 := E.ok; have e8 := E.sp
  apply Enc_of (s' := { s with adj := false }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

/-! ### an arm `|` -/

theorem Bnd_bar {s : St} {B : Nat} (Bd : Bnd s B) (hc : s.col + 1 ≤ B) (hl : s.ps.length + 1 ≤ B) : Bnd (bar s) B := by
  have Bo := Bnd_op Bd (k := 0) (c := s.col + 1) (by omega) hc
  have hd := Bd.depth
  have pushB : Bnd { opTok s 0 (s.col + 1) with ps := (s.depth, 1, s.col) :: s.ps } B :=
    Bnd_push Bo (s := opTok s 0 (s.col + 1)) hd (by omega) (by omega) hl
  unfold bar
  cases hp : s.ps with
  | nil => rw [hp] at pushB; exact pushB
  | cons e r =>
    obtain ⟨d, k, c⟩ := e
    rw [hp] at pushB
    have he := Bd.ps (d, k, c) (by rw [hp]; simp); simp only at he
    have hr : r.length + 1 ≤ B := by have := Bd.len; rw [hp] at this; simp at this; omega
    simp only
    split
    · split
      · exact ⟨Bo.B32, Bo.col, Bo.pk, Bo.dcol, Bo.depth, by simp; omega,
          fun e' he' => by
            simp at he'; rcases he' with rfl | he'
            · exact ⟨he.1, by simp, by simp; have := Bd.col; omega⟩
            · exact Bd.ps e' (by rw [hp]; simp [he'])⟩
      · split
        · exact ⟨Bo.B32, Bo.col, Bo.pk, Bo.dcol, Bo.depth, Bo.len, Bo.ps⟩
        · exact pushB
    · exact pushB

/-- `l17` is `bar` -/
theorem l17_eq {h : Buf} {s : St} {i : Nat} (E : Enc h s) (Bd : Bnd s i) (hi : i + 1 < 2 ^ 32) (hl : h.length ≤ 9 + 4 * i) :
    Enc (l17 h) (bar s) ∧ (l17 h).length ≤ 9 + 4 * (i + 1) := by
  have B1 : Bnd s (i + 1) := Bnd_mono Bd (by omega) hi
  have Bc := Bd.col; have Bl := Bd.len; have Bdp := Bd.depth
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  have c1 : s.col.toUInt64 + 1 = (s.col + 1).toUInt64 := by
    apply UInt64.toNat_inj.1; rw [inc1 (by rw [u64_of _ (by omega)]; omega), u64_of _ (by omega), u64_of _ (by omega)]
  have Eg := l16_eq E Bd 0 (s.col + 1)
  have Bo := Bnd_op B1 (k := 0) (by omega) (show s.col + 1 ≤ i + 1 by omega)
  have Lg := len_l16 h 0 (s.col + 1).toUInt64
  rw [show (0 : Nat).toUInt64 = 0 from rfl] at Eg
  have push : Enc (l6 (l16 h 0 (s.col + 1).toUInt64) s.depth.toUInt64 1 s.col.toUInt64)
      { opTok s 0 (s.col + 1) with ps := (s.depth, 1, s.col) :: s.ps } ∧
      (l6 (l16 h 0 (s.col + 1).toUInt64) s.depth.toUInt64 1 s.col.toUInt64).length ≤ 9 + 4 * (i + 1) :=
    l6_eq Eg Bo (by rw [Lg]; omega) s.depth 1 s.col (by omega) (by omega) (by omega) (by simp [opTok]; omega)
  unfold l17 bar
  simp only [p0, p6, p8, c1]
  cases hp : s.ps with
  | nil => simp only [List.length_nil]; simpa [hp] using push
  | cons e r =>
    obtain ⟨d, k, c⟩ := e
    obtain ⟨t5, t6, t7, -⟩ := top_eq E Bd hp
    have z := sp_ne0 Bd hp
    rw [hp] at t5 t6 t7 z push
    have hr : r.length + 1 ≤ i := by have := Bd.len; rw [hp] at this; simp at this; omega
    have he := Bd.ps (d, k, c) (by rw [hp]; simp); simp only at he
    have db : (d.toUInt64 == s.depth.toUInt64) = (d == s.depth) := nbeq (by omega) (by omega)
    have k0 : (k.toUInt64 == 0) = (k == 0) := nbeq (b := 0) (by omega) (by omega)
    have k1 : (k.toUInt64 == 1) = (k == 1) := nbeq (b := 1) (by omega) (by omega)
    have cl : (s.col.toUInt64 < c.toUInt64) ↔ s.col < c := U64.toU_lt _ _ (by omega) (by omega)
    simp only [z, Bool.false_eq_true, ite_false, t5, t6, t7, db, k0, k1, cl]
    by_cases dd : d = s.depth
    · subst dd; simp only [beq_self_eq_true, ite_true]
      by_cases kk : k = 0
      · subst kk; simp only [beq_self_eq_true, ite_true]
        have hl' : ((s.depth, 0, c) :: r).length.toUInt64 - 1 = r.length.toUInt64 := by
          apply UInt64.toNat_inj.1; rw [usub (by rw [u64_of _ (by simp; omega)]; simp), u64_of _ (by simp; omega),
            u64_of _ (by omega)]; simp
        rw [hl']
        have Es := Enc_suffix Eg (pre := [(s.depth, 0, c)]) (r := r) (by simp [opTok, hp])
        have Bs := Bnd_suffix Bo (pre := [(s.depth, 0, c)]) (r := r) (by simp [opTok, hp])
        obtain ⟨E2, L2⟩ := l6_eq Es Bs (by rw [BufL.length_bset, Lg]; omega) s.depth 1 s.col (by omega) (by omega) (by omega)
          (by have := Bd.len; rw [hp] at this; simp at this; simp only; omega)
        exact ⟨E2, L2⟩
      · simp only [show (k == 0) = false from by simp [kk], Bool.false_eq_true, ite_false]
        by_cases kk1 : k = 1
        · subst kk1; simp only [beq_self_eq_true, ite_true]
          by_cases lt : s.col < c
          · simp only [lt, ite_true]
            have := Enc_ok0 Eg
            refine ⟨?_, by rw [BufL.length_bset, Lg]; omega⟩
            have e : ({ opTok s 0 (s.col + 1) with ok := (opTok s 0 (s.col + 1)).ok && decide (c ≤ s.col) } : St) =
                { opTok s 0 (s.col + 1) with ok := false } := by
              have hcl : ¬ c ≤ s.col := by omega
              simp only [hcl, decide_false, Bool.and_false]
            rw [e]; exact this
          · simp only [lt, ite_false]
            have e : ({ opTok s 0 (s.col + 1) with ok := (opTok s 0 (s.col + 1)).ok && decide (c ≤ s.col) } : St) =
                opTok s 0 (s.col + 1) := by
              have hcl : c ≤ s.col := by omega
              simp only [hcl, decide_true, Bool.and_true]
            rw [e]; exact ⟨Eg, by rw [Lg]; omega⟩
        · simp only [show (k == 1) = false from by simp [kk1], Bool.false_eq_true, ite_false]; exact push
    · simp only [show (d == s.depth) = false from by simp [dd], Bool.false_eq_true, ite_false]; exact push

end LaySpec
