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
theorem t87 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 105) = decide (w = LexSpec.STRUCT) :=
  kw_tag w _ 105 (by decide) (by decide) (by decide)
theorem t107 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 107) = decide (w = LexSpec.INDU) :=
  kw_tag w _ 107 (by decide) (by decide) (by decide)
theorem t116 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 116) = decide (w = LexSpec.DERIV) :=
  kw_tag w _ 116 (by decide) (by decide) (by decide)
theorem t88 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 106) = decide (w = [119, 104, 101, 114, 101]) :=
  kw_tag w _ 106 (by decide) (by decide) (by decide)
theorem tU8 (w : List UInt8) : ((LexSpec.kwX.lookup w).getD 14 == 38) = decide (w = [85, 73, 110, 116, 56]) :=
  kw_tag w _ 38 (by decide) (by decide) (by decide)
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
theorem Bnd_op {s : St} {B : Nat} (Bd : Bnd s B) {k c : Nat} (hk : k ≤ 3) (hc : c ≤ B) : Bnd (opTok s k c) B :=
  ⟨Bd.B32, hc, Nat.le_trans hk (by decide), Bd.dcol, Bd.depth, Bd.len, Bd.ps⟩
theorem Bnd_hdr {s : St} {B : Nat} (Bd : Bnd s B) {c : Nat} (hc : c ≤ B) : Bnd (hdrTok s c) B :=
  ⟨Bd.B32, hc, by simp [hdrTok], by have := Bd.col; have := Bd.dcol; simp only [hdrTok]; split <;> omega,
    by simp [hdrTok], by simp [hdrTok], by simp [hdrTok]⟩
theorem Bnd_scope {s : St} {B : Nat} (Bd : Bnd s B) {c : Nat} (hc : c ≤ B) : Bnd (scopeTok s c) B :=
  ⟨Bd.B32, hc, by simp [scopeTok], by simp [scopeTok], by simp [scopeTok], by simp [scopeTok], by simp [scopeTok]⟩
theorem Bnd_push {s : St} {B : Nat} (Bd : Bnd s B) {d k c : Nat} (hd : d ≤ B) (hk : k ≤ 3) (hc : c ≤ B)
    (hl : s.ps.length + 1 ≤ B) : Bnd { s with ps := (d, k, c) :: s.ps } B :=
  ⟨Bd.B32, Bd.col, Bd.pk, Bd.dcol, Bd.depth, by simp; omega,
    fun e he => by simp at he; rcases he with rfl | he; exact ⟨hd, hk, hc⟩; exact Bd.ps e he⟩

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

theorem Enc_pk {h : Buf} {s : St} (E : Enc h s) (v : Nat) : Enc (bset h 2 v.toUInt64) { s with pk := v } := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol; have e6 := E.depth
  have e7 := E.ok; have e8 := E.sp
  apply Enc_of (s' := { s with pk := v }) E rfl (by simp [BufL.length_bset])
  · intro n hn; slots
    all_goals first | rfl | omega
  all_goals simp only; slots
  all_goals first | rfl | omega | assumption

theorem Bnd_pk {s : St} {B : Nat} (Bd : Bnd s B) {v : Nat} (h : v ≤ 4) : Bnd { s with pk := v } B :=
  ⟨Bd.B32, Bd.col, h, Bd.dcol, Bd.depth, Bd.len, Bd.ps⟩
theorem Bnd_okb {s : St} {B : Nat} (Bd : Bnd s B) (b : Bool) : Bnd { s with ok := b } B :=
  ⟨Bd.B32, Bd.col, Bd.pk, Bd.dcol, Bd.depth, Bd.len, Bd.ps⟩

/-! ### fields (F) -/

/-- `l29`: the scan is directly in a list of fields -/
theorem l29_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) : l29 h = bv (topFld s).isSome := by
  have hB := Bd.B32; have Bdp := Bd.depth
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  unfold l29 topFld; simp only [p6, p8]
  cases hp : s.ps with
  | nil => rfl
  | cons e r =>
    obtain ⟨d, k, c⟩ := e
    obtain ⟨t5, t6, -, -⟩ := top_eq E Bd hp
    have z := sp_ne0 Bd hp
    have he := Bd.ps (d, k, c) (by rw [hp]; simp); simp only at he
    rw [hp] at t5 t6 z
    have db : (d.toUInt64 == s.depth.toUInt64) = (d == s.depth) := nbeq (by omega) (by omega)
    have kb : (k.toUInt64 == 3) = (k == 3) := nbeq (b := 3) (by omega) (by omega)
    simp only [z, Bool.false_eq_true, ite_false, t5, t6, db, kb]
    cases d == s.depth <;> cases k == 3 <;> rfl

theorem topFld_some {s : St} {b : Nat} (h : topFld s = some b) : ∃ r, s.ps = (s.depth, 3, b) :: r := by
  unfold topFld at h
  split at h
  · rename_i d k c r hp
    split at h
    · rename_i q; simp at q; cases h; exact ⟨r, by rw [hp, q.1, q.2]⟩
    · cases h
  · cases h

theorem len_l30 (h : Buf) (c b : UInt64) : (l30 h c b).length = h.length := by
  unfold l30; simp only; split <;> simp [BufL.length_bset, len_l13]

/-- `l30` is `fldTok` -/
theorem l30_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (c : Nat) (hc : c ≤ B) (b : Bool) :
    Enc (l30 h c.toUInt64 (bv b)) (fldTok s c b) ∧ Bnd (fldTok s c b) B := by
  have E0 : Enc (bset h 2 0) { s with pk := 0 } := Enc_pk E 0
  have B0 := Bnd_pk Bd (v := 0) (by omega)
  have E1 : Enc (l13 (bset h 2 0) 1 1 c.toUInt64) (tok { s with pk := 0 } true true c) := l13_eq E0 B0 true true c
  have B1 := Bnd_tok B0 true true hc
  refine ⟨?_, Bnd_okb B1 _⟩
  unfold l30 fldTok; simp only [bvb0]
  cases b
  · simpa using Enc_ok0 E1
  · simpa using E1

/-- `l31` is `nameTok` -/
theorem l31_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (c : Nat) (hc : c ≤ B)
    (hl : h.length ≤ 9 + 4 * B) (hsp : s.ps.length < B) :
    Enc (l31 h c.toUInt64) (nameTok s c) ∧ (l31 h c.toUInt64).length ≤ 9 + 4 * B ∧ Bnd (nameTok s c) B := by
  have hB := Bd.B32; have Bdp := Bd.depth; have Bc := Bd.col; have Bdc := Bd.dcol; have Bpk := Bd.pk
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p2 : bget h 2 = s.pk.toUInt64 := E.pk
  have p5 : bget h 5 = s.dcol.toUInt64 := E.dcol
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  have k3 : (s.pk.toUInt64 == 3) = (s.pk == 3) := nbeq (b := 3) (by omega) (by omega)
  have k1 : (s.pk.toUInt64 == 1) = (s.pk == 1) := nbeq (b := 1) (by omega) (by omega)
  have d0 : (s.depth.toUInt64 == 0) = (s.depth == 0) := nbeq (b := 0) (by omega) (by omega)
  have O : Enc (l13 h 1 1 c.toUInt64) (tok s true true c) ∧ (l13 h 1 1 c.toUInt64).length ≤ 9 + 4 * B ∧
      Bnd (tok s true true c) B := ⟨l13_eq E Bd true true c, by rw [len_l13]; exact hl, Bnd_tok Bd true true hc⟩
  have F : ∀ b : Bool, Enc (l30 h c.toUInt64 (bv b)) (fldTok s c b) ∧ (l30 h c.toUInt64 (bv b)).length ≤ 9 + 4 * B ∧
      Bnd (fldTok s c b) B := fun b => ⟨(l30_eq E Bd c hc b).1, by rw [len_l30]; exact hl, (l30_eq E Bd c hc b).2⟩
  unfold l31 nameTok
  simp only [p0, p2, p5, p6, p8, l29_eq E Bd, bvb1, k3, k1, d0]
  cases ht : topFld s with
  | some b =>
    obtain ⟨r, hp⟩ := topFld_some ht
    obtain ⟨-, -, t7, -⟩ := top_eq E Bd hp
    have he := Bd.ps (s.depth, 3, b) (by rw [hp]; simp); simp only at he
    simp only [Option.isSome_some, ite_true, t7]
    by_cases a : s.pk = 3
    · have q : (if s.col.toUInt64 < b.toUInt64 then (0 : UInt64) else 1) = bv (decide (b ≤ s.col)) := by
        have : (s.col.toUInt64 < b.toUInt64) ↔ s.col < b := U64.toU_lt _ _ (by omega) (by omega)
        by_cases z : s.col < b
        · rw [ite_eq_left (this.2 z), show decide (b ≤ s.col) = false by simp; omega]; rfl
        · rw [ite_eq_right (fun e => z (this.1 e)), show decide (b ≤ s.col) = true by simp; omega]; rfl
      simp only [a, beq_self_eq_true, ite_true, q]; exact F _
    · simp only [beq_iff_eq, a, ite_false]
      by_cases a1 : s.pk = 1
      · by_cases z : s.depth = 0
        · have q : (if (s.col.toUInt64 == b.toUInt64) = true then (1 : UInt64) else 0) = bv (s.col == b) := by
            rw [nbeq (by omega) (by omega)]; rfl
          simp only [a1, z, ite_true, beq_self_eq_true, Bool.and_self]; simp only [beq_iff_eq] at q ⊢; rw [q]; exact F _
        · simpa [a1, z] using O
      · simpa [a1] using O
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases a : s.pk = 3
    · have q : (if (s.depth == 0) = true then (if s.col.toUInt64 < s.dcol.toUInt64 then (0 : UInt64) else 1) else 1) =
          bv (s.depth != 0 || decide (s.dcol ≤ s.col)) := by
        have : (s.col.toUInt64 < s.dcol.toUInt64) ↔ s.col < s.dcol := U64.toU_lt _ _ (by omega) (by omega)
        by_cases y : s.depth = 0
        · by_cases z : s.col < s.dcol
          · rw [ite_eq_left (by simp [y]), ite_eq_left (this.2 z), show decide (s.dcol ≤ s.col) = false by simp; omega]; simp [y, bv]
          · rw [ite_eq_left (by simp [y]), ite_eq_right (fun e => z (this.1 e)), show decide (s.dcol ≤ s.col) = true by simp; omega]; simp [bv]
        · rw [ite_eq_right (by simp [y])]; simp [y, bv]
      simp only [a, beq_self_eq_true, ite_true, q]
      obtain ⟨E1, L1, B1⟩ := F (s.depth != 0 || decide (s.dcol ≤ s.col))
      obtain ⟨E2, L2⟩ := l6_eq E1 B1 L1 s.depth 3 s.col Bdp (by omega) Bc hsp
      exact ⟨E2, L2, Bnd_push B1 Bdp (by omega) Bc hsp⟩
    · simp only [beq_iff_eq, a, ite_false]; exact O

/-- the word `with` -/
theorem with_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (c : Nat) (hc : c ≤ B)
    (hl : h.length ≤ 9 + 4 * B) :
    let g := if (l29 h == 1) = true then bset (bset (l13 h 0 0 c.toUInt64) 8 (bget h 8 - 1)) 2 3 else l13 h 0 0 c.toUInt64
    Enc g (withTok s c) ∧ g.length ≤ 9 + 4 * B ∧ Bnd (withTok s c) B := by
  have Et : Enc (l13 h 0 0 c.toUInt64) (tok s false false c) := l13_eq E Bd false false c
  have Bt := Bnd_tok Bd false false hc
  intro g
  have hg : g = if (l29 h == 1) = true then bset (bset (l13 h 0 0 c.toUInt64) 8 (bget h 8 - 1)) 2 3 else l13 h 0 0 c.toUInt64 := rfl
  rw [l29_eq E Bd, bvb1] at hg
  rw [hg]; unfold withTok
  cases ht : topFld s with
  | none => exact ⟨Et, by simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; rw [len_l13]; exact hl, Bt⟩
  | some b =>
    obtain ⟨r, hp⟩ := topFld_some ht
    have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
    have hm : s.ps.length.toUInt64 - 1 = r.length.toUInt64 := by
      apply UInt64.toNat_inj.1; have := Bd.B32
      have h2 := Bd.len; rw [hp] at h2 ⊢; simp at h2
      rw [usub (by simp; omega)]; simp; omega
    have hT : s.ps.tail = r := by rw [hp]; rfl
    simp only [Option.isSome_some, ite_true, p8, hm, hT]
    have E8 := Enc_suffix Et (pre := [(s.depth, 3, b)]) (r := r) (by show s.ps = _; rw [hp]; rfl)
    have B8 := Bnd_suffix Bt (pre := [(s.depth, 3, b)]) (r := r) (by show s.ps = _; rw [hp]; rfl)
    exact ⟨Enc_pk E8 3, by simp [BufL.length_bset, len_l13]; omega, Bnd_pk B8 (by omega)⟩

/-! ### a word -/
theorem sh8 (a : UInt8) (k : Nat) (hk : k ≤ 40) : (a.toUInt64 <<< k.toUInt64).toNat = a.toNat * 2 ^ k := by
  have ha := a.toNat_lt
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, show k.toUInt64.toNat % 64 = k by simp; omega, UInt8.toNat_toUInt64]
  apply Nat.mod_eq_of_lt
  calc a.toNat * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)
    _ ≤ 2 ^ 8 * 2 ^ 40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
    _ < 2 ^ 64 := by decide
theorem orS (x : UInt64) (a : UInt8) (k : Nat) (hk : k ≤ 40) (h : x.toNat < 2 ^ k) : (x ||| a.toUInt64 <<< k.toUInt64).toNat = x.toNat + a.toNat * 2 ^ k := by
  rw [UInt64.toNat_or, sh8 a k hk, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]; omega
/-- six bytes packed are the word `Option` -/
theorem optW (w : List UInt8) (h : w.length = 6) : (KwRes.pk w 0 == 121424789663823) = decide (w = [79, 112, 116, 105, 111, 110]) := by
  match w, h with
  | [a, b, c, d, e, f], _ =>
    have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt; have he := e.toNat_lt; have hf := f.toNat_lt
    have q0 : a.toUInt64.toNat = a.toNat := by simp
    have q1 := orS a.toUInt64 b 8 (by omega) (by omega)
    have q2 := orS _ c 16 (by omega) (by rw [q1]; omega)
    have q3 := orS _ d 24 (by omega) (by rw [q2]; omega)
    have q4 := orS _ e 32 (by omega) (by rw [q3]; omega)
    have q5 := orS _ f 40 (by omega) (by rw [q4]; omega)
    have hp : (KwRes.pk [a, b, c, d, e, f] 0).toNat = a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 + e.toNat * 2 ^ 32 + f.toNat * 2 ^ 40 := by
      rw [← q0, ← q1, ← q2, ← q3, ← q4, ← q5]
      simp [KwRes.pk, KwRes.g8]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hp]
    simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt64.reduceToNat, UInt8.reduceToNat]
    constructor
    · intro h; omega
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; rw [h1, h2, h3, h4, h5, h6]
/-- the test of `Option` in `l19` -/
theorem l19_opt (x : List UInt8) (i j : Nat) (hx : x.length < 2 ^ 32) (hij : i < j) (hj : j ≤ x.length) :
    ((if (s3 x i.toUInt64 j.toUInt64 == 14) = true then (if (j.toUInt64 - i.toUInt64 == 6) = true then s82 x i.toUInt64 j.toUInt64 else 0) else 0) == 121424789663823) =
      decide ((x.drop i).take (j - i) = [79, 112, 116, 105, 111, 110]) := by
  have ii : i.toUInt64.toNat = i := u64_of i (by omega)
  have jj : j.toUInt64.toNat = j := u64_of j (by omega)
  have lw := len_w x i j hj
  have dd : (j.toUInt64 - i.toUInt64 == 6) = (j - i == 6) := by rw [ub, usub (by rw [ii, jj]; omega), ii, jj]; rfl
  rw [dd, s3_w x i j hx (by omega) hj]
  by_cases h6 : j - i = 6
  · have hs := KwRes.s82_eq x i.toUInt64 j.toUInt64 i.toUInt64 0 hx (by omega) (by omega) (by omega) (by omega)
    rw [ii, jj] at hs
    have hw := optW _ (lw.trans h6)
    rw [hs]; simp only [h6, beq_self_eq_true, ite_true]; rw [h6] at hw
    by_cases e : (x.drop i).take 6 = [79, 112, 116, 105, 111, 110]
    · rw [ite_eq_left (by rw [e]; decide)]; exact hw
    · simp only [e, decide_false] at hw ⊢; split
      · exact hw
      · decide
  · have z : (if (j - i == 6) = true then s82 x i.toUInt64 j.toUInt64 else 0) = 0 := ite_eq_right (by simpa using h6)
    rw [z, ite_self]
    have : (x.drop i).take (j - i) ≠ [79, 112, 116, 105, 111, 110] := fun e => h6 (by rw [← lw, e]; rfl)
    simp only [this, decide_false]; decide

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
  have ko := l19_opt x i j hx hij hj
  generalize hw : (x.drop i).take (j - i) = w at q18 k3 ko
  unfold l19 l20 word
  simp only [ko]
  simp only [k3, q18, p0, p1, p6, hc, hw, t1, t93, t97, t92, t98, t2, t32, t33, t34, t87, t107, t116, t88, tU8, bvb1]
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
  have O_id := l31_eq E Bj (s.col + (j - i)) Bw (by omega) (by omega)
  have O_opt : Enc (bset (l31 h (s.col + (j - i)).toUInt64) 2 4) { nameTok s (s.col + (j - i)) with pk := 4 } ∧
      (bset (l31 h (s.col + (j - i)).toUInt64) 2 4).length ≤ 9 + 4 * j ∧ Bnd { nameTok s (s.col + (j - i)) with pk := 4 } j :=
    ⟨Enc_pk O_id.1 4, by rw [BufL.length_bset]; exact O_id.2.1, Bnd_pk O_id.2.2 (by omega)⟩
  have O_arg : Enc (l13 h 1 1 (s.col + (j - i)).toUInt64) (tok s true true (s.col + (j - i))) ∧
      (l13 h 1 1 (s.col + (j - i)).toUInt64).length ≤ 9 + 4 * j ∧ Bnd (tok s true true (s.col + (j - i))) j :=
    ⟨l13_eq E Bj true true _, by rw [len_l13]; omega, Bnd_tok Bj true true Bw⟩
  have O_with := with_eq E Bj (s.col + (j - i)) Bw (by omega)
  have O_wh : Enc (bset (l13 h 0 0 (s.col + (j - i)).toUInt64) 2 3) { tok s false false (s.col + (j - i)) with pk := 3 } ∧
      (bset (l13 h 0 0 (s.col + (j - i)).toUInt64) 2 3).length ≤ 9 + 4 * j ∧
      Bnd { tok s false false (s.col + (j - i)) with pk := 3 } j :=
    ⟨Enc_pk O_kw.1 3, by rw [BufL.length_bset]; exact O_kw.2.1, Bnd_pk O_kw.2.2 (by omega)⟩
  have O_push : ∀ (k c : Nat), k ≤ 3 → c ≤ i →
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
  by_cases a3 : w = LexSpec.STRUCT
  · subst a3; simpa using O_hdr
  by_cases a4 : w = LexSpec.INDU
  · subst a4; simpa using O_hdr
  by_cases a5 : w = LexSpec.DERIV
  · subst a5; simpa using O_hdr
  by_cases a6 : w = [79, 112, 116, 105, 111, 110]
  · subst a6; simpa [LexSpec.DEF, LexSpec.PRIV, LexSpec.STRUCT, LexSpec.INDU, LexSpec.DERIV, LexSpec.END, LexSpec.NS, LexSpec.SEC] using O_opt
  simp only [a1, a2, a3, a4, a5, a6, decide_false, Bool.false_eq_true, ite_false, false_or]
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
    · subst f4; simpa using O_with
    by_cases f5 : w = [119, 104, 101, 114, 101]
    · subst f5; simpa using O_wh
    by_cases f6 : w = [85, 73, 110, 116, 56]
    · subst f6; simpa using O_arg
    simp only [m1, l1, l2, f1, f2, f3, f4, f5, f6, decide_false, Bool.false_eq_true, ite_false, or_self]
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
    · subst f4; simpa using O_with
    by_cases f5 : w = [119, 104, 101, 114, 101]
    · subst f5; simpa using O_wh
    by_cases f6 : w = [85, 73, 110, 116, 56]
    · subst f6; simpa using O_arg
    simp only [m1, l1, l2, f1, f2, f3, f4, f5, f6, decide_false, Bool.false_eq_true, ite_false, or_self]
    simpa using O_id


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
