/- Nano/Lexer/LaySound2: C's layout state Buf encodes `LaySpec.St` (`Enc`), and C's state steps are the spec's
(part 2: the saved positions, R1 / R3, the token kinds, an arm `|`). -/
import Nano.Lexer.LaySound1
import Nano.Base.BufLemmas
namespace LaySpec
open C

/-- word `n` of a Buf -/
abbrev wd (h : Buf) (n : Nat) : UInt64 := h.getD n 0

/-- a Bool as C's 0 / 1 -/
def bv (b : Bool) : UInt64 := if b then 1 else 0

/-- the saved positions from slot 9 (innermost last), each with the `lim` of its depth up to it -/
def EncP (h : Buf) : List Pos → Prop
  | [] => True
  | (d, k, c) :: r => EncP h r ∧ wd h (9 + 4 * r.length) = d.toUInt64 ∧ wd h (10 + 4 * r.length) = k.toUInt64 ∧
      wd h (11 + 4 * r.length) = c.toUInt64 ∧ wd h (12 + 4 * r.length) = (lim d ((d, k, c) :: r)).toUInt64

/-- C's state Buf `h` holds the spec state `s` -/
structure Enc (h : Buf) (s : St) : Prop where
  col : wd h 0 = s.col.toUInt64
  bol : wd h 1 = bv s.bol
  pk : wd h 2 = s.pk.toUInt64
  adj : wd h 3 = bv s.adj
  hdr : wd h 4 = bv s.hdr
  dcol : wd h 5 = s.dcol.toUInt64
  depth : wd h 6 = s.depth.toUInt64
  ok : wd h 7 = bv s.ok
  sp : wd h 8 = s.ps.length.toUInt64
  ps : EncP h s.ps
  /-- the Buf holds whole positions (`w` of them, the most ever saved) -/
  len : ∃ w, h.length = 9 + 4 * w ∧ s.ps.length ≤ w

/-- the spec state's numbers are at most `B` (and `B < 2^32`): no C word overflows -/
structure Bnd (s : St) (B : Nat) : Prop where
  B32 : B < 2 ^ 32
  col : s.col ≤ B
  pk : s.pk ≤ 4
  dcol : s.dcol ≤ B + 1
  depth : s.depth ≤ B
  len : s.ps.length ≤ B
  ps : ∀ e ∈ s.ps, e.1 ≤ B ∧ e.2.1 ≤ 3 ∧ e.2.2 ≤ B

theorem lim_le (d B : Nat) : ∀ l : List Pos, (∀ e ∈ l, e.2.2 ≤ B) → lim d l ≤ B + 1
  | [], _ => by simp [lim]
  | (e1, k1, c1) :: r, H => by
      simp only [lim]
      have h1 := H (e1, k1, c1) (by simp)
      have h2 := lim_le d B r (fun e he => H e (by simp [he]))
      split
      · apply Nat.max_le.2; constructor
        · split <;> simp at h1 ⊢ <;> omega
        · exact h2
      · omega

theorem bget_wd (h : Buf) (j : UInt64) : bget h j = wd h j.toNat := rfl

theorem wd_set {h : Buf} {i : Nat} (n : Nat) (v : UInt64) (hi : i < h.length) :
    wd (h.set i v) n = if i = n then v else wd h n := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = n
  · subst e; simp [hi]
  · simp [e]

theorem wd_bset {h : Buf} {j : UInt64} (n : Nat) (v : UInt64) (hj : j.toNat < h.length) :
    wd (bset h j v) n = if j.toNat = n then v else wd h n := wd_set n v hj

theorem wd_push (h : Buf) (v : UInt64) (n : Nat) : wd (bpush h v) n = if n = h.length then v else wd h n := by
  simp only [wd, bpush, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases a : n < h.length
  · simp [a]; omega
  · by_cases e : n = h.length
    · subst e; simp
    · simp [a, e]
      have : n - h.length ≠ 0 := by omega
      rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem len_push (h : Buf) (v : UInt64) : (bpush h v).length = h.length + 1 := by simp [bpush]

/-- the positions survive writes outside slots 9 .. 9 + 4 len -/
theorem EncP_frame : ∀ (ps : List Pos) (h h' : Buf), EncP h ps →
    (∀ n, 9 ≤ n → n < 9 + 4 * ps.length → wd h' n = wd h n) → EncP h' ps
  | [], _, _, _, _ => trivial
  | (d, k, c) :: r, h, h', ⟨hr, a, b, e, f⟩, hf => by
      refine ⟨EncP_frame r h h' hr (fun n h1 h2 => hf n h1 (by simp only [List.length_cons]; omega)), ?_, ?_, ?_, ?_⟩
      · rw [hf _ (by omega) (by simp only [List.length_cons]; omega)]; exact a
      · rw [hf _ (by omega) (by simp only [List.length_cons]; omega)]; exact b
      · rw [hf _ (by omega) (by simp only [List.length_cons]; omega)]; exact e
      · rw [hf _ (by omega) (by simp only [List.length_cons]; omega)]; exact f

theorem EncP_tail {h : Buf} {e : Pos} {r : List Pos} (H : EncP h (e :: r)) : EncP h r := by
  obtain ⟨d, k, c⟩ := e; exact H.1

theorem EncP_suffix : ∀ (pre r : List Pos) (h : Buf), EncP h (pre ++ r) → EncP h r
  | [], _, _, H => H
  | _ :: pre, r, h, H => EncP_suffix pre r h (EncP_tail H)

theorem u32 {n B : Nat} (h : n ≤ B) (hB : B < 2 ^ 32) : n.toUInt64.toNat = n := u64_of n (by omega)

/-- `l5`: 1 + the rightmost column saved at depth `d` -/
theorem l5_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (d : Nat) (hd : d ≤ B) :
    l5 h d.toUInt64 = (lim d s.ps).toUInt64 := by
  have hB := Bd.B32
  unfold l5
  have e8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  simp only [e8]
  cases hp : s.ps with
  | nil => simp [lim]
  | cons e r =>
    obtain ⟨e1, k, c⟩ := e
    have P := E.ps; rw [hp] at P
    have hl := Bd.len; rw [hp] at hl; simp at hl
    have he := Bd.ps (e1, k, c) (by rw [hp]; simp)
    have hlen : (r.length + 1).toUInt64.toNat = r.length + 1 := u64_of _ (by omega)
    have s0 : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, hlen]; simp
    simp only [List.length_cons, s0]
    have i5 : (5 + 4 * (r.length + 1).toUInt64).toNat = 9 + 4 * r.length := by
      rw [U64.toNat_add _ _ (by simp [UInt64.toNat_mul]; omega)]; simp [UInt64.toNat_mul]; omega
    have i8 : (8 + 4 * (r.length + 1).toUInt64).toNat = 12 + 4 * r.length := by
      rw [U64.toNat_add _ _ (by simp [UInt64.toNat_mul]; omega)]; simp [UInt64.toNat_mul]; omega
    simp only [bget_wd, i5, i8]; rw [P.2.1, P.2.2.2.2]
    simp only [lim]
    rw [ub, u32 he.1 hB, u32 hd hB]
    by_cases q : e1 = d
    · subst q; simp
    · simp [q]

/-- `l6`: save a position -/
theorem l6_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (hl : h.length ≤ 9 + 4 * B) (d k c : Nat)
    (hd : d ≤ B) (hk : k ≤ 3) (hc : c ≤ B) (hsp : s.ps.length < B) :
    Enc (l6 h d.toUInt64 k.toUInt64 c.toUInt64) { s with ps := (d, k, c) :: s.ps } ∧
      (l6 h d.toUInt64 k.toUInt64 c.toUInt64).length ≤ 9 + 4 * B := by
  have hB := Bd.B32
  obtain ⟨w, hw, hpw⟩ := E.len
  have sl : s.ps.length.toUInt64.toNat = s.ps.length := u64_of _ (by omega)
  unfold l6
  have e8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  simp only [e8, l5_eq E Bd d hd]
  have j0 : (9 + 4 * s.ps.length.toUInt64).toNat = 9 + 4 * s.ps.length := by
    rw [U64.toNat_add _ _ (by simp [UInt64.toNat_mul, sl]; omega)]; simp [UInt64.toNat_mul, sl]; omega
  have j1 : (9 + 4 * s.ps.length.toUInt64 + 1).toNat = 10 + 4 * s.ps.length := by rw [inc1 (by omega), j0]; omega
  have j2 : (9 + 4 * s.ps.length.toUInt64 + 2).toNat = 11 + 4 * s.ps.length := by rw [inc2 (by omega), j0]; omega
  have j3 : (9 + 4 * s.ps.length.toUInt64 + 3).toNat = 12 + 4 * s.ps.length := by rw [inc3 (by omega), j0]; omega
  have hlimB : lim d s.ps ≤ B + 1 := lim_le d B s.ps (fun e he => (Bd.ps e he).2.2)
  have hLn : (lim d s.ps).toUInt64.toNat = lim d s.ps := u64_of _ (by omega)
  have hon : (if (k.toUInt64 == 0) = true then (0 : UInt64) else c.toUInt64 + 1).toNat = (if k = 0 then 0 else c + 1) := by
    by_cases k0 : k = 0
    · subst k0; simp
    · have : (k.toUInt64 == 0) = false := by rw [ub, u32 hk (by omega)]; simp [k0]
      rw [this]; simp only [Bool.false_eq_true, ite_false, ite_eq_right k0]; rw [U64.toNat_add _ _ (by rw [u32 hc hB]; simp; omega), u32 hc hB]; simp
  generalize hm : (if (lim d s.ps).toUInt64 < (if (k.toUInt64 == 0) = true then 0 else c.toUInt64 + 1) then
      (if (k.toUInt64 == 0) = true then 0 else c.toUInt64 + 1) else (lim d s.ps).toUInt64) = m
  have hm' : m = (lim d ((d, k, c) :: s.ps)).toUInt64 := by
    rw [← hm]; apply UInt64.toNat_inj.1
    have target : lim d ((d, k, c) :: s.ps) = max (if k = 0 then 0 else c + 1) (lim d s.ps) := by
      simp only [lim, beq_self_eq_true, ite_true]; by_cases k0 : k = 0 <;> simp [k0]
    rw [target, u64_of _ (by have := hlimB; split <;> omega)]
    by_cases hlt : (lim d s.ps).toUInt64 < (if (k.toUInt64 == 0) = true then (0 : UInt64) else c.toUInt64 + 1)
    · rw [ite_eq_left hlt]; rw [ult, hLn, hon] at hlt; rw [hon]; omega
    · rw [ite_eq_right hlt]; rw [ult, hLn, hon] at hlt; rw [hLn]; omega
  -- the Buf after the four writes: one characterization for both branches
  suffices key : ∀ g : Buf, (∀ n, wd g n = if n = 9 + 4 * s.ps.length then d.toUInt64 else if n = 10 + 4 * s.ps.length
      then k.toUInt64 else if n = 11 + 4 * s.ps.length then c.toUInt64 else if n = 12 + 4 * s.ps.length then m
      else wd h n) → g.length = max h.length (13 + 4 * s.ps.length) →
      Enc (bset g 8 (s.ps.length.toUInt64 + 1)) { s with ps := (d, k, c) :: s.ps } ∧
        (bset g 8 (s.ps.length.toUInt64 + 1)).length ≤ 9 + 4 * B by
    split
    · next a =>
      have ja : 9 + 4 * s.ps.length < h.length := by rw [ult, j0] at a; simp [bsize] at a; omega
      have hw' : s.ps.length < w := by omega
      apply key
      · intro n
        rw [wd_bset n m (by simp [BufL.length_bset, j3]; omega), j3, wd_bset n c.toUInt64 (by simp [BufL.length_bset, j2]; omega), j2,
          wd_bset n k.toUInt64 (by simp [BufL.length_bset, j1]; omega), j1, wd_bset n d.toUInt64 (by rw [j0]; omega), j0]
        grind
      · simp [BufL.length_bset]; omega
    · next a =>
      have ja : h.length ≤ 9 + 4 * s.ps.length := by rw [ult, j0] at a; simp [bsize] at a; omega
      have ew : s.ps.length = w := by omega
      apply key
      · intro n
        simp only [wd_push, len_push]
        grind
      · simp [len_push]; omega
  intro g W hgl
  have h8 : (8 : UInt64).toNat < g.length := by simp; omega
  have Wg : ∀ n, n < 9 → wd (bset g 8 (s.ps.length.toUInt64 + 1)) n = if n = 8 then s.ps.length.toUInt64 + 1 else wd h n := by
    intro n hn; rw [wd_bset n _ h8, W n]; simp only [UInt64.reduceToNat]
    grind
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Wg 0 (by omega)]; exact E.col
  · rw [Wg 1 (by omega)]; exact E.bol
  · rw [Wg 2 (by omega)]; exact E.pk
  · rw [Wg 3 (by omega)]; exact E.adj
  · rw [Wg 4 (by omega)]; exact E.hdr
  · rw [Wg 5 (by omega)]; exact E.dcol
  · rw [Wg 6 (by omega)]; exact E.depth
  · rw [Wg 7 (by omega)]; exact E.ok
  · rw [Wg 8 (by omega)]; simp only [ite_true, List.length_cons]
    apply UInt64.toNat_inj.1; rw [U64.toNat_add _ _ (by rw [sl]; simp; omega), sl, u64_of _ (by omega)]; simp
  · have n8 : ∀ j, 9 ≤ j → ¬ (8 : UInt64).toNat = j := fun j hj => by simp only [UInt64.reduceToNat]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply EncP_frame s.ps h _ E.ps
      intro n h1 h2; rw [wd_bset n _ h8, ite_eq_right (n8 n h1), W n]
      grind
    · rw [wd_bset _ _ h8, ite_eq_right (n8 _ (by omega)), W, ite_eq_left rfl]
    · rw [wd_bset _ _ h8, ite_eq_right (n8 _ (by omega)), W, ite_eq_right (by omega), ite_eq_left rfl]
    · rw [wd_bset _ _ h8, ite_eq_right (n8 _ (by omega)), W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [wd_bset _ _ h8, ite_eq_right (n8 _ (by omega)), W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      exact hm'
  · rw [BufL.length_bset, hgl, hw]; exact ⟨max w (s.ps.length + 1), by omega, by simp only [List.length_cons]; omega⟩
  · rw [BufL.length_bset, hgl]; omega

theorem wd_bset' (h : Buf) (j v : UInt64) (n : Nat) :
    wd (bset h j v) n = if j.toNat = n ∧ j.toNat < h.length then v else wd h n := by
  by_cases a : j.toNat < h.length
  · rw [wd_bset n v a]; simp [a]
  · simp only [a, and_false, ite_false, wd, bset]
    rw [List.set_eq_of_length_le (by omega)]

/-- the scalar slots of `h'` hold `s'`, which keeps `s`'s positions -/
theorem Enc_of {h h' : Buf} {s s' : St} (E : Enc h s) (hps : s'.ps = s.ps) (hl : h'.length = h.length)
    (hf : ∀ n, 9 ≤ n → wd h' n = wd h n)
    (c0 : wd h' 0 = s'.col.toUInt64) (c1 : wd h' 1 = bv s'.bol) (c2 : wd h' 2 = s'.pk.toUInt64) (c3 : wd h' 3 = bv s'.adj)
    (c4 : wd h' 4 = bv s'.hdr) (c5 : wd h' 5 = s'.dcol.toUInt64) (c6 : wd h' 6 = s'.depth.toUInt64)
    (c7 : wd h' 7 = bv s'.ok) (c8 : wd h' 8 = s'.ps.length.toUInt64) : Enc h' s' := by
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, ?_, ?_⟩
  · rw [hps]; exact EncP_frame s.ps h h' E.ps (fun n h1 _ => hf n h1)
  · rw [hps, hl]; exact E.len

theorem len9 {h : Buf} {s : St} (E : Enc h s) : 9 ≤ h.length := by obtain ⟨w, hw, _⟩ := E.len; omega

theorem nbeq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [ub, u64_of a ha, u64_of b hb]

theorem lim_bnd {s : St} {B : Nat} (Bd : Bnd s B) (d : Nat) : lim d s.ps ≤ B + 1 :=
  lim_le d B s.ps (fun e he => (Bd.ps e he).2.2)

/-- `l11` is R1 -/
theorem l11_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) : l11 h = bv (r1 s) := by
  have hB := Bd.B32
  have hlim := lim_bnd Bd s.depth
  have hlim0 := lim_bnd Bd 0
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p1 : bget h 1 = bv s.bol := E.bol
  have p2 : bget h 2 = s.pk.toUInt64 := E.pk
  have p5 : bget h 5 = s.dcol.toUInt64 := E.dcol
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have q0 : l5 h 0 = (lim 0 s.ps).toUInt64 := l5_eq E Bd 0 (by omega)
  have qd : l5 h s.depth.toUInt64 = (lim s.depth s.ps).toUInt64 := l5_eq E Bd s.depth Bd.depth
  have Bc := Bd.col; have Bdc := Bd.dcol; have Bdp := Bd.depth; have Bpk := Bd.pk
  have b1 : (s.pk.toUInt64 == 1) = (s.pk == 1) := nbeq (b := 1) (by omega) (by omega)
  have b4 : (s.pk.toUInt64 == 4) = (s.pk == 4) := nbeq (b := 4) (by omega) (by omega)
  have b2 : (s.depth.toUInt64 == 0) = (s.depth == 0) := nbeq (b := 0) (by omega) (by omega)
  have l1' : (s.col.toUInt64 < s.dcol.toUInt64) ↔ s.col < s.dcol := U64.toU_lt _ _ (by omega) (by omega)
  have l2' : (s.col.toUInt64 < (lim 0 s.ps).toUInt64) ↔ s.col < lim 0 s.ps := U64.toU_lt _ _ (by omega) (by omega)
  have l3' : (s.col.toUInt64 < (lim s.depth s.ps).toUInt64) ↔ s.col < lim s.depth s.ps := U64.toU_lt _ _ (by omega) (by omega)
  unfold l11
  simp only [p0, p1, p2, p5, p6]
  simp only [qd, b2, b4, l1', l3', bv]
  have X : (if (s.depth == 0) = true then (if s.col < s.dcol then (0 : UInt64) else if s.col.toUInt64 < l5 h 0 then 0 else 1)
      else if s.col < lim s.depth s.ps then 0 else 1) =
      if ((s.depth != 0 || decide (s.dcol ≤ s.col)) && decide (lim s.depth s.ps ≤ s.col)) = true then 1 else 0 := by
    by_cases b : s.depth = 0
    · rw [b, q0]; simp only [l2', beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      by_cases c1 : s.col < s.dcol
      · rw [ite_eq_left c1, ite_eq_right (by omega)]
      · rw [ite_eq_right c1]; by_cases c2 : s.col < lim 0 s.ps
        · rw [ite_eq_left c2, ite_eq_right (by omega)]
        · rw [ite_eq_right c2, ite_eq_left (by omega)]
    · simp only [beq_iff_eq, b, ite_false, bne_iff_ne, ne_eq, not_false_eq_true, Bool.or_eq_true, true_or, true_and, Bool.and_eq_true, decide_eq_true_eq]
      by_cases c2 : s.col < lim s.depth s.ps
      · rw [ite_eq_left c2, ite_eq_right (by omega)]
      · rw [ite_eq_right c2, ite_eq_left (by omega)]
  simp only [X]
  have hr : r1 s = ((s.pk != 4 || !s.bol) && ((s.pk != 1 && s.pk != 4) || ((s.depth != 0 || decide (s.dcol ≤ s.col)) && decide (lim s.depth s.ps ≤ s.col)))) := rfl
  rw [hr]; generalize ((s.depth != 0 || decide (s.dcol ≤ s.col)) && decide (lim s.depth s.ps ≤ s.col)) = Y
  by_cases a4 : s.pk = 4
  · cases s.bol <;> cases Y <;> simp [a4]
  · have a4' : (s.pk == 4) = false := by simpa using a4
    by_cases a : s.pk = 1
    · cases Y <;> simp [a, a4', b1]
    · have b1' : ¬ s.pk.toUInt64 = 1 := by have := b1; rw [show (s.pk == 1) = false by simpa using a] at this; simpa using this
      cases Y <;> simp [a, a4, b1']

/-- the top position's slots, addressed from the count -/
theorem top_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) {d k c : Nat} {r : List Pos}
    (hp : s.ps = (d, k, c) :: r) :
    bget h (5 + 4 * s.ps.length.toUInt64) = d.toUInt64 ∧ bget h (6 + 4 * s.ps.length.toUInt64) = k.toUInt64 ∧
      bget h (7 + 4 * s.ps.length.toUInt64) = c.toUInt64 ∧ bget h (8 + 4 * s.ps.length.toUInt64) = (lim d s.ps).toUInt64 := by
  have hB := Bd.B32
  have hl := Bd.len
  have P := E.ps; rw [hp] at P hl
  simp only [List.length_cons] at hl
  have sl : s.ps.length.toUInt64.toNat = r.length + 1 := by rw [hp]; exact u64_of _ (by simp; omega)
  have ix : ∀ a : Nat, a < 9 → (a.toUInt64 + 4 * s.ps.length.toUInt64).toNat = a + 4 + 4 * r.length := by
    intro a ha; rw [U64.toNat_add _ _ (by simp [UInt64.toNat_mul, sl]; omega)]; simp [UInt64.toNat_mul, sl]; omega
  have i5 := ix 5 (by omega); have i6 := ix 6 (by omega); have i7 := ix 7 (by omega); have i8 := ix 8 (by omega)
  simp only [Nat.toUInt64] at i5 i6 i7 i8
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bget_wd]; erw [i5]; exact P.2.1
  · rw [bget_wd]; erw [i6]; exact P.2.2.1
  · rw [bget_wd]; erw [i7]; exact P.2.2.2.1
  · rw [bget_wd]; erw [i8, hp]; exact P.2.2.2.2

theorem sp_ne0 {s : St} {B : Nat} (Bd : Bnd s B) {e : Pos} {r : List Pos} (hp : s.ps = e :: r) :
    (s.ps.length.toUInt64 == 0) = false := by
  have := Bd.len; have := Bd.B32; rw [ub, u64_of _ (by omega), hp]; simp

/-- `l12` is R3 -/
theorem l12_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) : l12 h = bv (rhs s) := by
  have hB := Bd.B32
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p2 : bget h 2 = s.pk.toUInt64 := E.pk
  have p6 : bget h 6 = s.depth.toUInt64 := E.depth
  have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
  have Bc := Bd.col; have Bdp := Bd.depth; have Bpk := Bd.pk
  have b2 : (s.pk.toUInt64 == 2) = (s.pk == 2) := nbeq (b := 2) (by omega) (by omega)
  unfold l12
  simp only [p0, p2, p6, p8, b2, rhs, bv]
  by_cases a : s.pk = 2
  · simp only [a, beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_or]
    cases hp : s.ps with
    | nil => simp [List.length_nil]
    | cons e r =>
      obtain ⟨d, k, c⟩ := e
      obtain ⟨t5, t6, t7, -⟩ := top_eq E Bd hp
      have z := sp_ne0 Bd hp
      rw [hp] at t5 t6 t7 z
      have he := Bd.ps (d, k, c) (by rw [hp]; simp)
      simp only at he
      have kb : (k.toUInt64 == 1) = (k == 1) := nbeq (b := 1) (by omega) (by omega)
      have db : (d.toUInt64 == s.depth.toUInt64) = (d == s.depth) := nbeq (by omega) (by omega)
      have cb : (s.col.toUInt64 < c.toUInt64) ↔ s.col < c := U64.toU_lt _ _ (by omega) (by omega)
      simp only [z, Bool.false_eq_true, ite_false, t5, t6, t7, kb, db, cb]
      by_cases k1 : k = 1
      · subst k1
        by_cases dd : d = s.depth
        · subst dd; by_cases cc : s.col < c <;> simp [cc] <;> omega
        · simp [dd]
      · rcases k with _ | _ | k <;> simp_all
  · simp [a]

theorem bvb1 (b : Bool) : (bv b == 1) = b := by cases b <;> decide
theorem bvb0 (b : Bool) : (bv b == 0) = !b := by cases b <;> decide

/-- rewrite the slots of a chain of scalar writes -/
macro "slots" : tactic =>
  `(tactic| (simp only [wd_bset', BufL.length_bset, UInt64.reduceToNat, Nat.reduceEqDiff, true_and, false_and, and_true,
    and_false, ite_true, ite_false]; repeat' split))

/-- `l13` is `tok` -/
theorem l13_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (arg te : Bool) (c : Nat) :
    Enc (l13 h (bv arg) (bv te) c.toUInt64) (tok s arg te c) := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e6 := E.depth; have e7 := E.ok; have e8 := E.sp
  have v : (if bget h 7 == 0 then (0 : UInt64) else if l12 h == 0 then 0
      else if bv arg == 1 then (if l11 h == 0 then 0 else if bget h 3 == 1 then 0 else 1) else 1) =
      bv (s.ok && rhs s && (!arg || (r1 s && !s.adj))) := by
    have p7 : bget h 7 = bv s.ok := E.ok
    have p3 : bget h 3 = bv s.adj := E.adj
    simp only [p7, p3, l12_eq E Bd, l11_eq E Bd, bvb0, bvb1]
    cases s.ok <;> cases rhs s <;> cases arg <;> cases r1 s <;> cases s.adj <;> rfl
  unfold l13; simp only [k1, v]
  apply Enc_of (s' := tok s arg te c) E rfl (by simp [BufL.length_bset])
  · intro n hn; simp only [wd_bset', BufL.length_bset, UInt64.reduceToNat]; grind
  all_goals simp only [tok]; slots
  all_goals first | rfl | omega | assumption | (cases te <;> simp_all <;> rfl)

/-- `l14` is `hdrTok` -/
theorem l14_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (c : Nat) :
    Enc (l14 h c.toUInt64) (hdrTok s c) := by
  have L := len9 E
  have hB := Bd.B32; have Bc := Bd.col; have Bdc := Bd.dcol
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e6 := E.depth; have e7 := E.ok
  have v : (if bget h 4 == 1 then bget h 5 else bget h 0 + 1) = (if s.hdr then s.dcol else s.col + 1).toUInt64 := by
    have p4 : bget h 4 = bv s.hdr := E.hdr
    have p5 : bget h 5 = s.dcol.toUInt64 := E.dcol
    have p0 : bget h 0 = s.col.toUInt64 := E.col
    simp only [p4, p5, p0, bvb1]
    cases s.hdr <;> simp
  unfold l14; simp only [v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  all_goals simp only [hdrTok]
  all_goals try slots
  all_goals first | rfl | omega | assumption | skip
  · exact ⟨(h.length - 9) / 4, by obtain ⟨w, hw, _⟩ := E.len; omega, by simp⟩

/-- `l15` is `scopeTok` -/
theorem l15_eq {h : Buf} {s : St} (E : Enc h s) (c : Nat) : Enc (l15 h c.toUInt64) (scopeTok s c) := by
  have L := len9 E
  have e7 := E.ok
  unfold l15
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  all_goals simp only [scopeTok]
  all_goals try slots
  all_goals first | rfl | omega | assumption | skip
  · exact ⟨(h.length - 9) / 4, by obtain ⟨w, hw, _⟩ := E.len; omega, by simp⟩

/-- `l16` is `opTok` -/
theorem l16_eq {h : Buf} {s : St} {B : Nat} (E : Enc h s) (Bd : Bnd s B) (k c : Nat) :
    Enc (l16 h k.toUInt64 c.toUInt64) (opTok s k c) := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e6 := E.depth; have e7 := E.ok; have e8 := E.sp
  have v : (if bget h 7 == 0 then (0 : UInt64) else if l12 h == 0 then 0 else 1) = bv (s.ok && rhs s) := by
    have p7 : bget h 7 = bv s.ok := E.ok
    simp only [p7, l12_eq E Bd, bvb0]
    cases s.ok <;> cases rhs s <;> rfl
  unfold l16; simp only [v]
  apply Enc_of (s' := opTok s k c) E rfl (by simp [BufL.length_bset])
  · intro n hn; simp only [wd_bset', BufL.length_bset, UInt64.reduceToNat]; grind
  all_goals simp only [opTok]; slots
  all_goals first | rfl | omega | assumption

theorem Bnd_mono {s : St} {B B' : Nat} (Bd : Bnd s B) (h1 : B ≤ B') (h2 : B' < 2 ^ 32) : Bnd s B' :=
  ⟨h2, by have := Bd.col; omega, Bd.pk, by have := Bd.dcol; omega, by have := Bd.depth; omega,
    by have := Bd.len; omega, fun e he => by have := Bd.ps e he; omega⟩

/-- set the count to a suffix's length -/
theorem Enc_suffix {h : Buf} {s : St} (E : Enc h s) {pre r : List Pos} (hp : s.ps = pre ++ r) :
    Enc (bset h 8 r.length.toUInt64) { s with ps := r } := by
  have L := len9 E
  have e0 := E.col; have e1 := E.bol; have e2 := E.pk; have e3 := E.adj; have e4 := E.hdr; have e5 := E.dcol
  have e6 := E.depth; have e7 := E.ok
  have h8 : (8 : UInt64).toNat < h.length := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only; slots)
  all_goals first | rfl | omega | assumption | skip
  · have P := E.ps; rw [hp] at P
    exact EncP_frame r h _ (EncP_suffix pre r h P) (fun n h1 _ => by rw [wd_bset n _ h8]; simp; omega)
  · obtain ⟨w, hw, hw'⟩ := E.len; rw [hp] at hw'; simp at hw'
    exact ⟨w, hw, by omega⟩

theorem popTo_suffix (d : Nat) : ∀ ps : List Pos, ∃ pre, ps = pre ++ popTo d ps
  | [] => ⟨[], by simp [popTo]⟩
  | (e, k, c) :: r => by
      simp only [popTo]; split
      · obtain ⟨pre, hp⟩ := popTo_suffix d r; exact ⟨(e, k, c) :: pre, by simp [← hp]⟩
      · exact ⟨[], rfl⟩

theorem popLet_suffix (d : Nat) : ∀ (ps r : List Pos), popLet d ps = some r → ∃ pre, ps = pre ++ r
  | [], _, h => by simp [popLet] at h
  | (e, k, c) :: t, r, h => by
      simp only [popLet] at h; split at h
      · split at h
        · cases h; exact ⟨[(e, k, c)], rfl⟩
        · obtain ⟨pre, hp⟩ := popLet_suffix d t r h; exact ⟨(e, k, c) :: pre, by simp [hp]⟩
      · cases h

theorem Bnd_suffix {s : St} {B : Nat} (Bd : Bnd s B) {pre r : List Pos} (hp : s.ps = pre ++ r) :
    Bnd { s with ps := r } B :=
  ⟨Bd.B32, Bd.col, Bd.pk, Bd.dcol, Bd.depth, by have := Bd.len; rw [hp] at this; simp at this; simp only; omega,
    fun e he => Bd.ps e (by rw [hp]; simp [he])⟩

/-- `l7` drops the positions of depth `d` or deeper -/
theorem l7_eq : ∀ (n : Nat) (h : Buf) (s : St) (B d : Nat), Enc h s → Bnd s B → d ≤ B → s.ps.length ≤ n →
    Enc (l7 n h d.toUInt64) { s with ps := popTo d s.ps } ∧ (l7 n h d.toUInt64).length = h.length
  | 0, h, s, B, d, E, Bd, hd, hn => by
      have : s.ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e : { s with ps := popTo d s.ps } = s := by rw [this]; simp [popTo]; rw [← this]
      simp only [l7]; rw [e]; exact ⟨E, trivial⟩
  | n + 1, h, s, B, d, E, Bd, hd, hn => by
      have hB := Bd.B32
      have p8 : bget h 8 = s.ps.length.toUInt64 := E.sp
      unfold l7; simp only [p8]
      cases hp : s.ps with
      | nil =>
        have e : ({ s with ps := popTo d [] } : St) = s := by simp only [popTo]; cases s; simp_all
        rw [e]; simp; exact E
      | cons e r =>
        obtain ⟨e1, k, c⟩ := e
        obtain ⟨t5, -, -, -⟩ := top_eq E Bd hp
        have he := Bd.ps (e1, k, c) (by rw [hp]; simp); simp only at he
        rw [← hp, sp_ne0 Bd hp, t5]
        simp only [Bool.false_eq_true, ite_false]
        have q : (e1.toUInt64 < d.toUInt64) ↔ (e1 < d) := U64.toU_lt _ _ (by omega) (by omega)
        by_cases lt : e1 < d
        · rw [ite_eq_left (q.2 lt)]
          have e : { s with ps := popTo d s.ps } = s := by rw [hp]; simp [popTo, show ¬ d ≤ e1 by omega]; rw [← hp]
          rw [e]; exact ⟨E, rfl⟩
        · rw [ite_eq_right (fun x => lt (q.1 x))]
          have hl : (s.ps.length.toUInt64 - 1) = r.length.toUInt64 := by
            apply UInt64.toNat_inj.1; have := Bd.len; rw [hp] at this ⊢; simp at this
            rw [usub (by simp; omega)]; simp; omega
          rw [hl]
          have E' := Enc_suffix E (pre := [(e1, k, c)]) (r := r) (by rw [hp]; rfl)
          have B' := Bnd_suffix Bd (pre := [(e1, k, c)]) (r := r) (by rw [hp]; rfl)
          obtain ⟨E2, L2⟩ := l7_eq n _ _ B d E' B' hd (by rw [hp] at hn; simp at hn; simp only; omega)
          simp only [hp, popTo, show d ≤ e1 by omega, ite_true]
          exact ⟨E2, by rw [L2, BufL.length_bset]⟩

/-- the positions from the innermost one of kind `m` and depth `d` on -/
def popKd (m d : Nat) : List Pos → Option (List Pos)
  | (e, k, c) :: r => if e == d then (if k == m then some ((e, k, c) :: r) else popKd m d r) else none
  | [] => none

theorem popKd_fld (d : Nat) : ∀ t : List Pos, popKd 3 d t = popFld d t
  | [] => rfl
  | (e, k, c) :: r => by simp only [popKd, popFld, popKd_fld d r]

theorem popKd_let (d : Nat) : ∀ t : List Pos,
    ((popKd 2 d t).map List.length).getD 0 = ((popLet d t).map (fun (r : List Pos) => r.length + 1)).getD 0
  | [] => rfl
  | (e, k, c) :: r => by
      simp only [popKd, popLet]
      repeat' split
      · simp
      · exact popKd_let d r
      · rfl

theorem popFld_suffix (d : Nat) : ∀ (ps r : List Pos), popFld d ps = some r → ∃ pre, ps = pre ++ r
  | [], _, h => by simp [popFld] at h
  | (e, k, c) :: t, r, h => by
      simp only [popFld] at h; split at h
      · split at h
        · cases h; exact ⟨[], rfl⟩
        · obtain ⟨pre, hp⟩ := popFld_suffix d t r h; exact ⟨(e, k, c) :: pre, by simp [hp]⟩
      · cases h

/-- `l8` finds the innermost position of kind `m` and depth `d` among the positions `t` (a suffix): their number up to it -/
theorem l8_kd : ∀ (n : Nat) (h : Buf) (t : List Pos) (B m d : Nat), EncP h t → B < 2 ^ 32 →
    (∀ e ∈ t, e.1 ≤ B ∧ e.2.1 ≤ 3 ∧ e.2.2 ≤ B) → m ≤ 3 → t.length ≤ B → d ≤ B → t.length ≤ n →
    l8 n h m.toUInt64 d.toUInt64 t.length.toUInt64 = (((popKd m d t).map List.length).getD 0).toUInt64
  | 0, h, t, B, m, d, _, _, _, _, _, _, hn => by
      have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [l8, popKd]
  | n + 1, h, t, B, m, d, P, hB, Ht, hm, hl, hd, hn => by
      unfold l8
      cases t with
      | nil => simp [popKd]
      | cons e r =>
        obtain ⟨e1, k, c⟩ := e
        have he := Ht (e1, k, c) (by simp); simp only at he
        simp only [List.length_cons] at hl hn ⊢
        have sl : (r.length + 1).toUInt64.toNat = r.length + 1 := u64_of _ (by omega)
        have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, sl]; simp
        have ix : ∀ a : Nat, a < 9 → (a.toUInt64 + 4 * (r.length + 1).toUInt64).toNat = a + 4 + 4 * r.length := by
          intro a ha; rw [U64.toNat_add _ _ (by simp [UInt64.toNat_mul]; omega)]; simp [UInt64.toNat_mul]; omega
        have i5 := ix 5 (by omega); have i6 := ix 6 (by omega)
        simp only [Nat.toUInt64] at i5 i6
        have g5 : bget h (5 + 4 * (r.length + 1).toUInt64) = e1.toUInt64 := by rw [bget_wd]; erw [i5]; exact P.2.1
        have g6 : bget h (6 + 4 * (r.length + 1).toUInt64) = k.toUInt64 := by rw [bget_wd]; erw [i6]; exact P.2.2.1
        have eb : (e1.toUInt64 == d.toUInt64) = (e1 == d) := nbeq (by omega) (by omega)
        have kb : (k.toUInt64 == m.toUInt64) = (k == m) := nbeq (by omega) (by omega)
        simp only [z, Bool.false_eq_true, ite_false, g5, g6, popKd, eb, kb]
        by_cases a : e1 = d
        · subst a; simp only [beq_self_eq_true, ite_true]
          by_cases k2 : k = m
          · subst k2; simp
          · simp only [beq_iff_eq, k2, ite_false]
            have hl' : (r.length + 1).toUInt64 - 1 = r.length.toUInt64 := by
              apply UInt64.toNat_inj.1; rw [usub (by rw [sl]; simp), sl]; simp; omega
            rw [hl']
            exact l8_kd n h r B m e1 P.1 hB (fun e h' => Ht e (by simp [h'])) hm (by omega) hd (by omega)
        · simp [beq_iff_eq, a]

/-- the innermost `let` -/
theorem l8_eq (n : Nat) (h : Buf) (t : List Pos) (B d : Nat) (P : EncP h t) (hB : B < 2 ^ 32)
    (Ht : ∀ e ∈ t, e.1 ≤ B ∧ e.2.1 ≤ 3 ∧ e.2.2 ≤ B) (hl : t.length ≤ B) (hd : d ≤ B) (hn : t.length ≤ n) :
    l8 n h 2 d.toUInt64 t.length.toUInt64 = (((popLet d t).map (fun (r : List Pos) => r.length + 1)).getD 0).toUInt64 := by
  rw [← popKd_let]; exact l8_kd n h t B 2 d P hB Ht (by omega) hl hd hn

end LaySpec
