/- Nano/Lexer/LaySound: **C's layout check is `LaySpec.layOk`**: `l10_eq : C.l10 x = bv (LaySpec.layOk x)` for every
text shorter than 2^32 - 8 bytes (C's scan `l9` simulates the spec's `go` step for step: same fuel, same branches; the
state Buf encodes the spec state, `Enc`).  Parts: LaySound1 (scanners), LaySound2 (state encoding, positions, token
steps), LaySound3 (words, an arm, scalar writes, bounds). -/
import Nano.Lexer.LaySoundNl
namespace LaySpec
open C

theorem Bnd_upd {s s' : St} {B : Nat} (Bd : Bnd s B) (hps : s'.ps = s.ps) (hpk : s'.pk ≤ 4) (hdc : s'.dcol ≤ B + 1)
    (hd : s'.depth ≤ B) (hc : s'.col ≤ B) : Bnd s' B :=
  ⟨Bd.B32, hc, hpk, hdc, hd, hps ▸ Bd.len, hps ▸ Bd.ps⟩

/-! ### one step of the scan

`l9_eq` below is an induction on the fuel; its step is a table "byte → case lemma".  Every case lemma has the same two
hypotheses: `K : Next n x` (the induction hypothesis: what the scan does from the next state) and `A : At x i h s`
(where the scan is).  A new layout rule is: its branch in `LaySpec.go` and `C.l9`, one case lemma here, one line in
the table (Testing/notes/FE_SPEED.md has the checklist). -/

/-- the induction hypothesis of the scan: from every encoded, bounded state the C scan with fuel `n` is the spec's -/
def Next (n : Nat) (x : List UInt8) : Prop :=
  ∀ (o : Buf) (j' : UInt64) (h' : Buf) (s' : St) (j : Nat), j'.toNat = j → j ≤ x.length + 2 → Enc h' s' → Bnd s' j →
    h'.length ≤ 9 + 4 * j → l9 n x o j' h' = fin o (go n x j s')

/-- the scan at byte `i`, inside the text: C's state `h` holds the spec state `s`, whose numbers are at most `i` -/
structure At (x : List UInt8) (i : UInt64) (h : Buf) (s : St) : Prop where
  hx : x.length + 8 < 2 ^ 32
  lt : i.toNat < x.length
  E : Enc h s
  Bd : Bnd s i.toNat
  hl : h.length ≤ 9 + 4 * i.toNat

section
variable {n : Nat} {x : List UInt8} {i : UInt64} {h : Buf} {s : St} {o : Buf}

theorem At.i1 (A : At x i h s) : (i + 1).toNat = i.toNat + 1 := inc1 (by have := A.hx; have := A.lt; omega)
theorem At.i2 (A : At x i h s) : (i + 2).toNat = i.toNat + 2 := inc2 (by have := A.hx; have := A.lt; omega)
theorem At.i3 (A : At x i h s) : (i + 3).toNat = i.toNat + 3 := inc3 (by have := A.hx; have := A.lt; omega)

/-- the bound holds further on in the text -/
theorem At.Bm (A : At x i h s) (j : Nat) (h1 : i.toNat ≤ j) (h2 : j ≤ x.length + 2) : Bnd s j :=
  Bnd_mono A.Bd h1 (by have := A.hx; omega)

set_option hygiene false in
/-- the facts of `A : At x i h s` that the `omega`s of a case use, under fixed names -/
macro "at_facts" : tactic => `(tactic| (
  have hx := A.hx; have a := A.lt; have hl := A.hl; have E := A.E; have Bd := A.Bd
  have hx' : x.length < 2 ^ 32 := by omega
  have Bc := Bd.col; have Bdc := Bd.dcol; have Bdp := Bd.depth; have Bl := Bd.len; have Bpk := Bd.pk
  have i1 := A.i1; have i2 := A.i2; have i3 := A.i3
  have Bm := A.Bm))

/-- the columns of the next three bytes do not overflow -/
theorem At.col (A : At x i h s) (m : Nat) (hm : m ≤ 3) : s.col.toUInt64 + m.toUInt64 = (s.col + m).toUInt64 := by
  at_facts
  apply UInt64.toNat_inj.1
  rw [U64.toNat_add _ _ (by rw [u64_of _ (by omega), u64_of _ (by omega)]; omega), u64_of _ (by omega), u64_of _ (by omega),
    u64_of _ (by omega)]

/-- a newline -/
theorem step_nl (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1) (bset (bset (bset h 0 0) 1 1) 3 0) =
      fin o (go n x (i.toNat + 1) { s with col := 0, bol := true, adj := false }) := by
  at_facts
  exact K o _ _ _ _ i1 (by omega) (Enc_ws E 0 true)
    (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by simp))
    (by simp [BufL.length_bset]; omega)

/-- a space or a carriage return -/
theorem step_sp (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1) (bset (bset h 0 (s.col + 1).toUInt64) 3 0) =
      fin o (go n x (i.toNat + 1) { s with col := s.col + 1, adj := false }) := by
  at_facts
  exact K o _ _ _ _ i1 (by omega) (Enc_sp E (s.col + 1))
    (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
    (by simp [BufL.length_bset]; omega)

/-- an operator: `m` bytes after which only the column moves (`kk`: the kind it leaves, 2 for `=>`) -/
theorem step_op (K : Next n x) (A : At x i h s) (kk m : Nat) (hk : kk ≤ 3) (h1 : 1 ≤ m) (h2 : m ≤ 3)
    (h3 : i.toNat + m ≤ x.length + 2) :
    l9 n x o (i + m.toUInt64) (l16 h kk.toUInt64 (s.col + m).toUInt64) =
      fin o (go n x (i.toNat + m) (opTok s kk (s.col + m))) := by
  at_facts
  exact K o _ _ _ _ (inc m (by omega) (by omega)) h3 (l16_eq E (Bm _ (by omega) h3) kk (s.col + m))
    (Bnd_op (Bm _ (by omega) h3) hk (by omega)) (by rw [len_l16]; omega)

/-- a one-byte operator -/
theorem step_op1 (K : Next n x) (A : At x i h s) (kk : Nat) (hk : kk ≤ 3) :
    l9 n x o (i + 1) (l16 h kk.toUInt64 (s.col + 1).toUInt64) = fin o (go n x (i.toNat + 1) (opTok s kk (s.col + 1))) :=
  step_op K A kk 1 hk (by omega) (by omega) (by have := A.lt; omega)

/-- a dash-dash line comment (to the newline) -/
theorem step_line (K : Next n x) (A : At x i h s) (d45 : (byte x (i.toNat + 1) == 45) = true) :
    l9 n x o (s12 (len' x) x (i + 2) 10) (bset h 3 0) =
      fin o (go n x (findB x.length x (i.toNat + 2) 10) { s with adj := false }) := by
  at_facts
  have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d45; omega)
  have hs : (s12 (len' x) x (i + 2) 10).toNat = findB x.length x (i.toNat + 2) 10 := by
    have := s12_eq' x.length x (i + 2) 10 hx' (by omega) (by omega); rw [i2] at this; exact this
  have fge := findB_ge x.length x (i.toNat + 2) 10
  have fle := findB_le x.length x (i.toNat + 2) 10 (by omega)
  exact K o _ _ _ _ hs (by omega) (Enc_adj E)
    (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
    (by simp [BufL.length_bset]; omega)

/-- a comment body from `p` at column `c` (newline flag `w`): C's triple is the spec's, and where it ends -/
theorem blk_C (hx' : x.length < 2 ^ 32) (p c : Nat) (w : Bool) (hp : p ≤ x.length + 2) (hc : c ≤ p) :
    (l3 x.length x p.toUInt64 0 c.toUInt64 (if w = true then 1 else 0) = tri (blk x.length x p 0 c w)) ∧
      (let r := blk x.length x p 0 c w; (r.2.1 ≤ r.1) ∧ (r.1 ≤ x.length + 2) ∧ (p ≤ r.1)) := by
  refine ⟨?_, blk_bnd x.length x p 0 c w hp hc⟩
  rw [l3_eq x.length x _ 0 _ _ hx' (by rw [u64_of _ (by omega)]; omega) (by simp)
    (by rw [u64_of _ (by omega), u64_of _ (by omega)]; omega) (by cases w <;> simp),
    u64_of p (by omega), u64_of c (by omega)]
  simp only [UInt64.reduceToNat]; cases w <;> rfl

/-- a doc comment (slash-dash-dash): a declaration modifier; Lean's whitespace skip (`pre`), then its body -/
theorem step_doc (K : Next n x) (A : At x i h s) (d45 : (byte x (i.toNat + 1) == 45) = true)
    (e45 : (byte x (i.toNat + 2) == 45) = true) :
    (let p := l4 (len' x) x (i + 3) (s.col + 3).toUInt64 0
     let r := l3 (len' x) x p.1 0 p.2.1 p.2.2
     l9 n x o r.1 (l14 h r.2.1)) =
      fin o (let p := pre x.length x (i.toNat + 3) (s.col + 3) false
          let r := blk x.length x p.1 0 p.2.1 p.2.2
          go n x r.1 (hdrTok s r.2.1)) := by
  at_facts
  have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d45; omega)
  have hl2 : i.toNat + 2 < x.length := byte_pos (by simp at e45; omega)
  dsimp only
  rw [show len' x = x.length from rfl, l4_eq x.length x (i + 3) (s.col + 3).toUInt64 0 hx' (by omega)
    (by rw [i3, u64_of _ (by omega)]; omega) (Or.inl rfl), i3, u64_of _ (show s.col + 3 < 2 ^ 64 by omega),
    show ((0 : UInt64) == 1) = false from rfl]
  have pb := pre_bnd x.length x (i.toNat + 3) (s.col + 3) false (by omega) (by omega)
  rcases hp : pre x.length x (i.toNat + 3) (s.col + 3) false with ⟨q1, q2, q3⟩
  rw [hp] at pb; simp only at pb
  simp only [tri]
  obtain ⟨cb, bb⟩ := blk_C hx' q1 q2 q3 (by omega) (by omega)
  simp only [cb]
  rcases hr : blk x.length x q1 0 q2 q3 with ⟨r1, r2, r3⟩
  rw [hr] at bb; simp only at bb
  simp only [tri]
  exact K o _ _ _ _ (u64_of r1 (by omega)) (by omega) (l14_eq E (Bm r1 (by omega) (by omega)) r2)
    (Bnd_hdr (Bm r1 (by omega) (by omega)) (by omega)) (by rw [len_l14]; omega)

/-- a module doc (slash-dash-bang): trivia; the same skip and body -/
theorem step_mdoc (K : Next n x) (A : At x i h s) (d45 : (byte x (i.toNat + 1) == 45) = true)
    (e33 : (byte x (i.toNat + 2) == 33) = true) :
    (let p := l4 (len' x) x (i + 3) (s.col + 3).toUInt64 0
     let r := l3 (len' x) x p.1 0 p.2.1 p.2.2
     l9 n x o r.1 (bset (bset (bset h 0 r.2.1) 1 (if (r.2.2 == 1) = true then 1 else bv s.bol)) 3 0)) =
      fin o (let p := pre x.length x (i.toNat + 3) (s.col + 3) false
          let r := blk x.length x p.1 0 p.2.1 p.2.2
          go n x r.1 { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false }) := by
  at_facts
  have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d45; omega)
  have hl2 : i.toNat + 2 < x.length := byte_pos (by simp at e33; omega)
  dsimp only
  rw [show len' x = x.length from rfl, l4_eq x.length x (i + 3) (s.col + 3).toUInt64 0 hx' (by omega)
    (by rw [i3, u64_of _ (by omega)]; omega) (Or.inl rfl), i3, u64_of _ (show s.col + 3 < 2 ^ 64 by omega),
    show ((0 : UInt64) == 1) = false from rfl]
  have pb := pre_bnd x.length x (i.toNat + 3) (s.col + 3) false (by omega) (by omega)
  rcases hp : pre x.length x (i.toNat + 3) (s.col + 3) false with ⟨q1, q2, q3⟩
  rw [hp] at pb; simp only at pb
  simp only [tri]
  obtain ⟨cb, bb⟩ := blk_C hx' q1 q2 q3 (by omega) (by omega)
  simp only [cb]
  rcases hr : blk x.length x q1 0 q2 q3 with ⟨r1, r2, r3⟩
  rw [hr] at bb; simp only at bb
  simp only [tri]
  exact K o _ _ _ _ (u64_of r1 (by omega)) (by omega) (Enc_ws' E r2 (r3 || s.bol) _ (by cases r3 <;> rfl))
    (Bnd_upd (Bm r1 (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)) (by simp [BufL.length_bset]; omega)

/-- a plain block comment (slash-dash): trivia -/
theorem step_blk (K : Next n x) (A : At x i h s) (d45 : (byte x (i.toNat + 1) == 45) = true) :
    (let r := l3 (len' x) x (i + 2) 0 (s.col + 2).toUInt64 0
     l9 n x o r.1 (bset (bset (bset h 0 r.2.1) 1 (if (r.2.2 == 1) = true then 1 else bv s.bol)) 3 0)) =
      fin o (let r := blk x.length x (i.toNat + 2) 0 (s.col + 2) false
          go n x r.1 { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false }) := by
  at_facts
  have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d45; omega)
  dsimp only
  rw [show len' x = x.length from rfl, show i + 2 = (i.toNat + 2).toUInt64 from
      UInt64.toNat_inj.1 (by rw [i2, u64_of _ (by omega)])]
  obtain ⟨cb, bb⟩ := blk_C hx' (i.toNat + 2) (s.col + 2) false (by omega) (by omega)
  simp only [show (if false = true then (1 : UInt64) else 0) = 0 from rfl] at cb
  simp only [cb]
  rcases hr : blk x.length x (i.toNat + 2) 0 (s.col + 2) false with ⟨r1, r2, r3⟩
  rw [hr] at bb; simp only at bb
  simp only [tri]
  exact K o _ _ _ _ (u64_of r1 (by omega)) (by omega) (Enc_ws' E r2 (r3 || s.bol) _ (by cases r3 <;> rfl))
    (Bnd_upd (Bm r1 (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)) (by simp [BufL.length_bset]; omega)

/-- an arm `|` (R2) -/
theorem step_bar (K : Next n x) (A : At x i h s) : l9 n x o (i + 1) (l17 h) = fin o (go n x (i.toNat + 1) (bar s)) := by
  at_facts
  obtain ⟨E2, L2⟩ := l17_eq E Bd (by omega) hl
  exact K o _ _ _ _ i1 (by omega) E2 (Bnd_bar (Bm _ (by omega) (by omega)) (by omega) (by omega)) L2

/-- an attribute `@[ … ]` (to its `]`): a declaration modifier -/
theorem step_attr (K : Next n x) (A : At x i h s) (d91 : (byte x (i.toNat + 1) == 91) = true) :
    l9 n x o (s12 (len' x) x (i + 2) 93 + 1) (l14 h (s.col.toUInt64 + (s12 (len' x) x (i + 2) 93 + 1 - i))) =
      fin o (go n x (findB x.length x (i.toNat + 2) 93 + 1)
        (hdrTok s (s.col + (findB x.length x (i.toNat + 2) 93 + 1 - i.toNat)))) := by
  at_facts
  have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d91; omega)
  have hs : (s12 (len' x) x (i + 2) 93).toNat = findB x.length x (i.toNat + 2) 93 := by
    have := s12_eq' x.length x (i + 2) 93 hx' (by omega) (by omega); rw [i2] at this; exact this
  have fge := findB_ge x.length x (i.toNat + 2) 93
  have fle := findB_le x.length x (i.toNat + 2) 93 (by omega)
  generalize hj : s12 (len' x) x (i + 2) 93 = j at hs
  have j1 : (j + 1).toNat = findB x.length x (i.toNat + 2) 93 + 1 := by rw [inc1 (by omega), hs]
  have cj : s.col.toUInt64 + (j + 1 - i) = (s.col + (findB x.length x (i.toNat + 2) 93 + 1 - i.toNat)).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [U64.toNat_add _ _ (by rw [usub (by rw [j1]; omega), j1, u64_of _ (by omega)]; omega), usub (by rw [j1]; omega), j1,
      u64_of _ (by omega), u64_of _ (by omega)]
  rw [cj]
  have Bj := Bm (findB x.length x (i.toNat + 2) 93 + 1) (by omega) (by omega)
  exact K o _ _ _ _ j1 (by omega) (l14_eq E Bj _) (Bnd_hdr Bj (by omega)) (by rw [len_l14]; omega)

/-- the length of a bracket -/
theorem openW_cases (x : List UInt8) (i : Nat) : openW x i = 0 ∨ openW x i = 1 ∨ (openW x i = 3 ∧ byte x (i + 2) ≠ 0) := by
  unfold openW; split
  · exact .inr (.inl rfl)
  · split
    · rename_i h; simp at h; exact .inr (.inr ⟨rfl, by omega⟩)
    · exact .inl rfl
theorem closeW_cases (x : List UInt8) (i : Nat) : closeW x i = 0 ∨ closeW x i = 1 ∨ (closeW x i = 3 ∧ byte x (i + 2) ≠ 0) := by
  unfold closeW; split
  · exact .inr (.inl rfl)
  · split
    · rename_i h; simp at h; exact .inr (.inr ⟨rfl, by omega⟩)
    · exact .inl rfl

/-- `l26` is `openW`, else `closeW` -/
theorem l26_eq (A : At x i h s) :
    l26 x i (rd x i) = (if openW x i.toNat != 0 then openW x i.toNat else if closeW x i.toNat != 0 then closeW x i.toNat + 4 else 0).toUInt64 := by
  unfold l26 openW closeW
  simp only [rdb, A.i1, A.i2, UInt64.reduceToNat]
  by_cases a : byte x i.toNat = 40
  · simp [a]
  by_cases b : byte x i.toNat = 123
  · simp [b]
  by_cases c : byte x i.toNat = 41
  · simp [c]
  by_cases d : byte x i.toNat = 125
  · simp [d]
  by_cases e : byte x i.toNat = 226
  · by_cases f : byte x (i.toNat + 1) = 159
    · by_cases g : byte x (i.toNat + 2) = 168
      · simp [e, f, g]
      · by_cases k : byte x (i.toNat + 2) = 169 <;> simp [e, f, g, k]
    · simp [e, f]
  · simp [a, b, c, d, e]

/-- `(` `{` `⟨` (`m` bytes): an argument start; one paren deeper; `v`: what comes next (3: a field) -/
theorem step_lp (K : Next n x) (A : At x i h s) (m v : Nat) (h2 : m ≤ 3) (h1 : 1 ≤ m) (h3 : i.toNat + m ≤ x.length + 2)
    (hv : v ≤ 3) :
    l9 n x o (i + m.toUInt64) (bset (bset (l13 h 1 0 (s.col + 1).toUInt64) 6 (s.depth.toUInt64 + 1)) 2 v.toUInt64) =
      fin o (go n x (i.toNat + m) { tok s true false (s.col + 1) with depth := s.depth + 1, pk := v }) := by
  at_facts
  have B1 := Bm (i.toNat + m) (by omega) (by omega)
  have Et := l13_eq E B1 true false (s.col + 1)
  have dd : s.depth.toUInt64 + 1 = (s.depth + 1).toUInt64 := by
    apply UInt64.toNat_inj.1; rw [inc1 (by rw [u64_of _ (by omega)]; omega), u64_of _ (by omega), u64_of _ (by omega)]
  rw [dd]
  exact K o _ _ _ _ (inc m (by omega) (by omega)) (by omega) (Enc_pk (Enc_depth Et (s.depth + 1)) v)
    (Bnd_upd B1 rfl (by dsimp only; exact (Nat.le_trans hv (by decide))) (by dsimp only [tok]; omega)
      (by dsimp only [tok]; omega) (by dsimp only [tok]; omega)) (by simp [BufL.length_bset, len_l13]; omega)

/-- `)` `}` `⟩` (`m` bytes): an argument end; drops the positions of its depth -/
theorem step_rp (K : Next n x) (A : At x i h s) (m : Nat) (h2 : m ≤ 3) (h1 : 1 ≤ m) (h3 : i.toNat + m ≤ x.length + 2) :
    l9 n x o (i + m.toUInt64) (bset (l7 (len' x) (l13 h 0 1 (s.col + 1).toUInt64) s.depth.toUInt64) 6
        (if (s.depth.toUInt64 == 0) = true then 0 else s.depth.toUInt64 - 1)) =
      fin o (go n x (i.toNat + m)
        { tok s false true (s.col + 1) with depth := s.depth - 1, ps := popTo s.depth s.ps }) := by
  at_facts
  have B1 := Bm (i.toNat + m) (by omega) (by omega)
  have Et : Enc (l13 h 0 1 (s.col + 1).toUInt64) (tok s false true (s.col + 1)) := l13_eq E B1 false true (s.col + 1)
  have Bt := Bnd_tok B1 false true (show s.col + 1 ≤ i.toNat + m by omega)
  obtain ⟨E7, L7⟩ := l7_eq (len' x) _ _ (i.toNat + m) s.depth Et Bt (by omega)
    (by show s.ps.length ≤ x.length; omega)
  have dd : (if (s.depth.toUInt64 == 0) = true then (0 : UInt64) else s.depth.toUInt64 - 1) = (s.depth - 1).toUInt64 := by
    have z0 : (s.depth.toUInt64 == 0) = (s.depth == 0) := nbeq (b := 0) (by omega) (by omega)
    simp only [z0]
    by_cases z : s.depth = 0
    · simp [z]
    · simp only [beq_iff_eq, z, ite_false]; apply UInt64.toNat_inj.1
      rw [usub (by rw [u64_of _ (by omega)]; simp; omega), u64_of _ (by omega), u64_of _ (by omega)]; simp
  rw [dd]
  have Bp := Bnd_suffix Bt (popTo_suffix s.depth s.ps).choose_spec
  exact K o _ _ _ _ (inc m (by omega) (by omega)) (by omega) (Enc_depth E7 (s.depth - 1))
    (Bnd_upd Bp rfl (by dsimp only [tok]; simp) (by dsimp only [tok]; omega) (by dsimp only [tok]; omega)
      (by dsimp only [tok]; omega)) (by rw [BufL.length_bset, L7, len_l13]; omega)

/-- a one-byte token with no other effect (`[`: `arg`; `]`: `te`) -/
theorem step_tok (K : Next n x) (A : At x i h s) (arg te : Bool) :
    l9 n x o (i + 1) (l13 h (bv arg) (bv te) (s.col + 1).toUInt64) =
      fin o (go n x (i.toNat + 1) (tok s arg te (s.col + 1))) := by
  at_facts
  have B1 := Bm (i.toNat + 1) (by omega) (by omega)
  exact K o _ _ _ _ i1 (by omega) (l13_eq E B1 arg te (s.col + 1)) (Bnd_tok B1 arg te (by omega))
    (by rw [len_l13]; omega)

/-- `;`: closes the innermost `let` of its depth -/
theorem step_semi (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1)
        (if (l8 (len' x) (l13 h 0 0 (s.col + 1).toUInt64) 2 s.depth.toUInt64 (bget (l13 h 0 0 (s.col + 1).toUInt64) 8)
            == 0) = true then bset (l13 h 0 0 (s.col + 1).toUInt64) 7 0
          else bset (l13 h 0 0 (s.col + 1).toUInt64) 8
            (l8 (len' x) (l13 h 0 0 (s.col + 1).toUInt64) 2 s.depth.toUInt64 (bget (l13 h 0 0 (s.col + 1).toUInt64) 8) - 1)) =
      fin o (go n x (i.toNat + 1) { tok s false false (s.col + 1) with
        ps := (popLet s.depth s.ps).getD s.ps,
        ok := (tok s false false (s.col + 1)).ok && (popLet s.depth s.ps).isSome }) := by
  at_facts
  have B1 := Bm (i.toNat + 1) (by omega) (by omega)
  have Et : Enc (l13 h 0 0 (s.col + 1).toUInt64) (tok s false false (s.col + 1)) := l13_eq E B1 false false (s.col + 1)
  have Bt := Bnd_tok B1 false false (show s.col + 1 ≤ i.toNat + 1 by omega)
  have g8 : bget (l13 h 0 0 (s.col + 1).toUInt64) 8 = s.ps.length.toUInt64 := Et.sp
  simp only [g8]
  rw [l8_eq (len' x) _ s.ps (i.toNat + 1) s.depth Et.ps (by omega) Bt.ps Bt.len (by omega)
    (by show s.ps.length ≤ x.length; omega)]
  cases hp : popLet s.depth s.ps with
  | none =>
    simp only [Option.map_none, Option.getD_none, Option.isSome_none, Bool.and_false]
    rw [show ((0 : Nat).toUInt64 == 0) = true from rfl, ite_eq_left rfl]
    exact K o _ _ _ _ i1 (by omega) (Enc_ok0 Et) ⟨Bt.B32, Bt.col, Bt.pk, Bt.dcol, Bt.depth, Bt.len, Bt.ps⟩
      (by rw [BufL.length_bset, len_l13]; omega)
  | some r =>
    simp only [Option.map_some, Option.getD_some, Option.isSome_some, Bool.and_true]
    obtain ⟨pre, hpre⟩ := popLet_suffix s.depth s.ps r hp
    have hrl : r.length + 1 ≤ x.length := by have := congrArg List.length hpre; simp at this; omega
    have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, u64_of _ (by omega)]; simp
    have m1 : (r.length + 1).toUInt64 - 1 = r.length.toUInt64 := UInt64.toNat_inj.1 (by
        rw [usub (by rw [u64_of _ (by omega)]; simp), u64_of _ (by omega), u64_of _ (by omega)]; simp)
    simp only [z, Bool.false_eq_true, ite_false, m1]
    exact K o _ _ _ _ i1 (by omega) (Enc_suffix Et (pre := pre) hpre) (Bnd_suffix Bt (pre := pre) hpre)
      (by rw [BufL.length_bset, len_l13]; omega)

/-- a word (`LaySpec.word`: header, scope word, keyword, argument) -/
theorem step_word (K : Next n x) (A : At x i h s) (cw0 : LexSpec.isW (x.getD i.toNat 0) = true) :
    l9 n x o (s1 (len' x) x i) (l19 x i (s1 (len' x) x i) h) =
      fin o (go n x (wordEnd x.length x i.toNat) (word x i.toNat (wordEnd x.length x i.toNat) s)) := by
  at_facts
  have hs : (s1 (len' x) x i).toNat = wordEnd x.length x i.toNat := s1_eq' x.length x i hx' (by omega)
  have wg : i.toNat < wordEnd x.length x i.toNat := by
    obtain ⟨m, hm⟩ : ∃ m, x.length = m + 1 := ⟨x.length - 1, by omega⟩
    rw [hm]; exact wordEnd_gt m x i.toNat a cw0
  have wl := wordEnd_le x.length x i.toNat (by omega)
  generalize hj : s1 (len' x) x i = j at hs
  have ij : i = (i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [u64_of _ (by omega)])
  have jj : j = (wordEnd x.length x i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [hs, u64_of _ (by omega)])
  have W := l19_eq x i.toNat (wordEnd x.length x i.toNat) hx' wg wl E Bd hl
  rw [← ij, ← jj] at W
  exact K o _ _ _ _ hs (by omega) W.1 W.2.2 W.2.1

/-- the scan at a token that may start a `let` body (NL): the state with the `let` closed is where the scan is -/
theorem At.cut (A : At x i h s) (ro : Option (List Pos)) (hs : ∀ r, ro = some r → ∃ pre, s.ps = pre ++ r) :
    At x i (l23 h (code ro).toUInt64) (cut s ro) := by
  obtain ⟨E', L', B'⟩ := l23_eq A.E A.Bd ro hs
  exact ⟨A.hx, A.lt, E', B', by rw [L']; exact A.hl⟩

/-- `l8` on the scan's state: the code of `popLet` -/
theorem At.l8 (A : At x i h s) :
    l8 (len' x) h 2 s.depth.toUInt64 (bget h 8) = (code (popLet s.depth s.ps)).toUInt64 := by
  at_facts
  rw [show bget h 8 = s.ps.length.toUInt64 from E.sp]
  exact l8_eq (len' x) h s.ps i.toNat s.depth E.ps (by omega) Bd.ps Bd.len (by omega)
    (by show s.ps.length ≤ x.length; omega)

theorem At.code (A : At x i h s) (ro : Option (List Pos)) (hs : ∀ r, ro = some r → ∃ pre, s.ps = pre ++ r) :
    code ro < 2 ^ 64 := by
  at_facts
  cases ro with
  | none => show (0 : Nat) < 2 ^ 64; decide
  | some r =>
    obtain ⟨pre, hpre⟩ := hs r rfl
    have hh := congrArg List.length hpre
    rw [List.length_append] at hh
    show r.length + 1 < 2 ^ 64; omega

/-- `(` `{` `⟨` with NL -/
theorem step_lpN (K : Next n x) (A : At x i h s) (m v : Nat) (h2 : m ≤ 3) (h1 : 1 ≤ m) (h3 : i.toNat + m ≤ x.length + 2)
    (hv : v ≤ 3) :
    l9 n x (l24 o (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))) i) (i + m.toUInt64)
        (bset (bset (l13 (l23 h (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8)))) 1 0 (s.col + 1).toUInt64) 6
          (s.depth.toUInt64 + 1)) 2 v.toUInt64) =
      fin o (con (nlR s false).isSome i.toNat
        (go n x (i.toNat + m) { tok (nl s false) true false (s.col + 1) with depth := s.depth + 1, pk := v })) := by
  rw [A.l8, l21_eq0 A.E A.Bd]
  have S := step_lp K (A.cut (nlR s false) (fun r => nlR_suffix)) m v h2 h1 h3 hv (o := l24 o (code (nlR s false)).toUInt64 i)
  rw [cut_col, cut_depth] at S
  rw [S, nl_fin _ _ _ _ (A.code _ (fun r => nlR_suffix))]; rfl

/-- a `,` -/
theorem step_comma (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1) (l32 h (l8 (len' x) h 3 s.depth.toUInt64 (bget h 8))) = fin o (go n x (i.toNat + 1) (comma s)) := by
  at_facts
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have k1 : s.col.toUInt64 + 1 = (s.col + 1).toUInt64 := A.col 1 (by omega)
  have B1 := Bm (i.toNat + 1) (by omega) (by omega)
  have q := l8_kd (len' x) h s.ps i.toNat 3 s.depth E.ps (by omega) Bd.ps (by omega) Bd.len (by omega)
    (by show s.ps.length ≤ x.length; omega)
  rw [popKd_fld] at q
  rw [show bget h 8 = s.ps.length.toUInt64 from E.sp, show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, q]
  unfold l32 comma; simp only [p0, k1]
  cases hp : popFld s.depth s.ps with
  | none => exact step_op1 K A 0 (by omega)
  | some r =>
    obtain ⟨pre, hpre⟩ := popFld_suffix _ _ _ hp
    have hne : r.length ≠ 0 := by
      intro e
      have : ∀ (t r : List Pos), popFld s.depth t = some r → r.length ≠ 0 := by
        intro t; induction t with
        | nil => intro r h; simp [popFld] at h
        | cons e t ih =>
          obtain ⟨e1, k, c⟩ := e; intro r h; simp only [popFld] at h
          split at h
          · split at h
            · cases h; simp
            · exact ih r h
          · cases h
      exact this _ _ hp e
    have hh := congrArg List.length hpre; rw [List.length_append] at hh
    have z : (r.length.toUInt64 == 0) = false := by rw [ub, u64_of _ (by omega)]; simpa using hne
    simp only [Option.map_some, Option.getD_some, z, Bool.false_eq_true, ite_false]
    have Eo := l16_eq E B1 3 (s.col + 1)
    have Bo := Bnd_op B1 (k := 3) (by omega) (show s.col + 1 ≤ i.toNat + 1 by omega)
    exact K o _ _ _ _ i1 (by omega) (Enc_suffix Eo (pre := pre) hpre) (Bnd_suffix Bo (pre := pre) hpre)
      (by rw [BufL.length_bset, len_l16]; omega)

/-- `[` with NL -/
theorem step_lbN (K : Next n x) (A : At x i h s) :
    l9 n x (l24 o (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))) i) (i + 1)
        (l13 (l23 h (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8)))) 1 0 (s.col + 1).toUInt64) =
      fin o (con (nlR s false).isSome i.toNat (go n x (i.toNat + 1) (tok (nl s false) true false (s.col + 1)))) := by
  rw [A.l8, l21_eq0 A.E A.Bd]
  have S := step_tok K (A.cut (nlR s false) (fun r => nlR_suffix)) true false
    (o := l24 o (code (nlR s false)).toUInt64 i)
  rw [cut_col] at S
  rw [nl_fin _ _ _ _ (A.code _ (fun r => nlR_suffix))] at S
  exact S

/-- a text or a character constant with NL: an argument, and an argument can follow -/
theorem step_quo (K : Next n x) (A : At x i h s) :
    l9 n x (l24 o (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))) i) (l33 (len' x) x (i + 1) (rd x i))
        (l13 (l23 h (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8)))) 1 1 (s.col.toUInt64 + (l33 (len' x) x (i + 1) (rd x i) - i))) =
      fin o (con (nlR s false).isSome i.toNat (go n x (quo x.length x (i.toNat + 1) (byte x i.toNat))
        (tok (nl s false) true true (s.col + (quo x.length x (i.toNat + 1) (byte x i.toNat) - i.toNat))))) := by
  rw [A.l8, l21_eq0 A.E A.Bd]
  have C := A.cut (nlR s false) (fun r => nlR_suffix)
  at_facts
  have hb : byte x i.toNat < 256 := by unfold byte; exact UInt8.toNat_lt _
  have hc : rd x i = (byte x i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [rd_toNat, u64_of _ (by omega)])
  have q := l33_eq x.length x (i + 1) (byte x i.toNat) hx' (by omega) hb
  rw [← hc, i1] at q
  have g1 := quo_ge x.length x (i.toNat + 1) (byte x i.toNat)
  have g2 := quo_le x.length x (i.toNat + 1) (byte x i.toNat) (by omega)
  have q' : (l33 (len' x) x (i + 1) (rd x i)).toNat = quo x.length x (i.toNat + 1) (byte x i.toNat) := q
  generalize quo x.length x (i.toNat + 1) (byte x i.toNat) = j at *
  have cc : s.col.toUInt64 + (l33 (len' x) x (i + 1) (rd x i) - i) = (s.col + (j - i.toNat)).toUInt64 := by
    have e : (l33 (len' x) x (i + 1) (rd x i) - i).toNat = j - i.toNat := by rw [usub (by omega), q']
    apply UInt64.toNat_inj.1
    rw [U64.toNat_add _ _ (by rw [u64_of _ (by omega), e]; omega), u64_of _ (by omega), e, u64_of _ (by omega)]
  rw [cc]
  have B1 := C.Bm j (by omega) (by omega)
  have hl := C.hl
  have S := K (l24 o (code (nlR s false)).toUInt64 i) _ _ _ _ q' (by omega) (l13_eq C.E B1 true true (s.col + (j - i.toNat)))
    (Bnd_tok B1 true true (by omega)) (by rw [len_l13]; omega)
  rw [nl_fin _ _ _ _ (A.code _ (fun r => nlR_suffix))] at S
  exact S

/-- a word with NL -/
theorem step_wordN (K : Next n x) (A : At x i h s) (cw0 : LexSpec.isW (x.getD i.toNat 0) = true) :
    l9 n x (l24 o (l22 x i (s1 (len' x) x i) h (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))) i) (s1 (len' x) x i)
        (l19 x i (s1 (len' x) x i)
          (l23 h (l22 x i (s1 (len' x) x i) h (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))))) =
      fin o (con (nlW x i.toNat (wordEnd x.length x i.toNat) s).isSome i.toNat
        (go n x (wordEnd x.length x i.toNat)
          (word x i.toNat (wordEnd x.length x i.toNat) (nlS x i.toNat (wordEnd x.length x i.toNat) s)))) := by
  at_facts
  have hs : (s1 (len' x) x i).toNat = wordEnd x.length x i.toNat := s1_eq' x.length x i hx' (by omega)
  have wg : i.toNat < wordEnd x.length x i.toNat := by
    obtain ⟨m, hm⟩ : ∃ m, x.length = m + 1 := ⟨x.length - 1, by omega⟩
    rw [hm]; exact wordEnd_gt m x i.toNat a cw0
  have wl := wordEnd_le x.length x i.toNat (by omega)
  have ij : i = (i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [u64_of _ (by omega)])
  have jj : s1 (len' x) x i = (wordEnd x.length x i.toNat).toUInt64 :=
    UInt64.toNat_inj.1 (by rw [hs, u64_of _ (by omega)])
  have q := l22_eq x i.toNat (wordEnd x.length x i.toNat) hx' wg wl E Bd
  rw [← ij, ← jj] at q
  rw [A.l8, q]
  have S := step_word K (A.cut (nlW x i.toNat (wordEnd x.length x i.toNat) s) (fun r => nlW_suffix)) cw0
    (o := l24 o (code (nlW x i.toNat (wordEnd x.length x i.toNat) s)).toUInt64 i)
  rw [S, nl_fin _ _ _ _ (A.code _ (fun r => nlW_suffix))]; rfl

theorem l37_ok (a b : UInt8) : l37 a.toUInt64 b.toUInt64 = bv (afterDot a b) := by
  unfold l37 afterDot LexSpec.isD
  simp only [LexSpec.s0_eq, beq_iff_eq]
  have E : ∀ n : UInt64, a.toUInt64 = n ↔ a.toNat = n.toNat := fun n => by rw [← UInt64.toNat_inj]; simp
  have e48 : (a != 48) = decide (a.toNat ≠ 48) := by
    by_cases h : a = 48
    · subst h; rfl
    · have : a.toNat ≠ 48 := fun e => h (UInt8.toNat_inj.1 e)
      simp [h, this]
  simp only [e48, UInt64.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, E, UInt8.toNat_toUInt64]
  have h0 : LexSpec.isW a = true → True := fun _ => trivial
  cases LexSpec.isW a <;> cases LexSpec.isW b <;> simp [bv]
  all_goals (repeat' split) <;> first | rfl | omega | (simp_all; done) | (simp_all; omega)

/-- a `.` -/
theorem step_dot (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1) (l25 h (l37 (rd x (i + 1)) (rd x (i + 2))) (if i == 0 then 0 else if rd x (i - 1) == 32 then 1 else 0)
        (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8))) (if i == 0 then 0 else s0 (rd x (i - 1)))) =
      fin o (go n x (i.toNat + 1) (dotTok s (afterDot (x.getD (i.toNat + 1) 0) (x.getD (i.toNat + 2) 0)) (i.toNat != 0 && byte x (i.toNat - 1) == 32)
        (i.toNat != 0 && LexSpec.isW (x.getD (i.toNat - 1) 0)))) := by
  at_facts
  have p3 : bget h 3 = bv s.adj := E.adj
  have p0 : bget h 0 = s.col.toUInt64 := E.col
  have p2 : (bget h 2 == 1) = (s.pk == 1) := by
    rw [show bget h 2 = s.pk.toUInt64 from E.pk]; exact nbeq (b := 1) (by omega) (by omega)
  have k1 : s.col.toUInt64 + 1 = (s.col + 1).toUInt64 := A.col 1 (by omega)
  have i2' : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have w0 : l37 (rd x (i + 1)) (rd x (i + 2)) = bv (afterDot (x.getD (i.toNat + 1) 0) (x.getD (i.toNat + 2) 0)) := by
    rw [LexSpec.rd_eq, LexSpec.rd_eq, i1, i2']; exact l37_ok _ _
  have b0 : (if i == 0 then (0 : UInt64) else if rd x (i - 1) == 32 then 1 else 0) = bv (i.toNat != 0 && byte x (i.toNat - 1) == 32) := by
    by_cases z : i = 0
    · subst z; rfl
    · have z' : i.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.1 e)
      have q : (i - 1).toNat = i.toNat - 1 := by rw [usub (by simp; omega)]; rfl
      rw [ite_eq_right (by simpa using z), rdb, q]
      have z2 : (i.toNat != 0) = true := by simpa using z'
      rw [z2, Bool.true_and]
      cases hb : byte x (i.toNat - 1) == 32 <;> simp [bv, hb]
  have a0 : (if i == 0 then (0 : UInt64) else s0 (rd x (i - 1))) = bv (i.toNat != 0 && LexSpec.isW (x.getD (i.toNat - 1) 0)) := by
    by_cases z : i = 0
    · subst z; rfl
    · have z' : i.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.1 e)
      have q : (i - 1).toNat = i.toNat - 1 := by rw [usub (by simp; omega)]; rfl
      have z2 : (i.toNat != 0) = true := by simpa using z'
      rw [ite_eq_right (by simpa using z), LexSpec.rd_eq, LexSpec.s0_eq, q, z2, Bool.true_and]
      cases LexSpec.isW (x.getD (i.toNat - 1) 0) <;> rfl
  have r0 : (l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8)) == 0) = !(nlR s false).isSome := by
    rw [A.l8, l21_eq0 E Bd]
    cases hr : nlR s false with
    | none => rfl
    | some r =>
      obtain ⟨pre, hp⟩ := nlR_suffix hr
      have : r.length ≤ s.ps.length := by rw [hp]; simp
      simp only [code, Option.map_some, Option.getD_some, Option.isSome_some, Bool.not_true]
      rw [ub, u64_of _ (by omega)]; simp
  have Bi := Bm (i.toNat + 1) (by omega) (by omega)
  -- the state without the test, and the test
  have T : ∃ g t, (if (bv s.adj == 1) = true then l16 h 0 (s.col + 1).toUInt64 else l13 h 1 0 (s.col + 1).toUInt64) = g ∧
      (if s.adj = true then opTok s 0 (s.col + 1) else tok s true false (s.col + 1)) = t ∧ Enc g t ∧ Bnd t (i.toNat + 1) ∧
      g.length = h.length := by
    cases s.adj
    · exact ⟨_, _, rfl, rfl, l13_eq E Bi true false (s.col + 1), Bnd_tok Bi true false (by omega), len_l13 _ _ _ _⟩
    · exact ⟨_, _, rfl, rfl, l16_eq E Bi 0 (s.col + 1), Bnd_op Bi (by omega) (by omega), len_l16 _ _ _⟩
  obtain ⟨g, t, hg, ht, Eg, Bt, Lg⟩ := T
  rw [w0, b0, a0]
  generalize afterDot (x.getD (i.toNat + 1) 0) (x.getD (i.toNat + 2) 0) = w
  generalize (i.toNat != 0 && byte x (i.toNat - 1) == 32) = b
  generalize (i.toNat != 0 && LexSpec.isW (x.getD (i.toNat - 1) 0)) = p
  have Z : (if bv w == 0 then (0 : UInt64) else if bv s.adj == 1 then 1 else if bv p == 1 then 0 else
      if l21 h 0 (l8 (len' x) h 2 s.depth.toUInt64 (bget h 8)) == 0 then (if bget h 2 == 1 then bv b else 1) else 0) =
      bv (w && (s.adj || (!p && ((s.pk != 1 || b) && !(nlR s false).isSome)))) := by
    rw [r0, p2]
    simp only [bne]
    cases w <;> cases s.adj <;> cases (nlR s false).isSome <;> cases (s.pk == 1) <;> cases b <;> cases p <;> rfl
  unfold l25 dotTok
  simp only [p3, p0, k1, Z, hg, ht]
  generalize (w && (s.adj || (!p && ((s.pk != 1 || b) && !(nlR s false).isSome)))) = q
  cases q
  · simp only [bv, Bool.and_false, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    exact K o _ _ _ _ i1 (by omega) (Enc_ok0 Eg) ⟨Bt.B32, Bt.col, Bt.pk, Bt.dcol, Bt.depth, Bt.len, Bt.ps⟩ (by rw [BufL.length_bset, Lg]; omega)
  · simp only [bv, Bool.and_true, show ((1 : UInt64) == 1) = true from rfl, ite_true]
    exact K o _ _ _ _ i1 (by omega) Eg Bt (by rw [Lg]; omega)

/-- any other byte: an operator of its column width -/
theorem step_other (K : Next n x) (A : At x i h s) :
    l9 n x o (i + 1) (l16 h 0 (s.col.toUInt64 + l2 (rd x i))) =
      fin o (go n x (i.toNat + 1) (opTok s 0 (s.col + cw (byte x i.toNat)))) := by
  at_facts
  have cwb : cw (byte x i.toNat) ≤ 1 := by unfold cw; split <;> (try split) <;> simp
  have l2e : (l2 (byte x i.toNat).toUInt64).toNat = cw (byte x i.toNat) := l2_eq _ (byte_lt x i.toNat)
  have kc : s.col.toUInt64 + l2 (byte x i.toNat).toUInt64 = (s.col + cw (byte x i.toNat)).toUInt64 := by
    apply UInt64.toNat_inj.1; rw [U64.toNat_add _ _ (by rw [l2e, u64_of _ (by omega)]; omega), l2e, u64_of _ (by omega),
      u64_of _ (by omega)]
  rw [rd_eq', kc]
  exact K o _ _ _ _ i1 (by omega) (l16_eq E (Bm _ (Nat.le_succ _) (by omega)) 0 _) (Bnd_op (Bm _ (by omega) (by omega)) (by omega) (by omega))
    (by rw [len_l16]; omega)

end

/-- the scan: induction on the fuel; the step is the table of byte cases, in the order of `LaySpec.go` -/
theorem l9_eq : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (h : Buf) (s : St), x.length + 8 < 2 ^ 32 →
    i.toNat ≤ x.length + 2 → Enc h s → Bnd s i.toNat → h.length ≤ 9 + 4 * i.toNat → ∀ o : Buf,
    l9 n x o i h = fin o (go n x i.toNat s)
  | 0, x, i, h, s, hx, hi, E, Bd, hl, o => by
      simp only [l9, go]
      by_cases a : i.toNat < x.length
      · rw [ite_eq_left ((LexSpec.lt_len (by omega)).2 a), ite_eq_left a]; simp [fin]; rfl
      · rw [ite_eq_right (fun e => a ((LexSpec.lt_len (by omega)).1 e)), ite_eq_right a]
        simp only [fin, List.map_nil, List.append_nil]; exact congrArg _ E.ok
  | n + 1, x, i, h, s, hx, hi, E, Bd, hl, o => by
      have hx' : x.length < 2 ^ 32 := by omega
      have K : Next n x := by
        intro o' j' h' s' j hj a b c d; subst hj; exact l9_eq n x j' h' s' hx a b c d o'
      simp only [l9, go]
      by_cases a : i.toNat < x.length
      case neg =>
        rw [ite_eq_right (fun e => a ((LexSpec.lt_len hx').1 e)), ite_eq_right a]
        simp only [fin, List.map_nil, List.append_nil]; exact congrArg _ E.ok
      rw [ite_eq_left ((LexSpec.lt_len hx').2 a), ite_eq_left a]
      have A : At x i h s := ⟨hx, a, E, Bd, hl⟩
      -- C's reads as the spec's: the bytes at `i`, `i + 1`, `i + 2`, the column, the line-start flag, the depth
      have i1 := A.i1; have i2 := A.i2
      have p0 : bget h 0 = s.col.toUInt64 := E.col
      have p1 : bget h 1 = bv s.bol := E.bol
      have p6 : bget h 6 = s.depth.toUInt64 := E.depth
      have k1 : s.col.toUInt64 + 1 = (s.col + 1).toUInt64 := A.col 1 (by omega)
      have k2 : s.col.toUInt64 + 2 = (s.col + 2).toUInt64 := A.col 2 (by omega)
      have k3 : s.col.toUInt64 + 3 = (s.col + 3).toUInt64 := A.col 3 (by omega)
      have w0 : (s0 (rd x i) == 1) = LexSpec.isW (x.getD i.toNat 0) := by
        rw [LexSpec.rd_eq, LexSpec.s0_eq]; cases LexSpec.isW (x.getD i.toNat 0) <;> rfl
      simp only [rdb, i1, i2, p0, p1, p6, k1, k2, k3, w0, UInt64.reduceToNat]
      -- the table: byte → case lemma
      by_cases c10 : (byte x i.toNat == 10) = true
      · rw [ite_eq_left c10, ite_eq_left c10]; exact step_nl K A
      rw [ite_eq_right c10, ite_eq_right c10]
      by_cases c32 : (byte x i.toNat == 32) = true
      · rw [ite_eq_left c32, ite_eq_left c32]; exact step_sp K A
      rw [ite_eq_right c32, ite_eq_right c32]
      by_cases c13 : (byte x i.toNat == 13) = true
      · rw [ite_eq_left c13, ite_eq_left c13]; exact step_sp K A
      rw [ite_eq_right c13, ite_eq_right c13]
      by_cases c45 : (byte x i.toNat == 45) = true
      · rw [ite_eq_left c45, ite_eq_left c45]
        by_cases d45 : (byte x (i.toNat + 1) == 45) = true
        · rw [ite_eq_left d45, ite_eq_left d45]; exact step_line K A d45
        · rw [ite_eq_right d45, ite_eq_right d45]; exact step_op1 K A 0 (by omega)
      rw [ite_eq_right c45, ite_eq_right c45]
      by_cases c47 : (byte x i.toNat == 47) = true
      · rw [ite_eq_left c47, ite_eq_left c47]
        by_cases d45 : (byte x (i.toNat + 1) == 45) = true
        · rw [ite_eq_left d45, ite_eq_left d45]
          by_cases e45 : (byte x (i.toNat + 2) == 45) = true
          · rw [ite_eq_left e45, ite_eq_left e45]; exact step_doc K A d45 e45
          rw [ite_eq_right e45, ite_eq_right e45]
          by_cases e33 : (byte x (i.toNat + 2) == 33) = true
          · rw [ite_eq_left e33, ite_eq_left e33]; exact step_mdoc K A d45 e33
          · rw [ite_eq_right e33, ite_eq_right e33]; exact step_blk K A d45
        · rw [ite_eq_right d45, ite_eq_right d45]; exact step_op1 K A 0 (by omega)
      rw [ite_eq_right c47, ite_eq_right c47]
      by_cases c124 : (byte x i.toNat == 124) = true
      · rw [ite_eq_left c124, ite_eq_left c124]
        by_cases d124 : (byte x (i.toNat + 1) == 124) = true
        · rw [ite_eq_left d124, ite_eq_left d124]
          have hl1 : i.toNat + 1 < x.length := byte_pos (by simp at d124; omega)
          by_cases e124 : (byte x (i.toNat + 2) == 124) = true
          · rw [ite_eq_left e124, ite_eq_left e124]; exact step_op K A 0 3 (by omega) (by omega) (by omega) (by omega)
          · rw [ite_eq_right e124, ite_eq_right e124]; exact step_op K A 0 2 (by omega) (by omega) (by omega) (by omega)
        rw [ite_eq_right d124, ite_eq_right d124]
        by_cases d62 : (byte x (i.toNat + 1) == 62) = true
        · rw [ite_eq_left d62, ite_eq_left d62]; exact step_op K A 0 2 (by omega) (by omega) (by omega) (by omega)
        · rw [ite_eq_right d62, ite_eq_right d62]; exact step_bar K A
      rw [ite_eq_right c124, ite_eq_right c124]
      by_cases c60 : (byte x i.toNat == 60) = true
      · rw [ite_eq_left c60, ite_eq_left c60]
        by_cases d60 : (byte x (i.toNat + 1) == 60) = true
        · rw [ite_eq_left d60, ite_eq_left d60]
          by_cases e60 : (byte x (i.toNat + 2) == 60) = true
          · rw [ite_eq_left e60, ite_eq_left e60]; exact step_op K A 0 3 (by omega) (by omega) (by omega) (by omega)
          · rw [ite_eq_right e60, ite_eq_right e60]; exact step_op1 K A 0 (by omega)
        rw [ite_eq_right d60, ite_eq_right d60]
        by_cases d124 : (byte x (i.toNat + 1) == 124) = true
        · rw [ite_eq_left d124, ite_eq_left d124]; exact step_op K A 0 2 (by omega) (by omega) (by omega) (by omega)
        · rw [ite_eq_right d124, ite_eq_right d124]; exact step_op1 K A 0 (by omega)
      rw [ite_eq_right c60, ite_eq_right c60]
      by_cases c64 : (byte x i.toNat == 64) = true
      · rw [ite_eq_left c64, ite_eq_left c64]
        by_cases d91 : (byte x (i.toNat + 1) == 91) = true
        · rw [ite_eq_left d91, ite_eq_left d91]; exact step_attr K A d91
        · rw [ite_eq_right d91, ite_eq_right d91]; exact step_op1 K A 0 (by omega)
      rw [ite_eq_right c64, ite_eq_right c64]
      by_cases cq : (byte x i.toNat == 34 || byte x i.toNat == 39) = true
      · rw [ite_eq_left (by rw [l34_eq]; exact cq), ite_eq_left cq]; exact step_quo K A
      rw [ite_eq_right (by rw [l34_eq]; exact cq), ite_eq_right cq]
      have w26 := l26_eq A
      by_cases c40 : (openW x i.toNat != 0) = true
      · rw [ite_eq_left c40] at w26
        have hw : openW x i.toNat = 1 ∨ (openW x i.toNat = 3 ∧ byte x (i.toNat + 2) ≠ 0) := by
          rcases openW_cases x i.toNat with e | e
          · simp [e] at c40
          · exact e
        have hw3 : openW x i.toNat ≤ 3 := by omega
        have hw1 : 1 ≤ openW x i.toNat := by omega
        have hwl : i.toNat + openW x i.toNat ≤ x.length + 2 := by
          rcases hw with e | ⟨e, e2⟩
          · omega
          · have := byte_pos e2; omega
        have g0 : 0 < l26 x i (rd x i) := by rw [w26, ult, u64_of _ (by omega)]; simp; omega
        have g4 : l26 x i (rd x i) < 4 := by rw [w26, ult, u64_of _ (by omega)]; simp; omega
        have v3 : (if (byte x i.toNat == 123) = true then (3 : UInt64) else 0) =
            (if (byte x i.toNat == 123) = true then 3 else 0 : Nat).toUInt64 := by split <;> rfl
        rw [ite_eq_left g0, ite_eq_left g4, ite_eq_left c40, w26, v3]
        exact step_lpN K A _ _ hw3 hw1 hwl (by split <;> omega)
      rw [ite_eq_right c40] at w26
      by_cases c41 : (closeW x i.toNat != 0) = true
      · rw [ite_eq_left c41] at w26
        have hw : closeW x i.toNat = 1 ∨ (closeW x i.toNat = 3 ∧ byte x (i.toNat + 2) ≠ 0) := by
          rcases closeW_cases x i.toNat with e | e
          · simp [e] at c41
          · exact e
        have hw3 : closeW x i.toNat ≤ 3 := by omega
        have hw1 : 1 ≤ closeW x i.toNat := by omega
        have hwl : i.toNat + closeW x i.toNat ≤ x.length + 2 := by
          rcases hw with e | ⟨e, e2⟩
          · omega
          · have := byte_pos e2; omega
        have g0 : 0 < l26 x i (rd x i) := by rw [w26, ult, u64_of _ (by omega)]; simp
        have g4 : ¬ l26 x i (rd x i) < 4 := by rw [w26, ult, u64_of _ (by omega)]; simp
        have g5 : l26 x i (rd x i) - 4 = (closeW x i.toNat).toUInt64 := by
          rw [w26]; apply UInt64.toNat_inj.1
          rw [usub (by rw [u64_of _ (by omega)]; simp), u64_of _ (by omega), u64_of _ (by omega)]; simp
        rw [ite_eq_left g0, ite_eq_right g4, ite_eq_right c40, ite_eq_left c41, g5]
        exact step_rp K A _ hw3 hw1 hwl
      rw [ite_eq_right c41] at w26
      rw [ite_eq_right (by rw [w26]; decide), ite_eq_right c40, ite_eq_right c41]
      by_cases c44 : (byte x i.toNat == 44) = true
      · rw [ite_eq_left c44, ite_eq_left c44]; exact step_comma K A
      rw [ite_eq_right c44, ite_eq_right c44]
      by_cases c91 : (byte x i.toNat == 91) = true
      · rw [ite_eq_left c91, ite_eq_left c91]; exact step_lbN K A
      rw [ite_eq_right c91, ite_eq_right c91]
      by_cases c93 : (byte x i.toNat == 93) = true
      · rw [ite_eq_left c93, ite_eq_left c93]; exact step_tok K A false true
      rw [ite_eq_right c93, ite_eq_right c93]
      by_cases c59 : (byte x i.toNat == 59) = true
      · rw [ite_eq_left c59, ite_eq_left c59]; exact step_semi K A
      rw [ite_eq_right c59, ite_eq_right c59]
      by_cases c61 : (byte x i.toNat == 61) = true
      · rw [ite_eq_left c61, ite_eq_left c61]
        by_cases d62 : (byte x (i.toNat + 1) == 62) = true
        · rw [ite_eq_left d62, ite_eq_left d62]; exact step_op K A 2 2 (by omega) (by omega) (by omega) (by omega)
        · rw [ite_eq_right d62, ite_eq_right d62]; exact step_op1 K A 0 (by omega)
      rw [ite_eq_right c61, ite_eq_right c61]
      by_cases c46 : (byte x i.toNat == 46) = true
      · rw [ite_eq_left c46, ite_eq_left c46]; exact step_dot K A
      rw [ite_eq_right c46, ite_eq_right c46]
      by_cases cw0 : LexSpec.isW (x.getD i.toNat 0) = true
      · rw [ite_eq_left cw0, ite_eq_left cw0]; exact step_wordN K A cw0
      · rw [ite_eq_right cw0, ite_eq_right cw0]; exact step_other K A

/-- the whole scan: the NL offsets, then the verdict -/
theorem l28_eq (x : List UInt8) (hx : x.length + 8 < 2 ^ 32) :
    l28 x = (sites x).map Nat.toUInt64 ++ [bv (scanOk x)] := by
  have e := l9_eq x.length x 0 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 0) 1) 0) 0) 0) 0) 0) 1) 0)
    ⟨0, true, 0, false, false, 0, 0, [], true⟩ hx (by simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, ⟨0, rfl, by simp⟩⟩
    ⟨by decide, by simp, by simp, by simp, by simp, by simp, fun e he => by simp at he⟩ (by simp [bpush, bnew]) bnew
  unfold l28 scanOk sites
  rw [show len' x = x.length from rfl, e]
  simp [fin, bnew, bpush]

theorem sites_len (x : List UInt8) : (sites x).length ≤ x.length := (go_sites _ _ _ _).1
theorem sites_lt (x : List UInt8) : ∀ j ∈ sites x, j < x.length := (go_sites _ _ _ _).2

theorem l40_eq (x : List UInt8) (hx : x.length < 2 ^ 32) : ∀ (n : Nat) (i : UInt64), i.toNat ≤ x.length → x.length ≤ i.toNat + n → l40 n x i = bv (crLf (x.drop i.toNat))
  | 0, i, _, h => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, hi, h => by
    simp only [l40]
    by_cases hl : i.toNat < x.length
    · have e1 := inc1 (i := i) (by omega)
      have ih := l40_eq x hx n (i + 1) (by omega) (by omega)
      rw [e1] at ih
      have hd : (x.drop (i.toNat + 1)).head? = x[i.toNat + 1]? := by rw [List.head?_drop]
      rw [ite_eq_left ((lt_len' hx).2 hl), List.drop_eq_getElem_cons hl, crLf, ih, rdb, rdb, e1, hd]
      have g : byte x i.toNat = x[i.toNat].toNat := by unfold byte; simp [List.getD, List.getElem?_eq_getElem hl]
      have g' : (byte x (i.toNat + 1) == 10) = (x[i.toNat + 1]? == some 10) := by
        unfold byte List.getD; generalize x[i.toNat + 1]? = o; cases o with
        | none => rfl
        | some b => rw [Bool.eq_iff_iff]; simp [← UInt8.toNat_inj]
      rw [g, show (13 : UInt64).toNat = 13 from rfl, show (10 : UInt64).toNat = 10 from rfl, g']
      by_cases c : x[i.toNat] = 13
      · rw [c]; cases x[i.toNat + 1]? == some 10 <;> simp [bv]
      · have c' : ¬ x[i.toNat].toNat = 13 := fun e => c (UInt8.toNat_inj.1 e)
        rw [ite_eq_right (by simp [c']), show (x[i.toNat] != 13) = true by simp [c], Bool.true_or, Bool.true_and]
    · rw [ite_eq_right (fun q => hl ((lt_len' hx).1 q)), List.drop_eq_nil_of_le (by omega)]; rfl

/-- **C's layout check is the spec** -/
theorem l10_eq (x : List UInt8) (hx : x.length + 8 < 2 ^ 32) : l10 x = bv (layOk x) := by
  have hl := sites_len x
  unfold l10 layOk
  rw [l40_eq x (by omega) _ 0 (Nat.zero_le _) (by show x.length ≤ 0 + x.length; omega), show (0 : UInt64).toNat = 0 from rfl, List.drop_zero]
  cases crLf x
  · rfl
  rw [ite_eq_left (by rfl), Bool.true_and]
  simp only [l28_eq x hx, bsize, bget]
  have e : (((sites x).map Nat.toUInt64 ++ [bv (scanOk x)]).length.toUInt64 - 1).toNat = (sites x).length := by
    simp only [List.length_append, List.length_map, List.length_singleton]
    rw [usub (by rw [u64_of _ (by omega)]; simp), u64_of _ (by omega)]; simp
  rw [e]; simp

/-- soundness: C accepts only texts the spec accepts -/
theorem l10_sound (x : List UInt8) (hx : x.length + 8 < 2 ^ 32) (h : l10 x = 1) : layOk x = true := by
  rw [l10_eq x hx] at h; cases e : layOk x
  · rw [e] at h; exact absurd h (by decide)
  · rfl

end LaySpec
