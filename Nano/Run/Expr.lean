/- Gen's expression templates on the abstract machine `CallProbe.J` (Nano/Run/Call.lean).
Templates exactly as Nano/Codegen/Gen.lean emits them (g21/g22 push, g23 li, g25 LOCAL, g30/g31 BIN, g32 prims).
Every lemma is stated for an ARBITRARY live stack prefix: cells at or above the pre-op sp are untouched (except the result
cell), registers outside the written set are unchanged (s0 = x8, the heap top t5 = x30 included), and the push-type
templates take the capacity exit when t6 − 8 < t5. -/
import Nano.Run.Call
namespace CallProbe

theorem upd_ne {α} (f : Nat → α) {k i : Nat} (v : α) (h : i ≠ k) : upd f k v i = f i := upd_other f v h

/-- push to the capacity exit: t6 − 8 < t5 ⇒ the third instruction (`jal x0 oom`) transfers to the stub -/
theorem push_oom {C pc s r oom} (hC : At C pc (push r oom)) (h8 : 8 ≤ (s.x 31).toNat)
    (hh : (s.x 31).toNat < (s.x 30).toNat + 8) :
    run C 3 (pc, s) = some (((pc : Int) + 2 + oom).toNat, ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 8)), s.m, s.b, s.ly⟩) := by
  have lt : (s.x 31).toNat < 2 ^ 64 := (s.x 31).toNat_lt
  have e : ea (s.x 31) (-8) = (s.x 31).toNat - 8 := by simp [ea]; omega
  have t6' : (UInt64.ofNat ((s.x 31).toNat - 8)).toNat = (s.x 31).toNat - 8 := by
    simp; omega
  have h0 := hC.at 0 (by simp [push]); have h1 := hC.at 1 (by simp [push]); have h2 := hC.at 2 (by simp [push])
  simp only [push, Nat.add_zero] at h0 h1 h2
  simp at h0 h1 h2
  have c1 : ¬ (s.x 30).toNat ≤ (UInt64.ofNat ((s.x 31).toNat - 8)).toNat := by rw [t6']; omega
  have c2 : ¬ (s.x 30).toNat ≤ (s.x 31).toNat - 8 := by omega
  simp [run, step, h0, h1, h2, e, wr, upd_same, upd_other _ _ (show (30:Nat) ≠ 31 by decide), c2, t6',
    show pc + 1 + 1 = pc + 2 by omega]

/-! ## li (g23): the value in 11-bit pieces, top piece first: `addi d x0 top`, then `slli d d 11; addi d d piece` for each further piece;
`liN v` further pieces (0 to 5), the fewest that hold `v` -/
def liN (v : Nat) : Nat :=
  if v < 2048 then 0 else if v < 4194304 then 1 else if v < 8589934592 then 2 else if v < 17592186044416 then 3
  else if v < 36028797018963968 then 4 else 5
def liQ (d v : Nat) : Nat → List J
  | 0 => []
  | k + 1 => .slli d d 11 :: .addi d d ((v / 2 ^ (11 * k) % 2048 : Nat) : Int) :: liQ d v k
def liT (d : Nat) (v : UInt64) : List J :=
  .addi d 0 ((v.toNat / 2 ^ (11 * liN v.toNat) : Nat) : Int) :: liQ d v.toNat (liN v.toNat)

theorem liN_le (v : Nat) : liN v ≤ 5 := by unfold liN; repeat' split
                                           all_goals omega
/-- the top piece fits an `addi` -/
theorem liN_top (v : Nat) (h : v < 2 ^ 64) : v / 2 ^ (11 * liN v) < 2048 := by
  unfold liN; repeat' split
  all_goals simp only [Nat.reduceMul, Nat.reducePow] at *; omega
theorem liQ_len (d v) : ∀ k, (liQ d v k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [liQ, liQ_len d v k]; omega
theorem liT_len (d v) : (liT d v).length = 1 + 2 * liN v.toNat := by simp [liT, liQ_len]; omega
theorem liT_le (d : Nat) (v : UInt64) : (liT d v).length ≤ 11 := by rw [liT_len]; have := liN_le v.toNat; omega

theorem At.cons_tail {C pc a l} (h : At C pc (a :: l)) : At C (pc + 1) l := by
  have := h.right (l1 := [a]); simpa using this

/-- one more piece: `slli d d 11; addi d d piece` -/
theorem li_piece {C pc d v k} (s : St) (hd : d ≠ 0) (hv : v < 2 ^ 64) (hx : s.x d = UInt64.ofNat (v / 2 ^ (11 * (k + 1))))
    (hC : At C pc (liQ d v (k + 1))) :
    (s.x d <<< Nat.toUInt64 11).toNat = v / 2 ^ (11 * (k + 1)) * 2048 ∧
    v / 2 ^ (11 * (k + 1)) * 2048 + v / 2 ^ (11 * k) % 2048 = v / 2 ^ (11 * k) ∧
    step C (pc, s) = some (pc + 1, wr s d (s.x d <<< Nat.toUInt64 11)) ∧
    step C (pc + 1, wr s d (s.x d <<< Nat.toUInt64 11)) =
      some (pc + 2, ⟨upd s.x d (UInt64.ofNat (v / 2 ^ (11 * k))), s.m, s.b, s.ly⟩) := by
  have h0 : C[pc]? = some (.slli d d 11) := by simpa [liQ] using hC.at 0 (by simp [liQ])
  have h1 : C[pc + 1]? = some (.addi d d ((v / 2 ^ (11 * k) % 2048 : Nat) : Int)) := by simpa [liQ] using hC.at 1 (by simp [liQ])
  have e : v / 2 ^ (11 * (k + 1)) = v / 2 ^ (11 * k) / 2048 := by
    rw [show 11 * (k + 1) = 11 * k + 11 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hB : v / 2 ^ (11 * k) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  have sum : v / 2 ^ (11 * (k + 1)) * 2048 + v / 2 ^ (11 * k) % 2048 = v / 2 ^ (11 * k) := by rw [e]; omega
  have sh : (s.x d <<< Nat.toUInt64 11).toNat = v / 2 ^ (11 * (k + 1)) * 2048 := by
    rw [hx]; generalize v / 2 ^ (11 * (k + 1)) = A at *
    simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine ⟨sh, sum, by simp [step, h0], ?_⟩
  have ee : ea (s.x d <<< Nat.toUInt64 11) ((v / 2 ^ (11 * k) % 2048 : Nat) : Int) = v / 2 ^ (11 * k) := by
    simp only [ea, sh]; omega
  simp only [step, h1, wr, ite_eq_right hd, upd_same, ee, upd_upd]

/-- the pieces after the first -/
theorem liQ_run {C d v} (hd : d ≠ 0) (hv : v < 2 ^ 64) : ∀ (k pc : Nat) (s : St), At C pc (liQ d v k) →
    s.x d = UInt64.ofNat (v / 2 ^ (11 * k)) → run C (2 * k) (pc, s) = some (pc + 2 * k, ⟨upd s.x d (UInt64.ofNat v), s.m, s.b, s.ly⟩)
  | 0, pc, s, _, hx => by
    have : upd s.x d (UInt64.ofNat v) = s.x := by funext i; by_cases h : i = d <;> simp [upd, h, hx]
    simp [run, this]
  | k + 1, pc, s, hC, hx => by
    obtain ⟨-, -, a, b⟩ := li_piece s hd hv hx hC
    have hT : At C (pc + 2) (liQ d v k) := hC.cons_tail.cons_tail
    have ih := liQ_run hd hv k (pc + 2) ⟨upd s.x d (UInt64.ofNat (v / 2 ^ (11 * k))), s.m, s.b, s.ly⟩ hT (upd_same _ _ _)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [run, a, b, Option.bind_some, ih, upd_upd, show pc + 2 + 2 * k = pc + (2 * k + 1 + 1) by omega]

/-- the first piece -/
theorem li_first {C pc d} {v : UInt64} (s : St) (hd : d ≠ 0) (hx0 : s.x 0 = 0) (hC : At C pc (liT d v)) :
    step C (pc, s) = some (pc + 1, ⟨upd s.x d (UInt64.ofNat (v.toNat / 2 ^ (11 * liN v.toNat))), s.m, s.b, s.ly⟩) := by
  have h0 : C[pc]? = some (.addi d 0 ((v.toNat / 2 ^ (11 * liN v.toNat) : Nat) : Int)) := by
    simpa [liT] using hC.at 0 (by simp [liT])
  have e : ea 0 ((v.toNat / 2 ^ (11 * liN v.toNat) : Nat) : Int) = v.toNat / 2 ^ (11 * liN v.toNat) := by
    generalize v.toNat / 2 ^ (11 * liN v.toNat) = A
    simp only [ea, show (0 : UInt64).toNat = 0 from rfl]; omega
  simp only [step, h0, wr, ite_eq_right hd, hx0, e]

theorem li_run {C pc d} {v : UInt64} (s : St) (hd : d ≠ 0) (hx0 : s.x 0 = 0) (hC : At C pc (liT d v)) :
    ∃ s', run C (liT d v).length (pc, s) = some (pc + (liT d v).length, s') ∧ s'.x = upd s.x d v ∧ s'.m = s.m ∧ s'.b = s.b := by
  have r := liQ_run hd v.toNat_lt (liN v.toNat) (pc + 1)
    ⟨upd s.x d (UInt64.ofNat (v.toNat / 2 ^ (11 * liN v.toNat))), s.m, s.b, s.ly⟩ hC.cons_tail (upd_same _ _ _)
  refine ⟨⟨upd s.x d v, s.m, s.b, s.ly⟩, ?_, rfl, rfl, rfl⟩
  rw [liT_len, show 1 + 2 * liN v.toNat = 2 * liN v.toNat + 1 by omega]
  simp only [run, li_first s hd hx0 hC, Option.bind_some, r, upd_upd, UInt64.ofNat_toNat,
    show pc + 1 + 2 * liN v.toNat = pc + (2 * liN v.toNat + 1) by omega]

/-- push at an absolute position: the capacity stub is word `tgt` -/
def pushA (tgt q r : Nat) : List J := push r ((tgt : Int) - ((q : Int) + 2))

theorem pushA_len (tgt q r : Nat) : (pushA tgt q r).length = 4 := rfl

/-- CONST v (g21 (g23 o 5 v)) -/
def constT (tgt q : Nat) (v : UInt64) : List J := liT 5 v ++ pushA tgt (q + (liT 5 v).length) 5

/-! ## BIN: both operands to t0, t1 (g30, or g72 for a leaf), then g31: t0 := t0 op t1, stored at the stack top -/
/-- A4: a guarded op (the table's `guard` column: op 9, `divu`) is followed by the zero guard
`divu t1,t1,t1; srl t1,t1,t1; add t0,t0,t1` (`guard_div`) -/
def binG (op : Nat) : List J := if (OpTab.row op).guard then [.alu 9 6 6 6, .alu 7 6 6 6, .alu 1 5 5 6] else []
/-- both operands popped to t0, t1 (Gen's g30) -/
def popT (z : Nat) : List J := [.ld 6 31 0, .ld 5 31 8, .addi 31 31 z]
/-- BIN's op on t0, t1, the result stored at the stack top (Gen's g31) -/
def binO (op : Nat) : List J := .alu op 5 5 6 :: (binG op ++ [.sd 5 31 0])
/-- its length (2; 5 for a guarded op) -/
def binOL (op : Nat) : Nat := if (OpTab.row op).guard then 5 else 2
theorem binO_len (op : Nat) : (binO op).length = binOL op := by unfold binO binG binOL; split <;> rfl
/-- BIN's value is the ALU's for an unguarded op -/
theorem binR_aluf {op : Nat} (hop : OpTab.OpOk op) (h : op ≠ 9) : binR op = aluf op :=
  funext fun a => funext fun b => (OpTab.alu_lean hop (OpTab.guard_ne h) a b).symm

theorem binO_ne {op : Nat} (h : op ≠ 9) : binO op = [.alu op 5 5 6, .sd 5 31 0] := by
  simp [binO, binG, OpTab.guard_ne h]
theorem binO_9 : binO 9 = [.alu 9 5 5 6, .alu 9 6 6 6, .alu 7 6 6 6, .alu 1 5 5 6, .sd 5 31 0] := rfl

/-- ISIZE / LEN (g32 p = 1, 3): push t4 (the input length) -/
def lenT (tgt q : Nat) : List J := pushA tgt q 29

/-! ## BSIZE (g32 p = 6): top := header length word of the buffer on top -/
def bsizeT : List J := [.ld 5 31 0, .ld 5 5 0, .sd 5 31 0]

theorem bsize_run {C pc} (s : St) (hC : At C pc bsizeT) :
    run C 3 (pc, s) = some (pc + 3, ⟨upd s.x 5 (s.m (s.m (s.x 31).toNat).toNat), upd s.m (s.x 31).toNat (s.m (s.m (s.x 31).toNat).toNat), s.b, s.ly⟩) := by
  have h0 := hC.at 0 (by simp [bsizeT]); have h1 := hC.at 1 (by simp [bsizeT]); have h2 := hC.at 2 (by simp [bsizeT])
  simp [bsizeT] at h0 h1 h2
  have e0 : ea (s.x 31) 0 = (s.x 31).toNat := by simp [ea]
  have e1 : ∀ b : UInt64, ea b 0 = b.toNat := by intro b; simp [ea]
  simp [run, step, h0, h1, h2, wr, e0, e1, upd_same, upd_other _ _ (show (31:Nat) ≠ 5 by decide), upd_upd]

/-! ## RD (g32 p = 2): top := the input byte at index top (0 if out of range); t3 = input base, t4 = input length -/
def rdT : List J := [.ld 6 31 0, .addi 5 0 0, .bgeu 6 29 3, .alu 1 5 28 6, .lbu 5 5 0, .sd 5 31 0]

/-- RD with its exact step count (6 in range, 4 out of range) -/
theorem rd_runK {C pc} (s : St) (hC : At C pc rdT) (hx0 : s.x 0 = 0) (hb : (s.x 28).toNat + (s.x 29).toNat < 2 ^ 63) :
    run C (if (s.m (s.x 31).toNat).toNat < (s.x 29).toNat then 6 else 4) (pc, s) = some (pc + 6,
      ⟨upd (upd s.x 6 (s.m (s.x 31).toNat)) 5
          (if (s.m (s.x 31).toNat).toNat < (s.x 29).toNat then lbm s.m ((s.x 28).toNat + (s.m (s.x 31).toNat).toNat) else 0),
       upd s.m (s.x 31).toNat
          (if (s.m (s.x 31).toNat).toNat < (s.x 29).toNat then lbm s.m ((s.x 28).toNat + (s.m (s.x 31).toNat).toNat) else 0), s.b, s.ly⟩) := by
  have h0 := hC.at 0 (by simp [rdT]); have h1 := hC.at 1 (by simp [rdT]); have h2 := hC.at 2 (by simp [rdT])
  have h3 := hC.at 3 (by simp [rdT]); have h4 := hC.at 4 (by simp [rdT]); have h5 := hC.at 5 (by simp [rdT])
  simp [rdT] at h0 h1 h2 h3 h4 h5
  have e0 : ea (s.x 31) 0 = (s.x 31).toNat := by simp [ea]
  have e1 : ∀ b : UInt64, ea b 0 = b.toNat := by intro b; simp [ea]
  by_cases hi : (s.m (s.x 31).toNat).toNat < (s.x 29).toNat
  · rw [ite_eq_left hi]
    have hs : (s.x 28 + s.m (s.x 31).toNat).toNat = (s.x 28).toNat + (s.m (s.x 31).toNat).toNat := by
      rw [UInt64.toNat_add]; simp; omega
    have hc : ¬ (s.x 29).toNat ≤ (s.m (s.x 31).toNat).toNat := by omega
    simp [run, step, h0, h1, h2, h3, h4, h5, wr, e0, e1, hc, hs, hi, hx0, aluf, upd_same, upd_upd, upd_other _ _ (show (0:Nat) ≠ 6 by decide), upd_other _ _ (show (31:Nat) ≠ 5 by decide), upd_other _ _ (show (31:Nat) ≠ 6 by decide),
      upd_other _ _ (show (28:Nat) ≠ 5 by decide), upd_other _ _ (show (28:Nat) ≠ 6 by decide),
      upd_other _ _ (show (6:Nat) ≠ 5 by decide), upd_other _ _ (show (29:Nat) ≠ 5 by decide),
      upd_other _ _ (show (29:Nat) ≠ 6 by decide)]
  · rw [ite_eq_right hi]
    have hc : (s.x 29).toNat ≤ (s.m (s.x 31).toNat).toNat := by omega
    simp [run, step, h0, h1, h2, h5, wr, hc, hi, hx0, ea, aluf, upd_same, upd_other _ _ (show (0:Nat) ≠ 6 by decide), upd_other _ _ (show (31:Nat) ≠ 5 by decide), upd_other _ _ (show (31:Nat) ≠ 6 by decide),
      upd_other _ _ (show (29:Nat) ≠ 6 by decide), upd_other _ _ (show (29:Nat) ≠ 5 by decide), upd_other _ _ (show (6:Nat) ≠ 5 by decide), show ((pc : Int) + 1 + 1 + 3).toNat = pc + 5 by omega]

/-! ## BGET (g32 p = 7): top = index, below = buffer (layout [len][cap][words…]); result over the new top -/
def bgetT : List J :=
  [.ld 6 31 0, .ld 5 31 8, .addi 31 31 8, .ld 7 5 0, .addi 14 0 0, .bgeu 6 7 4, .slli 6 6 3, .alu 1 5 5 6, .ld 14 5 16, .sd 14 31 0]

/-- BGET with its exact step count (10 in range, 7 out of range) -/
theorem bget_runK {C pc} (s : St) (hC : At C pc bgetT) (hx0 : s.x 0 = 0) (hlt : (s.x 31).toNat + 16 < 2 ^ 63)
    (hb : (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat > (s.m (s.x 31).toNat).toNat →
      (s.m ((s.x 31).toNat + 8)).toNat + 16 + 8 * (s.m (s.x 31).toNat).toNat < 2 ^ 63) :
    ∃ s', run C (if (s.m (s.x 31).toNat).toNat < (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat then 10 else 7) (pc, s)
      = some (pc + 10, s') ∧
      s'.m = upd s.m ((s.x 31).toNat + 8)
        (if (s.m (s.x 31).toNat).toNat < (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat
         then s.m ((s.m ((s.x 31).toNat + 8)).toNat + 16 + 8 * (s.m (s.x 31).toNat).toNat) else 0) ∧
      s'.x 31 = UInt64.ofNat ((s.x 31).toNat + 8) ∧
      ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 31 → s'.x r = s.x r := by
  have h0 := hC.at 0 (by simp [bgetT]); have h1 := hC.at 1 (by simp [bgetT]); have h2 := hC.at 2 (by simp [bgetT])
  have h3 := hC.at 3 (by simp [bgetT]); have h4 := hC.at 4 (by simp [bgetT]); have h5 := hC.at 5 (by simp [bgetT])
  have h6 := hC.at 6 (by simp [bgetT]); have h7 := hC.at 7 (by simp [bgetT]); have h8 := hC.at 8 (by simp [bgetT])
  have h9 := hC.at 9 (by simp [bgetT])
  simp [bgetT] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have lt : (s.x 31).toNat < 2 ^ 64 := (s.x 31).toNat_lt
  have e0 : ea (s.x 31) 0 = (s.x 31).toNat := by simp [ea]
  have e8 : ea (s.x 31) 8 = (s.x 31).toNat + 8 := by simp [ea]; omega
  have t8 : (UInt64.ofNat ((s.x 31).toNat + 8)).toNat = (s.x 31).toNat + 8 := by simp only [UInt64.toNat_ofNat']; omega
  have t8' : (s.x 31 + 8).toNat = (s.x 31).toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  have e8'' : ea (s.x 31 + 8) 0 = (s.x 31).toNat + 8 := by simp only [ea, t8']; omega
  have e1 : ∀ b : UInt64, ea b 0 = b.toNat := by intro b; simp [ea]
  by_cases hi : (s.m (s.x 31).toNat).toNat < (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat
  · have hb' := hb hi
    simp only [ite_eq_left hi]
    have s3 : (s.m (s.x 31).toNat <<< 3).toNat = 8 * (s.m (s.x 31).toNat).toNat := by
      simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hc : ¬ (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat ≤ (s.m (s.x 31).toNat).toNat := by omega
    have sa : (s.m ((s.x 31).toNat + 8) + s.m (s.x 31).toNat <<< 3).toNat
        = (s.m ((s.x 31).toNat + 8)).toNat + 8 * (s.m (s.x 31).toNat).toNat := by
      rw [UInt64.toNat_add, s3]; simp; omega
    have ea16 : ea (s.m ((s.x 31).toNat + 8) + s.m (s.x 31).toNat <<< 3) 16
        = (s.m ((s.x 31).toNat + 8)).toNat + 16 + 8 * (s.m (s.x 31).toNat).toNat := by
      simp only [ea, sa]; omega
    simp [run, step, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, wr, e0, e8, e8'', e1, hx0, aluf, upd_same, upd_ne, hc, ea16]
    intro r h5' h6' h7' h14' h31'
    simp [upd, h5', h6', h7', h14', h31']
  · simp only [ite_eq_right hi]
    have hc : (s.m (s.m ((s.x 31).toNat + 8)).toNat).toNat ≤ (s.m (s.x 31).toNat).toNat := by omega
    simp [run, step, h0, h1, h2, h3, h4, h5, h9, wr, e0, e8, e8'', e1, hx0, aluf, upd_same, upd_ne, hc, show ((pc : Int) + 1 + 1 + 1 + 1 + 1 + 4).toNat = pc + 9 by omega]
    intro r h5' h6' h7' h14' h31'
    simp [upd, h5', h6', h7', h14', h31']

/-! ## LOCAL (g25 + g24): for each word, `ld t0, off(s0)` then the checked push.  Slot k < p (an argument slot) at
s0 + 16 + 8(p−1−k), slot k ≥ p at s0 − 8(k−p+1). -/
def offOf (p k : Nat) : Int := if k < p then ((8 * (p - 1 - k) + 16 : Nat) : Int) else -((8 * (k - p + 1) : Nat) : Int)
def slotAddr (p k s0 : Nat) : Nat := if k < p then s0 + 16 + 8 * (p - 1 - k) else s0 - 8 * (k - p + 1)

def localT (tgt p : Nat) : Nat → Nat → Nat → List J
  | _, _, 0 => []
  | k, q, w + 1 => [.ld 5 8 (offOf p k)] ++ pushA tgt (q + 1) 5 ++ localT tgt p (k + 1) (q + 5) w

theorem localT_len (tgt p : Nat) : ∀ w k q, (localT tgt p k q w).length = 5 * w
  | 0, _, _ => rfl
  | w + 1, k, q => by simp [localT, pushA, push, localT_len tgt p w]; omega

theorem ea_slot (p k s0 : Nat) (hs : s0 < 2 ^ 62) (u : UInt64)
    (hu : u.toNat = s0) : ea u (offOf p k) = slotAddr p k s0 := by
  unfold ea offOf slotAddr; rw [hu]; split <;> omega

end CallProbe
