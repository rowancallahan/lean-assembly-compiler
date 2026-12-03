/- KswPort: the nano port `ksw.lean` as Lean definitions, next to lean-align's `MapSpec.bandEnd`, with the reference
   `ref`, a differential test and the proved part of `m x = ref x`. NOT built by this repo's lake targets (it imports
   lean-align). Check: `Testing/nano/align/ksw/ksw_run.sh` (runs `lake env lean` inside a lean-align checkout).
   The block between the BEGIN/END PORT marks must equal the non-comment lines of ksw.lean (ksw_run.sh diffs them).
   No sorry here; the open goals are in KswTodo.lean. -/
import MapperBandProof
import Std.Tactic.BVDecide
namespace KswPort
-- nano prelude (copy of Nano/Main/Prelude.lean)
def rd (xs : List UInt8) (i : UInt64) : UInt64 := (xs.getD i.toNat 0).toUInt64
def len (xs : List UInt8) : UInt64 := xs.length.toUInt64
def put (o : List UInt8) (b : UInt64) : List UInt8 := o ++ [b.toUInt8]
def len' (xs : List UInt8) : Nat := xs.length
abbrev Buf := List UInt64
def bnew : Buf := []
def bsize (b : Buf) : UInt64 := b.length.toUInt64
def bget (b : Buf) (i : UInt64) : UInt64 := b.getD i.toNat 0
def bset (b : Buf) (i v : UInt64) : Buf := b.set i.toNat v
def bpush (b : Buf) (v : UInt64) : Buf := b ++ [v]
-- BEGIN PORT
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def sl (a t : UInt64) : UInt64 := if a + 9223372036854775808 < t + 9223372036854775808 then 1 else 0
def i0 : Nat → Buf → Buf
  | 0, r => r
  | f + 1, r => i0 f (bpush r (0 - 13))
def rw : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, x, n, e, i, k, b, a => (b, a)
  | f + 1, x, n, e, i, k, b, a =>
    if 6 < k then (b, a) else
    if e + i + 3 < n + k then rw f x n e i (k + 1) b a else
    if n + k < i + 3 then rw f x n e i (k + 1) b a else
    let p := e + i + 3 - n - k;
    let xx := if k == 0 then 0 - 13 else bget b (6 + k);
    let yy := if k + 1 < 7 then bget b (15 + k) else 0 - 13;
    let d := (if rd x (1 + i) == rd x (1 + n + p) then 0 else 0 - 4) + bget b k;
    let v := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 8 else x2 (x2 d (xx - 8)) (yy - 8);
    let w := if i == n then (if p == e then 0 else xx - 2) else if p == e then yy - 8 else x2 (x2 d (xx - 2)) (yy - 8);
    let y := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 2 else x2 (x2 d (xx - 8)) (yy - 2);
    let c := if sl v (0 - 12) == 0 then 1 else if sl w (0 - 6) == 0 then 1 else if sl y (0 - 6) == 0 then 1 else a;
    rw f x n e i (k + 1) (bset (bset (bset b k v) (7 + k) w) (14 + k) y) c
def rs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf × UInt64
  | 0, x, n, e, i, b => (b, 0)
  | f + 1, x, n, e, i, b =>
    let (q, a) := rw 8 x n e i 0 b 0;
    if a == 0 then (q, 0) else if i == 0 then (q, 1) else rs f x n e (i - 1) q
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | f + 1, x, v, o => g f x (v >>> 8) (put o v)
def o7 : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, x, b, k, o => o
  | f + 1, x, b, k, o => if 6 < k then o else o7 f x b (k + 1) (g 8 x (bget b k) o)
def m (x : List UInt8) : List UInt8 :=
  let n := rd x 0;
  let e := len x - 1 - n;
  if len x < n + 1 then [] else
  let (q, a) := rs (len' x) x n e n (i0 21 bnew);
  if a == 0 then g 8 x 0 [] else o7 8 x q 0 (g 8 x 1 [])
-- END PORT

/-! ## Reference: lean-align's `bandEnd` behind the same byte convention -/
open MapSpec AlignmentSpec
def sc0 : Scoring := ⟨0, -4, -6, -2⟩
/-- 8 bytes little-endian. -/
def w8 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def enc (v : Int) : UInt64 := UInt64.ofInt v
def ref (x : List UInt8) : List UInt8 :=
  let n := (x.getD 0 0).toNat
  if x.length < n + 1 then [] else
  let rb : ByteArray := ⟨((x.drop 1).take n).toArray⟩
  let gb : ByteArray := ⟨(x.drop (1 + n)).toArray⟩
  match bandEnd sc0 (-12) 3 rb gb gb.size with
  | none => w8 0
  | some A => w8 1 ++ A.toList.flatMap fun v => w8 (enc v)

/-! ## Differential test (`#eval`): `m x = ref x` on pseudo-random inputs; prints `KSWCASE in => out` lines for QEMU -/
def hex (x : List UInt8) : String :=
  " ".intercalate (x.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def bytesOf : Nat → Nat → Nat → List UInt8
  | 0, _, _ => []
  | f + 1, s, al => (if al = 0 then ((lcg s) >>> 33).toUInt8 else "ACGT".toList[((lcg s) >>> 33) % al]!.toNat.toUInt8) :: bytesOf f (lcg s) al
/-- Case `t`: read length, a genome segment that is the read with a few edits (so that rows stay alive), alphabet. -/
def mkCase (t : Nat) : List UInt8 :=
  let s := lcg (t + 1)
  let la := (s >>> 40) % (if t % 7 = 0 then 256 else 40)
  let al := [2, 4, 4, 0][t % 4]!
  let a := bytesOf la s al
  let kind := (s >>> 20) % 6
  let b := if kind = 0 then bytesOf ((s >>> 50) % 60) (s + 7) al           -- unrelated
    else if kind = 1 then a                                                -- equal
    else if kind = 2 then bytesOf ((s >>> 50) % 5) (s + 9) al ++ a         -- prefix added (free start is not part of bandEnd)
    else if kind = 3 then a.take (la / 2) ++ a.drop (la / 2 + 1 + (s >>> 55) % 3)      -- deletion
    else if kind = 4 then a.take (la / 3) ++ bytesOf (1 + (s >>> 55) % 3) (s + 3) al ++ a.drop (la / 3)  -- insertion
    else a.set (la / 2) 78                                                 -- mismatch
  la.toUInt8 :: (a ++ b)
def fixed : List (List UInt8) := [[], [0], [0, 65, 67, 71], [3, 65, 67, 71], [5, 65], [4, 65, 67, 71, 84, 65, 67, 71, 84]]
def runTest (n : Nat) (emit : Nat) : IO Unit := do
  let mut some_ := 0
  for t in [0:n + fixed.length] do
    let x := if t < fixed.length then fixed[t]! else mkCase t
    let a := m x
    let r := ref x
    if a != r then throw (IO.userError s!"KSW MISMATCH case {t}: in={hex x} port={hex a} ref={hex r}")
    if r.length > 8 then some_ := some_ + 1
    if t < emit then IO.println s!"KSWCASE {hex x} => {hex r}"
  IO.println s!"KSWTEST ok: {n + fixed.length} cases agree, {some_} with result `some`"
#eval runTest 3000 60

/-! ## Proved part of `m x = ref x` -/
theorem slt_bias (a b : UInt64) :
    (a + 9223372036854775808 < b + 9223372036854775808) ↔ a.toBitVec.slt b.toBitVec = true := by
  bv_decide
/-- Words that stand for small integers. -/
def Small (v : Int) : Prop := -2 ^ 62 ≤ v ∧ v < 2 ^ 62
theorem toInt_enc (v : Int) (h : Small v) : (enc v).toBitVec.toInt = v := by
  unfold enc; obtain ⟨h1, h2⟩ := h
  show (BitVec.ofNat 64 (v % 2 ^ 64).toNat).toInt = v
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
  have h3 : (((v % 2 ^ 64).toNat % 2 ^ 64 : Nat) : Int) = v % 2 ^ 64 := by omega
  rw [h3, Int.bmod_def]
  have h4 : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  rw [h4]
  split <;> omega
theorem lt_enc (a b : Int) (ha : Small a) (hb : Small b) :
    (enc a + 9223372036854775808 < enc b + 9223372036854775808) ↔ a < b := by
  rw [slt_bias, BitVec.slt_iff_toInt_lt, toInt_enc a ha, toInt_enc b hb]
theorem x2_enc (a b : Int) (ha : Small a) (hb : Small b) : x2 (enc a) (enc b) = enc (max a b) := by
  unfold x2
  by_cases h : b < a
  · rw [if_pos ((lt_enc b a hb ha).2 h)]; congr 1; omega
  · rw [if_neg (fun c => h ((lt_enc b a hb ha).1 c))]; congr 1; omega
theorem sl_enc (a t : Int) (ha : Small a) (ht : Small t) : sl (enc a) (enc t) = if a < t then 1 else 0 := by
  unfold sl
  by_cases h : a < t
  · rw [if_pos ((lt_enc a t ha ht).2 h), if_pos h]
  · rw [if_neg (fun c => h ((lt_enc a t ha ht).1 c)), if_neg h]
theorem enc_add (a b : Int) : enc a + enc b = enc (a + b) := by unfold enc; exact (UInt64.ofInt_add a b).symm
theorem enc_sub (a b : Int) : enc a - enc b = enc (a - b) := by
  unfold enc; rw [Int.sub_eq_add_neg, UInt64.ofInt_add, UInt64.ofInt_neg, UInt64.sub_eq_add_neg]
theorem i0_init : i0 21 bnew = List.replicate 21 (enc (-13)) := by decide
theorem g8 (x : List UInt8) (v : UInt64) (o : List UInt8) : g 8 x v o = o ++ w8 v := by
  simp [g, put, w8, List.range, List.range.loop]
  bv_decide
/-- The three values the port writes for one cell, from the encoded inputs (the `let v w y` of `rw`). -/
def cellP (lr ae eq : Bool) (dn xx yy : UInt64) : UInt64 × UInt64 × UInt64 :=
  let d := (if eq then 0 else 0 - 4) + dn
  (if lr then (if ae then 0 else xx - 8) else if ae then yy - 8 else x2 (x2 d (xx - 8)) (yy - 8),
   if lr then (if ae then 0 else xx - 2) else if ae then yy - 8 else x2 (x2 d (xx - 2)) (yy - 8),
   if lr then (if ae then 0 else xx - 8) else if ae then yy - 2 else x2 (x2 d (xx - 8)) (yy - 2))
/-- Entries stay in `[-L, 0]`. -/
def In (L v : Int) : Prop := -L ≤ v ∧ v ≤ 0
theorem In.small {L v : Int} (h : In L v) (hL : L < 2 ^ 61) : Small v := by
  obtain ⟨h1, h2⟩ := h; unfold Small; omega
theorem e8 : (8 : UInt64) = enc 8 := by decide
theorem e2 : (2 : UInt64) = enc 2 := by decide
theorem enc0 : enc 0 = 0 := by decide
theorem e4 : (0 - 4 : UInt64) = enc (-4) := by decide
/-- **Cell**: the port's cell = `cellVals` of lean-align at the default scoring, on encoded values; and the range. -/
theorem cellP_enc (rb gb : ByteArray) (i p : Nat) (lr ae : Bool) (dN xX yY L : Int)
    (hd : In L dN) (hx : In L xX) (hy : In L yY) (hL : L < 2 ^ 60) (hL0 : 0 ≤ L) :
    let c := cellVals sc0 rb gb i p lr ae dN xX yY
    cellP lr ae (rb.get! i == GRead.get gb p) (enc dN) (enc xX) (enc yY) = (enc c.1, enc c.2.1, enc c.2.2) ∧
    In (L + 8) c.1 ∧ In (L + 8) c.2.1 ∧ In (L + 8) c.2.2 := by
  have sx := hx.small (by omega); have sy := hy.small (by omega); have sd := hd.small (by omega)
  obtain ⟨hd1, hd2⟩ := hd; obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  have S : ∀ v : Int, -(L + 8) ≤ v → v ≤ 0 → Small v := fun v a b => by unfold Small; omega
  have r1 : -6 + -2 + xX = xX - 8 := by omega
  have r2 : -2 + xX = xX - 2 := by omega
  have r3 : -6 + -2 + yY = yY - 8 := by omega
  have r4 : -2 + yY = yY - 2 := by omega
  cases lr <;> cases ae <;> cases hq : (rb.get! i == GRead.get gb p) <;>
    simp only [cellVals, cellP, sc0, hq, Bool.false_eq_true, if_true, if_false, e8, e2, e4, enc0, enc_sub, enc_add, In,
      UInt64.zero_add, Int.zero_add, r1, r2, r3, r4] <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    (try rw [x2_enc _ _ (S _ (by omega) (by omega)) (S _ (by omega) (by omega))]) <;>
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | omega | (with_reducible rfl) | trivial
end KswPort
