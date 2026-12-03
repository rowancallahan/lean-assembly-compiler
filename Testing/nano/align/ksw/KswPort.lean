/- KswPort: the nano port `ksw.lean` as Lean definitions, next to lean-align's `MapSpec.bandEnd`, with the reference
   `ref`, a differential test and the proof of `m_eq_ref : x.length < 2^32 → m x = ref x`. NOT built by this repo's lake targets (it imports
   lean-align). Check: `Testing/nano/align/ksw/ksw_run.sh` (runs `lake env lean` inside a lean-align checkout).
   The block between the BEGIN/END PORT marks must equal the non-comment lines of ksw.lean (ksw_run.sh diffs them).
   No sorry: `m_eq_ref` and `m_spec` (last theorems) are proved; `#print axioms` at the end shows their axioms. -/
import MapperBandProof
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
def w8go : Nat → UInt64 → List UInt8
  | 0, _ => []
  | f + 1, v => v.toUInt8 :: w8go f (v >>> 8)
def w8 (v : UInt64) : List UInt8 := w8go 8 v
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
/-- Words that stand for small integers. -/
def Small (v : Int) : Prop := -2 ^ 62 ≤ v ∧ v < 2 ^ 62
theorem toNat_enc (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) : (enc v).toNat = v.toNat := by
  show (UInt64.ofNat (v % 2 ^ 64).toNat).toNat = v.toNat
  rw [UInt64.toNat_ofNat']; omega
theorem enc_add (a b : Int) : enc a + enc b = enc (a + b) := by unfold enc; exact (UInt64.ofInt_add a b).symm
/-- The 2^63-bias compare of the port is the signed compare. -/
theorem lt_enc (a b : Int) (ha : Small a) (hb : Small b) :
    (enc a + 9223372036854775808 < enc b + 9223372036854775808) ↔ a < b := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have H : (9223372036854775808 : UInt64) = enc (2 ^ 63) := by decide
  rw [H, enc_add, enc_add, UInt64.lt_iff_toNat_lt, toNat_enc _ (by omega) (by omega), toNat_enc _ (by omega) (by omega)]
  omega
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
theorem enc_sub (a b : Int) : enc a - enc b = enc (a - b) := by
  unfold enc; rw [Int.sub_eq_add_neg, UInt64.ofInt_add, UInt64.ofInt_neg, UInt64.sub_eq_add_neg]
theorem i0_init : i0 21 bnew = List.replicate 21 (enc (-13)) := by decide
theorem g_go (x : List UInt8) : ∀ (f : Nat) (v : UInt64) (o : List UInt8), g f x v o = o ++ w8go f v
  | 0, v, o => by simp [g, w8go]
  | f + 1, v, o => by simp [g, w8go, put, g_go x f]
theorem g8 (x : List UInt8) (v : UInt64) (o : List UInt8) : g 8 x v o = o ++ w8 v := g_go x 8 v o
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
theorem o7_out (x : List UInt8) (b : Buf) (o : List UInt8) (hb : 7 ≤ b.length) :
    o7 8 x b 0 o = o ++ (b.take 7).flatMap w8 := by
  match b, hb with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest, _ =>
    simp [o7, g8, bget, List.flatMap]
theorem cellP_irrel (lr ae q q' : Bool) (dn xx yy : UInt64) (h : (lr || ae) = true) :
    cellP lr ae q dn xx yy = cellP lr ae q' dn xx yy := by
  cases lr <;> cases ae <;> simp_all [cellP]
theorem em12 : (0 - 12 : UInt64) = enc (-12) := by decide
theorem em6 : (0 - 6 : UInt64) = enc (-6) := by decide
theorem em13 : (0 - 13 : UInt64) = enc (-13) := by decide
theorem alive_enc (v w y : Int) (alive : Bool) (hv : Small v) (hw : Small w) (hy : Small y) :
    (if sl (enc v) (0 - 12) == 0 then 1 else if sl (enc w) (0 - 6) == 0 then 1 else if sl (enc y) (0 - 6) == 0 then 1
      else (if alive then 1 else 0 : UInt64)) =
    if (alive || decide ((-12 : Int) ≤ v) || decide ((-12 : Int) - sc0.gapOpen ≤ w) || decide ((-12 : Int) - sc0.gapOpen ≤ y))
      then 1 else 0 := by
  have s12 : Small (-12) := by unfold Small; omega
  have s6 : Small (-6) := by unfold Small; omega
  have g : sc0.gapOpen = -6 := rfl
  rw [em12, em6, sl_enc v _ hv s12, sl_enc w _ hw s6, sl_enc y _ hy s6, g]
  by_cases h1 : v < -12 <;> by_cases h2 : w < -6 <;> by_cases h3 : y < -6 <;> cases alive <;>
    simp [h1, h2, h3] <;> omega
theorem olt (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a < UInt64.ofNat b) ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem oeq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a = UInt64.ofNat b) ↔ a = b := by
  constructor
  · intro h; have := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]
theorem oadd (a b : Nat) : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := (UInt64.ofNat_add a b).symm
theorem osub (a b : Nat) (h : b ≤ a) : UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := (UInt64.ofNat_sub h).symm
theorem arr7 (A : Array Int) (h : A.size = 7) : ∃ a0 a1 a2 a3 a4 a5 a6, A = #[a0, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨l⟩ := A
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, rfl⟩
/-- The Buf holds the three rows `N ++ X ++ Y`, encoded, every entry in `[-L, 0]`. -/
def Rep (b : Buf) (N X Y : Array Int) (L : Int) : Prop :=
  N.size = 7 ∧ X.size = 7 ∧ Y.size = 7 ∧ b = (N.toList ++ X.toList ++ Y.toList).map enc ∧
  ∀ v ∈ N.toList ++ X.toList ++ Y.toList, In L v
/-- The input bytes: `la`, the read, the genome segment. In range: `la < 256` (one byte), total length `< 2^32`. -/
def Inp (x : List UInt8) (rb gb : ByteArray) : Prop :=
  x = rb.size.toUInt8 :: (rb.data.toList ++ gb.data.toList) ∧ rb.size < 256 ∧ x.length < 2 ^ 32
theorem Inp.gsize {x : List UInt8} {rb gb : ByteArray} (h : Inp x rb gb) : gb.size < 2 ^ 32 := by
  obtain ⟨hx, hn, hl⟩ := h
  rw [hx] at hl; simp at hl; have : gb.size = gb.data.size := rfl; omega
theorem rd_rb {x : List UInt8} {rb gb : ByteArray} (h : Inp x rb gb) (i : Nat) (hi : i < rb.size) :
    rd x (1 + UInt64.ofNat i) = (rb.get! i).toUInt64 := by
  obtain ⟨hx, hn, hl⟩ := h
  have e1 : (1 + UInt64.ofNat i).toNat = i + 1 := by
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, oadd, UInt64.toNat_ofNat']; omega
  have hs : rb.size = rb.data.size := rfl
  unfold rd; rw [e1, hx]
  simp [ByteArray.get!, List.getD, List.getElem?_append_left (by simpa using (by omega : i < rb.data.size) : i < rb.data.toList.length)]
  simp [Array.getElem?_eq_getElem (show i < rb.data.size by omega)]
  rw [getElem!_pos rb.data i (by omega)]
theorem rd_gb {x : List UInt8} {rb gb : ByteArray} (h : Inp x rb gb) (p : Nat) (hp : p < gb.size) :
    rd x (1 + UInt64.ofNat rb.size + UInt64.ofNat p) = (gb.get! p).toUInt64 := by
  have hg := h.gsize
  obtain ⟨hx, hn, hl⟩ := h
  have e1 : (1 + UInt64.ofNat rb.size + UInt64.ofNat p).toNat = rb.size + p + 1 := by
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, oadd, oadd, UInt64.toNat_ofNat']; omega
  have hs : rb.size = rb.data.size := rfl
  have hs2 : gb.size = gb.data.size := rfl
  unfold rd; rw [e1, hx]
  have : (rb.data.toList ++ gb.data.toList)[rb.size + p]? = gb.data[p]? := by
    rw [List.getElem?_append_right (by simp)]; simp
  simp [ByteArray.get!, List.getD, this, Array.getElem?_eq_getElem (show p < gb.data.size by omega)]
  try rw [getElem!_pos gb.data p (by omega)]
theorem Rep.mono {b : Buf} {N X Y : Array Int} {L L' : Int} (h : Rep b N X Y L) (hl : L ≤ L') : Rep b N X Y L' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun v hv => by obtain ⟨a, c⟩ := h5 v hv; exact ⟨by omega, c⟩⟩
theorem buf_get {b : Buf} {N X Y : Array Int} {L : Int} (h : Rep b N X Y L) (k : Nat) (hk : k < 7) :
    bget b (UInt64.ofNat k) = enc N[k]! ∧ bget b (7 + UInt64.ofNat k) = enc X[k]! ∧
      bget b (14 + UInt64.ofNat k) = enc Y[k]! ∧ In L N[k]! ∧ In L X[k]! ∧ In L Y[k]! := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, rfl⟩ := arr7 N h1
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩ := arr7 X h2
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := arr7 Y h3
  subst h4
  simp at h5
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | omega
    | (refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [h5])
theorem buf_set {b : Buf} {N X Y : Array Int} {L L' : Int} (h : Rep b N X Y L) (hl : L ≤ L') (k : Nat) (hk : k < 7)
    (v w y : Int) (hv : In L' v) (hw : In L' w) (hy : In L' y) :
    Rep (bset (bset (bset b (UInt64.ofNat k) (enc v)) (7 + UInt64.ofNat k) (enc w)) (14 + UInt64.ofNat k) (enc y))
      (N.set! k v) (X.set! k w) (Y.set! k y) L' := by
  have h' := h.mono hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := h'
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, rfl⟩ := arr7 N h1
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩ := arr7 X h2
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := arr7 Y h3
  subst h4
  simp at h5
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | omega
    | (refine ⟨rfl, rfl, rfl, rfl, ?_⟩; simp [Array.set!, Array.setIfInBounds, h5, hv, hw, hy])
theorem bq (a c : UInt8) : (a.toUInt64 == c.toUInt64) = (a == c) := by
  by_cases h : a = c
  · subst h; simp
  · have : a.toUInt64 ≠ c.toUInt64 := fun e => h (by have := congrArg UInt64.toUInt8 e; simpa using this)
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]
/-- T1 (row loop): `rw` from cell `k` = `bandRow` from cell `k`; the range grows by 8 per cell (`cellP_enc`). -/
theorem rw_sim (x : List UInt8) (rb gb : ByteArray) (h : Inp x rb gb) (i : Nat) (hi : i ≤ rb.size) :
    ∀ (f k : Nat) (b : Buf) (N X Y : Array Int) (alive : Bool) (L : Int), Rep b N X Y L → 13 ≤ L →
      L + 8 * ((7 - k : Nat) : Int) < 2 ^ 59 → k ≤ 7 → 7 ≤ f + k →
      ∃ b', rw f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) (UInt64.ofNat k) b
              (if alive then 1 else 0) = (b', if (bandRow sc0 (-12) 3 rb gb gb.size i k N X Y alive).2.2.2 then 1 else 0) ∧
            Rep b' (bandRow sc0 (-12) 3 rb gb gb.size i k N X Y alive).1 (bandRow sc0 (-12) 3 rb gb gb.size i k N X Y alive).2.1
              (bandRow sc0 (-12) 3 rb gb gb.size i k N X Y alive).2.2.1 (L + 8 * ((7 - k : Nat) : Int)) := by
  have hg := h.gsize
  have hn := h.2.1
  intro f
  induction f with
  | zero =>
    intro k b N X Y alive L hr hL hL2 hk hf
    have : k = 7 := by omega
    subst this
    rw [bandRow]
    exact ⟨b, by simp [KswPort.rw], by simpa using hr⟩
  | succ f ih =>
    intro k b N X Y alive L hr hL hL2 hk hf
    by_cases hk7 : k = 7
    · subst hk7
      rw [bandRow]
      exact ⟨b, by simp [KswPort.rw], by simpa using hr⟩
    · have hk' : k < 7 := by omega
      have c1 : ¬ ((6 : UInt64) < UInt64.ofNat k) := by
        rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, olt _ _ (by omega) (by omega)]; omega
      have k1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, oadd]
      have s1 : UInt64.ofNat gb.size + UInt64.ofNat i + 3 = UInt64.ofNat (gb.size + i + 3) := by
        rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, oadd, oadd]
      have s2 : UInt64.ofNat rb.size + UInt64.ofNat k = UInt64.ofNat (rb.size + k) := oadd _ _
      have s3 : UInt64.ofNat i + 3 = UInt64.ofNat (i + 3) := by rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, oadd]
      have c2 := olt (gb.size + i + 3) (rb.size + k) (by omega) (by omega)
      have c3 := olt (rb.size + k) (i + 3) (by omega) (by omega)
      rw [bandRow]
      simp only [KswPort.rw, c1, if_false, s1, s2, s3, c2, c3, show k < 2 * 3 + 1 from by omega, if_true]
      by_cases hv : rb.size + k ≤ gb.size + i + 3 ∧ i + 3 ≤ rb.size + k
      · obtain ⟨hv1, hv2⟩ := hv
        simp only [show ¬ (gb.size + i + 3 < rb.size + k) from by omega, show ¬ (rb.size + k < i + 3) from by omega,
          if_false, hv1, hv2, and_self, if_true]
        have hp : UInt64.ofNat (gb.size + i + 3) - UInt64.ofNat rb.size - UInt64.ofNat k
            = UInt64.ofNat (gb.size + i + 3 - rb.size - k) := by rw [osub _ _ (by omega), osub _ _ (by omega)]
        obtain ⟨gN, -, -, iN, -, -⟩ := buf_get hr k hk'
        have hxx : (if (UInt64.ofNat k == 0) = true then 0 - 13 else bget b (6 + UInt64.ofNat k))
            = enc (if k = 0 then (-12 : Int) - 1 else X[k - 1]!) ∧ In L (if k = 0 then (-12 : Int) - 1 else X[k - 1]!) := by
          by_cases h0 : k = 0
          · subst h0
            rw [if_pos (show (UInt64.ofNat 0 == 0) = true from rfl), if_pos (rfl : (0 : Nat) = 0)]
            exact ⟨by decide, by unfold In; omega⟩
          · have e6 : 6 + UInt64.ofNat k = 7 + UInt64.ofNat (k - 1) := by
              rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, show (7 : UInt64) = UInt64.ofNat 7 from rfl, oadd, oadd]
              congr 1; omega
            have kn : ¬ ((UInt64.ofNat k == 0) = true) := by
              rw [beq_iff_eq, show (0 : UInt64) = UInt64.ofNat 0 from rfl, oeq _ _ (by omega) (by omega)]; exact h0
            obtain ⟨-, gX, -, -, iX, -⟩ := buf_get hr (k - 1) (by omega)
            rw [if_neg kn, if_neg h0, e6]; exact ⟨gX, iX⟩
        have hyy : (if UInt64.ofNat k + 1 < 7 then bget b (15 + UInt64.ofNat k) else 0 - 13)
            = enc (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1) ∧
              In L (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1) := by
          have kq : (UInt64.ofNat k + 1 < 7) ↔ k + 1 < 7 := by
            rw [k1, show (7 : UInt64) = UInt64.ofNat 7 from rfl, olt _ _ (by omega) (by omega)]
          by_cases h6 : k + 1 < 7
          · have e15 : 15 + UInt64.ofNat k = 14 + UInt64.ofNat (k + 1) := by
              rw [show (15 : UInt64) = UInt64.ofNat 15 from rfl, show (14 : UInt64) = UInt64.ofNat 14 from rfl, oadd, oadd]
              congr 1; omega
            obtain ⟨-, -, gY, -, -, iY⟩ := buf_get hr (k + 1) h6
            rw [if_pos (kq.2 h6), if_pos (show k + 1 < 2 * 3 + 1 from h6), e15]; exact ⟨gY, iY⟩
          · rw [if_neg (fun c => h6 (kq.1 c)), if_neg (show ¬ (k + 1 < 2 * 3 + 1) from h6)]
            refine ⟨by decide, ?_⟩; unfold In; omega
        have hlr : (UInt64.ofNat i == UInt64.ofNat rb.size) = (i == rb.size) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, oeq _ _ (by omega) (by omega)]
        have hae : (UInt64.ofNat (gb.size + i + 3 - rb.size - k) == UInt64.ofNat gb.size) = (gb.size + i + 3 - rb.size - k == gb.size) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, oeq _ _ (by omega) (by omega)]
        have hc := cellP_enc rb gb i (gb.size + i + 3 - rb.size - k) (i == rb.size) (gb.size + i + 3 - rb.size - k == gb.size)
          N[k]! _ _ L iN hxx.2 hyy.2 (by omega) (by omega)
        obtain ⟨hc0, i1, i2, i3⟩ := hc
        have hcell : cellP (i == rb.size) (gb.size + i + 3 - rb.size - k == gb.size)
            (rd x (1 + UInt64.ofNat i) == rd x (1 + UInt64.ofNat rb.size + UInt64.ofNat (gb.size + i + 3 - rb.size - k)))
            (enc N[k]!) (enc (if k = 0 then (-12 : Int) - 1 else X[k - 1]!))
            (enc (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1)) =
            (enc (cellVals sc0 rb gb i (gb.size + i + 3 - rb.size - k) (i == rb.size) (gb.size + i + 3 - rb.size - k == gb.size)
              N[k]! (if k = 0 then (-12 : Int) - 1 else X[k - 1]!) (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1)).1, enc (cellVals sc0 rb gb i (gb.size + i + 3 - rb.size - k) (i == rb.size) (gb.size + i + 3 - rb.size - k == gb.size)
              N[k]! (if k = 0 then (-12 : Int) - 1 else X[k - 1]!) (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1)).2.1, enc (cellVals sc0 rb gb i (gb.size + i + 3 - rb.size - k) (i == rb.size) (gb.size + i + 3 - rb.size - k == gb.size)
              N[k]! (if k = 0 then (-12 : Int) - 1 else X[k - 1]!) (if k + 1 < 2 * 3 + 1 then Y[k + 1]! else (-12 : Int) - 1)).2.2) := by
          by_cases hb : ((i == rb.size) || (gb.size + i + 3 - rb.size - k == gb.size)) = true
          · rw [cellP_irrel _ _ _ (rb.get! i == GRead.get gb (gb.size + i + 3 - rb.size - k)) _ _ _ hb]; exact hc0
          · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hb
            rw [rd_rb h i (by omega), rd_gb h _ (by omega), bq]; exact hc0
        simp only [cellP, Prod.mk.injEq] at hcell
        obtain ⟨h1, h2, h3⟩ := hcell
        rw [hp]
        simp only [hxx.1, hyy.1, gN, hlr, hae]
        simp only [h1, h2, h3]
        rw [alive_enc _ _ _ alive (i1.small (by omega)) (i2.small (by omega)) (i3.small (by omega)), k1]
        obtain ⟨b', e1, e2⟩ := ih (k + 1) _ _ _ _ _ (L + 8) (buf_set hr (by omega) k hk' _ _ _ i1 i2 i3)
          (by omega) (by omega) (by omega) (by omega)
        exact ⟨b', e1, e2.mono (by omega)⟩
      · simp only [hv, if_false]
        obtain ⟨b', e1, e2⟩ := ih (k + 1) b N X Y alive L hr hL (by omega) (by omega) (by omega)
        refine ⟨b', ?_, e2.mono (by omega)⟩
        rw [← e1, k1]
        by_cases q : gb.size + i + 3 < rb.size + k
        · simp only [q, if_true]
        · simp only [q, if_false, show rb.size + k < i + 3 from by omega, if_true]
theorem rep_take {b : Buf} {N X Y : Array Int} {L : Int} (h : Rep b N X Y L) : N.size = 7 ∧ b.take 7 = N.toList.map enc := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_⟩
  rw [h4, List.map_append, List.map_append, List.append_assoc]
  exact List.take_left' (by simp [h1])
/-- T2 (rows): `rs` from row `i` = `bandRows` from row `i` (56 = 7 cells × 8 per row; at most 256 rows). -/
theorem rs_sim (x : List UInt8) (rb gb : ByteArray) (h : Inp x rb gb) :
    ∀ (f i : Nat) (b : Buf) (N X Y : Array Int) (L : Int), Rep b N X Y L → 13 ≤ L → L + 56 * ((i : Int) + 1) < 2 ^ 59 →
      i ≤ rb.size → i < f →
      (bandRows sc0 (-12) 3 rb gb gb.size i N X Y = none →
        ∃ b', rs f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) b = (b', 0)) ∧
      (∀ A, bandRows sc0 (-12) 3 rb gb gb.size i N X Y = some A →
        ∃ b', rs f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) b = (b', 1) ∧ A.size = 7 ∧
          b'.take 7 = A.toList.map enc) := by
  have hn := h.2.1
  intro f
  induction f with
  | zero => intro i _ _ _ _ _ _ _ _ _ hf; omega
  | succ f ih =>
    intro i b N X Y L hr hL hL2 hi hf
    obtain ⟨q, e1, e2⟩ := rw_sim x rb gb h i hi 8 0 b N X Y false L hr hL (by omega) (by omega) (by omega)
    rcases hbr : bandRow sc0 (-12) 3 rb gb gb.size i 0 N X Y false with ⟨N', X', Y', al⟩
    rw [hbr] at e1 e2
    have e1' : rw 8 x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) 0 b 0 = (q, if al then 1 else 0) := e1
    have e2' : Rep q N' X' Y' (L + 56) := e2.mono (by omega)
    simp only [KswPort.rs, e1']
    rw [bandRows, hbr]
    cases al
    · simp
    · cases i with
      | zero =>
        refine ⟨by simp, fun A hA => ?_⟩
        simp at hA; subst hA
        exact ⟨q, by simp, (rep_take e2').1, (rep_take e2').2⟩
      | succ j =>
        have z1 : ¬ ((UInt64.ofNat (j + 1) == 0) = true) := by
          rw [beq_iff_eq, show (0 : UInt64) = UInt64.ofNat 0 from rfl, oeq _ _ (by omega) (by omega)]; omega
        have z2 : UInt64.ofNat (j + 1) - 1 = UInt64.ofNat j := by
          rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, osub _ _ (by omega)]; rfl
        have := ih j q N' X' Y' (L + 56) e2' (by omega) (by omega) (by omega) (by omega)
        have z3 : ¬ (UInt64.ofNat j + 1 = 0) := fun hc => z1 (by rw [beq_iff_eq, ← oadd j 1]; exact hc)
        simpa [z1, z2, z3] using this
theorem u8 (a : UInt8) : a.toUInt64 = UInt64.ofNat a.toNat := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_ofNat']
  have := a.toNat_lt
  simp <;> omega
/-- T4 (top): the port computes lean-align's `bandEnd` (default scoring, T = -12, B = 3, e = |b|) on every input
shorter than 2^32 bytes. With `bandEnd_spec` this gives the capped window scores of the specification. -/
theorem m_eq_ref (x : List UInt8) (hx : x.length < 2 ^ 32) : m x = ref x := by
  have hnl := (x.getD 0 0).toNat_lt
  have r0 : rd x 0 = UInt64.ofNat (x.getD 0 0).toNat := by unfold rd; exact u8 _
  have l0 : len x = UInt64.ofNat x.length := rfl
  have g0 : (len x < rd x 0 + 1) ↔ x.length < (x.getD 0 0).toNat + 1 := by
    rw [r0, l0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, oadd, olt _ _ (by omega) (by omega)]
  unfold m ref
  by_cases hg : x.length < (x.getD 0 0).toNat + 1
  · simp only [g0.2 hg, hg, if_true]
  · simp only [hg, if_false]
    rw [if_neg (fun c => hg (g0.1 c))]
    generalize hn0 : (x.getD 0 0).toNat = n at *
    generalize hrb : (⟨(List.take n (List.drop 1 x)).toArray⟩ : ByteArray) = rb
    generalize hgb : (⟨(List.drop (1 + n) x).toArray⟩ : ByteArray) = gb
    have sr : rb.size = n := by subst hrb; simp [ByteArray.size]; omega
    have sg : gb.size = x.length - 1 - n := by subst hgb; simp [ByteArray.size]; omega
    have hI : Inp x rb gb := by
      refine ⟨?_, by omega, hx⟩
      subst hrb hgb
      cases x with
      | nil => simp at hg
      | cons a t =>
        simp at hn0 hg
        subst hn0
        simp [ByteArray.size]
        refine ⟨?_, ?_⟩
        · rw [Nat.min_eq_left (by omega)]; simp
        · rw [Nat.add_comm 1, List.drop_succ_cons, List.take_append_drop]
    have he : len x - 1 - rd x 0 = UInt64.ofNat gb.size := by
      rw [r0, l0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, osub _ _ (by omega), osub _ _ (by omega), sg]
    rw [he, r0, ← sr]
    have hR : Rep (i0 21 bnew) (Array.replicate (2 * 3 + 1) ((-12 : Int) - 1)) (Array.replicate (2 * 3 + 1) ((-12 : Int) - 1))
        (Array.replicate (2 * 3 + 1) ((-12 : Int) - 1)) 13 := by
      refine ⟨rfl, rfl, rfl, by rw [i0_init]; rfl, ?_⟩
      intro v hv; simp at hv; subst hv; unfold In; omega
    obtain ⟨hnone, hsome⟩ := rs_sim x rb gb hI (len' x) rb.size _ _ _ _ 13 hR (by omega) (by omega) (Nat.le_refl _)
      (by unfold len'; omega)
    rcases hb : bandEnd sc0 (-12) 3 rb gb gb.size with _ | A
    · obtain ⟨b', eb⟩ := hnone hb
      rw [eb]; simp [g8]
    · obtain ⟨b', eb, sA, tA⟩ := hsome A hb
      have lb : 7 ≤ b'.length := by have := congrArg List.length tA; simp at this; omega
      rw [eb]; simp [g8, o7_out x b' _ lb, tA, List.flatMap_map]
/-- The port on an input split as `la, rb, gb` = `bandEnd` on `rb`, `gb`. -/
theorem m_eq_band (x : List UInt8) (rb gb : ByteArray) (hI : Inp x rb gb) :
    m x = match bandEnd sc0 (-12) 3 rb gb gb.size with
      | none => w8 0
      | some A => w8 1 ++ A.toList.flatMap fun v => w8 (enc v) := by
  rw [m_eq_ref x hI.2.2]
  obtain ⟨hx, hn, hl⟩ := hI
  have hs : rb.data.toList.length = rb.size := by simp
  have n0 : (x.getD 0 0).toNat = rb.size := by rw [hx]; simp; omega
  have e1 : (⟨((x.drop 1).take rb.size).toArray⟩ : ByteArray) = rb := by
    rw [hx, List.drop_succ_cons, List.drop_zero, ← hs, List.take_left]
  have e2 : (⟨(x.drop (1 + rb.size)).toArray⟩ : ByteArray) = gb := by
    rw [hx, Nat.add_comm, List.drop_succ_cons, ← hs, List.drop_left]
  unfold ref
  simp only [n0]
  rw [if_neg (by rw [hx]; simp), e1, e2]
/-- **The port computes the specification's capped window scores** (`bandEnd_spec` through `m_eq_ref`): `xs`, `gs` the
letters of the read and of the genome segment; entry `k` is the optimal affine score (`cv … 0 p`, score part of the
specification's `bellmanAux`) of the whole read against the last `|xs| + k − 3` letters of `gs`, exact when it or the
computed value is ≥ −12; `none` only when every window ending at the end of `gs` scores below −12. -/
theorem m_spec (x : List UInt8) (rb gb : ByteArray) (hI : Inp x rb gb) (xs gs : List Char) (hr : Encodes rb xs)
    (hg : Encodes gb gs) :
    match bandEnd sc0 (-12) 3 rb gb gb.size with
    | some A => m x = (w8 1 ++ A.toList.flatMap fun v => w8 (enc v)) ∧ A.size = 7 ∧
        ∀ k, k < 7 → Valid xs.length 3 gs.length 0 k →
          Rel (-12) A[k]! (cv sc0 xs gs gs.length none 0 (pOf xs.length 3 gs.length 0 k))
    | none => m x = w8 0 ∧ DeadRow sc0 (-12) xs gs gs.length 0 := by
  have hm := m_eq_band x rb gb hI
  have hs := bandEnd_spec sc0 (by unfold ValidScoring sc0; decide) (-12) 3 (by unfold BandOK sc0; decide) xs gs gs.length (Nat.le_refl _) rb gb hr hg
  rw [hg.1] at hm ⊢
  cases hb : bandEnd sc0 (-12) 3 rb gb gs.length with
  | none => rw [hb] at hm hs; exact ⟨hm, hs⟩
  | some A => rw [hb] at hm hs; exact ⟨hm, hs.1, hs.2⟩
end KswPort
#print axioms KswPort.m_eq_ref
#print axioms KswPort.m_spec
