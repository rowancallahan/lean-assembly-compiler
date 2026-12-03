/- KswTodo: OPEN GOALS of the equivalence `m x = ref x` (nano port ksw.lean = lean-align `MapSpec.bandEnd`).
   *** CONTAINS sorry. NOT BUILT by any lake target. *** It is not a module: ksw_run.sh appends it to KswPort.lean
   (minus that file's `end KswPort` and `#eval`) and elaborates the result inside a lean-align checkout, so the
   statements below are type-checked. Plan and estimate: Testing/notes/KSW_PORT.md §4. -/

/-- The Buf holds the three rows `N ++ X ++ Y`, encoded, every entry in `[-L, 0]`. -/
def Rep (b : Buf) (N X Y : Array Int) (L : Int) : Prop :=
  N.size = 7 ∧ X.size = 7 ∧ Y.size = 7 ∧ b = (N.toList ++ X.toList ++ Y.toList).map enc ∧
  ∀ v ∈ N.toList ++ X.toList ++ Y.toList, In L v

/-- The input bytes: `la`, the read, the genome segment. In range: `la < 256` (one byte), total length `< 2^32`. -/
def Inp (x : List UInt8) (rb gb : ByteArray) : Prop :=
  x = rb.size.toUInt8 :: (rb.data.toList ++ gb.data.toList) ∧ rb.size < 256 ∧ x.length < 2 ^ 32

/-- T1 (row loop): `rw` from cell `k` = `bandRow` from cell `k`; the range grows by 8 per cell (`cellP_enc`). -/
theorem rw_sim (x : List UInt8) (rb gb : ByteArray) (h : Inp x rb gb) (i : Nat) (hi : i ≤ rb.size) :
    ∀ (f k : Nat) (b : Buf) (N X Y : Array Int) (alive : Bool) (L : Int), Rep b N X Y L → 13 ≤ L → L < 2 ^ 59 →
      k ≤ 7 → 7 ≤ f + k →
      let r := bandRow sc0 (-12) 3 rb gb gb.size i k N X Y alive
      ∃ b', rw f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) (UInt64.ofNat k) b
              (if alive then 1 else 0) = (b', if r.2.2.2 then 1 else 0) ∧
            Rep b' r.1 r.2.1 r.2.2.1 (L + 8 * ((7 - k : Nat) : Int)) := by
  sorry

/-- T2 (rows): `rs` from row `i` = `bandRows` from row `i` (56 = 7 cells × 8 per row; at most 256 rows). -/
theorem rs_sim (x : List UInt8) (rb gb : ByteArray) (h : Inp x rb gb) :
    ∀ (f i : Nat) (b : Buf) (N X Y : Array Int) (L : Int), Rep b N X Y L → 13 ≤ L → L + 56 * ((i : Int) + 1) < 2 ^ 59 →
      i ≤ rb.size → i < f →
      match bandRows sc0 (-12) 3 rb gb gb.size i N X Y with
      | none => ∃ b', rs f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) b = (b', 0)
      | some A => ∃ b', rs f x (UInt64.ofNat rb.size) (UInt64.ofNat gb.size) (UInt64.ofNat i) b = (b', 1) ∧
          A.size = 7 ∧ b'.take 7 = A.toList.map enc := by
  sorry

/-- T3 (output loop). -/
theorem o7_out (x : List UInt8) (b : Buf) (o : List UInt8) (hb : 7 ≤ b.length) :
    o7 8 x b 0 o = o ++ (b.take 7).flatMap w8 := by
  sorry

/-- T4 (top): the port computes lean-align's `bandEnd` (default scoring, T = -12, B = 3, e = |b|) on every input
shorter than 2^32 bytes. With `bandEnd_spec` this gives the capped window scores of the specification. -/
theorem m_eq_ref (x : List UInt8) (hx : x.length < 2 ^ 32) : m x = ref x := by
  sorry
end KswPort
