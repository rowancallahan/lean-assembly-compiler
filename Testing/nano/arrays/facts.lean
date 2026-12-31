import Nano.Main.Prelude
/- Lean's arrays against nano's `Buf` and built byte lists, for all arguments (Testing/notes/ARRAYS.md).  `L a` is the list that stands for the array `a`.
Each line is a rule that the compiler may use and a lemma that the proof tool needs: the operation on the array is nano's operation on the list, inside the bounds and outside. -/
namespace ArrFacts
/-- an array of `UInt64` is the list of its elements -/
abbrev L (a : Array UInt64) : Buf := a.toList
theorem get (a : Array UInt64) (i : UInt64) : a[i.toNat]! = bget (L a) i := by
  simp only [bget, L, List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem!_def]; cases a[i.toNat]? <;> rfl
theorem getD0 (a : Array UInt64) (i : UInt64) : a.getD i.toNat 0 = bget (L a) i := by
  simp [bget, L, Array.getD_eq_getD_getElem?]
/-- another default: a test of the bound -/
theorem getD (a : Array UInt64) (i d : UInt64) (h : a.size < 2 ^ 64) : a.getD i.toNat d = if i < bsize (L a) then bget (L a) i else d := by
  have e : (i < bsize (L a)) ↔ i.toNat < a.size := by
    rw [UInt64.lt_iff_toNat_lt]; simp only [bsize, L, Array.length_toList, Nat.toUInt64]; rw [UInt64.toNat_ofNat_of_lt' (by simpa using h)]
  by_cases c : i.toNat < a.size
  · rw [ite_eq_left (e.2 c)]; simp [bget, L, Array.getD_eq_getD_getElem?, c]
  · rw [ite_eq_right (fun x => c (e.1 x))]; simp [Array.getD_eq_getD_getElem?, c]
/-- `a[i]` with a proof: if Lean takes the text, it is the same read -/
theorem getP (a : Array UInt64) (i : UInt64) (h : i.toNat < a.size) : a[i.toNat] = bget (L a) i := by simp [bget, L, h]
theorem set (a : Array UInt64) (i v : UInt64) : L (a.set! i.toNat v) = bset (L a) i v := by simp [bset, L]
theorem setIf (a : Array UInt64) (i v : UInt64) : L (a.setIfInBounds i.toNat v) = bset (L a) i v := by simp [bset, L]
theorem push (a : Array UInt64) (v : UInt64) : L (a.push v) = bpush (L a) v := by simp [bpush, L]
theorem size (a : Array UInt64) : a.size.toUInt64 = bsize (L a) := by simp [bsize, L]
theorem empty : L #[] = bnew := rfl
theorem lit2 (v w : UInt64) : L #[v, w] = bpush (bpush bnew v) w := rfl
/-- `Array.replicate n v` is `n` pushes -/
def fill : Nat → UInt64 → Buf → Buf | 0, _, b => b | n + 1, v, b => fill n v (bpush b v)
theorem fill_eq (n : Nat) (v : UInt64) (b : Buf) : fill n v b = b ++ List.replicate n v := by
  induction n generalizing b with
  | zero => simp [fill]
  | succ n ih => rw [fill, ih, bpush, List.replicate_succ, List.append_assoc]; rfl
theorem repl (n : Nat) (v : UInt64) : L (Array.replicate n v) = fill n v bnew := by simp [fill_eq, L, bnew]

/-- a `ByteArray` is the byte list of its elements -/
abbrev B (a : ByteArray) : Bytes := a.data.toList
theorem bget' (a : ByteArray) (i : UInt64) : (a.get! i.toNat).toUInt64 = rd (B a) i := by
  cases a with | mk a => simp only [ByteArray.get!, rd, B, List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem!_def]; cases a[i.toNat]? <;> rfl
/-- nano has no such operation on a byte list yet; its machine code is `bset`'s -/
theorem bset' (a : ByteArray) (i : UInt64) (v : UInt8) : B (a.set! i.toNat v) = (B a).set i.toNat v := by cases a; simp [ByteArray.set!, B]
theorem bpush' (a : ByteArray) (v : UInt8) : B (a.push v) = put (B a) v.toUInt64 := by cases a; simp [ByteArray.push, B, put]
theorem bsize' (a : ByteArray) : a.size.toUInt64 = len (B a) := by simp only [len, B, ByteArray.size, Array.length_toList]
theorem bapp (a b : ByteArray) : B (a ++ b) = B a ++ B b := by show B (ByteArray.append a b) = _; simp [ByteArray.append, B]
theorem bext (a : ByteArray) (i j : Nat) : B (a.extract i j) = (B a).extract i j := by show (a.extract i j).data.toList = _; rw [ByteArray.data_extract, Array.toList_extract]
theorem ofList (l : List UInt8) : B l.toByteArray = l := List.toList_data_toByteArray
/-- THE TRAP: an index computed in `Nat` does not wrap round, one in `UInt64` does.  So `a[i.toNat + 1]!` is not `bget a (i + 1)` -/
theorem trap : (#[7] : Array UInt64)[(18446744073709551615 : UInt64).toNat + 1]! = 0 ∧ bget (L #[7]) (18446744073709551615 + 1) = 7 := by decide
/-- `Nat` as one word, held at the largest word if it does not fit -/
def sat (n : Nat) : UInt64 := if n < 2 ^ 64 then n.toUInt64 else 18446744073709551615
/-- an index that is a sum or product in `Nat`: held at the largest word it reads what Lean reads, without a stop.  Not so behind `-`, `/`, `%`: there a held value would be a wrong one -/
theorem satGet (a : Array UInt64) (n : Nat) (h : a.size < 2 ^ 64) : a[n]! = bget (L a) (sat n) := by
  by_cases c : n < 2 ^ 64
  · have e : (sat n).toNat = n := by rw [sat, ite_eq_left c]; exact UInt64.toNat_ofNat_of_lt' (by simpa using c)
    rw [← get, e]
  · have e : (sat n).toNat = 2 ^ 64 - 1 := by rw [sat, ite_eq_right c]; rfl
    rw [← get, e, getElem!_def, getElem!_def, Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
/-- the sum of two words, held: one comparison -/
theorem satAdd (a b : UInt64) : sat (a.toNat + b.toNat) = if a + b < a then 18446744073709551615 else a + b := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have s : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have l : (a + b < a) ↔ ¬ a.toNat + b.toNat < 2 ^ 64 := by rw [UInt64.lt_iff_toNat_lt, s]; omega
  by_cases c : a.toNat + b.toNat < 2 ^ 64
  · rw [sat, ite_eq_left c, ite_eq_right (fun x => l.1 x c)]; apply UInt64.toNat_inj.1; rw [s, Nat.mod_eq_of_lt c]; exact UInt64.toNat_ofNat_of_lt' (by simpa using c)
  · rw [sat, ite_eq_right c, ite_eq_left (l.2 c)]
end ArrFacts
#print axioms ArrFacts.getD
#print axioms ArrFacts.bext
