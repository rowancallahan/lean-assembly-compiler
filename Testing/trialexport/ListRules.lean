/- TRIAL: the lemmas for programs that take a list of bytes apart or build one (ProofGen.lean, `Lists`; plan: Testing/notes/PROOF_LISTS.md). Nothing here is trusted. -/
import ProofLemmas
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial
/-- the bytes that nano's count, list and index stand for, read as nano reads them: also behind the end, and with an index that wraps -/
def bytes : Nat → List UInt8 → UInt64 → List UInt8
  | 0, _, _ => []
  | n + 1, x, i => (rd x i).toUInt8 :: bytes n x (i + 1)
/-- a list as nano reads it from its start -/
def cut (x : List UInt8) : List UInt8 := bytes (len' x) x 0
theorem bytes_zero (x : List UInt8) (i : UInt64) : bytes 0 x i = [] := rfl
theorem bytes_succ (n : Nat) (x : List UInt8) (i : UInt64) : bytes (Nat.succ n) x i = (rd x i).toUInt8 :: bytes n x (i + 1) := rfl
theorem cut_def (x : List UInt8) : bytes (len' x) x 0 = cut x := rfl
theorem rd8 (x : List UInt8) (i : UInt64) : ((rd x i).toUInt8).toUInt64 = rd x i := by simp [rd]
theorem bytes_drop (n : Nat) (x : List UInt8) (i : UInt64) (h : x.length < 2 ^ 64) (e : n + i.toNat = x.length) : bytes n x i = x.drop i.toNat := by
  induction n generalizing i with
  | zero => rw [bytes, List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    have a : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have l : i.toNat < x.length := by omega
    rw [bytes, ih (i + 1) (by omega), a, List.drop_eq_getElem_cons l]; simp [rd, List.getD_eq_getElem?_getD, l]
/-- a list shorter than 2^64 is read as it is -/
theorem cut_small (x : List UInt8) (h : x.length < 2 ^ 64) : cut x = x := by simpa [cut, len'] using bytes_drop x.length x 0 h (by simp)
theorem bytes_len (n : Nat) (x : List UInt8) (i : UInt64) : (bytes n x i).length = n := by induction n generalizing i <;> simp [bytes, *]
theorem bytes_get (n k : Nat) (x : List UInt8) (i : UInt64) (h : k < n) : (bytes n x i)[k]? = some (rd x (i + k.toUInt64)).toUInt8 := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [bytes]
    | succ k =>
      rw [bytes, List.getElem?_cons_succ, ih k (i + 1) (by omega)]; congr 3
      rw [show (k + 1).toUInt64 = k.toUInt64 + 1 by simp [Nat.toUInt64], UInt64.add_assoc, UInt64.add_comm 1]
theorem len_cut (x : List UInt8) : len (cut x) = len x := by simp [len, cut, bytes_len, len']
theorem len'_cut (x : List UInt8) : len' (cut x) = len' x := by simp [cut, bytes_len, len']
theorem rd_cut (x : List UInt8) (i : UInt64) : rd (cut x) i = rd x i := by
  by_cases h : i.toNat < x.length
  · have g : (cut x)[i.toNat]? = some (rd x i).toUInt8 := by rw [cut, bytes_get (len' x) i.toNat x 0 h]; simp
    rw [rd, List.getD_eq_getElem?_getD, g]; exact rd8 x i
  · have a : (cut x)[i.toNat]? = none := by rw [List.getElem?_eq_none_iff, cut, bytes_len, len']; omega
    have b : x[i.toNat]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp [rd, List.getD_eq_getElem?_getD, a, b]
theorem bytes_cut (n : Nat) (x : List UInt8) (i : UInt64) : bytes n (cut x) i = bytes n x i := by induction n generalizing i <;> simp [bytes, rd_cut, *]
theorem cut_cut (x : List UInt8) : cut (cut x) = cut x := by rw [cut, len'_cut, bytes_cut, cut]
theorem app_ite (c : Prop) [Decidable c] (o a b : List UInt8) : (o ++ if c then a else b) = if c then o ++ a else o ++ b := by split <;> rfl
theorem ite_app (c : Prop) [Decidable c] (o a b : List UInt8) : (if c then a else b) ++ o = if c then a ++ o else b ++ o := by split <;> rfl
/-- what nano's own copy loops are: `%k`, `%l` (byte by byte) and `%a`, `%j` (the whole list), behind the output so far -/
def copy : List UInt8 → List UInt8 | [] => [] | b :: t => b :: copy t
def same (l : List UInt8) : List UInt8 := l
theorem copy_id (l : List UInt8) : copy l = l := by induction l <;> simp [copy, *]
theorem same_id (l : List UInt8) : same l = l := rfl
/-! constant texts (Nano/Lexer/StrSpec.lean): nano writes a text as numbers of 8 bytes, lowest first; these are its hidden defs `"b`, `"w`, `"i` -/
def tb : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, s => if s == 0 then [] else s.toUInt8 :: tb n (s >>> 8)
def tw (o : List UInt8) (a b c d : UInt64) : List UInt8 := o ++ (tb 8 a ++ (tb 8 b ++ (tb 8 c ++ tb 8 d)))
def ti (s : String) : String := s
theorem ti_id (s : String) : ti s = s := rfl
/-- the bytes of a text -/
def tby (s : String) : List UInt8 := s.toUTF8.data.toList
theorem puts_app (o : List UInt8) (s : String) : puts o s = o ++ tby s := rfl
/-- a call with a computed `Bool` as an argument, by the two values -/
theorem arg_bool {α : Type} (f : Bool → α) (e : Bool) : f e = if e = true then f true else f false := by cases e <;> rfl
/-- a program that computes `f` of its input as nano reads it computes `f`: the input of a run is shorter than 2^64 -/
theorem small {src : List UInt8} {f : List UInt8 → List UInt8} (h : CodeComputes src (fun x => f (cut x))) : CodeComputes src f := by
  intro machine compile H compiled input s call hy
  have e := cut_small input (Nat.lt_of_le_of_lt hy.2.2.2.1.inputSmall (by decide))
  have := h machine compile H compiled input s call; simp only [e] at this; exact this hy
theorem smallLoaded {src : List UInt8} {f : List UInt8 → List UInt8} (h : CodeComputesLoaded src (fun x => f (cut x))) : CodeComputesLoaded src f := by
  intro machine ex wr compile H compiled input s call hy
  have e := cut_small input (Nat.lt_of_le_of_lt hy.2.2.2.1.inputSmall (by decide))
  have := h machine ex wr compile H compiled input s call; simp only [e] at this; exact this hy
end Trial
