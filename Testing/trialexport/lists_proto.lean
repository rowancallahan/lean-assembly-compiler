import Nano.Main.Prelude
/-- the bytes that nano's count, list and index stand for -/
def bytes : Nat → List UInt8 → UInt64 → List UInt8 | 0, _, _ => [] | n + 1, x, i => (rd x i).toUInt8 :: bytes n x (i + 1)
/-- a list as nano reads it, through 64-bit indices -/
def cut (x : List UInt8) : List UInt8 := bytes (len' x) x 0
theorem rd8 (x : List UInt8) (i : UInt64) : ((rd x i).toUInt8).toUInt64 = rd x i := by simp [rd]
theorem bytes_drop (n : Nat) (x : List UInt8) (i : UInt64) (h : x.length < 2 ^ 64) (e : n + i.toNat = x.length) : bytes n x i = x.drop i.toNat := by
  induction n generalizing i with
  | zero => rw [bytes, List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    have a : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have l : i.toNat < x.length := by omega
    rw [bytes, ih (i + 1) (by omega), a, List.drop_eq_getElem_cons l]; simp [rd, List.getD_eq_getElem?_getD, l]
theorem cut_small (x : List UInt8) (h : x.length < 2 ^ 64) : cut x = x := by simpa [cut, len'] using bytes_drop x.length x 0 h (by simp)
theorem bytes_len (n : Nat) (x : List UInt8) (i : UInt64) : (bytes n x i).length = n := by induction n generalizing i <;> simp [bytes, *]
theorem bytes_get (n k : Nat) (x : List UInt8) (i : UInt64) (h : k < n) : (bytes n x i)[k]? = some (rd x (i + k.toUInt64)).toUInt8 := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [bytes]
    | succ k => rw [bytes, List.getElem?_cons_succ, ih k (i + 1) (by omega)]; congr 3; rw [show (k + 1).toUInt64 = k.toUInt64 + 1 by simp [Nat.toUInt64]]; rw [UInt64.add_assoc, UInt64.add_comm 1]
theorem len_cut (x : List UInt8) : len (cut x) = len x := by simp [len, cut, bytes_len, len']
theorem len'_cut (x : List UInt8) : len' (cut x) = len' x := by simp [cut, bytes_len, len']
theorem rd_cut (x : List UInt8) (i : UInt64) : rd (cut x) i = rd x i := by
  by_cases h : i.toNat < x.length
  · have e := bytes_get (len' x) i.toNat x 0 h
    have g : (cut x)[i.toNat]? = some (rd x i).toUInt8 := by rw [cut, e]; simp
    rw [rd, List.getD_eq_getElem?_getD, g]; exact rd8 x i
  · have a : (cut x)[i.toNat]? = none := by rw [List.getElem?_eq_none_iff, cut, bytes_len, len']; omega
    have b : x[i.toNat]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp [rd, List.getD_eq_getElem?_getD, a, b]
theorem app_ite (c : Prop) [Decidable c] (o a b : List UInt8) : (o ++ if c then a else b) = if c then o ++ a else o ++ b := by split <;> rfl
theorem ite_app (c : Prop) [Decidable c] (o a b : List UInt8) : (if c then a else b) ++ o = if c then a ++ o else b ++ o := by split <;> rfl
namespace U
def up : List UInt8 → List UInt8 | [] => [] | b :: t => if b.toUInt64 - 97 < 26 then (b.toUInt64 - 32).toUInt8 :: up t else b :: up t
def rev : List UInt8 → List UInt8 | [] => [] | b :: t => rev t ++ [b]
def line : List UInt8 → List UInt8 | [] => [] | b :: t => if b.toUInt64 = 10 then [] else b :: line t
def crlf : List UInt8 → List UInt8 | [] => [] | b :: t => if b.toUInt64 = 10 then 13 :: 10 :: crlf t else b :: crlf t
def run : List UInt8 → UInt64 → UInt64 → List UInt8 | [], c, n => [n.toUInt8, c.toUInt8] | b :: t, c, n => if b.toUInt64 = c then run t c (n + 1) else n.toUInt8 :: c.toUInt8 :: run t b.toUInt64 1
def sum : List UInt8 → UInt64 | [] => 0 | b :: t => b.toUInt64 + sum t
def max : List UInt8 → UInt64 → UInt64 | [], a => a | b :: t, a => max t (if a < b.toUInt64 then b.toUInt64 else a)
def mid : List UInt8 → List UInt8 | [] => [] | b :: t => (if b.toUInt64 < 100 then [b] else []) ++ mid t
def dec : Nat → UInt64 → List UInt8 | 0, _ => [] | n + 1, a => if a < 10 then [(a + 48).toUInt8] else dec n (a / 10) ++ [(a % 10 + 48).toUInt8]
end U

/-! nano's defs, defined by the user's (as `Enums.lowDef` does): each must satisfy nano's own equations -/
macro "lists " a:ident b:ident : tactic => `(tactic| (intros; simp only [$a:ident, $b:ident, bytes, rd8, put, app_ite, ite_app, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))
def up (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) := o ++ U.up (bytes n x i)
example : ∀ x i o, up 0 x i o = o := by lists up U.up
example : ∀ n x i o, up (n + 1) x i o = if rd x i - 97 < 26 then (let a := rd x i - 32; let q := put o a; up n x (i + 1) q) else (let q := put o (rd x i); up n x (i + 1) q) := by lists up U.up
def rev (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) := o ++ U.rev (bytes n x i)
example : ∀ n x i o, rev (n + 1) x i o = (let q := rev n x (i + 1) o; let r := put q (rd x i); r) := by lists rev U.rev
def line (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) := o ++ U.line (bytes n x i)
example : ∀ n x i o, line (n + 1) x i o = if rd x i = 10 then o else (let q := put o (rd x i); line n x (i + 1) q) := by lists line U.line
def run (n : Nat) (x : List UInt8) (i c m : UInt64) (o : List UInt8) := o ++ U.run (bytes n x i) c m
example : ∀ x i c m o, run 0 x i c m o = put (put o m) c := by lists run U.run
example : ∀ n x i c m o, run (n + 1) x i c m o = if rd x i = c then run n x (i + 1) c (m + 1) o else (let q := put o m; let r := put q c; run n x (i + 1) (rd x i) 1 r) := by lists run U.run
def sum (n : Nat) (x : List UInt8) (i : UInt64) := U.sum (bytes n x i)
example : ∀ n x i, sum (n + 1) x i = rd x i + sum n x (i + 1) := by lists sum U.sum
def mx (n : Nat) (x : List UInt8) (i a : UInt64) := U.max (bytes n x i) a
example : ∀ n x i a, mx (n + 1) x i a = mx n x (i + 1) (if a < rd x i then rd x i else a) := by lists mx U.max
def mid (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) := o ++ U.mid (bytes n x i)
example : ∀ n x i o, mid (n + 1) x i o = (let q := if rd x i < 100 then put o (rd x i) else o; mid n x (i + 1) q) := by lists mid U.mid
def dec (n : Nat) (a : UInt64) (o : List UInt8) := o ++ U.dec n a
example : ∀ n a o, dec (n + 1) a o = if a < 10 then (let q := put o (a + 48); q) else (let q := dec n (a / 10) o; let r := put q (a % 10 + 48); r) := by lists dec U.dec
theorem cut_def (x : List UInt8) : bytes (len' x) x 0 = cut x := rfl
/-! a def that hands the input on: read through `cut`; only the end needs that the input is short -/
def top (x o : List UInt8) := o ++ (len (cut x)).toUInt8 :: U.run (cut x) (rd (cut x) 0) 7
example : ∀ x o, top x o = (let q := put o (len x); run (len' x) x 0 (rd x 0) 7 q) := by
  intros; simp only [top, run, len_cut, rd_cut, put, cut_def, List.append_assoc, List.cons_append, List.nil_append]
theorem rd8' (x : List UInt8) (h : x.length < 2 ^ 64) : top x [] = (len x).toUInt8 :: U.run x (rd x 0) 7 := by simp only [top, cut_small x h, List.nil_append]
#print axioms rd8'
