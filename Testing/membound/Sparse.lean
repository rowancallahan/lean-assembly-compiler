/- Testing/membound/Sparse: a sparse form of the parser's heap.  `abs s` is the list that `s` stands for; `sget`, `sset`,
`spush`, `ssize` are the four heap operations on it.  Reason: nano's parser works on a heap of 202,000 words held as a list,
which the kernel cannot run; on this form it can.  `gen_sparse.py` writes the parser again over this form, with a proof for
each def that it is the same function (SparseParser.lean). -/
import Nano.Main.Prelude
import Sparse.Attr

set_option autoImplicit false
namespace CS

/-- a trie on the bits of a key -/
inductive T | nil | node (v : UInt64) (l r : T)

def T.val : T → UInt64 | .nil => 0 | .node v _ _ => v
def T.left : T → T | .nil => .nil | .node _ l _ => l
def T.right : T → T | .nil => .nil | .node _ _ r => r

def T.get : T → Nat → UInt64
  | .nil, _ => 0
  | .node v l r, k => if k ≤ 1 then v else if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

def T.set : Nat → T → Nat → UInt64 → T
  | 0, t, _, v => .node v t.left t.right
  | f + 1, t, k, v =>
    if k ≤ 1 then .node v t.left t.right
    else if k % 2 = 0 then .node t.val (T.set f t.left (k / 2) v) t.right
    else .node t.val t.left (T.set f t.right (k / 2) v)

theorem T.get_eq (t : T) (k : Nat) :
    t.get k = if k ≤ 1 then t.val else if k % 2 = 0 then t.left.get (k / 2) else t.right.get (k / 2) := by
  cases t <;> simp [T.get, T.val, T.left, T.right]

theorem T.get_set : ∀ (f : Nat) (t : T) (k j : Nat) (v : UInt64), 1 ≤ k → 1 ≤ j → k ≤ f + 1 →
    (T.set f t k v).get j = if j = k then v else t.get j
  | 0, t, k, j, v, k1, j1, kf => by
    have : k = 1 := by omega
    subst this
    rw [T.set, T.get_eq, T.get_eq t j]
    by_cases h : j ≤ 1
    · have : j = 1 := by omega
      simp [this, T.val]
    · have : j ≠ 1 := by omega
      simp [h, this, T.left, T.right]
  | f + 1, t, k, j, v, k1, j1, kf => by
    rw [T.set]
    by_cases h : k ≤ 1
    · have : k = 1 := by omega
      subst this
      rw [ite_eq_left h, T.get_eq, T.get_eq t j]
      by_cases hj : j ≤ 1
      · have : j = 1 := by omega
        simp [this, T.val]
      · have : j ≠ 1 := by omega
        simp [hj, this, T.left, T.right]
    · rw [ite_eq_right h]
      by_cases e : k % 2 = 0
      · rw [ite_eq_left e, T.get_eq, T.get_eq t j]
        by_cases hj : j ≤ 1
        · have : j ≠ k := by omega
          simp [hj, this, T.val]
        · by_cases ej : j % 2 = 0
          · simp only [ite_eq_right hj, ite_eq_left ej, T.left]
            rw [T.get_set f _ (k / 2) (j / 2) v (by omega) (by omega) (by omega)]
            by_cases q : j / 2 = k / 2
            · have : j = k := by omega
              rw [ite_eq_left q, ite_eq_left this]
            · have : j ≠ k := by omega
              rw [ite_eq_right q, ite_eq_right this]
          · have : j ≠ k := by omega
            simp [hj, ej, this, T.right]
      · rw [ite_eq_right e, T.get_eq, T.get_eq t j]
        by_cases hj : j ≤ 1
        · have : j ≠ k := by omega
          simp [hj, this, T.val]
        · by_cases ej : j % 2 = 0
          · have : j ≠ k := by omega
            simp [hj, ej, this, T.left]
          · simp only [ite_eq_right hj, ite_eq_right ej, T.right]
            rw [T.get_set f _ (k / 2) (j / 2) v (by omega) (by omega) (by omega)]
            by_cases q : j / 2 = k / 2
            · have : j = k := by omega
              rw [ite_eq_left q, ite_eq_left this]
            · have : j ≠ k := by omega
              rw [ite_eq_right q, ite_eq_right this]

structure SB where
  n : Nat
  t : T

/-- the list that `s` stands for -/
def abs (s : SB) : Buf := (List.range s.n).map fun i => s.t.get (i + 1)

def snew : SB := ⟨0, .nil⟩
def ssize (s : SB) : UInt64 := s.n.toUInt64
def sget (s : SB) (i : UInt64) : UInt64 := if i.toNat < s.n then s.t.get (i.toNat + 1) else 0
def sset (s : SB) (i v : UInt64) : SB :=
  if i.toNat < s.n then ⟨s.n, T.set (i.toNat + 1) s.t (i.toNat + 1) v⟩ else s
def spush (s : SB) (v : UInt64) : SB := ⟨s.n + 1, T.set (s.n + 1) s.t (s.n + 1) v⟩

theorem abs_length (s : SB) : (abs s).length = s.n := by simp [abs]

@[par_abs] theorem new_abs : bnew = abs snew := rfl
@[par_abs] theorem size_abs (s : SB) : bsize (abs s) = ssize s := by simp [bsize, ssize, abs_length]
@[par_abs] theorem get_abs (s : SB) (i : UInt64) : bget (abs s) i = sget s i := by
  unfold bget sget abs
  by_cases h : i.toNat < s.n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]
@[par_abs] theorem set_abs (s : SB) (i v : UInt64) : bset (abs s) i v = abs (sset s i v) := by
  unfold bset sset
  split
  case isFalse h => exact List.set_eq_of_length_le (by rw [abs_length]; omega)
  case isTrue h =>
    apply List.ext_getElem
    · simp [abs]
    · intro j h1 h2
      simp only [List.length_set, abs_length] at h1
      simp only [abs, List.getElem_set, List.getElem_map, List.getElem_range]
      rw [T.get_set _ _ _ _ _ (by omega) (by omega) (by omega)]
      by_cases q : i.toNat = j
      · simp [q]
      · have : j ≠ i.toNat := by omega
        simp [q, this]
@[par_abs] theorem push_abs (s : SB) (v : UInt64) : bpush (abs s) v = abs (spush s v) := by
  unfold bpush spush abs
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    show s.t.get (i + 1) = (T.set (s.n + 1) s.t (s.n + 1) v).get (i + 1)
    rw [T.get_set _ _ _ _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega)]
  · simp only [List.map_cons, List.map_nil]
    rw [T.get_set _ _ _ _ _ (by omega) (by omega) (by omega), ite_eq_left rfl]

@[par_abs] theorem ite_abs (c : Prop) [Decidable c] (a b : SB) : (if c then abs a else abs b) = abs (if c then a else b) := by
  split <;> rfl

def ofList (l : List UInt64) : SB := l.foldl spush snew

theorem foldl_push : ∀ (l : List UInt64) (s : SB), abs (l.foldl spush s) = abs s ++ l
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldl_cons, foldl_push l, ← push_abs]; simp [bpush]

theorem abs_ofList (l : List UInt64) : abs (ofList l) = l := by
  unfold ofList; rw [foldl_push]; rfl

end CS
