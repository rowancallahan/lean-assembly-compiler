/- Nano/Lexer/LstThm: **the loop that the list stage writes is the recursion on the list** (`loop_eq`), once for every body.  That Lean reads the user's text as this recursion, and nano's text as this loop,
is tested (Testing/nano/lists), not proved.  THE LENGTH: an index is a `UInt64`, so the list must be shorter than 2^64 (`i + 1` would wrap round).  Every list of a running program is: the input has at most
1 MiB (2^20 bytes) and a list that the program builds at most 2^21 (Spec/).  `sum_eq` is an example without any assumption left but this length, `sum_abc` one with none. -/
import Nano.Main.Prelude
namespace LstThm

/-- the recursion on the list that the user writes, `| [], a => Z a | b :: t, a => S b.toUInt64 (h t) (f t) a`.  `a`: the other parameters, `h t`: what the body has from other defs over a list, given `t`;
`f t` may be called any number of times, with any `a` -/
def onList {A R B : Type} (Z : A → R) (S : UInt64 → B → (A → R) → A → R) (h : List UInt8 → B) : List UInt8 → A → R
  | [], a => Z a
  | b :: t, a => S b.toUInt64 (h t) (onList Z S h t) a

/-- the loop that the stage writes: `n` bytes of `x` from `i` on -/
def loop {A R B : Type} (Z : A → R) (S : UInt64 → B → (A → R) → A → R) (h : Nat → List UInt8 → UInt64 → B) : Nat → List UInt8 → UInt64 → A → R
  | 0, _, _, a => Z a
  | n + 1, x, i, a => S (rd x i) (h n x (i + 1)) (loop Z S h n x (i + 1)) a

/-- `g` on (count, list, index) is `f` on the rest of the list -/
def Same {B : Type} (g : Nat → List UInt8 → UInt64 → B) (f : List UInt8 → B) : Prop :=
  ∀ (x : List UInt8) (i : UInt64), x.length < 2 ^ 64 → i.toNat ≤ x.length → g (x.length - i.toNat) x i = f (x.drop i.toNat)

/-- **the loop is the recursion**, on every rest of a list; `H`: the other defs that the body calls were done before (this same theorem gives it) -/
theorem same {A R B : Type} (Z : A → R) (S : UInt64 → B → (A → R) → A → R) (g : Nat → List UInt8 → UInt64 → B) (h : List UInt8 → B) (H : Same g h) : Same (loop Z S g) (onList Z S h) := by
  intro x i L hi
  generalize hn : x.length - i.toNat = n
  induction n generalizing i with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hx : i.toNat < x.length := by omega
    have r : rd x i = (x[i.toNat]).toUInt64 := by simp [rd, List.getD_eq_getElem?_getD, hx]
    have G := H x (i + 1) L (by omega)
    rw [e, show x.length - (i.toNat + 1) = n by omega] at G
    have F := ih (i + 1) (by omega) (by omega)
    rw [e] at F
    rw [List.drop_eq_getElem_cons hx]
    funext a
    simp only [loop, onList, r, G, F]

/-- **a call from outside**: `f y` becomes the loop on `(len' y) y 0` -/
theorem loop_eq {A R B : Type} (Z : A → R) (S : UInt64 → B → (A → R) → A → R) (g : Nat → List UInt8 → UInt64 → B) (h : List UInt8 → B) (H : Same g h) (y : List UInt8) (L : y.length < 2 ^ 64) :
    loop Z S g (len' y) y 0 = onList Z S h y := by
  simpa [len'] using same Z S g h H y 0 L (by simp)

/-! ### examples: `def s : List UInt8 → UInt64 | [] => 0 | b :: t => b.toUInt64 + s t`, and `def p : List UInt8 → UInt64 → UInt64 | [], a => a | b :: t, a => p t (a * s t + b.toUInt64)`, which calls `s` -/

def sL : List UInt8 → UInt64 | [] => 0 | b :: t => b.toUInt64 + sL t
def sN : Nat → List UInt8 → UInt64 → UInt64 | 0, _, _ => 0 | n + 1, x, i => rd x i + sN n x (i + 1)
def pL : List UInt8 → UInt64 → UInt64 | [], a => a | b :: t, a => pL t (a * sL t + b.toUInt64)
def pN : Nat → List UInt8 → UInt64 → UInt64 → UInt64 | 0, _, _, a => a | n + 1, x, i, a => pN n x (i + 1) (a * sN n x (i + 1) + rd x i)

theorem sum_same : Same sN sL := by
  have H := same (A := Unit) (fun _ => (0 : UInt64)) (fun b _ f a => b + f a) (fun _ _ _ => ()) (fun _ => ()) (fun _ _ _ _ => rfl)
  have e1 : ∀ n x i, loop (A := Unit) (fun _ => (0 : UInt64)) (fun b _ f a => b + f a) (fun _ _ _ => ()) n x i () = sN n x i := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih => intro x i; simp only [loop, sN, ih]
  have e2 : ∀ l, onList (A := Unit) (fun _ => (0 : UInt64)) (fun b _ f a => b + f a) (fun _ => ()) l () = sL l := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih => simp only [onList, sL, ih]
  intro x i L hi
  have := congrFun (H x i L hi) ()
  rwa [e1, e2] at this
theorem sum_eq (y : List UInt8) (L : y.length < 2 ^ 64) : sN (len' y) y 0 = sL y := by simpa [len'] using sum_same y 0 L (by simp)
theorem sum_abc : sN (len' [97, 98, 99]) [97, 98, 99] 0 = sL [97, 98, 99] := sum_eq _ (by decide)

/-- the assumption `H` on a called def is met by `sum_same` -/
theorem two_eq (y : List UInt8) (L : y.length < 2 ^ 64) (a : UInt64) : pN (len' y) y 0 a = pL y a := by
  have H := congrFun (loop_eq (A := UInt64) (fun a => a) (fun b s f a => f (a * s + b)) sN sL sum_same y L) a
  have e1 : ∀ n x i a, loop (A := UInt64) (fun a => a) (fun b s f a => f (a * s + b)) sN n x i a = pN n x i a := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih => intro x i a; simp only [loop, pN, ih]
  have e2 : ∀ l a, onList (A := UInt64) (fun a => a) (fun b s f a => f (a * s + b)) sL l a = pL l a := by
    intro l; induction l with
    | nil => intro; rfl
    | cons b t ih => intro a; simp only [onList, pL, ih]
  rwa [e1, e2] at H

end LstThm
