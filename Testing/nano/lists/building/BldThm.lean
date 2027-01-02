import Nano.Main.Prelude
/-- `k` writes the list `l` behind the output so far -/
def Wr (k : List UInt8 → List UInt8) (l : List UInt8) : Prop := ∀ (o : List UInt8), k o = o ++ l
theorem wr_nil : Wr (fun o => o) [] := fun o => by simp
theorem wr_cons (e : UInt64) (k : List UInt8 → List UInt8) (l : List UInt8) (h : Wr k l) : Wr (fun o => k (put o e)) (e.toUInt8 :: l) := fun o => by simp [h _, put]
theorem wr_app (k k' : List UInt8 → List UInt8) (l l' : List UInt8) (h : Wr k l) (h' : Wr k' l') : Wr (fun o => k' (k o)) (l ++ l') := fun o => by simp [h _, h' _]
theorem wr_ite (c : Prop) [Decidable c] (k k' : List UInt8 → List UInt8) (l l' : List UInt8) (h : Wr k l) (h' : Wr k' l') : Wr (fun o => if c then k o else k' o) (if c then l else l') := fun o => by
  by_cases hc : c <;> simp [hc, h _, h' _]
/-- a call from outside, or a `let`: the list alone -/
theorem wr_run (k : List UInt8 → List UInt8) (l : List UInt8) (h : Wr k l) : k [] = l := by simp [h _]

/-- the recursion on the list, and the loop with the output so far -/
def onL {A : Type} (Z : A → List UInt8) (S : UInt64 → (A → List UInt8) → A → List UInt8) : List UInt8 → A → List UInt8
  | [], a => Z a
  | b :: t, a => S b.toUInt64 (onL Z S t) a
def loopO {A : Type} (Z : A → List UInt8 → List UInt8) (S : UInt64 → (A → List UInt8 → List UInt8) → A → List UInt8 → List UInt8) : Nat → List UInt8 → UInt64 → A → List UInt8 → List UInt8
  | 0, _, _, a, o => Z a o
  | n + 1, x, i, a, o => S (rd x i) (loopO Z S n x (i + 1)) a o
/-- **building**: if both arms write what the user's arms are, the loop writes the user's list -/
theorem build {A : Type} (Z : A → List UInt8) (S : UInt64 → (A → List UInt8) → A → List UInt8) (Z' : A → List UInt8 → List UInt8)
    (S' : UInt64 → (A → List UInt8 → List UInt8) → A → List UInt8 → List UInt8) (hZ : ∀ a, Wr (Z' a) (Z a)) (hS : ∀ b f g a, (∀ a, Wr (g a) (f a)) → Wr (S' b g a) (S b f a)) (x : List UInt8) (i : UInt64) (a : A)
    (L : x.length < 2 ^ 64) (hi : i.toNat ≤ x.length) : Wr (loopO Z' S' (x.length - i.toNat) x i a) (onL Z S (x.drop i.toNat) a) := by
  generalize hn : x.length - i.toNat = n
  induction n generalizing i a with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; exact hZ a
  | succ n ih =>
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hx : i.toNat < x.length := by omega
    have r : rd x i = (x[i.toNat]).toUInt64 := by simp [rd, List.getD_eq_getElem?_getD, hx]
    rw [List.drop_eq_getElem_cons hx, ← e, onL, ← r]
    exact hS _ _ _ _ fun a => ih (i + 1) a (by omega) (by omega)

/-! `def rev | [] => [] | b :: t => rev t ++ [b]` : the recursive call is not the last thing -/
def rev : List UInt8 → List UInt8 | [] => [] | b :: t => rev t ++ [b]
def revO : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8 | 0, _, _, o => o | n + 1, x, i, o => put (revO n x (i + 1) o) (rd x i)
theorem rev_eq (y : List UInt8) (L : y.length < 2 ^ 64) : revO (len' y) y 0 [] = rev y := by
  have H := build (A := Unit) (fun _ => []) (fun b f a => f a ++ [b.toUInt8]) (fun _ o => o) (fun b f a o => put (f a o) b) (fun _ => wr_nil)
    (fun b f g a h => wr_app (g a) (fun o => put o b) (f a) [b.toUInt8] (h a) (wr_cons b _ [] wr_nil)) y 0 () L (by simp)
  have e1 : ∀ n x i o, loopO (A := Unit) (fun _ o => o) (fun b f a o => put (f a o) b) n x i () o = revO n x i o := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih => intro x i o; simp only [loopO, revO, ih]
  have e2 : ∀ l, onL (A := Unit) (fun _ => []) (fun b f a => f a ++ [b.toUInt8]) l () = rev l := by
    intro l; induction l with
    | nil => rfl
    | cons b t ih => simp [onL, rev, ih]
  have := wr_run _ _ H
  simpa [e1, e2, len'] using this
#print axioms build
#print axioms rev_eq
#eval revO 3 [1,2,3] 0 []
