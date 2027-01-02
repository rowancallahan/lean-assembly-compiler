@[irreducible] def bigl : Nat → Nat → Nat × Nat
  | 0, a => (a, a)
  | n + 1, a => bigl n (a + 1)
def kc (x : Nat) (p : Nat × Nat) : Nat := Prod.casesOn (motive := fun _ => Nat) p (fun a b => a + b + x)
theorem kc_def : ∀ x p, kc x p = Prod.casesOn (motive := fun _ => Nat) p (fun a b => a + b + x) := fun _ _ => rfl
def g (x : Nat) : Nat := Prod.casesOn (motive := fun _ => Nat) (bigl 100000 x) (fun a b => a + b + x)
def g3 (x : Nat) : Nat := kc x (bigl 100000 x)
theorem g_def : g = fun x => Prod.casesOn (motive := fun _ => Nat) (bigl 100000 x) (fun a b => a + b + x) := rfl
theorem g3_def : g3 = fun x => kc x (bigl 100000 x) := rfl
theorem t4 : ∀ x, g x = g3 x := by
  intro x
  rw [g_def, g3_def]
  show Prod.casesOn (motive := fun _ => Nat) (bigl 100000 x) (fun a b => a + b + x) = kc x (bigl 100000 x)
  rw [kc_def]
