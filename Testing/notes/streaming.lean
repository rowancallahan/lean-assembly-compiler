/- For Testing/notes/STREAMING.md: a program that gets its input in pieces, what is claimed about it, and that a proof about one step is enough. A proposal; nothing uses it. -/
structure InPieces (S : Type) where
  start : S
  step (s : S) (piece : List UInt8) : S × List UInt8
  fin (s : S) : List UInt8
def InPieces.from' {S : Type} (M : InPieces S) (s : S) : List (List UInt8) → List UInt8
  | [] => M.fin s
  | p :: ps => (M.step s p).2 ++ M.from' (M.step s p).1 ps
def InPieces.Does {S : Type} (M : InPieces S) (f : List UInt8 → List UInt8) : Prop :=
  ∀ pieces : List (List UInt8), M.from' M.start pieces = f pieces.flatten
/-- one obligation about a single step is enough: `rest s x` is what still comes out if x is still to be read -/
theorem InPieces.does_of {S : Type} (M : InPieces S) (f : List UInt8 → List UInt8) (Good : S → Prop) (rest : S → List UInt8 → List UInt8)
    (h0 : Good M.start) (h1 : ∀ (x : List UInt8), rest M.start x = f x) (h2 : ∀ (s : S), Good s → rest s [] = M.fin s)
    (h3 : ∀ (s : S) (p x : List UInt8), Good s → Good (M.step s p).1 ∧ rest s (p ++ x) = (M.step s p).2 ++ rest (M.step s p).1 x) : M.Does f := by
  have go : ∀ (ps : List (List UInt8)) (s : S), Good s → M.from' s ps = rest s ps.flatten := by
    intro ps
    induction ps with
    | nil => intro s h; exact (h2 s h).symm
    | cons p ps ih => intro s h; simp [InPieces.from', ih _ (h3 s p [] h).1, (h3 s p ps.flatten h).2]
  intro ps; rw [go ps _ h0, h1]
/-- the assumptions are met: count the bytes, and give each one back -/
def copy : InPieces Nat := ⟨0, fun n p => (n + p.length, p), fun n => [n.toUInt8]⟩
example : copy.Does fun x => x ++ [x.length.toUInt8] :=
  copy.does_of _ (fun _ => True) (fun n x => x ++ [(n + x.length).toUInt8]) trivial (by simp [copy]) (by simp [copy]) (by simp [copy, Nat.add_assoc])
/-- it is not true of every machine: this one sees the cuts -/
def cuts : InPieces Nat := ⟨0, fun n _ => (n + 1, []), fun n => [n.toUInt8]⟩
example : ¬ ∃ f, cuts.Does f := by
  rintro ⟨f, h⟩; have a := h []; have b := h [[]]; simp at a b; rw [← b] at a; revert a; decide
#print axioms InPieces.does_of
