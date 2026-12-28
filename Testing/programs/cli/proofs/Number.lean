-- uses: Seg
/-- the number that digits mean; from 2^40 on it counts as 2^40 (no input is that long). Nothing if it is not a number -/
def digit? (d : UInt8) : Bool := 48 ≤ d && d ≤ 57
def number (a : List UInt8) : Option Nat := if a ≠ [] ∧ a.all digit? then some (min (a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) 1099511627776) else none
theorem fold_min (a : List UInt8) : ∀ n, min (a.foldl (fun n d => n * 10 + (d.toNat - 48)) (min n 1099511627776)) 1099511627776 = min (a.foldl (fun n d => n * 10 + (d.toNat - 48)) n) 1099511627776 := by
  have mono : ∀ (a : List UInt8) (n k : Nat), n ≤ k → a.foldl (fun n d => n * 10 + (d.toNat - 48)) n ≤ a.foldl (fun n d => n * 10 + (d.toNat - 48)) k := by
    intro a; induction a with
    | nil => intro n k h; exact h
    | cons d a ih => intro n k h; exact ih _ _ (show n * 10 + (d.toNat - 48) ≤ k * 10 + (d.toNat - 48) by omega)
  have grow : ∀ (a : List UInt8) (n : Nat), n ≤ a.foldl (fun n d => n * 10 + (d.toNat - 48)) n := by
    intro a; induction a with
    | nil => intro n; exact Nat.le_refl n
    | cons d a ih => intro n; exact Nat.le_trans (show n ≤ n * 10 + (d.toNat - 48) by omega) (ih _)
  intro n
  by_cases h : n ≤ 1099511627776
  · rw [Nat.min_eq_left h]
  · have h1 := grow a 1099511627776
    have h2 := mono a 1099511627776 n (by omega)
    rw [show min n 1099511627776 = 1099511627776 by omega]; omega
theorem number_le {a n} (h : number a = some n) : n ≤ 1099511627776 := by
  unfold number at h; split at h <;> simp at h; omega
