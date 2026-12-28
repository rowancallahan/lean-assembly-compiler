-- uses: Opts Sort Same
/-- equal ones in a row become one -/
def once : List (List UInt8) → List (List UInt8)
  | a :: b :: l => if a = b then once (b :: l) else a :: once (b :: l)
  | l => l
/-- 114 is `r`, 117 `u`. `mergeSort` is Lean's; `lineOrder` (Sort.lean) is the order of the dictionary, byte by byte, or the other way round -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [114, 117] [] [] args) with
  | none => (2, [])
  | some l =>
    let s := (lines inp).mergeSort (lineOrder (has 114 l))
    (0, (if has 117 l then once s else s).flatMap (· ++ [10]))
def onceFrom (p : Option (List UInt8)) (l : List (List UInt8)) : List (List UInt8) := match p with | none => once l | some a => (once (a :: l)).drop 1
theorem once_head (a : List UInt8) (l : List (List UInt8)) : ∃ t, once (a :: l) = a :: t := by
  induction l generalizing a with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    rw [once]; split
    · rename_i h; subst h; exact ih a
    · exact ⟨_, rfl⟩
theorem onceFrom_some (p a : List UInt8) (l) : onceFrom (some p) (a :: l) = (if p = a then [] else [a]) ++ onceFrom (some a) l := by
  obtain ⟨t, ht⟩ := once_head a l
  simp only [onceFrom]; rw [once]; split
  · rename_i h; subst h; rfl
  · simp [ht]
theorem onceFrom_none (a : List UInt8) (l) : onceFrom none (a :: l) = [a] ++ onceFrom (some a) l := by
  obtain ⟨t, ht⟩ := once_head a l; simp [onceFrom, ht]
theorem print_eq (u : Bool) (x : List UInt8) (b : Buf) (S : List UInt64) : ∀ (n : Nat) (p k : UInt64) (o : List UInt8), Slice b k (bsize b) S → S.length ≤ n → (∀ i ∈ S, Within x i) → (p = 0 ∨ Within x p) →
    print n x (if u then 1 else 0) (len x) p k b o = o ++ (if u then onceFrom (if p = 0 then none else some (lineAt x p)) (S.map (lineAt x)) else S.map (lineAt x)).flatMap (· ++ [10]) := by
  induction S with
  | nil =>
    intro n p k o h _ _ _
    have h1 : onceFrom (if p = 0 then none else some (lineAt x p)) [] = [] := by split <;> rfl
    cases n <;> cases u <;> simp [print, h.nil.1, h1]
  | cons i S ih =>
    intro n p k o h hn hw hp
    obtain ⟨g1, g2, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have wi := hw i (by simp)
      have hi : ¬ i = 0 := fun q => by have := wi.2.2; subst q; simp at this
      have next := fun o => ih n i (k + 1) o g3 (by simpa using hn) (fun j hj => hw j (by simp [hj])) (.inr wi)
      rw [print, if_pos g1]
      simp only [g2, next, copy_all (lineAt_seg wi), bit, if_neg hi]
      cases u
      · simp [put]
      · by_cases p0 : p = 0
        · subst p0; simp [put, onceFrom_none]
        · have wp : Within x p := hp.resolve_left p0
          rw [same_seg (lineAt_seg wp) (lineAt_seg wi)]
          simp only [if_neg p0, List.map_cons, onceFrom_some]
          by_cases q : lineAt x p = lineAt x i <;> simp [p0, q, put]
theorem sort_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x7275) (w := 0) (F := [114, 117]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 0
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ops ⊢
    have f1 := (ops 114).flag; have f2 := (ops 117).flag
    simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 114 = 114 from rfl, show UInt8.toUInt64 117 = 117 from rfl] at h1 f1 f2
    simp only [h1, f1, f2, only, bne_self_eq_false, Bool.false_eq_true, if_false]
    have hle := hi.le; have hble := hb.le
    obtain ⟨L, l1, l2, l3⟩ := starts_eq inp (len' x) x (argsEnd x) bnew (by simp at hble; omega) hi hi.fuel
    have hL : L.length ≤ inp.length := by have := lines_le inp; rw [← l3] at this; simpa using this
    simp only [bnew, List.nil_append] at l1
    simp only [bnew, l1]
    have hL2 : L.length < 2 ^ 60 := by omega
    have hk := bsize_eq L hL2
    obtain ⟨C, S, s1, s2, s3, s4, s5⟩ := sorted_eq (has 114 l) x 64 0 (bsize L) _ L L (Slice.all L hL2) hk l2 (by omega) (by have := hi.fuel; omega) (by omega)
    simp only [s1]
    have hs := Slice.last (b := L ++ C) (l := S) (k := bsize L) (by simp; omega) (by rw [hk, s2])
    rw [print_eq _ x _ S _ 0 _ _ hs (by have := hi.fuel; omega) s4 (.inl rfl), s5.eq, l3]
    rfl
  · rw [show UInt8.toUInt64 0 = 0 from rfl] at h1
    rw [if_pos h1, h2]; rfl
