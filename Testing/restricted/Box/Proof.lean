/- The promise holds for the decision. -/
import Box.Decide
namespace Box

theorem allowed_may (l : List Range) (b : UInt64) (h : allowed l b = true) : may l b := by
  induction l with
  | nil => simp [allowed] at h
  | cons r l ih =>
    unfold allowed at h
    split at h
    · rename_i c; exact ⟨r, List.mem_cons_self, c⟩
    · obtain ⟨q, hq, x⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, x⟩

theorem only_allowed (u : Setup) (c : Call) :
    (∀ b o, decideCall u c = .write b o → may u.write b) ∧
    (∀ b o, decideCall u c = .read b o → may u.read b) := by
  have blk : ∀ (rights : List Range) (act : UInt64 → UInt64 → Act) (x : Act),
      block u c rights act = x → (∀ e, x ≠ .answer e) → may rights c.a0 ∧ x = act c.a0 (c.a1 - u.start) := by
    intro rights act x h ne
    unfold block at h
    split at h
    · exact absurd h.symm (ne _)
    split at h
    · exact absurd h.symm (ne _)
    rename_i a
    split at h
    · exact absurd h.symm (ne _)
    exact ⟨allowed_may _ _ (by simpa using a), h.symm⟩
  constructor <;> intro b o h <;> unfold decideCall at h
  all_goals
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      split at h
      · cases h
      split at h <;> cases h
    split at h
    · obtain ⟨m, e⟩ := blk _ _ _ h (fun _ => by simp)
      cases e <;> exact m
    split at h
    · obtain ⟨m, e⟩ := blk _ _ _ h (fun _ => by simp)
      cases e <;> exact m
    cases h

/-- A decision that only ever reads and writes allowed blocks keeps the promise. -/
theorem promise_of (dec : Decide)
    (ok : ∀ u c, (∀ b o, dec u c = .write b o → may u.write b) ∧
      (∀ b o, dec u c = .read b o → may u.read b)) : Promise dec := by
  constructor
  · intro R S a v good u sys w n b no
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [play]
      generalize play a v dec u sys w n = x at ih ⊢
      split
      · exact ih
      split
      · rename_i r m _
        cases act : dec u (a.call r) with
        | write bl o =>
          exact (good.write_only _ _ _ _ _ (fun c => no (by rw [c]; exact (ok u _).1 _ _ act))).trans ih
        | read bl o => simp only [perform]; split <;> exact ih
        | _ => exact ih
      · exact ih
  · intro R S a v own good u sys sys' w d n same
    have key : let x := play a v dec u sys w n
        let y := play a v dec u sys' { w with disk := d } n
        y.regs = x.regs ∧ y.memory = x.memory ∧ y.out = x.out ∧ y.stopped = x.stopped ∧
        ∀ b, may u.read b → y.disk b = x.disk b := by
      induction n with
      | zero => exact ⟨rfl, rfl, rfl, rfl, same⟩
      | succ n ih =>
        dsimp only at ih ⊢
        simp only [play]
        generalize play a v dec u sys w n = x at ih ⊢
        generalize play a v dec u sys' { w with disk := d } n = y at ih ⊢
        obtain ⟨hr, hm, ho, hs, hd⟩ := ih
        rw [hr, hm, hs, own (sys' n) (sys n)]
        split
        · exact ⟨hr, hm, ho, hs, hd⟩
        split
        · rename_i r m _
          cases act : dec u (a.call r) with
          | answer e => exact ⟨rfl, rfl, ho, rfl, hd⟩
          | print o l => exact ⟨rfl, rfl, by simp [perform, ho], rfl, hd⟩
          | stop => exact ⟨rfl, rfl, ho, rfl, hd⟩
          | read bl o =>
            have m1 := (ok u _).2 _ _ act
            have e : v.read n y.disk bl = v.read n x.disk bl := by
              cases h : v.read n x.disk bl with
              | none => exact good.read_fails_alike _ _ _ _ h
              | some z =>
                cases h' : v.read n y.disk bl with
                | none => rw [good.read_fails_alike _ _ x.disk _ h'] at h; cases h
                | some z' =>
                  rw [good.read_true _ _ _ _ h, good.read_true _ _ _ _ h', hd _ m1]
            simp only [perform, e]
            cases v.read n x.disk bl <;> exact ⟨rfl, rfl, ho, rfl, hd⟩
          | write bl o =>
            simp only [perform]
            refine ⟨by rw [good.write_fails_alike _ y.disk x.disk], by trivial, ho, by trivial, fun b hb => ?_⟩
            by_cases h : b = bl
            · subst h; exact good.write_alike _ _ _ _ _ (hd _ hb)
            · rw [good.write_only _ _ _ _ _ h, good.write_only _ _ _ _ _ h]; exact hd _ hb
        · exact ⟨rfl, rfl, ho, rfl, hd⟩
    exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1⟩

theorem box_promise : Promise decideCall := promise_of _ only_allowed

end Box
