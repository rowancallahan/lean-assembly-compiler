/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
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
      (∀ b o, dec u c = .read b o → may u.read b))
    (inw : ∀ u c, InWindow u (dec u c)) : Promise dec := by
  refine ⟨inw, ?_, ?_, ?_⟩
  · intro R S a v good u sys w n len
    induction n with
    | zero => exact len
    | succ n ih =>
      rw [play]
      generalize play a v dec u sys w n = x at ih ⊢
      split
      · exact ih
      have sz := good.sized (sys n) n x.regs x.memory
      split
      · rename_i r m e
        rw [e] at sz
        have hm : m.length = u.length.toNat := sz.trans ih
        cases act : dec u (a.call r) with
        | read bl o =>
          have w_ := inw u (a.call r)
          rw [act] at w_
          obtain ⟨h1, h2⟩ := w_
          have o_ : o.toNat + 512 ≤ u.length.toNat := by
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1] at h2
            rw [UInt64.le_iff_toNat_le] at h1
            simp only [UInt64.reduceToNat] at h1 h2; omega
          simp only [perform]
          split
          · simp [store, hm]; omega
          · exact hm
        | _ => exact hm
      · rename_i e
        rw [e] at sz
        exact sz.trans ih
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
        rw [hr, hm, hs, own.alike (sys' n) (sys n)]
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

theorem within_of (u : Setup) (a n : UInt64) (h : inside u a n = true) : Within u (a - u.start) n := by
  unfold inside at h
  split at h
  · rename_i c; exact ⟨c.2.1, c.2.2⟩
  · cases h

theorem block_inside (u : Setup) (c : Call) (rights : List Range) (act : UInt64 → UInt64 → Act)
    (h : ∀ b o, Within u o 512 → InWindow u (act b o)) : InWindow u (block u c rights act) := by
  unfold block
  split
  · trivial
  split
  · trivial
  split
  · trivial
  rename_i i
  exact h _ _ (within_of u _ _ (by simpa using i))

theorem decide_inside (u : Setup) (c : Call) : InWindow u (decideCall u c) := by
  unfold decideCall
  split
  · trivial
  split
  · split
    · trivial
    split
    · trivial
    split
    · trivial
    rename_i i
    exact within_of u _ _ (by simpa using i)
  split
  · exact block_inside _ _ _ _ (fun _ _ h => h)
  split
  · exact block_inside _ _ _ _ (fun _ _ h => h)
  trivial

theorem box_promise : Promise decideCall := promise_of _ only_allowed decide_inside

theorem allowed_of_may (l : List Range) (b : UInt64) (h : may l b) : allowed l b = true := by
  induction l with
  | nil => obtain ⟨r, hr, _⟩ := h; simp at hr
  | cons r l ih =>
    obtain ⟨q, hq, x⟩ := h
    unfold allowed
    split
    · rfl
    rename_i no
    rcases List.mem_cons.1 hq with e | hq
    · subst e; exact absurd x no
    · exact ih ⟨q, hq, x⟩

theorem allowed_no (l : List Range) (b : UInt64) (h : ¬ may l b) : allowed l b = false := by
  cases e : allowed l b
  · rfl
  · exact absurd (allowed_may _ _ e) h

theorem inside_of (u : Setup) (a n : UInt64) (h : Inside u a n) : inside u a n = true := by
  unfold inside; exact if_pos h

theorem box_serves : Serves decideCall := by
  have below : ∀ {a b : UInt64}, a < b → ¬ b ≤ a := fun h => UInt64.not_le.2 h
  constructor
  · intro R S a v u c t w x n lt m i rd
    have d : decideCall u c = .read c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    simp only [d, perform, rd]
  · intro R S a v good u c t w n lt m i x done y
    have d : decideCall u c = .write c.a0 (c.a1 - u.start) := by
      simp [decideCall, block, n, below lt, allowed_of_may _ _ m, inside_of _ _ _ i]
    have e : y = { w with disk := (v.write t w.disk c.a0 x).1, regs := a.answer w.regs 0 } := by
      show perform a v t w (decideCall u c) = _
      simp only [d, perform]
      show { w with disk := _, regs := a.answer w.regs (if (v.write t w.disk c.a0 x).2 then 0 else errno 5) } = _
      rw [done]; rfl
    rw [e]
    exact ⟨good.write_done _ _ _ _ done, fun b hb => good.write_only _ _ _ _ _ hb, rfl, rfl, rfl, rfl⟩
  · intro R S a v u c t w lt h
    have d : decideCall u c = .answer (errno 13) := by
      rcases h with ⟨n, no⟩ | ⟨n, no⟩ <;> simp [decideCall, block, n, below lt, allowed_no _ _ no]
    simp only [d, perform]
  · intro R S a v u c t w n one le i
    have d : decideCall u c = .print (c.a1 - u.start) c.a2 := by
      have : ¬ 512 < c.a2 := UInt64.not_lt.2 le
      simp [decideCall, n, one, this, inside_of _ _ _ i]
    simp only [d, perform]

end Box
