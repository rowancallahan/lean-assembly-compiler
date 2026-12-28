-- uses: Text Opts Num Print
/-- the lines with numbers from `k` on, in steps of `d`; `b` is 97 `a`: all lines, 116 `t`: those with text, 110 `n`: none -/
def numbered (b : UInt8) (w : Nat) (sep : List UInt8) (d : Nat) : Nat → List (List UInt8) → List UInt8
  | _, [] => []
  | k, a :: t =>
    if b = 97 ∨ b = 116 ∧ a ≠ [] then padded w k ++ sep ++ a ++ [10] ++ numbered b w sep d (k + d) t
    else List.replicate (w + sep.length) 32 ++ a ++ [10] ++ numbered b w sep d k t
/-- the number given for an option, or `d` -/
def numberOr (d : Nat) : Option (List UInt8) → Option Nat
  | none => some d
  | some a => number a
/-- 98 is `b`, 119 `w`, 115 `s`, 118 `v`, 105 `i` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [] [98, 119, 115, 118, 105] [] args with
  | some (l, []) => match numberOr 6 (valueOf 119 l), numberOr 1 (valueOf 118 l), numberOr 1 (valueOf 105 l), (valueOf 98 l).getD [116] with
    | some w, some k, some d, [b] =>
      if b ∈ [97, 116, 110] ∧ 0 < w ∧ w ≤ 4096 ∧ d ≤ 2 ^ 30 then (0, numbered b w ((valueOf 115 l).getD [9]) d k (lines inp)) else (1, [])
    | _, _, _, _ => (1, [])
  | _ => (1, [])
/-- how `go` says `b` -/
def code (b : UInt8) : UInt64 := if b = 97 then 2 else if b = 116 then 1 else 0
theorem go_eq (b : UInt8) (w p q d : UInt64) (x sep : List UInt8) (hw : w.toNat ≤ 4096) (hd : d.toNat ≤ 2 ^ 30) (hs : (p = 0 ∧ sep = [9]) ∨ (p ≠ 0 ∧ Seg x p q sep)) (l : List UInt8) :
    ∀ (n : Nat) (i e k : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → k.toNat + l.length * 2 ^ 30 < 2 ^ 63 → go n x (code b) w p q d k i e o = o ++ numbered b w.toNat sep d.toNat k.toNat (lines l) := by
  induction l using byLines with
  | nil => intro n i e k o h _ _; cases n <;> simp [go, h.nil, lines_nil, numbered]
  | more l hl ih =>
    intro n i e k o h hn hk
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, r, h1, _, h3, h4, h5, _⟩ := line_step h hl
      have hkd : (k + d).toNat = k.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
      have hne : i < lineEnd (len' x) x i e ↔ a ≠ [] := by have := h4.le; rw [lt64]; cases a <;> simp at this ⊢ <;> omega
      have hc : (code b == 2 || code b == 1 && decide (i < lineEnd (len' x) x i e)) = decide (b = 97 ∨ b = 116 ∧ a ≠ []) := by
        rw [Bool.eq_iff_iff]; simp only [code, hne]
        by_cases b1 : b = 97
        · simp [b1]
        · by_cases b2 : b = 116 <;> simp [b1, b2]
      have pad := fun o => decPad_eq x k w o hw
      have blank : ∀ o, fill 4096 x w 32 o = o ++ List.replicate w.toNat 32 := fun o => fill_eq _ x 32 w o hw
      have hkm : r.length * 2 ^ 30 + 2 ^ 30 ≤ l.length * 2 ^ 30 := by omega
      have ih1 := fun o => ih r h3 n _ e (k + d) o h5 (by omega) (by have := hkd; omega)
      have hk2 : k.toNat + r.length * 2 ^ 30 < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt h3)) _) hk
      have ih2 := fun o => ih r h3 n _ e k o h5 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h3 hn)) hk2
      rw [hkd] at ih1
      have one : ∀ o, fill (len' x) x 1 32 o = o ++ [32] := fun o => (fill_eq (len' x) x 32 1 o (by have := h.fuel; have : 0 < l.length := List.length_pos_iff.2 hl; simp; omega)).trans (by simp)
      rw [go, if_pos (h.pos hl)]
      simp only [hc, decide_eq_true_eq, h1, numbered, copy_all h4, pad, blank]
      rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · subst s1; subst s2
        simp only [beq_self_eq_true, if_true]
        rw [ih1, ih2, one]
        split <;> simp [put, ← List.replicate_append_replicate]
      · have sz := s2.size
        simp only [beq_iff_eq, s1, if_false, copy_all s2]
        rw [ih1, ih2, fill_eq _ x 32 (q - p) _ (by rw [sz]; exact s2.fuel), sz]
        split <;> simp [put, ← List.replicate_append_replicate]
theorem value_eq {x e l ops} (q : UInt8) (d : UInt64) (hd : d.toNat ≤ 4096) (h : Right x e [] q 0 (optOf x 0 0x6976737762 q.toUInt64) (some (l, ops))) :
    (value x q.toUInt64 d).toNat = (numberOr d.toNat (valueOf q l)).getD 2199023255552 := by
  simp only [value]
  cases hv : valueOf q l with
  | none => rw [if_pos (by simp [h.given.2 hv])]; rfl
  | some a => obtain ⟨z1, z2, j, z3, z4⟩ := h.value hv (by simp); rw [if_neg (by simpa using z1), num_eq z2 z3 z4]; rfl
theorem style_eq {x e l ops} (h : Right x e [] 98 0 (optOf x 0 0x6976737762 98) (some (l, ops))) :
    style x (optOf x 0 0x6976737762 98).val = match (valueOf 98 l).getD [116] with | [b] => if b ∈ [97, 116, 110] then code b else 3 | _ => 3 := by
  rw [style]
  cases hv : valueOf 98 l with
  | none => rw [if_pos (by simp [h.given.2 hv])]; rfl
  | some a =>
    obtain ⟨z1, z2, j, z3, z4⟩ := h.value hv (by simp); rw [if_neg (by simpa using z1)]
    match a with
    | [] => cases z3.nil_eq; simp [z4]
    | [b] =>
      obtain ⟨g1, g2, g3, _⟩ := z3.cons
      have hb : b ≠ 0 := by simp at z2; exact Ne.symm z2
      rw [g3.nil_eq, g2, z4, if_neg (by simp [zero8, hb])]; simp only [Option.getD_some, code]
      by_cases b1 : b = 97
      · simp [b1]
      · by_cases b2 : b = 116
        · simp [b2]
        · by_cases b3 : b = 110 <;> simp [eqn, b1, b2, b3]
    | b :: c :: a =>
      obtain ⟨g1, g2, g3, _⟩ := z3.cons
      have hc : c ≠ 0 := by simp at z2; exact Ne.symm z2.2.1
      rw [if_pos (by rw [g3.cons.2.1]; simp [zero8, hc])]; rfl
theorem nl_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0) (w := 0x6976737762) (F := []) (W := [98, 119, 115, 118, 105]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := (op 115).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 115 = 115 from rfl] at h1
  match ho : options [] [98, 119, 115, 118, 105] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6976737762 115).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0 0x6976737762 115).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have hw : (value x 119 6).toNat = _ := value_eq 119 6 (by decide) (op 119)
    have hv : (value x 118 1).toNat = _ := value_eq 118 1 (by decide) (op 118)
    have hd : (value x 105 1).toNat = _ := value_eq 105 1 (by decide) (op 105)
    have hs := style_eq (op 98)
    simp only [h1, hs]
    generalize value x 119 6 = w at *; generalize value x 118 1 = k at *; generalize value x 105 1 = d at *
    simp only [show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 1 = 1 from rfl] at hw hv hd
    have hw0 : (w = 0) ↔ w.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    have bad : ∀ (c : UInt64), c = 3 ∨ w.toNat = 0 ∨ 4096 < w.toNat ∨ 1099511627776 < k.toNat ∨ 2 ^ 30 < d.toNat → (argsEnd x != argsEnd x || c == 3 || w == 0 || decide (4096 < w) || decide (1099511627776 < k) || decide (1073741824 < d)) = true := by
      intro c hc; simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, lt64, hw0, UInt64.reduceToNat, or_assoc]
      rcases hc with hc | hc
      · exact .inl hc
      · exact .inr (by omega)
    cases n1 : numberOr 6 (valueOf 119 l) with
    | none => rw [n1] at hw; simp at hw; rw [if_pos (bad _ (by omega))]; rfl
    | some w' => cases n2 : numberOr 1 (valueOf 118 l) with
      | none => rw [n2] at hv; simp at hv; rw [if_pos (bad _ (by omega))]; rfl
      | some k' => cases n3 : numberOr 1 (valueOf 105 l) with
        | none => rw [n3] at hd; simp at hd; rw [if_pos (bad _ (by omega))]; rfl
        | some d' =>
          rw [n1] at hw; rw [n2] at hv; rw [n3] at hd; simp only [Option.getD_some] at hw hv hd; subst hw; subst hv; subst hd
          match n4 : (valueOf 98 l).getD [116] with
          | [] => rw [if_pos (bad _ (.inl rfl))]; rfl
          | _ :: _ :: _ => rw [if_pos (bad _ (.inl rfl))]; rfl
          | [b] =>
            simp only []
            by_cases hc : b ∈ [97, 116, 110] ∧ 0 < w.toNat ∧ w.toNat ≤ 4096 ∧ d.toNat ≤ 2 ^ 30
            · obtain ⟨c1, c2, c3, c4⟩ := hc
              have hk : k.toNat ≤ 1099511627776 := by
                cases q : valueOf 118 l with
                | none => rw [q] at n2; simp [numberOr] at n2; omega
                | some a => rw [q] at n2; exact number_le n2
              have c5 : ¬ code b = 3 := by unfold code; split <;> (try split) <;> decide
              rw [if_pos c1, if_neg (by simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, lt64, hw0, UInt64.reduceToNat, c5, false_or]; omega), if_pos ⟨c1, c2, c3, c4⟩]
              refine go_eq b w _ _ d x ((valueOf 115 l).getD [9]) c3 c4 ?_ inp _ _ _ k _ hi hi.fuel (by have := hi.le; omega)
              cases hs : valueOf 115 l with
              | none => exact .inl ⟨(op 115).given.2 hs, rfl⟩
              | some a =>
                obtain ⟨z1, z2, j, z3, z4⟩ := (op 115).value hs (by simp)
                have := argEnd_eq a z2 (len' x) x _ j z3 z4 z3.fuel
                exact .inr ⟨z1, by rw [show UInt8.toUInt64 115 = 115 from rfl] at this z3; rw [this]; exact z3⟩
            · rw [if_neg hc]
              by_cases c1 : b ∈ [97, 116, 110]
              · have hc : ¬ (0 < w.toNat ∧ w.toNat ≤ 4096 ∧ d.toNat ≤ 2 ^ 30) := fun q => hc ⟨c1, q⟩
                rw [if_pos (bad _ (.inr (by omega)))]; rfl
              · rw [if_neg c1, if_pos (bad _ (.inl rfl))]; rfl
