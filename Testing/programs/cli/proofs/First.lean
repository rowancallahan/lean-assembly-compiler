-- uses: Longest Pat
/-! The proof of lib/First.lean. The text stands in a buffer, one byte in each number. -/
/-- the numbers i .. e - 1 of `s` are the bytes `l` -/
def Text (s : Buf) (i e : UInt64) (l : List UInt8) : Prop := s.length < 2 ^ 59 ∧ ∃ u r, s = u ++ (l.map UInt8.toUInt64 ++ r) ∧ i.toNat = u.length ∧ e.toNat = u.length + l.length
theorem Text.le {s i e l} (h : Text s i e l) : i.toNat + l.length = e.toNat ∧ e.toNat ≤ s.length ∧ s.length < 2 ^ 59 := by
  obtain ⟨h0, u, r, h1, h2, h3⟩ := h; have := congrArg List.length h1; simp at this; omega
/-- the byte at place k of the text -/
theorem Text.get {s i e l} (h : Text s i e l) (j : UInt64) (k : Nat) (hj : j.toNat = i.toNat + k) (hk : k < l.length) : bget s j = l[k].toUInt64 := by
  obtain ⟨h0, u, r, h1, h2, h3⟩ := h
  refine bget_at (u ++ (l.take k).map UInt8.toUInt64) _ ((l.drop (k + 1)).map UInt8.toUInt64 ++ r) ?_ (by simp; omega)
  have e : l = l.take k ++ l[k] :: l.drop (k + 1) := by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have := congrArg (List.map UInt8.toUInt64) e
  rw [h1, this]; simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
theorem hereIn_eq {s i e l} (h : Text s i e l) (j : UInt64) (k : Nat) (hj : j.toNat = i.toNat + k) (hk : k ≤ l.length) : hereIn s i j e = bits (before l k) l[k]? := by
  have w : ∀ c : UInt8, wordByte c.toUInt64 = if wordy (some c) then 1 else 0 := allBytes (by decide)
  have hle := h.le
  have hp : (if i < j then wordByte (bget s (j - 1)) else 0) = if wordy (before l k) then 1 else 0 := by
    cases k with
    | zero => rw [if_neg (by rw [lt64]; omega)]; rfl
    | succ k =>
      have hk' : k < l.length := by omega
      rw [if_pos (by rw [lt64]; omega), h.get (j - 1) k (by rw [sub_nat _ _ (by simp; omega)]; simp; omega) hk', w, before, show (l.take (k + 1)).getLast? = some l[k] by rw [List.take_add_one, List.getElem?_eq_getElem hk']; generalize l[k] = c; simp]
  have hq : (if j < e then wordByte (bget s j) else 0) = if wordy l[k]? then 1 else 0 := by
    by_cases q : k < l.length
    · rw [if_pos (by rw [lt64]; omega), h.get j k hj q, w, List.getElem?_eq_getElem q]
    · rw [if_neg (by rw [lt64]; omega), List.getElem?_eq_none (by omega)]; rfl
  have h1 : (i == j) = (before l k).isNone := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, before]; simp only [Option.isNone_iff_eq_none, List.getLast?_eq_none_iff, List.take_eq_nil_iff]
    exact ⟨fun q => .inl (by omega), fun q => by rcases q with q | q; omega; subst q; simp at hk; omega⟩
  have h2 : (j == e) = l[k]?.isNone := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]; simp only [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]; omega
  simp only [hereIn, hp, hq, h1, h2, bits]
  cases wordy (before l k) <;> cases wordy l[k]? <;> rfl
theorem far_eq {s i e w pre post z} (h : Text s i e w) (l : List UInt8) : ∀ (n : Nat) (j : UInt64) (jn : Nat) (r : Res) (k t : UInt64) (b : Buf), w.drop jn = l → jn ≤ w.length → j.toNat = i.toNat + jn → l.length < n → Held r.t pre post z b →
    Held (St.far w.length l jn r k (t.toNat - i.toNat)).1 pre post z (far n s z i j e (if r.u then 1 else 0) r.f r.live k t b).b ∧ (far n s z i j e (if r.u then 1 else 0) r.f r.live k t b).k = (St.far w.length l jn r k (t.toNat - i.toNat)).2.1 ∧
      ((k ≠ 0 → i.toNat ≤ t.toNat) → (far n s z i j e (if r.u then 1 else 0) r.f r.live k t b).k ≠ 0 → i.toNat ≤ (far n s z i j e (if r.u then 1 else 0) r.f r.live k t b).t.toNat) ∧ (far n s z i j e (if r.u then 1 else 0) r.f r.live k t b).t.toNat - i.toNat = (St.far w.length l jn r k (t.toNat - i.toNat)).2.2 := by
  have hle := h.le
  induction l with
  | nil =>
    intro n j jn r k t b hd hj hji hn hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    have hjn : jn = w.length := by have := congrArg List.length hd; simp at this; omega
    have hc : e + 1 - j = mark w.length jn := by
      apply UInt64.toNat_inj.1
      rw [mark_nat (by omega), sub_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega)]; simp; omega
    simp only [far, hc, bit, St.far]
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, lt64]; omega)]
    generalize larger r.f (if r.u = true then mark w.length jn else 0) = g
    cases q : (g != 0 && decide (k ≤ g))
    · simp only [Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]; exact ⟨hb, trivial, fun h h' => h h', trivial⟩
    · simp only [if_true, show ((1 : UInt64) == 1) = true from rfl]; exact ⟨hb, trivial, fun _ _ => by omega, by omega⟩
  | cons c l ih =>
    intro n j jn r k t b hd hj hji hn hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    have hlt : jn < w.length := by have := congrArg List.length hd; simp at this; omega
    have hcg : w[jn]? = some c := by have := congrArg List.head? hd; rwa [List.head?_drop] at this
    have hd' : w.drop (jn + 1) = l := by rw [← List.drop_drop, hd]; rfl
    have hbf : before w (jn + 1) = some c := by rw [before, List.take_add_one, hcg]; simp
    have hnx : w[jn + 1]? = l.head? := by rw [← hd', List.head?_drop]
    have hge : bget s j = c.toUInt64 := by rw [h.get j jn hji hlt]; rw [List.getElem?_eq_getElem hlt] at hcg; cases hcg; rfl
    have hj1 : (j + 1).toNat = i.toNat + (jn + 1) := by rw [add_nat _ _ (by simp; omega), hji]; simp; omega
    have hc : e + 1 - j = mark w.length jn := by
      apply UInt64.toNat_inj.1
      rw [mark_nat (by omega), sub_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega)]; simp; omega
    simp only [far, hc, bit, hge, hereIn_eq h (j + 1) (jn + 1) hj1 (by omega), hbf, hnx]
    rw [St.far]
    have hjt : j.toNat - i.toNat = jn := by omega
    generalize larger r.f (if r.u = true then mark w.length jn else 0) = g
    have e1 : ((if (g != 0 && decide (k ≤ g)) = true then (1 : UInt64) else 0) == 1) = (g != 0 && decide (k ≤ g)) := bit _
    have e2 : (if (g != 0 && decide (k ≤ g)) = true then j else t).toNat - i.toNat = if (g != 0 && decide (k ≤ g)) = true then jn else t.toNat - i.toNat := by split <;> simp [hjt]
    have e3 : (k ≠ 0 → i.toNat ≤ t.toNat) → (if (g != 0 && decide (k ≤ g)) = true then g else k) ≠ 0 → i.toNat ≤ (if (g != 0 && decide (k ≤ g)) = true then j else t).toNat := by
      intro h; split; intro _; omega; exact h
    rw [← e2]
    generalize (if (g != 0 && decide (k ≤ g)) = true then j else t) = t1 at e3 ⊢
    generalize (if (g != 0 && decide (k ≤ g)) = true then g else k) = k1 at e3 ⊢
    by_cases q : r.live < k1 ∧ mark w.length jn < k1
    · rw [if_pos q, if_neg (by simp [q.1, q.2])]; exact ⟨hb, rfl, e3, rfl⟩
    · have q' : (decide (j < e) && !(decide (r.live < k1) && decide (mark w.length jn < k1))) = true := by
        have : j < e := by rw [lt64]; omega
        simp only [this, decide_true, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq]; exact q
      rw [if_neg q, if_pos q']
      obtain ⟨a1, a2, a3, a4⟩ := hb.pass (some c) (some c) l.head? (mark w.length jn)
      simp only [show c.toUInt64 = codeOf (some c) from rfl, a2, a3, a4]
      obtain ⟨b1, b2, b3, b4⟩ := ih n (j + 1) (jn + 1) _ k1 t1 _ hd' (by omega) hj1 (by simpa using hn) a1
      exact ⟨b1, b2, fun h => b3 (e3 h), b4⟩
/-- **`first` in the text `w` at i .. e - 1, from place j on**: what `firstMatch` says; the pattern stays in the buffer -/
theorem first_eq {P : Pat} {T : St} {s i j e w pre post z b} (hC : T.clean = P.build.clean) (hb : Held T pre post z b) (h : Text s i e w) (a : Nat) (hj : j.toNat = i.toNat + a) (ha : a ≤ w.length) (hl : w.length < 2 ^ 39) :
    (∃ T', Held T' pre post z (first s z i j e b).b ∧ T'.clean = P.build.clean) ∧
      match firstMatch P w a with
      | none => (first s z i j e b).k = 0
      | some (x, y) => (first s z i j e b).k ≠ 0 ∧ (e + 1 - (first s z i j e b).k).toNat = i.toNat + x ∧ (first s z i j e b).t.toNat = i.toNat + y ∧ a ≤ x ∧ x ≤ y ∧ y ≤ w.length := by
  have hle := h.le
  have hT : ∀ w, T.on w = P.build.on w := fun w => by rw [← clean_on, hC, clean_on]
  have up := St.upto w T
  obtain ⟨a1, a2, _, _⟩ := hb.pass none (before w a) w[a]? 0
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  have hl' : (w.drop a).length < N := by rw [hN, List.length_drop]; omega
  obtain ⟨b1, b2, b3, b4⟩ := far_eq h (w.drop a) N j a ⟨_, (T.pass none (before w a) w[a]? 0).u, 0, 0⟩ 0 0 _ rfl ha hj hl' a1
  rw [UInt64.toNat_zero, Nat.zero_sub] at b1 b2 b4
  have e0 : first s z i j e b = far N s z i j e (if (T.pass none (before w a) w[a]? 0).u then 1 else 0) 0 0 0 0 (pass 65536 z 0 (codeOf none) (bits (before w a) w[a]?) b).b := by
    simp only [first, ← hN, hereIn_eq h j a hj ha, show (256 : UInt64) = codeOf none from rfl, a2]
  simp only at b1 b2 b3 b4
  rw [← e0] at b1 b2 b3 b4
  have f1 := firstMatch_none P w a (by omega) ha
  obtain ⟨g1, g2⟩ := first_right w T a (by omega) ha
  have b2 : (first s z i j e b).k = (T.first w a).2.1 := b2
  have b4 : (first s z i j e b).t.toNat - i.toNat = (T.first w a).2.2 := b4
  refine ⟨⟨_, b1, (first_clean w T a).trans hC⟩, ?_⟩
  cases q : firstMatch P w a with
  | none =>
    simp only
    rw [b2]; refine Classical.byContradiction fun r => ?_
    obtain ⟨s', c1, c2, c3⟩ := g2 r
    exact f1.1 q s' _ c3.1 ((build_on w P _ _).2 ⟨c3.2.1, by rw [← hT]; exact c3.2.2.1⟩)
  | some xy =>
    obtain ⟨x, y⟩ := xy
    simp only
    have hbest := (firstMatch_some P w a x y (by omega) ha).1 q
    have hT' : T.on w = P.build.on w := hT w
    rw [← best_build P w _ a x y rfl, ← hT'] at hbest
    have k0 : (T.first w a).2.1 ≠ 0 := fun r => g1 r x y hbest.1 hbest.2.1 hbest.2.2.1
    obtain ⟨s', c1, c2, c3⟩ := g2 k0
    obtain ⟨rfl, e2⟩ := hbest.unique c3
    have := up _ _ hbest.2.2.1; have := hbest.1; have := hbest.2.1
    have t1 := b3 (fun r => absurd rfl r) (by rw [b2]; exact k0)
    refine ⟨by rw [b2]; exact k0, ?_, by omega, by omega, by omega, by omega⟩
    rw [b2, sub_nat _ _ (by rw [add_nat _ _ (by simp; omega), c1]; simp; omega), add_nat _ _ (by simp; omega), c1]; simp; omega
