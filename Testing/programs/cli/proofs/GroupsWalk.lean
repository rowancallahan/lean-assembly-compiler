-- uses: GroupsCut
/-! ## lib/Groups: `walk` finds what the specification says -/
theorem Star.first {R : Rel} (h : Upto R) {i j} (q : Star R i j) : i = j ∨ ∃ k, i < k ∧ R i k ∧ Star R k j := by
  induction q with
  | refl => exact .inl rfl
  | step h1 h2 ih =>
    rename_i i t j
    have u1 := h _ _ h2
    rcases ih with e | ⟨k, k1, k2, k3⟩
    · rw [← e] at h2 u1
      by_cases e : i = j
      · exact .inl e
      · exact .inr ⟨j, by omega, h2, .refl _⟩
    · exact .inr ⟨k, k1, k2, .step k3 h2⟩
theorem star_split {w f p i j} (h : (St.star f p).on w i j) (hij : i < j) : ∃ k, Split w true (p.on w) ((St.star f p).on w) i j k := by
  rcases Star.first (St.upto w p) h with e | ⟨k, h1, h2, h3⟩
  · omega
  · exact ⟨k, by omega, Star.upto (St.upto w p) _ _ h3, fun _ => h1, h2, h3⟩
/-- more rounds than bytes change nothing -/
theorem rounds_enough {w : List UInt8} (hw : w.length < 2 ^ 59) (f p F) (n : Nat) : ∀ (m i j : Nat) (s : Where), j - i ≤ n → j - i ≤ m → j ≤ w.length → (St.star f p).on w i j →
    roundsIn w p (.star f p) F n i j s = roundsIn w p (.star f p) F m i j s := by
  induction n with
  | zero => intro m i j s h _ _ _; cases m with
    | zero => rfl
    | succ m => rw [roundsIn, roundsIn, if_neg (by omega)]
  | succ n ih =>
    intro m i j s h h' hj hon
    cases m with
    | zero => rw [roundsIn, roundsIn, if_neg (by omega)]
    | succ m =>
      rw [roundsIn, roundsIn]
      by_cases q : i < j
      · rw [if_pos q, if_pos q]; simp only
        obtain ⟨⟨a1, a2, a3, a4, a5⟩, _⟩ := longest_right w hw true p (.star f p) i j (by omega) hj (star_split hon q)
        have := a3 rfl
        exact ih m _ j _ (by omega) (by omega) hj a5
      · rw [if_neg q, if_neg q]
theorem count_lt {S : St} (h : S.linked = true) : S.count + 4 ≤ S.len := by
  obtain ⟨u, f, p, q, rfl⟩ := linked_seq S h
  rw [(parts_linked [] 0 u f p q h).2, St.len]
  have := count_len p; have := len_pos q; omega
theorem part_len (m : Nat) : ∀ {S : St}, S.linked = true → m < S.count → (S.lefts m).lastPart.len + S.count + 2 ≤ S.len := by
  induction m with
  | zero =>
    intro S h _
    obtain ⟨u, f, p, q, rfl⟩ := linked_seq S h
    rw [show (St.seq u f p q).lefts 0 = .seq u f p q from rfl, lastPart_row u f p q h, (parts_linked [] 0 u f p q h).2, St.len]
    have := count_len p; omega
  | succ m ih =>
    intro S h hm
    obtain ⟨u, f, p, q, rfl⟩ := linked_seq S h
    rw [(parts_linked [] 0 u f p q h).2] at hm
    show (p.lefts m).lastPart.len + _ + 2 ≤ _
    rw [(parts_linked [] 0 u f p q h).2, St.len]
    have := len_pos q
    cases k : p.linked
    · have c := (parts_single [] 0 p k).2
      have : m = 0 := by omega
      subst this
      rw [show p.lefts 0 = p by cases p <;> rfl, lastPart_one p k]; omega
    · have := ih k (by omega); omega
/-- what `walk` with m > 0 looks at: the last m parts -/
def LastOn (w : List UInt8) (S : St) : Nat → Rel
  | 0 => S.on w
  | m + 1 => Then ((S.lefts m).lastPart.on w) (S.tailOn w m)
def lastInto (w : List UInt8) (v : Nat) (S : St) : Nat → Nat → Nat → Where → Where
  | 0 => S.into w v
  | m + 1 => inRow w (lastOf (m + 1) (S.parts w v))
theorem place_mark {G i b} {z : UInt64} (h : Stands G (.mark i) z.toNat) (hb : G b) : bget b (z - 2) / 256 = UInt64.ofNat i ∧ i < 2 ^ 32 := by
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, _⟩ := h.opens b hb
  cases t <;> simp only [St.clean, reduceCtorEq, St.mark.injEq] at h3
  subst h3
  have k := h.kind hb
  obtain ⟨h5, _⟩ := h2
  exact ⟨(k.2 k.1).1, h5.2⟩
/-- the quick cases of `cutPart` say the same -/
theorem cutPart_at {G s e w A R b} {h q z m : UInt64} (ht : Text s 0 e w) (hA0 : Stands G A q.toNat) (hA : Stands G A (q + h).toNat) (hR : Stands G R z.toNat) (far : z.toNat + A.len ≤ (q + h).toNat) (hb : G b) (hm : m.toNat ≤ R.depth) (i j : UInt64) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ w.length) (hw : w.length < 2 ^ 39)
    (ex : ∃ k, Split w false (A.on w) (R.tailOn w m.toNat) i.toNat j.toNat k) :
    G (cutPart s e h q z m i j b).b ∧ ∃ k, (cutPart s e h q z m i j b).k.toNat = k + 1 ∧ Largest (Split w false (A.on w) (R.tailOn w m.toNat) i.toNat j.toNat) k := by
  have ki := (hA0.kind hb).1
  have full : G (cut s e (q + h) z 0 m i j b).b ∧ ∃ k, (cut s e (q + h) z 0 m i j b).k.toNat = k + 1 ∧ Largest (Split w false (A.on w) (R.tailOn w m.toNat) i.toNat j.toNat) k := by
    obtain ⟨g1, g2⟩ := cut_at ht hA hR far hb false (B := R.tailOn w m.toNat) ⟨hm, rfl⟩ i j hij hj hw
    rcases g2 with ⟨_, g3⟩ | g3
    · obtain ⟨k, hk⟩ := ex; exact absurd hk (g3 k)
    · exact ⟨g1, g3⟩
  obtain ⟨k0, hk0⟩ := ex
  have one : ∀ (d : UInt64) (n : Nat), d.toNat = n + 1 → n ≤ 1 → (∀ k, A.on w i.toNat k → k = i.toNat + n) → (i + d).toNat = (i.toNat + n) + 1 ∧ Largest (Split w false (A.on w) (R.tailOn w m.toNat) i.toNat j.toNat) (i.toNat + n) := by
    intro d n hd hn hu
    refine ⟨by rw [add_nat _ _ (by omega), hd]; omega, ?_, fun l hl => Nat.le_of_eq (hu l hl.2.2.2.1)⟩
    rw [← hu k0 hk0.2.2.2.1]; exact hk0
  rw [cutPart]
  cases A with
  | set c =>
    have ki : bget b (q - 1) < 2 := ki
    rw [if_pos ki]; exact ⟨hb, _, one 2 1 rfl (Nat.le_refl _) fun k h => h.1⟩
  | seq u f p r => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_neg (by decide)]; exact full
  | alt p r => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_neg (by decide)]; exact full
  | star f p => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_neg (by decide)]; exact full
  | nothing => exact hk0.2.2.2.1.elim
  | place H => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_pos (by decide)]; exact ⟨hb, _, one 1 0 rfl (by omega) fun k h => h.1.symm⟩
  | mark n => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_pos (by decide)]; exact ⟨hb, _, one 1 0 rfl (by omega) fun k h => Eq.symm h⟩
  | empty => have ki : _ = _ := ki; rw [ki, if_neg (by decide), if_pos (by decide)]; exact ⟨hb, _, one 1 0 rfl (by omega) fun k h => Eq.symm h⟩
theorem inRow_two (w a f x L i j s) : inRow w ((a, f) :: x :: L) i j s = inRow w (x :: L) (longest w false a (rowOf ((x :: L).map (·.1))) i j) j (f i (longest w false a (rowOf ((x :: L).map (·.1))) i j) s) := rfl
theorem longest_same {w ne a} {b : St} {B : Rel} {i j k} (hw : w.length < 2 ^ 59) (hij : i ≤ j) (hj : j ≤ w.length) (hB : ∀ i j, b.on w i j ↔ B i j) (h : Largest (Split w ne (a.on w) B i j) k) : longest w ne a b i j = k := by
  have e : Split w ne (a.on w) (b.on w) i j = Split w ne (a.on w) B i j := by funext l; simp only [Split, hB]
  have := longest_right w hw ne a b i j hij hj (by rw [e]; exact ⟨k, h.1⟩)
  rw [e] at this; exact this.unique h
/-! ### A pattern without the group -/
def Idle (F : Nat → Nat → Where → Where) : Prop := ∀ i j s, F i j s = s
theorem inRow_idle (w) (L : List (St × (Nat → Nat → Where → Where))) (h : ∀ x ∈ L, Idle x.2) : Idle (inRow w L) := by
  induction L with
  | nil => intro i j s; rfl
  | cons a L ih =>
    obtain ⟨a, f⟩ := a
    intro i j s
    cases L with
    | nil => exact h _ (List.mem_cons_self ..) i j s
    | cons x L => rw [inRow_two, show ∀ i j s, f i j s = s from h _ (List.mem_cons_self ..)]; exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ _ _
theorem rounds_idle (w p t F) (h : Idle F) (n : Nat) : ∀ i j s, roundsIn w p t F n i j s = s := by
  induction n with
  | zero => intro i j s; rfl
  | succ n ih => intro i j s; rw [roundsIn]; split; simp only; rw [h, ih]; rfl
theorem parts_idle (w v) (t : St) (h : t.has v = false) : ∀ x ∈ t.parts w v, Idle x.2 := by
  induction t with
  | seq u f p q hp hq =>
    simp only [St.has, Bool.or_eq_false_iff] at h
    have h2 := inRow_idle w _ (hq h.2)
    cases k : (St.seq u f p q).linked
    · cases p <;> simp only [St.linked, reduceCtorEq] at k
      rename_i n
      have hn : ¬ n = v := by simpa [St.has] using h.1
      intro x hx i j s
      rw [St.parts, List.mem_singleton] at hx; subst hx
      show inRow w _ i j (if n = v then _ else _) = s
      rw [if_neg hn, if_neg (by rw [h.2]; decide)]; exact h2 i j s
    · intro x hx
      rw [(parts_linked w v u f p q k).1, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp h.1 x hx
      · exact h2
  | alt p q hp hq =>
    simp only [St.has, Bool.or_eq_false_iff] at h
    intro x hx i j s
    rw [St.parts, List.mem_singleton] at hx; subst hx
    simp only; split
    · rfl
    split
    · exact inRow_idle w _ (hp h.1) i j s
    · exact inRow_idle w _ (hq h.2) i j s
  | star f p hp =>
    intro x hx i j s
    rw [St.parts, List.mem_singleton] at hx; subst hx
    exact rounds_idle w p _ _ (inRow_idle w _ (hp h)) _ i j s
  | _ => intro x hx i j s; rw [show x = _ from List.mem_singleton.1 hx]
theorem last_idle (w v S m) (h : S.has v = false) : Idle (lastInto w v S m) := by
  cases m with
  | zero => exact inRow_idle w _ (parts_idle w v S h)
  | succ m => exact inRow_idle w _ fun x hx => parts_idle w v S h x (List.mem_of_mem_drop hx)
theorem holds_bit {b : Buf} {v : UInt64} (n : Nat) : ∀ z, holds n b z v = 0 ∨ holds n b z v = 1 := by
  induction n with
  | zero => intro z; exact .inr rfl
  | succ n ih => intro z; rw [holds]; repeat' split
                 all_goals first | exact .inr rfl | exact .inl rfl | exact ih _
theorem holds_eq {G b} (hb : G b) (v : UInt64) (S : St) : ∀ (n : Nat) (z : UInt64), Stands G S z.toNat → holds n b z v = 0 → S.has v.toNat = false := by
  induction S with
  | seq u f p q hp hq =>
    intro n z h h0
    have ki : bget b (z - 1) = 2 := (h.kind hb).1
    cases n with
    | zero => cases h0
    | succ n =>
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    rw [holds] at h0; simp only [ki] at h0; rw [if_pos (by decide)] at h0
    by_cases c : (holds n b (leftEnd b z) v == 1) = true
    · rw [if_pos c] at h0; cases h0
    · rw [if_neg c] at h0
      have l0 : holds n b (leftEnd b z) v = 0 := (holds_bit n _).resolve_right (by simpa using c)
      simp only [St.has, hp n _ (by rw [h.leftEnd hb]; exact h.seq.2) l0, hq n _ (by rw [z4]; exact h.seq.1) h0]; rfl
  | alt p q hp hq =>
    intro n z h h0
    have ki : bget b (z - 1) = 3 := (h.kind hb).1
    cases n with
    | zero => cases h0
    | succ n =>
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    rw [holds] at h0; simp only [ki] at h0; rw [if_pos (by decide)] at h0
    by_cases c : (holds n b (leftEnd b z) v == 1) = true
    · rw [if_pos c] at h0; cases h0
    · rw [if_neg c] at h0
      have l0 : holds n b (leftEnd b z) v = 0 := (holds_bit n _).resolve_right (by simpa using c)
      simp only [St.has, hp n _ (by rw [h.leftEnd' hb]; exact h.alt.2) l0, hq n _ (by rw [z4]; exact h.alt.1) h0]; rfl
  | star f p hp =>
    intro n z h h0
    have ki : bget b (z - 1) = 4 := (h.kind hb).1
    cases n with
    | zero => cases h0
    | succ n =>
    have z3 : (z - 3).toNat = z.toNat - 3 := h.minus hb 3 (by simp only [St.len]; show 3 ≤ _; omega)
    rw [holds] at h0; simp only [ki] at h0; rw [if_neg (by decide), if_pos (by decide)] at h0
    exact hp n _ (by rw [z3]; exact h.star) h0
  | mark i =>
    intro n z h h0
    have ki : bget b (z - 1) = 5 := (h.kind hb).1
    obtain ⟨p1, p2⟩ := place_mark h hb
    cases n with
    | zero => cases h0
    | succ n =>
    rw [holds] at h0; simp only [ki, p1] at h0; rw [if_neg (by decide), if_neg (by decide)] at h0
    by_cases c : UInt64.ofNat i = v
    · rw [if_pos (by rw [c]; simp)] at h0; cases h0
    · show (i == v.toNat) = false
      rw [beq_eq_false_iff_ne]; intro e; apply c; rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact e
  | _ => intro n z _ _; rfl
/-- `holds` has enough fuel for every pattern that stands in the buffer -/
theorem holds_has {G b} (hb : G b) (v : UInt64) (S : St) : ∀ (n : Nat) (z : UInt64), Stands G S z.toNat → S.len ≤ n → v ≠ 0 → holds n b z v ≠ 0 → S.has v.toNat = true := by
  induction S with
  | seq u f p q hp hq =>
    intro n z h hn hv h0
    have ki : bget b (z - 1) = 2 := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    simp only [St.len] at hn
    rw [holds] at h0; simp only [ki] at h0; rw [if_pos (by decide)] at h0
    simp only [St.has, Bool.or_eq_true]
    by_cases c : (holds n b (leftEnd b z) v == 1) = true
    · exact .inl (hp n _ (by rw [h.leftEnd hb]; exact h.seq.2) (by omega) hv (by rw [beq_iff_eq] at c; rw [c]; decide))
    · rw [if_neg c] at h0; exact .inr (hq n _ (by rw [z4]; exact h.seq.1) (by omega) hv h0)
  | alt p q hp hq =>
    intro n z h hn hv h0
    have ki : bget b (z - 1) = 3 := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    simp only [St.len] at hn
    rw [holds] at h0; simp only [ki] at h0; rw [if_pos (by decide)] at h0
    simp only [St.has, Bool.or_eq_true]
    by_cases c : (holds n b (leftEnd b z) v == 1) = true
    · exact .inl (hp n _ (by rw [h.leftEnd' hb]; exact h.alt.2) (by omega) hv (by rw [beq_iff_eq] at c; rw [c]; decide))
    · rw [if_neg c] at h0; exact .inr (hq n _ (by rw [z4]; exact h.alt.1) (by omega) hv h0)
  | star f p hp =>
    intro n z h hn hv h0
    have ki : bget b (z - 1) = 4 := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    have z3 : (z - 3).toNat = z.toNat - 3 := h.minus hb 3 (by simp only [St.len]; show 3 ≤ _; omega)
    simp only [St.len] at hn
    rw [holds] at h0; simp only [ki] at h0; rw [if_neg (by decide), if_pos (by decide)] at h0
    exact hp n _ (by rw [z3]; exact h.star) (by omega) hv h0
  | mark i =>
    intro n z h hn hv h0
    have ki : bget b (z - 1) = 5 := (h.kind hb).1
    obtain ⟨p1, p2⟩ := place_mark h hb
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    rw [holds] at h0; simp only [ki, p1] at h0; rw [if_neg (by decide), if_neg (by decide)] at h0
    by_cases c : UInt64.ofNat i = v
    · show (i == v.toNat) = true
      rw [beq_iff_eq, ← c, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · exact absurd (by rw [if_neg (by simpa using c)]) h0
  | nothing =>
    intro n z h hn hv h0
    have ki : _ = _ := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n => rw [holds] at h0; simp only [ki] at h0; exact absurd (by rw [if_neg (by decide), if_neg (by decide), if_neg (by rw [Bool.and_eq_true]; exact fun q => absurd q.1 (by decide))]) h0
  | empty =>
    intro n z h hn hv h0
    have ki : _ = _ := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n => rw [holds] at h0; simp only [ki] at h0; exact absurd (by rw [if_neg (by decide), if_neg (by decide), if_neg (by rw [Bool.and_eq_true]; exact fun q => absurd q.1 (by decide))]) h0
  | place H =>
    intro n z h hn hv h0
    have ki : bget b (z - 1) = 5 := (h.kind hb).1
    have p1 : bget b (z - 2) / 256 = 0 := ((h.kind hb).2 ki).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    rw [holds] at h0; simp only [ki, p1] at h0
    rw [if_neg (by decide), if_neg (by decide), if_neg (by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact fun q => hv q.2.symm)] at h0
    exact absurd rfl h0
  | set c =>
    intro n z h hn hv h0
    have k0 : bget b (z - 1) < 2 := (h.kind hb).1
    cases n with
    | zero => simp [St.len] at hn
    | succ n =>
    have ne : ∀ k : UInt64, 2 ≤ k.toNat → (bget b (z - 1) == k) = false := fun k hk => by rw [beq_eq_false_iff_ne]; intro q; rw [q, lt64] at k0; exact absurd k0 (by show ¬ k.toNat < 2; omega)
    rw [holds] at h0; simp only [ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), ne 5 (by decide), Bool.false_and] at h0; exact absurd rfl h0
def Found.place (f : Found) : Where := (f.p.toNat, f.q.toNat)
def Inside (w : List UInt8) (s : Where) : Prop := s.1 ≤ s.2 ∧ s.2 ≤ w.length
def need (S : St) (m : Nat) : Nat := if m = 0 then 2 * S.len else 2 * S.len - S.count + m - 1
theorem walk_eq {G s e w} (ht : Text s 0 e w) (hw : w.length < 2 ^ 39) (h v : UInt64) (hv : v ≠ 0) (n : Nat) : ∀ (S : St) (z m i j p q : UInt64) (b : Buf), G b → Stands G S z.toNat → Stands G S (z.toNat + h.toNat) → z.toNat ≤ h.toNat → (m.toNat = 0 ∨ S.linked = true ∧ m.toNat ≤ S.count) →
    i.toNat ≤ j.toNat → j.toNat ≤ w.length → LastOn w S m.toNat i.toNat j.toNat → j.toNat - i.toNat + need S m.toNat < n → Inside w (p.toNat, q.toNat) →
    G (walk n s e h v z m i j p q b).b ∧ (walk n s e h v z m i j p q b).place = lastInto w v.toNat S m.toNat i.toNat j.toNat (p.toNat, q.toNat) ∧ Inside w (walk n s e h v z m i j p q b).place := by
  induction n with
  | zero => intro S z m i j p q b _ _ _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro S z m i j p q b hb h1 h2 hz hm hij hj hon hn hin
    by_cases none : holds 65536 b z v = 0
    · rw [walk, if_pos (by rw [none]; rfl)]
      exact ⟨hb, (last_idle w v.toNat S m.toNat (holds_eq hb v S _ z h1 none) _ _ _).symm, hin⟩
    have some : ¬ (holds 65536 b z v == 0) = true := by simpa using none
    have zn := h1.nat hb
    have zh := h2.nat hb
    have shift' : ∀ y : UInt64, y.toNat ≤ z.toNat → (y + h).toNat = y.toNat + h.toNat := fun y hy => add_nat _ _ (by omega)
    have ki := (h1.kind hb).1
    by_cases hS : S.linked = true
    · -- a row
      have k2 : bget b (z - 1) = 2 := by obtain ⟨u, f, a, c, e⟩ := linked_seq S hS; rw [e] at ki; exact ki
      have lk := linked_eq h1 hb; rw [hS] at lk
      have cl := count_lt hS
      have cd := count_depth S
      rw [walk, if_neg some]; simp only [k2, lk]
      rw [if_pos (by decide), if_neg (by decide)]
      by_cases m0 : m.toNat = 0
      · have m0' : m = 0 := UInt64.toNat_inj.1 m0
        rw [if_pos (by rw [m0']; decide)]
        obtain ⟨N, hN⟩ : ∃ N, N = 65536 := ⟨_, rfl⟩
        have hl : (links 65536 b z 0 + 1).toNat = S.count := by
          have := links_eq hb S N z 0 h1 (by have := h1.small; omega) (by have := h1.small; simp; omega)
          rw [← hN, add_nat _ _ (by rw [this]; have := h1.small; simp; omega), this]; have := count_pos S; simp; omega
        obtain ⟨c', hc⟩ := Nat.exists_eq_succ_of_ne_zero (show S.count ≠ 0 by have := count_pos S; omega)
        rw [m0] at hon hn
        have := ih S z (links 65536 b z 0 + 1) i j p q b hb h1 h2 hz (.inr ⟨hS, by rw [hl]; exact Nat.le_refl _⟩) hij hj (by
          rw [hl, hc]; have := (tail_all w S _ _).1 hon; rw [hc] at this; exact this) (by
          rw [hl, need, if_neg (by omega)]; rw [need, if_pos rfl] at hn; omega) hin
        rw [hl, m0] at *
        have e1 : lastInto w v.toNat S S.count = lastInto w v.toNat S 0 := by
          have : lastInto w v.toNat S S.count = inRow w (lastOf S.count (S.parts w v.toNat)) := by rw [hc]; rfl
          rw [this, ← count_eq w v.toNat S, lastOf_all]; rfl
        rw [e1] at this; exact this
      · rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj]; exact m0)]
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero m0
        have mc : m.toNat ≤ S.count := by rcases hm with h | h; omega; exact h.2
        have m1 : (m - 1).toNat = m' := by rw [sub_nat _ _ (by simp; omega), hm']; rfl
        have pe := part_eq h1 hb m' (by omega) m1
        have pl := part_len m' hS (by omega)
        have a1 := Stands.part m' S _ h1; rw [← pe] at a1
        have a1n := a1.nat hb
        have a1p := len_pos (S.lefts m').lastPart
        have a2 := Stands.part m' S _ h2
        rw [show z.toNat + h.toNat - S.partOff m' = (part b z (m - 1)).toNat + h.toNat by omega] at a2
        have pz : (part b z (m - 1)).toNat ≤ h.toNat := by omega
        have li := lastOf_parts w v.toNat m' S (by omega)
        rw [hm'] at hon hn ⊢
        rw [need, if_neg (by omega)] at hn
        have hon : Then ((S.lefts m').lastPart.on w) (S.tailOn w m') i.toNat j.toNat := hon
        generalize part b z (m - 1) = y at *
        generalize (S.lefts m').lastPart = A at *
        by_cases m2 : m' = 0
        · subst m2
          rw [if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, hm']; rfl)]
          obtain ⟨l, o1, o2⟩ := hon
          have o2 : l = j.toNat := by cases S <;> exact o2
          have := ih A y 0 i j p q b hb a1 a2 pz (.inl rfl) hij hj (by rw [← o2]; exact o1) (by rw [need, if_pos (by rfl)]; omega) hin
          have e1 : lastInto w v.toNat S (0 + 1) = A.into w v.toNat := by show inRow w (lastOf _ _) = _; rw [li]; simp only [lastOf, Nat.sub_zero, List.drop_length]; rfl
          rw [e1]; exact this
        · rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hm']; show ¬ m' + 1 = 1; omega)]
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero m2
          obtain ⟨l, o1, o2⟩ := hon
          have yh := shift' y (by omega)
          obtain ⟨g1, k, g2, g3⟩ := cutPart_at (R := S) (q := y) (h := h) (z := z) (m := m - 1) ht a1 (by rw [yh]; exact a2) h1 (by rw [yh]; omega) hb (by omega) i j hij hj hw
            (by rw [m1]; exact ⟨l, St.upto w A _ _ o1, tailOn_upto w _ S _ _ o2, (fun h => by cases h), o1, o2⟩)
          rw [m1] at g3
          obtain ⟨g4, g5, _, g6, g7⟩ := g3.1
          generalize cutPart s e h y z (m - 1) i j b = r at *
          have rk : (r.k - 1).toNat = k := by rw [sub_nat _ _ (by simp; omega), g2]; rfl
          obtain ⟨w1, w2, w3⟩ := ih A y 0 i (r.k - 1) p q r.b g1 a1 a2 pz (.inl rfl) (by omega) (by omega) (by rw [rk]; exact g6) (by rw [need, if_pos (by rfl)]; omega) hin
          have w4 := ih S z (m - 1) (r.k - 1) j _ _ _ w1 h1 h2 hz (.inr ⟨hS, by omega⟩) (by omega) hj (by rw [rk, m1, hd]; rw [hd] at g7; exact (tail_step w d S (by omega) _ _).1 g7) (by rw [need, if_neg (by omega), m1]; omega) w3
          have li2 := lastOf_parts w v.toNat d S (by omega)
          have e1 : lastInto w v.toNat S (m' + 1) i.toNat j.toNat (p.toNat, q.toNat) = lastInto w v.toNat S m' k j.toNat (A.into w v.toNat i.toNat k (p.toNat, q.toNat)) := by
            show inRow w (lastOf _ _) _ _ _ = _
            have rt := row_tail w v.toNat m' S (by omega)
            rw [li, hd]; rw [hd] at rt
            show _ = inRow w (lastOf _ _) _ _ _
            rw [li2, inRow_two, ← li2, longest_same (by omega) hij hj rt (by rw [← hd]; exact g3)]
          rw [e1]
          have w2 : ((walk n s e h v y 0 i (r.k - 1) p q r.b).p.toNat, (walk n s e h v y 0 i (r.k - 1) p q r.b).q.toNat) = A.into w v.toNat i.toNat k (p.toNat, q.toNat) := by rw [← rk]; exact w2
          rw [w2, rk, m1] at w4; exact w4
    · -- one part
      replace hS : S.linked = false := by simpa using hS
      have m0 : m.toNat = 0 := by rcases hm with h | h; exact h; rw [hS] at h; cases h.1
      rw [m0] at hon hn ⊢
      rw [need, if_pos rfl] at hn
      have lk := linked_eq h1 hb; rw [hS] at lk
      cases S with
      | seq u f a c =>
        cases a <;> simp only [St.linked, reduceCtorEq] at hS
        rename_i i0
        have k2 : bget b (z - 1) = 2 := ki
        have z4 : (z - 4).toNat = z.toNat - 4 := h1.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
        have pm := h1.seq.2; rw [← h1.leftEnd hb] at pm
        obtain ⟨p1, p2⟩ := place_mark pm hb
        have c1 := h1.seq.1; rw [← z4] at c1
        have c2 := h2.seq.1; rw [show z.toNat + h.toNat - 4 = (z - 4).toNat + h.toNat by simp only [St.len] at zn; omega] at c2
        obtain ⟨l, o1, o2⟩ := hon
        have o1 : i.toNat = l := o1
        rw [← o1] at o2
        have go : ∀ p q : UInt64, Inside w (p.toNat, q.toNat) → _ := fun p q hin => ih c (z - 4) 0 i j p q b hb c1 c2 (by omega) (.inl rfl) hij hj o2 (by rw [need, if_pos (by rfl)]; simp only [St.len] at hn; omega) hin
        rw [walk, if_neg some]; simp only [k2, lk, p1]
        rw [if_pos (by decide), if_pos (by decide)]
        have ev : (UInt64.ofNat i0 == v) = decide (i0 = v.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have e1 : lastInto w v.toNat (.seq u f (.mark i0) c) 0 i.toNat j.toNat (p.toNat, q.toNat) = c.into w v.toNat i.toNat j.toNat (if i0 = v.toNat then (i.toNat, j.toNat) else if c.has v.toNat then (0, 0) else (p.toNat, q.toNat)) := rfl
        rw [ev, e1]
        by_cases q0 : i0 = v.toNat
        · rw [if_pos (by simpa using q0), if_pos q0]; exact go i j ⟨hij, hj⟩
        · have hc : c.has v.toNat = true := by
            cases k : c.has v.toNat
            · have := holds_has hb v _ _ z h1 h1.small hv none
              simp only [St.has, k, Bool.or_false, beq_iff_eq] at this
              exact absurd this q0
            · rfl
          rw [if_neg (by simpa using q0), if_neg q0, if_pos hc]; exact go 0 0 ⟨Nat.le_refl _, Nat.zero_le _⟩
      | alt a c =>
        have k3 : bget b (z - 1) = 3 := ki
        have z4 : (z - 4).toNat = z.toNat - 4 := h1.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
        have ea := h1.leftEnd' hb
        simp only [St.len] at zn zh hn
        have a1 := h1.alt.2; rw [← ea] at a1
        have a2 := h2.alt.2; rw [show z.toNat + h.toNat - 4 - c.len = (leftEnd b z).toNat + h.toNat by omega] at a2
        have c1 := h1.alt.1; rw [← z4] at c1
        have c2 := h2.alt.1; rw [show z.toNat + h.toNat - 4 = (z - 4).toNat + h.toNat by omega] at c2
        have em : (bget b (z - 5) == 6) = c.isEmpty := by
          have e5 : z - 4 - 1 = z - 5 := by grind
          have k := (c1.kind hb).1; rw [e5] at k
          generalize bget b (z - 5) = t at k ⊢
          cases c <;> simp only [St.kindIs] at k <;> first
            | (subst k; rfl)
            | (rw [UInt64.lt_iff_toNat_lt] at k; simp only [UInt64.reduceToNat] at k
               rw [show St.isEmpty _ = false from rfl, beq_eq_false_iff_ne]; intro r; subst r; simp at k)
        rw [walk, if_neg some]; simp only [k3]
        rw [if_neg (by decide), if_pos (by decide), em]
        have e1 : lastInto w v.toNat (.alt a c) 0 i.toNat j.toNat (p.toNat, q.toNat) = if i.toNat = j.toNat ∧ c.isEmpty then (p.toNat, q.toNat) else
            if fits w a i.toNat j.toNat then a.into w v.toNat i.toNat j.toNat (p.toNat, q.toNat) else c.into w v.toNat i.toNat j.toNat (p.toNat, q.toNat) := rfl
        rw [e1]
        by_cases skip : i.toNat = j.toNat ∧ c.isEmpty = true
        · have eij : i = j := UInt64.toNat_inj.1 skip.1
          rw [if_pos (by rw [eij, skip.2]; simp), if_pos skip]; exact ⟨hb, rfl, hin⟩
        rw [if_neg (by rw [Bool.and_eq_true, beq_iff_eq]; exact fun r => skip ⟨congrArg _ r.1, r.2⟩), if_neg skip]
        generalize leftEnd b z = y at *
        have yh := shift' y (by omega)
        obtain ⟨g1, g2⟩ := cut_at (za := y + h) (zr := z) (m := 0) ht (by rw [yh]; exact a2) h1 (by rw [yh]; have := (a1.nat hb).1; omega) hb false (B := (St.alt a c).tailOn w 0) ⟨Nat.zero_le _, rfl⟩ i j hij hj hw
        rw [show oneIf false = 0 from rfl] at g1 g2
        have g2 : ((cut s e (y + h) z 0 0 i j b).k == 0) = !fits w a i.toNat j.toNat := by
          have fr := fits_right w (by omega) a i.toNat j.toNat hij hj
          rcases g2 with ⟨g2, g3⟩ | ⟨k, g2, g3⟩
          · have : ¬ a.on w i.toNat j.toNat := fun q => g3 _ ⟨hij, Nat.le_refl _, (fun h => by cases h), q, rfl⟩
            rw [← fr] at this
            rw [g2]; simp only [Bool.not_eq_true] at this; rw [this]; rfl
          · obtain ⟨_, _, _, g4, g5⟩ := g3.1
            have g5 : k = j.toNat := g5
            rw [g5] at g4; rw [fr.2 g4]
            show _ = false
            rw [beq_eq_false_iff_ne]; intro q; rw [q] at g2; simp at g2
        simp only [g2]
        have fr := fits_right w (by omega) a i.toNat j.toNat hij hj
        cases qf : fits w a i.toNat j.toNat
        · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
          have : c.on w i.toNat j.toNat := by rcases hon with h | h; rw [fr.2 h] at qf; cases qf; exact h
          exact ih c (z - 4) 0 i j p q _ g1 c1 c2 (by omega) (.inl rfl) hij hj this (by rw [need, if_pos (by rfl)]; omega) hin
        · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
          exact ih a y 0 i j p q _ g1 a1 a2 (by omega) (.inl rfl) hij hj (fr.1 qf) (by rw [need, if_pos (by rfl)]; omega) hin
      | star f a =>
        have k4 : bget b (z - 1) = 4 := ki
        have z3 : (z - 3).toNat = z.toNat - 3 := h1.minus hb 3 (by simp only [St.len]; show 3 ≤ _; omega)
        simp only [St.len] at zn zh hn
        have a1 := h1.star; rw [← z3] at a1
        have a2 := h2.star; rw [show z.toNat + h.toNat - 3 = (z - 3).toNat + h.toNat by omega] at a2
        rw [walk, if_neg some]; simp only [k4]
        rw [if_neg (by decide), if_neg (by decide)]
        by_cases q0 : i.toNat < j.toNat
        · rw [if_pos (by simpa [lt64] using q0)]
          have yh := shift' (z - 3) (by omega)
          obtain ⟨g1, g2⟩ := cut_at (za := z - 3 + h) (zr := z) (m := 0) ht (by rw [yh]; exact a2) h1 (by rw [yh]; have := (a1.nat hb).1; omega) hb true (B := (St.star f a).on w) ⟨⟨f, a, rfl⟩, rfl⟩ i j hij hj hw
          rw [show oneIf true = 1 from rfl] at g1 g2
          obtain ⟨k, g2, g3⟩ : ∃ k, (cut s e (z - 3 + h) z 1 0 i j b).k.toNat = k + 1 ∧ Largest (Split w true (a.on w) ((St.star f a).on w) i.toNat j.toNat) k := by
            rcases g2 with ⟨_, g3⟩ | g3
            · obtain ⟨k, hk⟩ := star_split hon q0; exact absurd hk (g3 k)
            · exact g3
          obtain ⟨g4, g5, g6, g7, g8⟩ := g3.1
          have g6 := g6 rfl
          generalize cut s e (z - 3 + h) z 1 0 i j b = r at *
          have rk : (r.k - 1).toNat = k := by rw [sub_nat _ _ (by simp; omega), g2]; rfl
          obtain ⟨w1, w2, w3⟩ := ih a (z - 3) 0 i (r.k - 1) p q r.b g1 a1 a2 (by omega) (.inl rfl) (by omega) (by omega) (by rw [rk]; exact g7) (by rw [need, if_pos (by rfl)]; omega) hin
          have w4 := ih (.star f a) z 0 (r.k - 1) j _ _ _ w1 h1 h2 hz (.inl rfl) (by omega) hj (by rw [rk]; exact g8) (by rw [need, if_pos (by rfl), St.len]; omega) w3
          have w2 : ((walk n s e h v (z - 3) 0 i (r.k - 1) p q r.b).p.toNat, (walk n s e h v (z - 3) 0 i (r.k - 1) p q r.b).q.toNat) = a.into w v.toNat i.toNat k (p.toNat, q.toNat) := by rw [← rk]; exact w2
          have e1 : lastInto w v.toNat (.star f a) 0 i.toNat j.toNat (p.toNat, q.toNat) = lastInto w v.toNat (.star f a) 0 k j.toNat (a.into w v.toNat i.toNat k (p.toNat, q.toNat)) := by
            show roundsIn w a (.star f a) (a.into w v.toNat) (j.toNat - i.toNat) _ _ _ = roundsIn w a (.star f a) (a.into w v.toNat) (j.toNat - k) _ _ _
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j.toNat - i.toNat ≠ 0 by omega)
            rw [hd, roundsIn, if_pos q0]; simp only
            rw [longest_same (by omega) hij hj (fun _ _ => Iff.rfl) g3]
            exact rounds_enough (by omega) f a _ d _ k _ _ (by omega) (Nat.le_refl _) hj g8
          rw [e1]
          rw [w2, rk] at w4; exact w4
        · rw [if_neg (by simpa [lt64] using q0)]
          have e1 : lastInto w v.toNat (.star f a) 0 i.toNat j.toNat (p.toNat, q.toNat) = (p.toNat, q.toNat) := by
            show roundsIn w a (.star f a) (a.into w v.toNat) (j.toNat - i.toNat) _ _ _ = _
            rw [show j.toNat - i.toNat = 0 by omega]; rfl
          exact ⟨hb, e1.symm, hin⟩
      | nothing => have k0 : _ = _ := ki; rw [walk, if_neg some]; simp only [k0]; exact ⟨hb, rfl, hin⟩
      | empty => have k0 : _ = _ := ki; rw [walk, if_neg some]; simp only [k0]; exact ⟨hb, rfl, hin⟩
      | place H => have k0 : _ = _ := ki; rw [walk, if_neg some]; simp only [k0]; exact ⟨hb, rfl, hin⟩
      | mark H => have k0 : _ = _ := ki; rw [walk, if_neg some]; simp only [k0]; exact ⟨hb, rfl, hin⟩
      | set c =>
        have k0 : bget b (z - 1) < 2 := ki
        have ne : ∀ k : UInt64, 2 ≤ k.toNat → (bget b (z - 1) == k) = false := fun k hk => by rw [beq_eq_false_iff_ne]; intro q; rw [q, lt64] at k0; exact absurd k0 (by show ¬ k.toNat < 2; omega)
        rw [walk, if_neg some]; simp only [ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), Bool.false_and]; exact ⟨hb, rfl, hin⟩
/-! ### The mark of a group -/
theorem larger_nat (a b : UInt64) : (larger a b).toNat = max a.toNat b.toNat := by
  rw [larger]; by_cases q : a < b
  · rw [if_pos q]; rw [lt64] at q; omega
  · rw [if_neg q]; rw [lt64] at q; omega
theorem below_eq {G b} (hb : G b) (v : UInt64) (S : St) : ∀ (n : Nat) (z : UInt64), Stands G S z.toNat → S.len ≤ n → (markBelow n b z v).toNat = S.under v.toNat := by
  induction S with
  | seq u f p q hp hq =>
    intro n z h hn
    have ki : bget b (z - 1) = 2 := (h.kind hb).1
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    rw [markBelow]; simp only [ki]; rw [if_pos (by decide), larger_nat]
    rw [hp n _ (by rw [h.leftEnd hb]; exact h.seq.2) (by omega), hq n _ (by rw [z4]; exact h.seq.1) (by omega)]; rfl
  | alt p q hp hq =>
    intro n z h hn
    have ki : bget b (z - 1) = 3 := (h.kind hb).1
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have z4 : (z - 4).toNat = z.toNat - 4 := h.minus hb 4 (by simp only [St.len]; show 4 ≤ _; omega)
    rw [markBelow]; simp only [ki]; rw [if_pos (by decide), larger_nat]
    rw [hp n _ (by rw [h.leftEnd' hb]; exact h.alt.2) (by omega), hq n _ (by rw [z4]; exact h.alt.1) (by omega)]; rfl
  | star f p hp =>
    intro n z h hn
    have ki : bget b (z - 1) = 4 := (h.kind hb).1
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have z3 : (z - 3).toNat = z.toNat - 3 := h.minus hb 3 (by simp only [St.len]; show 3 ≤ _; omega)
    rw [markBelow]; simp only [ki]; rw [if_neg (by decide), if_pos (by decide)]
    rw [hp n _ (by rw [z3]; exact h.star) (by omega)]; rfl
  | mark i =>
    intro n z h hn
    have ki : bget b (z - 1) = 5 := (h.kind hb).1
    obtain ⟨p1, p2⟩ := place_mark h hb
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have e : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [markBelow]; simp only [ki, p1]; rw [if_neg (by decide), if_neg (by decide), St.under]
    by_cases q : i < v.toNat
    · rw [if_pos (by simpa [lt64, e] using q), if_pos q, e]
    · rw [if_neg (by simpa [lt64, e] using q), if_neg q]; rfl
  | place H =>
    intro n z h hn
    have k := h.kind hb
    have ki : bget b (z - 1) = 5 := k.1
    have p1 : bget b (z - 2) / 256 = 0 := (k.2 ki).1
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [markBelow]; simp only [ki, p1]; rw [if_neg (by decide), if_neg (by decide)]
    split <;> rfl
  | set c =>
    intro n z h hn
    have k0 : bget b (z - 1) < 2 := (h.kind hb).1
    simp only [St.len] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have ne : ∀ k : UInt64, 2 ≤ k.toNat → (bget b (z - 1) == k) = false := fun k hk => by rw [beq_eq_false_iff_ne]; intro q; rw [q, lt64] at k0; exact absurd k0 (by show ¬ k.toNat < 2; omega)
    rw [markBelow]; simp only [ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), ne 5 (by decide), Bool.false_and]; rfl
  | nothing =>
    intro n z h hn
    have ki : bget b (z - 1) = 7 := (h.kind hb).1
    cases n <;> rw [markBelow]
    · rfl
    · simp only [ki]; rfl
  | empty =>
    intro n z h hn
    have ki : bget b (z - 1) = 6 := (h.kind hb).1
    cases n <;> rw [markBelow]
    · rfl
    · simp only [ki]; rfl
theorem under_zero (S : St) : S.under 0 = 0 := by
  induction S with
  | mark n => rfl
  | seq u f p q hp hq => simp [St.under, hp, hq]
  | alt p q hp hq => simp [St.under, hp, hq]
  | star f p hp => simp [St.under, hp]
  | _ => rfl
theorem nth_zero (S : St) (k : Nat) : S.nth k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [St.nth, under_zero]; exact ih
theorem markOf_eq {G b} (hb : G b) (S : St) (z : UInt64) (h : Stands G S z.toNat) (n : Nat) : ∀ (k v : UInt64), k.toNat ≤ n → (markOf n b z k v).toNat = S.nth k.toNat v.toNat := by
  induction n with
  | zero => intro k v hk; rw [show k.toNat = 0 by omega]; rfl
  | succ n ih =>
    intro k v hk
    rw [markOf]
    by_cases k0 : k.toNat = 0
    · have : k = 0 := UInt64.toNat_inj.1 k0
      subst this; rfl
    by_cases v0 : v = 0
    · subst v0; rw [if_pos (by simp)]; exact (nth_zero S _).symm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero k0
      obtain ⟨N, hN⟩ : ∃ N, N = 65536 := ⟨_, rfl⟩
      have k1 : (k - 1).toNat = d := by rw [sub_nat _ _ (by simp; omega), hd]; rfl
      rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; rintro (q | q); rw [q] at k0; exact k0 rfl; exact v0 q), ih _ _ (by omega), k1, hd, ← hN, below_eq hb v S N z h (by have := h.small; omega)]; rfl
/-- **`group`: where group number k matched** -/
theorem group_eq {G s e w b} {P : Pat} (ht : Text s 0 e w) (hw : w.length < 2 ^ 38) (h z k i j : UInt64) (hb : G b) (h1 : Stands G P.build z.toNat) (h2 : Stands G P.build (z.toNat + h.toNat)) (hz : z.toNat ≤ h.toNat) (hk : k.toNat ≤ 9)
    (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ w.length) (hon : P.build.on w i.toNat j.toNat) :
    G (group s e h z k i j b).b ∧ (group s e h z k i j b).place = P.group w k.toNat i.toNat j.toNat ∧ Inside w (group s e h z k i j b).place := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  have mk := markOf_eq hb P.build z h1 10 k 1099511627776 (by omega)
  rw [group, ← hN]
  generalize markOf 10 b z k 1099511627776 = m at *
  by_cases m0 : m = 0
  · have e0 : P.markOf k.toNat = 0 := by rw [m0] at mk; exact mk.symm
    rw [if_pos (by simp [m0])]
    exact ⟨hb, by rw [Pat.group, if_pos e0]; rfl, Nat.le_refl _, Nat.zero_le _⟩
  rw [if_neg (by simpa using m0)]
  have e0 : P.markOf k.toNat ≠ 0 := by
    rw [show P.markOf k.toNat = m.toNat from mk.symm]; exact fun q => m0 (UInt64.toNat_inj.1 q)
  have := walk_eq ht (by omega) h m m0 N P.build z 0 i j 0 0 b hb h1 h2 hz (.inl rfl) hij hj hon (by have := h1.small; rw [need, if_pos (by rfl)]; omega) ⟨Nat.le_refl _, Nat.zero_le _⟩
  rw [Pat.group, if_neg e0, show P.markOf k.toNat = m.toNat from mk.symm]; exact this
