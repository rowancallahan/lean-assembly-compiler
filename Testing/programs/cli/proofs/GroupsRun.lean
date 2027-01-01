-- uses: Pat First Groups
/-! ## lib/Groups: the pattern in the buffer, its parts and where they stand -/
def St.len : St → Nat
  | .nothing => 1
  | .empty => 1
  | .set _ => 5
  | .place _ => 5
  | .mark _ => 5
  | .seq _ _ p q => p.len + q.len + 4
  | .alt p q => p.len + q.len + 4
  | .star _ p => p.len + 3
theorem code_len (t : St) : ∀ l, Code t l → l.length = t.len := by
  induction t with
  | nothing => intro l h; cases h; rfl
  | empty => intro l h; cases h; rfl
  | set s => rintro l (⟨d, rfl, _⟩ | ⟨w, hw, rfl, _⟩); rfl; simp [hw, St.len]
  | place h => rintro l ⟨m, rfl, _⟩; rfl
  | mark n => rintro l ⟨_, rfl⟩; rfl
  | seq u f p q hp hq => rintro l ⟨lp, lq, j, rfl, _, a, b⟩; simp [St.len, hp _ a, hq _ b]; omega
  | alt p q hp hq => rintro l ⟨lp, lq, j, rfl, _, a, b⟩; simp [St.len, hp _ a, hq _ b]; omega
  | star f p hp => rintro l ⟨lp, rfl, a⟩; simp [St.len, hp _ a]
theorem len_clean (t : St) : t.clean.len = t.len := by
  induction t with
  | seq u f p q hp hq => simp only [St.clean, St.len, hp, hq]
  | alt p q hp hq => simp only [St.clean, St.len, hp, hq]
  | star f p hp => simp only [St.clean, St.len, hp]
  | _ => rfl
theorem len_pos (t : St) : 0 < t.len := by cases t <;> simp only [St.len] <;> omega
/-- the pattern `S` stands in b before z, with some marks of a run; with other marks b would still be good -/
def Opens (Good : Buf → Prop) (S : St) (z : Nat) (b : Buf) : Prop :=
  ∃ pre l post t, b = pre ++ (l ++ post) ∧ Code t l ∧ t.clean = S.clean ∧ z = pre.length + l.length ∧ ∀ t' l', Code t' l' → t'.clean = S.clean → Good (pre ++ (l' ++ post))
/-- `S` stands before z in every good buffer -/
structure Stands (Good : Buf → Prop) (S : St) (z : Nat) : Prop where
  opens : ∀ b, Good b → Opens Good S z b
  size : ∀ b, Good b → b.length < 2 ^ 59
  small : S.len ≤ 65536
theorem Opens.len {G S z b} (h : Opens G S z b) : S.len ≤ z ∧ z ≤ b.length := by
  obtain ⟨pre, l, post, t, rfl, h2, h3, h4, _⟩ := h
  have := code_len t l h2; have := len_clean t; have := len_clean S; rw [h3] at *
  simp; omega
theorem Stands.seq {G u f p q z} (h : Stands G (.seq u f p q) z) : Stands G q (z - 4) ∧ Stands G p (z - 4 - q.len) := by
  have sm := h.small; simp only [St.len] at sm
  constructor
  · refine ⟨fun b hb => ?_, h.size, by omega⟩
    obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := h.opens b hb
    cases t <;> simp only [St.clean, reduceCtorEq] at h3
    rename_i u' f' p' q'
    simp only [St.seq.injEq] at h3
    obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
    refine ⟨pre ++ lp, lq, [if u' then 1 else 0, f', j, 2] ++ post, q', by simp [h1], cq, h3.2.2.2, by simp at h4 ⊢; omega, fun t' l' a1 a2 => ?_⟩
    have := h5 (.seq u' f' p' t') (lp ++ (l' ++ [if u' then 1 else 0, f', j, 2])) ⟨lp, l', j, rfl, by
      have := code_len _ _ a1; have := code_len _ _ cq; have := len_clean t'; have := len_clean q'; rw [a2] at *; rw [h3.2.2.2] at *; omega, cp, a1⟩ (by simp only [St.clean, a2, h3.2.2.1])
    simpa using this
  · refine ⟨fun b hb => ?_, h.size, by omega⟩
    obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := h.opens b hb
    cases t <;> simp only [St.clean, reduceCtorEq] at h3
    rename_i u' f' p' q'
    simp only [St.seq.injEq] at h3
    obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
    have e : lq.length = q.len := by have := code_len _ _ cq; have := len_clean q; have := len_clean q'; rw [h3.2.2.2] at *; omega
    refine ⟨pre, lp, lq ++ [if u' then 1 else 0, f', j, 2] ++ post, p', by simp [h1], cp, h3.2.2.1, by simp at h4 ⊢; omega, fun t' l' a1 a2 => ?_⟩
    have := h5 (.seq u' f' t' q') (l' ++ (lq ++ [if u' then 1 else 0, f', j, 2])) ⟨l', lq, j, rfl, hj, a1, cq⟩ (by simp only [St.clean, a2, h3.2.2.2])
    simpa using this
theorem Stands.alt {G p q z} (h : Stands G (.alt p q) z) : Stands G q (z - 4) ∧ Stands G p (z - 4 - q.len) := by
  have sm := h.small; simp only [St.len] at sm
  constructor
  · refine ⟨fun b hb => ?_, h.size, by omega⟩
    obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := h.opens b hb
    cases t <;> simp only [St.clean, reduceCtorEq] at h3
    rename_i p' q'
    simp only [St.alt.injEq] at h3
    obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
    refine ⟨pre ++ lp, lq, [0, 0, j, 3] ++ post, q', by simp [h1], cq, h3.2, by simp at h4 ⊢; omega, fun t' l' a1 a2 => ?_⟩
    have := h5 (.alt p' t') (lp ++ (l' ++ [0, 0, j, 3])) ⟨lp, l', j, rfl, by
      have := code_len _ _ a1; have := code_len _ _ cq; have := len_clean t'; have := len_clean q'; rw [a2] at *; rw [h3.2] at *; omega, cp, a1⟩ (by simp only [St.clean, a2, h3.1])
    simpa using this
  · refine ⟨fun b hb => ?_, h.size, by omega⟩
    obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := h.opens b hb
    cases t <;> simp only [St.clean, reduceCtorEq] at h3
    rename_i p' q'
    simp only [St.alt.injEq] at h3
    obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
    have e : lq.length = q.len := by have := code_len _ _ cq; have := len_clean q; have := len_clean q'; rw [h3.2] at *; omega
    refine ⟨pre, lp, lq ++ [0, 0, j, 3] ++ post, p', by simp [h1], cp, h3.1, by simp at h4 ⊢; omega, fun t' l' a1 a2 => ?_⟩
    have := h5 (.alt t' q') (l' ++ (lq ++ [0, 0, j, 3])) ⟨l', lq, j, rfl, hj, a1, cq⟩ (by simp only [St.clean, a2, h3.2])
    simpa using this
theorem Stands.star {G f p z} (h : Stands G (.star f p) z) : Stands G p (z - 3) := by
  have sm := h.small; simp only [St.len] at sm
  refine ⟨fun b hb => ?_, h.size, by omega⟩
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, h5⟩ := h.opens b hb
  cases t <;> simp only [St.clean, reduceCtorEq] at h3
  rename_i f' p'
  simp only [St.star.injEq] at h3
  obtain ⟨lp, rfl, cp⟩ := h2
  refine ⟨pre, lp, [0, f', 4] ++ post, p', by simp [h1], cp, h3.2, by simp at h4 ⊢; omega, fun t' l' a1 a2 => ?_⟩
  have := h5 (.star f' t') (l' ++ [0, f', 4]) ⟨l', rfl, a1⟩ (by simp only [St.clean, a2])
  simpa using this
/-! ### What the last numbers of a pattern say -/
def St.isMark : St → Bool
  | .mark _ => true
  | _ => false
def St.markIs : St → Nat
  | .mark n => n
  | _ => 0
def St.kindIs (t : St) (k : UInt64) : Prop :=
  match t with
  | .set _ => k < 2
  | .seq _ _ _ _ => k = 2
  | .alt _ _ => k = 3
  | .star _ _ => k = 4
  | .place _ => k = 5
  | .mark _ => k = 5
  | .empty => k = 6
  | .nothing => k = 7
theorem kind_clean (t : St) (k) : t.clean.kindIs k ↔ t.kindIs k := by cases t <;> exact Iff.rfl
theorem code_kind {t l} (h : Code t l) (pre post b : Buf) (z : UInt64) (hb : b = pre ++ (l ++ post)) (hz : z.toNat = pre.length + l.length) :
    t.kindIs (bget b (z - 1)) ∧ (bget b (z - 1) = 5 → bget b (z - 2) / 256 = UInt64.ofNat t.markIs ∧ (decide (255 < bget b (z - 2)) = t.isMark)) := by
  have go : ∀ (a : Buf) (k : UInt64), l = a ++ [k] → bget b (z - 1) = k := fun a k e => kind_at pre a k post z (by rw [hb, e]) (by rw [hz, e])
  have fst : ∀ (k : UInt64), l = [0, 0, 0, k, 5] → bget b (z - 2) = k := fun k e =>
    bget_at (pre ++ [0, 0, 0]) _ (5 :: post) (by simp [hb, e]) (by rw [e] at hz; simp at hz; rw [sub_nat _ _ (by simp; omega)]; simp; omega)
  cases t with
  | nothing => rw [go [] 7 h]; exact ⟨rfl, fun h => by cases h⟩
  | empty => rw [go [] 6 h]; exact ⟨rfl, fun h => by cases h⟩
  | set s =>
    rcases h with ⟨d, h, _⟩ | ⟨w, _, h, _⟩
    · rw [go [0, 0, 0, d.toUInt64] 0 h]; exact ⟨show _ < (2 : UInt64) by decide, fun h => by cases h⟩
    · rw [go w 1 h]; exact ⟨show _ < (2 : UInt64) by decide, fun h => by cases h⟩
  | place H =>
    obtain ⟨k, h, h1, _⟩ := h
    rw [go [0, 0, 0, k] 5 h, fst k h]
    rw [UInt64.lt_iff_toNat_lt] at h1
    have h1 : k.toNat < 256 := h1
    refine ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
    · rw [← UInt64.toNat_inj, UInt64.toNat_div]; show k.toNat / 256 = 0; omega
    · show decide _ = false; rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]; show ¬ 255 < k.toNat; omega
  | mark n =>
    obtain ⟨⟨h0, h1⟩, h⟩ := h
    rw [go [0, 0, 0, UInt64.ofNat (n * 256 + 48)] 5 h, fst _ h]
    refine ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
    · rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), show (St.mark n).markIs = n from rfl, Nat.mod_eq_of_lt (by omega)]; show _ / 256 = n; omega
    · show decide _ = true; rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; show 255 < _; omega
  | seq u f p q => obtain ⟨lp, lq, k, h, _⟩ := h; rw [go (lp ++ (lq ++ [if u then 1 else 0, f, k])) 2 (by rw [h]; simp)]; exact ⟨rfl, fun h => by cases h⟩
  | alt p q => obtain ⟨lp, lq, k, h, _⟩ := h; rw [go (lp ++ (lq ++ [0, 0, k])) 3 (by rw [h]; simp)]; exact ⟨rfl, fun h => by cases h⟩
  | star f p => obtain ⟨lp, h, _⟩ := h; rw [go (lp ++ [0, f]) 4 (by rw [h]; simp)]; exact ⟨rfl, fun h => by cases h⟩
theorem Stands.kind {G S z b} (h : Stands G S z.toNat) (hb : G b) :
    S.kindIs (bget b (z - 1)) ∧ (bget b (z - 1) = 5 → bget b (z - 2) / 256 = UInt64.ofNat S.markIs ∧ (decide (255 < bget b (z - 2)) = S.isMark)) := by
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, _⟩ := h.opens b hb
  obtain ⟨a1, a2⟩ := code_kind h2 pre post b z h1 h4
  refine ⟨(kind_clean S _).1 (h3 ▸ (kind_clean t _).2 a1), fun q => ?_⟩
  have e : t.markIs = S.markIs ∧ t.isMark = S.isMark := by
    cases S <;> cases t <;> simp only [St.clean, reduceCtorEq, St.mark.injEq] at h3 <;> first | exact ⟨rfl, rfl⟩ | (subst h3; exact ⟨rfl, rfl⟩)
  rw [← e.1, ← e.2]; exact a2 q
theorem Stands.nat {G S z b} (h : Stands G S z) (hb : G b) : S.len ≤ z ∧ z < 2 ^ 59 := by
  have := (h.opens b hb).len; have := h.size b hb; omega
theorem Stands.leftEnd {G u f p q b} {z : UInt64} (h : Stands G (.seq u f p q) z.toNat) (hb : G b) : (leftEnd b z).toNat = z.toNat - 4 - q.len := by
  obtain ⟨h0, h0'⟩ := h.nat hb; simp only [St.len] at h0
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, _⟩ := h.opens b hb
  cases t <;> simp only [St.clean, reduceCtorEq] at h3
  rename_i u' f' p' q'
  simp only [St.seq.injEq] at h3
  obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
  have e : lq.length = q.len := by have := code_len _ _ cq; have := len_clean q; have := len_clean q'; rw [h3.2.2.2] at *; omega
  have k : bget b (z - 2) = j := bget_at (pre ++ lp ++ lq ++ [if u' then 1 else 0, f']) _ (2 :: post) (by simp [h1]) (by rw [sub_nat _ _ (by simp; omega)]; simp at h4 ⊢; omega)
  have k1 : (z - 4).toNat = z.toNat - 4 := by rw [sub_nat _ _ (by simp; omega)]; rfl
  rw [_root_.leftEnd, k, sub_nat _ _ (by omega), k1, hj, e]
theorem Stands.leftEnd' {G p q b} {z : UInt64} (h : Stands G (.alt p q) z.toNat) (hb : G b) : (_root_.leftEnd b z).toNat = z.toNat - 4 - q.len := by
  obtain ⟨h0, h0'⟩ := h.nat hb; simp only [St.len] at h0
  obtain ⟨pre, l, post, t, h1, h2, h3, h4, _⟩ := h.opens b hb
  cases t <;> simp only [St.clean, reduceCtorEq] at h3
  rename_i p' q'
  simp only [St.alt.injEq] at h3
  obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h2
  have e : lq.length = q.len := by have := code_len _ _ cq; have := len_clean q; have := len_clean q'; rw [h3.2] at *; omega
  have k : bget b (z - 2) = j := bget_at (pre ++ lp ++ lq ++ [0, 0]) _ (3 :: post) (by simp [h1]) (by rw [sub_nat _ _ (by simp; omega)]; simp at h4 ⊢; omega)
  have k1 : (z - 4).toNat = z.toNat - 4 := by rw [sub_nat _ _ (by simp; omega)]; rfl
  rw [_root_.leftEnd, k, sub_nat _ _ (by omega), k1, hj, e]
theorem Stands.minus {G S b} {z : UInt64} (h : Stands G S z.toNat) (hb : G b) (k : UInt64) (hk : k.toNat ≤ S.len) : (z - k).toNat = z.toNat - k.toNat := by
  have := h.nat hb; rw [sub_nat _ _ (by omega)]
/-! ### The row of parts -/
theorem linked_mark (u f) (p q : St) : (St.seq u f p q).linked = !p.isMark := by cases p <;> rfl
theorem linked_eq {G S b} {z : UInt64} (h : Stands G S z.toNat) (hb : G b) : linked b z = oneIf S.linked := by
  have k := (h.kind hb).1
  cases S with
  | seq u f p q =>
    have k : bget b (z - 1) = 2 := k
    have hp := h.seq.2; rw [← h.leftEnd hb] at hp
    obtain ⟨p1, p2⟩ := hp.kind hb
    rw [linked, k, linked_mark, if_neg (by decide)]; simp only
    by_cases q5 : bget b (leftEnd b z - 1) = 5
    · rw [(p2 q5).2, q5]; cases p.isMark <;> rfl
    · have : p.isMark = false := by cases p <;> first | rfl | exact absurd p1 q5
      rw [this, beq_false_of_ne q5]; rfl
  | set s =>
    have k : bget b (z - 1) < 2 := k
    rw [linked, if_pos (by rw [bne_iff_ne]; intro h; rw [h] at k; exact absurd k (by decide))]; rfl
  | _ => simp only [St.kindIs] at k; rw [linked, k]; rfl
/-- how many numbers the last m parts take -/
def St.off : Nat → St → Nat
  | m + 1, .seq _ _ p q => 4 + q.len + p.off m
  | _, _ => 0
theorem count_len (t : St) : t.count ≤ t.len := by
  induction t with
  | seq u f p q hp hq =>
    cases h : (St.seq u f p q).linked
    · rw [(parts_single [] 0 _ h).2]; exact len_pos _
    · rw [(parts_linked [] 0 u f p q h).2, St.len]; omega
  | _ => exact len_pos _
theorem links_eq {G b} (hb : G b) (S : St) : ∀ (n : Nat) (z m : UInt64), Stands G S z.toNat → S.count ≤ n → m.toNat + S.count < 2 ^ 60 → (links n b z m).toNat = m.toNat + S.count - 1 := by
  induction S with
  | seq u f p q hp hq =>
    intro n z m h hn hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by have := count_pos (.seq u f p q); omega)
    rw [links, linked_eq h hb]
    cases k : (St.seq u f p q).linked
    · rw [(parts_single [] 0 _ k).2]; show m.toNat = _; omega
    · rw [(parts_linked [] 0 u f p q k).2] at hn hm ⊢
      rw [if_pos (by decide), hp n _ (m + 1) (by rw [h.leftEnd hb]; exact h.seq.2) (by omega) (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega)]
      show m.toNat + 1 + _ - 1 = _; omega
  | _ =>
    intro n z m h hn hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp only [St.count] at hn; omega)
    rw [links, linked_eq h hb]; show m.toNat = m.toNat + 1 - 1; omega
theorem lefts_eq {G b} (hb : G b) (m : Nat) : ∀ (S : St) (n : Nat) (z k : UInt64), Stands G S z.toNat → m < S.count → m ≤ n → k.toNat = m → (lefts n b z k).toNat = z.toNat - S.off m := by
  induction m with
  | zero =>
    intro S n z k h _ _ hk
    have hk : k = 0 := UInt64.toNat_inj.1 hk
    subst hk; cases n <;> cases S <;> rfl
  | succ m ih =>
    intro S n z k h hm hn hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have k1 : S.linked = true := by
      cases h : S.linked
      · rw [(parts_single [] 0 S h).2] at hm; omega
      · rfl
    obtain ⟨u, f, p, q, rfl⟩ := linked_seq S k1
    rw [(parts_linked [] 0 u f p q k1).2] at hm
    rw [lefts, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk]; simp), ih p n _ _ (by rw [h.leftEnd hb]; exact h.seq.2) (by omega) (by omega) (by rw [sub_nat _ _ (by simp; omega), hk]; rfl), h.leftEnd hb, St.off]
    omega
theorem Stands.lefts {G} (m : Nat) : ∀ (S : St) (z : Nat), Stands G S z → Stands G (S.lefts m) (z - S.off m) := by
  induction m with
  | zero => intro S z h; cases S <;> exact h
  | succ m ih => intro S z h; cases S with
    | seq u f p q => have := ih p _ h.seq.2; rw [show z - St.off (m + 1) (.seq u f p q) = z - 4 - q.len - p.off m by simp only [St.off]; omega]; exact this
    | _ => exact h
/-- how far behind the part that has m others behind it the row ends -/
def St.partOff (m : Nat) (S : St) : Nat := S.off m + if (S.lefts m).linked then 4 else 0
theorem Stands.part {G} (m : Nat) (S : St) (z : Nat) (h : Stands G S z) : Stands G (S.lefts m).lastPart (z - S.partOff m) := by
  have := Stands.lefts m S z h
  rw [St.partOff]
  generalize S.lefts m = T at *
  cases k : T.linked
  · rw [lastPart_one T k]; exact this
  · obtain ⟨u, f, p, q, e⟩ := linked_seq _ k
    subst e; rw [lastPart_row u f p q k, if_pos rfl, ← Nat.sub_sub]; exact this.seq.1
theorem part_eq {G S b} {z k : UInt64} (h : Stands G S z.toNat) (hb : G b) (m : Nat) (hm : m < S.count) (hk : k.toNat = m) : (part b z k).toNat = z.toNat - S.partOff m := by
  obtain ⟨N, hN⟩ : ∃ N, N = 65536 := ⟨_, rfl⟩
  have e := lefts_eq hb m S N z k h hm (by have := count_len S; have := h.small; omega) hk
  have a := Stands.lefts m S _ h; rw [← e] at a
  rw [part, ← hN, linked_eq a hb, St.partOff]
  cases k : (S.lefts m).linked
  · exact e
  · obtain ⟨u, f, p, q, e'⟩ := linked_seq _ k
    show (_ - 4 : UInt64).toNat = _
    rw [a.minus hb 4 (by rw [e']; simp only [St.len]; show 4 ≤ _; omega), e, Nat.sub_sub]; rfl
