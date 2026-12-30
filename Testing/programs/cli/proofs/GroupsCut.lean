-- uses: GroupsRun
/-! ## lib/Groups: `cut` finds the largest place -/
def St.depth : St → Nat
  | .seq _ _ p _ => p.depth + 1
  | _ => 0
theorem count_depth (t : St) : t.count ≤ t.depth + 1 := by
  induction t with
  | seq u f p q hp hq =>
    cases h : (St.seq u f p q).linked
    · rw [(parts_single [] 0 _ h).2]; omega
    · rw [(parts_linked [] 0 u f p q h).2, St.depth]; omega
  | _ => exact Nat.le_refl _
theorem depth_clean (t : St) : t.clean.depth = t.depth := by
  induction t with
  | seq u f p q hp hq => simp only [St.clean, St.depth, hp]
  | _ => rfl
theorem clean_tail (w : List UInt8) (m : Nat) : ∀ t : St, t.clean.tailOn w m = t.tailOn w m := by
  induction m with
  | zero => intro t; cases t <;> rfl
  | succ m ih => intro t; cases t with
    | seq u f p q => simp only [St.clean, St.tailOn, ih, clean_on]
    | _ => rfl
theorem feed_eq (c a a' : Option UInt8) (y : UInt64) (m : Nat) : ∀ (r : St) (n : Nat) (l pre post b : Buf) (z k : UInt64), Code r l → b = pre ++ (l ++ post) → z.toNat = pre.length + l.length → b.length < 2 ^ 59 → l.length ≤ 65536 → m ≤ r.depth → m ≤ n → k.toNat = m →
    ∃ l', Code (r.feed c a a' y m).1 l' ∧ l'.length = l.length ∧ (feed n z k y (codeOf c) (bits a a') b).b = pre ++ (l' ++ post) ∧ (feed n z k y (codeOf c) (bits a a') b).fin = (r.feed c a a' y m).2 := by
  induction m with
  | zero =>
    intro r n l pre post b z k h hb _ _ _ _ _ hk
    have hk : k = 0 := UInt64.toNat_inj.1 hk
    subst hk
    have e : r.feed c a a' y 0 = (r, y) := by cases r <;> rfl
    rw [e]
    refine ⟨l, h, rfl, ?_⟩
    cases n with
    | zero => exact ⟨hb, rfl⟩
    | succ n => rw [feed, if_pos (by decide)]; exact ⟨hb, rfl⟩
  | succ m ih =>
    intro r n l pre post b z k h hb hz hl hs hd hn hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    cases r with
    | seq u f p q =>
      obtain ⟨lp, lq, j, rfl, hj, cp, cq⟩ := h
      simp only [List.length_append, List.length_cons, List.length_nil] at hz hs
      have hbl : b.length = pre.length + lp.length + lq.length + 4 + post.length := by rw [hb]; simp; omega
      have h2 : bget b (z - 2) = j := bget_at (pre ++ lp ++ lq ++ [if u then 1 else 0, f]) _ (2 :: post) (by simp [hb]) (by rw [sub_nat _ _ (by simp; omega)]; simp; omega)
      have e4 : (z - 4).toNat = pre.length + lp.length + lq.length := by rw [sub_nat _ _ (by simp; omega)]; simp; omega
      have ep : (leftEnd b z).toNat = pre.length + lp.length := by rw [leftEnd, h2, sub_nat _ _ (by omega)]; omega
      obtain ⟨lp', a1, a2, a3, a4⟩ := ih p n lp pre (lq ++ [if u then 1 else 0, f, j, 2] ++ post) b (leftEnd b z) (k - 1) cp (by simp [hb]) ep hl (by omega) (by simpa [St.depth] using hd) (by omega) (by rw [sub_nat _ _ (by simp; omega), hk]; rfl)
      have h3 : bget (feed n (leftEnd b z) (k - 1) y (codeOf c) (bits a a') b).b (z - 3) = f :=
        bget_at (pre ++ lp' ++ lq ++ [if u then 1 else 0]) _ (j :: 2 :: post) (by simp [a3]) (by rw [sub_nat _ _ (by simp; omega)]; simp [a2]; omega)
      obtain ⟨lq', b1, b2, b3, b4, b5, _⟩ := pass_eq c a a' q 65536 lq (pre ++ lp') ([if u then 1 else 0, f, j, 2] ++ post) (feed n (leftEnd b z) (k - 1) y (codeOf c) (bits a a') b).b (z - 4) f cq
        (by rw [a3]; simp) (by rw [e4]; simp [a2]) (by rw [a3]; simp [a2]; omega) (by omega)
      refine ⟨lp' ++ (lq' ++ [if u then 1 else 0, (p.feed c a a' y m).2, j, 2]), ⟨lp', lq', j, rfl, by rw [b2]; exact hj, a1, b1⟩, by simp [a2, b2], ?_⟩
      rw [feed, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hk]; simp)]
      simp only [h3, a4, b3, b4, b5]
      refine ⟨?_, by rw [bit]; rfl⟩
      rw [bset_at (pre ++ lp' ++ lq' ++ [if u then 1 else 0]) f (j :: 2 :: post) _ (by simp) (by rw [sub_nat _ _ (by simp; omega)]; simp [a2, b2]; omega)]; simp
    | _ => simp only [St.depth] at hd; omega
/-- the rest `r` before zr and, further on, the part `a` before za -/
structure Both (pre mid post : Buf) (a r : St) (za zr : UInt64) (b : Buf) : Prop where
  codes : ∃ lr la, b = pre ++ (lr ++ (mid ++ (la ++ post))) ∧ Code r lr ∧ Code a la ∧ zr.toNat = pre.length + lr.length ∧ za.toNat = pre.length + lr.length + mid.length + la.length ∧ lr.length ≤ 65536 ∧ la.length ≤ 65536
  size : b.length < 2 ^ 59
section
variable {pre mid post : Buf} {a r : St} {za zr : UInt64} {b : Buf}
theorem Both.passA (h : Both pre mid post a r za zr b) (c p q : Option UInt8) (k : UInt64) :
    Both pre mid post (a.pass c p q k).t r za zr (pass 65536 za k (codeOf c) (bits p q) b).b ∧ (pass 65536 za k (codeOf c) (bits p q) b).nul = oneIf (a.pass c p q k).u ∧ (pass 65536 za k (codeOf c) (bits p q) b).fin = (a.pass c p q k).f := by
  obtain ⟨⟨lr, la, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  have bl := congrArg List.length h1; simp only [List.length_append] at bl
  obtain ⟨l', a1, a2, a3, a4, a5, _⟩ := pass_eq c p q a 65536 la (pre ++ (lr ++ mid)) post b za k h3 (by rw [h1]; simp) (by rw [h5]; simp; omega) (by omega) h7
  exact ⟨⟨⟨lr, l', by rw [a3]; simp, h2, a1, h4, by omega, h6, by omega⟩, by rw [a3]; simp only [List.length_append]; omega⟩, a4, a5⟩
theorem Both.passR (h : Both pre mid post a r za zr b) (c p q : Option UInt8) (k : UInt64) :
    Both pre mid post a (r.pass c p q k).t za zr (pass 65536 zr k (codeOf c) (bits p q) b).b ∧ (pass 65536 zr k (codeOf c) (bits p q) b).nul = oneIf (r.pass c p q k).u ∧ (pass 65536 zr k (codeOf c) (bits p q) b).fin = (r.pass c p q k).f := by
  obtain ⟨⟨lr, la, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  have bl := congrArg List.length h1; simp only [List.length_append] at bl
  obtain ⟨l', a1, a2, a3, a4, a5, _⟩ := pass_eq c p q r 65536 lr pre (mid ++ (la ++ post)) b zr k h2 h1 h4 (by omega) h6
  exact ⟨⟨⟨l', la, a3, a1, h3, by omega, by omega, by omega, h7⟩, by rw [a3]; simp only [List.length_append]; omega⟩, a4, a5⟩
theorem Both.feedR (h : Both pre mid post a r za zr b) (c p q : Option UInt8) (y m : UInt64) (hm : m.toNat ≤ r.depth) (hm' : m.toNat ≤ 65536) :
    Both pre mid post a (r.feed c p q y m.toNat).1 za zr (feed 65536 zr m y (codeOf c) (bits p q) b).b ∧ (feed 65536 zr m y (codeOf c) (bits p q) b).fin = (r.feed c p q y m.toNat).2 := by
  obtain ⟨⟨lr, la, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  have bl := congrArg List.length h1; simp only [List.length_append] at bl
  obtain ⟨l', a1, a2, a3, a4⟩ := feed_eq c p q y m.toNat r 65536 lr pre (mid ++ (la ++ post)) b zr m h2 h1 h4 (by omega) h6 hm hm' rfl
  exact ⟨⟨⟨l', la, a3, a1, h3, by omega, by omega, by omega, h7⟩, by rw [a3]; simp only [List.length_append]; omega⟩, a4⟩
end
/-- the rest that `behind` runs: the last d parts of `r0`, which is in the buffer; or the repetition `r0`, then `r` is a row of one part, and x is the mark in front of it -/
def Rest (ne : Bool) (m x : UInt64) (r0 r : St) (d : Nat) : Prop :=
  match ne with
  | false => r = r0 ∧ m.toNat = d ∧ d ≤ r0.depth ∧ d ≤ 65536
  | true => d = 1 ∧ ∃ u f p, r0 = .star f p ∧ r = .seq u x .empty r0
theorem behind_eq {pre mid post a r0 za zr b ne m x r d} (h : Both pre mid post a r0 za zr b) (hr : Rest ne m x r0 r d) (c p q : Option UInt8) (y : UInt64) :
    ∃ r0', Both pre mid post a r0' za zr (behind zr (oneIf ne) m x y (codeOf c) (bits p q) b).b ∧ r0'.clean = r0.clean ∧ Rest ne m y r0' (r.feed c p q y d).1 d ∧ (behind zr (oneIf ne) m x y (codeOf c) (bits p q) b).fin = (r.feed c p q y d).2 := by
  cases ne with
  | false =>
    obtain ⟨rfl, rfl, h1, h2⟩ := hr
    obtain ⟨a1, a2⟩ := h.feedR c p q y m h1 h2
    rw [behind, if_neg (by decide)]
    exact ⟨_, a1, clean_feed _ _ _ _ _ _, ⟨rfl, rfl, by rw [← depth_clean, clean_feed, depth_clean]; exact h1, h2⟩, a2⟩
  | true =>
    obtain ⟨rfl, u, f, s, rfl, rfl⟩ := hr
    obtain ⟨a1, _, a3⟩ := h.passR c p q x
    rw [behind, if_pos (by decide)]
    refine ⟨_, a1, clean_pass _ _ _ _ _, ⟨rfl, u, _, _, rfl, rfl⟩, ?_⟩
    simp only [a3]; rfl
theorem cutGo_eq {s e w pre mid post za zr ne m d} (ht : Text s 0 e w) (j : UInt64) (hj : j.toNat ≤ w.length) (n : Nat) : ∀ (N : Nat) (l f x g : UInt64) (a r0 r : St) (b : Buf), n < N → l.toNat + n = j.toNat → Both pre mid post a r0 za zr b → Rest ne m x r0 r d →
    ∃ a' r0', Both pre mid post a' r0' za zr (cutGo N s e za zr (oneIf ne) m j l f x g b).b ∧ a'.clean = a.clean ∧ r0'.clean = r0.clean ∧ (cutGo N s e za zr (oneIf ne) m j l f x g b).k = (St.cutGo w d n l.toNat f a r g).2.2 := by
  have hle := ht.le
  induction n with
  | zero =>
    intro N l f x g a r0 r b hN hl hb hr
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    rw [cutGo, if_neg (by rw [lt64]; omega)]
    exact ⟨a, r0, hb, rfl, rfl, rfl⟩
  | succ n ih =>
    intro N l f x g a r0 r b hN hl hb hr
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    have hlt : l.toNat < w.length := by omega
    have l1 : (l + 1).toNat = l.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have c1 : bget s l = codeOf w[l.toNat]? := by rw [ht.get l l.toNat (by simp) hlt, List.getElem?_eq_getElem hlt]; rfl
    have c2 := hereIn_eq ht (l + 1) (l.toNat + 1) (by rw [l1]; simp) (by omega)
    obtain ⟨a1, _, a3⟩ := hb.passA w[l.toNat]? (before w (l.toNat + 1)) w[l.toNat + 1]? f
    have hy : l + 2 = UInt64.ofNat (l.toNat + 2) := by rw [← UInt64.toNat_inj, add_nat _ _ (by simp; omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rfl
    rw [cutGo, if_pos (by rw [lt64]; omega), St.cutGo, ← l1]
    simp only [c1, c2, a3, hy, l1]
    generalize (if (a.pass w[l.toNat]? (before w (l.toNat + 1)) w[l.toNat + 1]? f).f == 0 then 0 else UInt64.ofNat (l.toNat + 2) : UInt64) = y
    obtain ⟨r0', b1, b2, b3, b4⟩ := behind_eq a1 hr w[l.toNat]? (before w (l.toNat + 1)) w[l.toNat + 1]? y
    rw [b4]
    obtain ⟨a', r', d1, d2, d3, d4⟩ := ih N (l + 1) 0 y _ _ _ _ _ (by omega) (by omega) b1 b3
    rw [l1] at d4
    exact ⟨a', r', d1, d2.trans (clean_pass _ _ _ _ _), d3.trans b2, d4⟩
theorem cut_eq {s e w pre mid post za zr ne m d a r0 r b} (ht : Text s 0 e w) (i j : UInt64) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ w.length) (hw : w.length < 2 ^ 39) (hb : Both pre mid post a r0 za zr b) (hr : Rest ne m 0 r0 r d) :
    ∃ a' r0', Both pre mid post a' r0' za zr (cut s e za zr (oneIf ne) m i j b).b ∧ a'.clean = a.clean ∧ r0'.clean = r0.clean ∧ (cut s e za zr (oneIf ne) m i j b).k = (St.cut w ne d i.toNat j.toNat a r).2.2 := by
  have hle := ht.le
  have c2 := hereIn_eq ht i i.toNat (by simp) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  obtain ⟨a1, a2, _⟩ := hb.passA none (before w i.toNat) w[i.toNat]? 0
  have hy : (if (oneIf (a.pass none (before w i.toNat) w[i.toNat]? 0).u == 1 && oneIf ne == 0) = true then i + 1 else 0) = if ((a.pass none (before w i.toNat) w[i.toNat]? 0).u && !ne) = true then UInt64.ofNat (i.toNat + 1) else 0 := by
    have : i + 1 = UInt64.ofNat (i.toNat + 1) := by rw [← UInt64.toNat_inj, add_nat _ _ (by simp; omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rfl
    rw [this]; cases (a.pass none (before w i.toNat) w[i.toNat]? 0).u <;> cases ne <;> rfl
  rw [cut, St.cut, ← hN]
  simp only [c2, show (256 : UInt64) = codeOf none from rfl, a2, hy]
  generalize (if ((a.pass none (before w i.toNat) w[i.toNat]? 0).u && !ne) = true then UInt64.ofNat (i.toNat + 1) else 0 : UInt64) = y
  obtain ⟨r0', b1, b2, b3, b4⟩ := behind_eq a1 hr none (before w i.toNat) w[i.toNat]? y
  rw [b4]
  obtain ⟨a', r', d1, d2, d3, d4⟩ := cutGo_eq ht j hj (j.toNat - i.toNat) N i 1 y _ _ _ _ _ (by omega) (by omega) b1 b3
  exact ⟨a', r', d1, d2.trans (clean_pass _ _ _ _ _), d3.trans b2, d4⟩
/-- the rest `B` that `cut` gets: the last m parts of `R`, or the whole repetition `R` -/
def RestOn (w : List UInt8) (ne : Bool) (m : UInt64) (R : St) (B : Rel) : Prop :=
  match ne with
  | false => m.toNat ≤ R.depth ∧ B = R.tailOn w m.toNat
  | true => (∃ f p, R = .star f p) ∧ B = R.on w
/-- **`cut`: the largest place where the part `A` can end, so that the rest `B` can still follow; 0 if there is none** -/
theorem cut_at {G s e w A R b B m} {za zr : UInt64} (ht : Text s 0 e w) (hA : Stands G A za.toNat) (hR : Stands G R zr.toNat) (far : zr.toNat + A.len ≤ za.toNat) (hb : G b) (ne : Bool) (hB : RestOn w ne m R B) (i j : UInt64) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ w.length) (hw : w.length < 2 ^ 39) :
    G (cut s e za zr (oneIf ne) m i j b).b ∧ (((cut s e za zr (oneIf ne) m i j b).k = 0 ∧ ∀ k, ¬ Split w ne (A.on w) B i.toNat j.toNat k) ∨
      ∃ k, (cut s e za zr (oneIf ne) m i j b).k.toNat = k + 1 ∧ Largest (Split w ne (A.on w) B i.toNat j.toNat) k) := by
  obtain ⟨pre, lr, post1, r0, h1, h2, h3, h4, h5⟩ := hR.opens b hb
  obtain ⟨pre2, la, post, a, k1, k2, k3, k4, _⟩ := hA.opens b hb
  have hsz := hR.size b hb
  have sr := hR.small; have sa := hA.small
  have lr1 := code_len _ _ h2; have lr2 := len_clean r0; rw [h3, len_clean] at lr2
  have la1 := code_len _ _ k2; have la2 := len_clean a; rw [k3, len_clean] at la2
  -- the part stands behind the rest
  obtain ⟨mid, hm⟩ : ∃ mid, pre2 = pre ++ (lr ++ mid) := by
    have e : (pre ++ lr) ++ post1 = pre2 ++ (la ++ post) := by rw [← k1, h1]; simp
    obtain ⟨t, h, _⟩ | ⟨t, h, _⟩ := List.append_eq_append_iff.1 e
    · exact ⟨t, by rw [h]; simp⟩
    · have := congrArg List.length h; simp only [List.length_append] at this
      have t0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [t0, List.append_nil] at h; exact ⟨[], by rw [← h]; simp⟩
  have two : Both pre mid post a r0 za zr b := ⟨⟨lr, la, by rw [k1, hm]; simp, h2, k2, h4, by rw [k4, hm]; simp; omega, by omega, by omega⟩, hsz⟩
  have back : ∀ a' r' b', Both pre mid post a' r' za zr b' → a'.clean = a.clean → r'.clean = r0.clean → G b' := by
    rintro a' r' b' ⟨⟨lr', la', q1, q2, q3, q4, q5, _⟩, _⟩ ha hr
    have g1 := h5 r' lr' q2 (hr.trans h3)
    obtain ⟨p3, l3, post3, a3, m1, m2, m3, m4, m5⟩ := hA.opens _ g1
    have la3 := code_len _ _ m2; have la4 := len_clean a3; rw [m3, len_clean] at la4
    have lr3 := code_len _ _ q2; have lr4 := len_clean r'; rw [hr, h3, len_clean] at lr4
    have e : post1 = mid ++ (la ++ post) := by
      have : pre ++ (lr ++ post1) = pre ++ (lr ++ (mid ++ (la ++ post))) := by rw [← h1, k1, hm]; simp
      exact List.append_cancel_left (List.append_cancel_left this)
    have e2 : (pre ++ (lr' ++ mid)) ++ (la ++ post) = p3 ++ (l3 ++ post3) := by rw [← m1, e]; simp
    obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [hm] at k4; simp only [List.length_append] at k4 ⊢; omega)
    obtain ⟨_, e5⟩ := List.append_inj e4 (by omega)
    have := m5 a' la' q3 (ha.trans k3)
    rw [q1, show pre ++ (lr' ++ (mid ++ (la' ++ post))) = (pre ++ (lr' ++ mid)) ++ (la' ++ post) by simp, e3, e5]; exact this
  have aon : a.on w = A.on w := by rw [← clean_on, k3, clean_on]
  cases ne with
  | false =>
    obtain ⟨hd, rfl⟩ := hB
    have hd' : m.toNat ≤ r0.depth := by rw [← depth_clean, h3, depth_clean]; exact hd
    have dl : ∀ t : St, t.depth ≤ t.len := by intro t; induction t <;> simp only [St.depth, St.len] <;> omega
    obtain ⟨a', r', d1, d2, d3, d4⟩ := cut_eq (ne := false) ht i j hij hj hw two (r := r0) (d := m.toNat) ⟨rfl, rfl, hd', by have := dl R; omega⟩
    refine ⟨back _ _ _ d1 d2 d3, ?_⟩
    rw [d4]
    have := cut_right w (by omega) false m.toNat i.toNat j.toNat hij hj a r0
    rw [aon, ← clean_tail w _ r0, h3, clean_tail] at this
    rcases this with ⟨h, h'⟩ | ⟨k, h, h', h''⟩
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨k, h, h', h''⟩
  | true =>
    obtain ⟨⟨f, p, rfl⟩, rfl⟩ := hB
    have : ∃ f' p', r0 = .star f' p' := by cases r0 <;> simp only [St.clean, reduceCtorEq] at h3; exact ⟨_, _, rfl⟩
    obtain ⟨f', p', rfl⟩ := this
    obtain ⟨a', r', d1, d2, d3, d4⟩ := cut_eq (ne := true) (m := m) ht i j hij hj hw two (r := .seq false 0 .empty (.star f' p')) (d := 1) ⟨rfl, false, f', p', rfl, rfl⟩
    refine ⟨back _ _ _ d1 d2 d3, ?_⟩
    rw [d4]
    have := cut_right w (by omega) true 1 i.toNat j.toNat hij hj a (.seq false 0 .empty (.star f' p'))
    simp only [tail_one] at this
    rw [aon, ← clean_on w (.star f' p'), h3, clean_on] at this
    rcases this with ⟨h, h'⟩ | ⟨k, h, h', h''⟩
    · exact .inl ⟨h, fun k hk => h' k ⟨hk.1, hk.2.1, fun _ => hk.2.2.1 rfl, hk.2.2.2⟩⟩
    · exact .inr ⟨k, h, ⟨h'.1, h'.2.1, fun _ => h'.2.2.1 trivial, h'.2.2.2⟩, fun l hl => h'' l ⟨hl.1, hl.2.1, fun _ => hl.2.2.1 rfl, hl.2.2.2⟩⟩
