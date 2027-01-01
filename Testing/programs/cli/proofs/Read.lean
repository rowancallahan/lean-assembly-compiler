-- uses: Signs
/-! **`reads` in lib/Read.lean reads the pattern that `readPat` says**, and leaves its numbers in the buffer. -/
theorem rounds_room (n lo : Nat) (hi : Option Nat) : n ≤ roundsRoom n lo hi := by
  match hi with
  | none => simp only [roundsRoom]; omega
  | some 0 => simp only [roundsRoom]; omega
  | some (h + 1) =>
    simp only [roundsRoom]
    by_cases q : lo = 0
    · subst q; rw [Nat.zero_mul, Nat.sub_zero, Nat.add_mul, Nat.one_mul]; omega
    · have := Nat.mul_le_mul_right n (show 1 ≤ lo by omega); omega
/-- what is read stays: the pattern has room for its parts -/
theorem readPat_room (k : Kind) (ec f : Bool) (n : Nat) : ∀ (d s : Nat) (a p c : Pat) (l : List UInt8) (g : Pat) (l' : List UInt8), readPat k ec f n d s a p c l = some (g, l') → room a + room p + room c ≤ room g := by
  induction n with
  | zero => intro d s a p c l g l' h; simp [readPat] at h
  | succ n ih =>
    intro d s a p c l g l' h
    rw [readPat] at h
    cases q : sign' k ec f d s l with
    | none => rw [q] at h; simp at h
    | some o =>
      obtain ⟨o, l1⟩ := o
      rw [q] at h
      cases o with
      | stop => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp only [room]; omega
      | closes => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp only [room]; omega
      | bar => have := ih _ _ _ _ _ _ _ _ h; simp only [room] at this; omega
      | times lo hi => have := ih _ _ _ _ _ _ _ _ h; rw [room_rep] at this; have := rounds_room (room c) lo hi; omega
      | one q => have := ih _ _ _ _ _ _ _ _ h; simp only [room] at this; omega
      | hat => have := ih _ _ _ _ _ _ _ _ h; simp only [room] at this; omega
      | opens =>
        simp only at h
        cases q1 : readPat k ec f n (d + 1) 2 .nothing .empty .empty l1 with
        | none => rw [q1] at h; simp at h
        | some g1 => rw [q1] at h; have := ih _ _ _ _ _ _ _ _ h; cases ec <;> simp [room] at this <;> omega
/-- the numbers of the pattern `p` -/
def Num (p : Pat) (l : Buf) : Prop := Code p.build l ∧ l.length + 4 = room p
theorem Num.seq {p q lp lq b} {i : UInt64} {pre : Buf} (h : Num p lp) (h' : Num q lq) (hb : b = pre ++ lp ++ lq) (hi : i.toNat = pre.length + lp.length) (hl : b.length < 2 ^ 60) : ∃ l, Num (.seq p q) l ∧ after i b = pre ++ l := by
  subst hb; simp only [List.length_append] at hl
  obtain ⟨l, h1, h2, h3⟩ := Has.after ⟨lp, lq, h.1, h'.1, rfl, rfl, rfl⟩ hi (by omega)
  exact ⟨l, ⟨h1, by rw [h2, room]; have := h.2; have := h'.2; omega⟩, h3⟩
theorem Num.alt {p q lp lq b} {i : UInt64} {pre : Buf} (h : Num p lp) (h' : Num q lq) (hb : b = pre ++ lp ++ lq) (hi : i.toNat = pre.length + lp.length) (hl : b.length < 2 ^ 60) : ∃ l, Num (.alt p q) l ∧ orElse i b = pre ++ l := by
  subst hb; simp only [List.length_append] at hl
  obtain ⟨l, h1, h2, h3⟩ := Has.orElse ⟨lp, lq, h.1, h'.1, rfl, rfl, rfl⟩ hi (by omega)
  exact ⟨l, ⟨h1, by rw [h2, room]; have := h.2; have := h'.2; omega⟩, h3⟩
theorem num_mark (n : Nat) (h : 0 < n ∧ n < 2 ^ 32) : Num (.mark n) [0, 0, 0, UInt64.ofNat (n * 256 + 48), 5] := ⟨⟨h, rfl⟩, rfl⟩
theorem num_empty : Num .empty [6] := ⟨rfl, rfl⟩
theorem num_nothing : Num .nothing [7] := ⟨rfl, rfl⟩
/-- the answer of `reads`: it is as the spec says, or the pattern takes too much room -/
def Got (x : List UInt8) (e : UInt64) (r : List UInt8) (n D M Z : Nat) (pre : Buf) (q : Cur) : Option (Pat × List UInt8) → Prop
  | none => q.i = 0
  | some (g, l') => q.i = 0 ∧ Z < pre.length + room g ∨
      q.i ≠ 0 ∧ Within x q.i e l' r ∧ l'.length ≤ n ∧ q.b.length + 32 * l'.length + 16 * D ≤ M + 8 ∧ ∃ lg, Num g lg ∧ q.b = pre ++ lg
theorem Got.mono {x e r n m D M Z pre q o} (h : Got x e r n D M Z pre q o) (hn : n ≤ m) : Got x e r m D M Z pre q o := by
  rcases o with _ | ⟨g, l'⟩
  · exact h
  · exact h.imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, Nat.le_trans h3 hn, h4⟩
/-- nano gave up because of the room, so the spec must say that it is too much -/
theorem Got.big {x e r n D M Z pre o} {b : Buf} (h : ∀ g l', o = some (g, l') → Z < pre.length + room g) : Got x e r n D M Z pre { b := b, i := 0 } o := by
  rcases o with _ | ⟨g, l'⟩
  · exact rfl
  · exact .inl ⟨rfl, h g l' rfl⟩
theorem reads_eq {x e r} {M : Nat} {z : UInt64} (hM : z.toNat + 2 ^ 38 ≤ M ∧ M ≤ 2 ^ 57) (ec f : Bool) (k : Kind) (n : Nat) : ∀ (m : Nat) (d s i p q : UInt64) (D : Nat) (A P C : Pat) (l : List UInt8) (pre la lp lc b : Buf), Within x i e l r → l.length < n → l.length < m → d.toNat = D → D + l.length ≤ 2 ^ 32 →
    Num A la → Num P lp → Num C lc → b = pre ++ la ++ lp ++ lc → p.toNat = pre.length + la.length → q.toNat = pre.length + la.length + lp.length → b.length + 32 * l.length + 16 * D ≤ M → z.toNat ≤ pre.length + 65536 →
    Got x e r l.length D M z.toNat pre (reads n x k.code (oneIf ec) (oneIf f) z d s p q i e b) (readPat k ec f m D s.toNat A P C l) := by
  induction n with
  | zero => intro m d s i p q D A P C l pre la lp lc b _ h; omega
  | succ n ih =>
    intro m d s i p q D A P C l pre la lp lc b w hn hm hd hD nA nP nC hb hp hq hs hz0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hg := sign_eq ec f k d s D (by rw [← hd, ← UInt64.toNat_inj]; rfl) w (Nat.le_refl _)
    have hbl : b.length = pre.length + la.length + lp.length + lc.length := by rw [hb]; simp; omega
    have room3 := fun d s a p c l => readPat_room k ec f m d s a p c l
    rw [readPat]
    simp only [reads]
    generalize sign x k.code (oneIf ec) d s i e = g at hg ⊢
    have hx := w.seg.le
    -- the last character joins what stands before it
    obtain ⟨l2, nS, hS⟩ := nP.seq nC (pre := pre ++ la) (by rw [hb]) (by simp; omega) (show b.length < 2 ^ 60 by omega)
    have hSl : (after q b).length = pre.length + la.length + l2.length := by rw [hS]; simp; omega
    have l2l : l2.length = lp.length + lc.length + 4 := by have h1 := nS.2; have h2 := nP.2; have h3 := nC.2; rw [room] at h1; omega
    have hSs : (bsize (after q b)).toNat = pre.length + la.length + l2.length := by rw [size_at _ (by omega), hSl]
    obtain ⟨l3, nO, hO⟩ := nA.alt nS (pre := pre) (by rw [hS]) hp (show (after q b).length < 2 ^ 60 by omega)
    have l3l : l3.length = la.length + l2.length + 4 := by have h1 := nO.2; have h2 := nA.2; have h3 := nS.2; rw [room] at h1; omega
    cases ho : sign' k ec f D s.toNat l with
    | none =>
      rw [ho] at hg; simp only
      rcases hg with hg | ⟨h1, h2⟩
      · rw [if_pos (by rw [hg]; rfl)]; exact rfl
      · rw [h1]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        rw [h1] at h2
        have := h2 (after q b) (by omega)
        simp only [this, beq_self_eq_true, if_true]; exact rfl
    | some o =>
      obtain ⟨o, l1⟩ := o
      rw [ho] at hg
      cases o with
      | stop =>
        obtain ⟨w1, h1, h2, h3⟩ := hg
        rw [h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), hO]
        exact .inr ⟨h2, w1, h3, by simp; omega, l3, nO, rfl⟩
      | closes =>
        obtain ⟨w1, h1, h2, h3⟩ := hg
        rw [h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), hO]
        exact .inr ⟨h2, w1, by omega, by simp; omega, l3, nO, rfl⟩
      | bar =>
        obtain ⟨w1, h1, h3⟩ := hg
        rw [h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), hO]
        have hz : (bsize (pre ++ l3)).toNat = pre.length + l3.length := by rw [size_at _ (by simp; omega)]; simp
        have := ih m d 2 g.to (bsize (pre ++ l3)) (bsize (pre ++ l3) + 1) D _ _ _ l1 pre l3 [6] [6] (bpush (bpush (pre ++ l3) 6) 6) w1 (by omega) (by omega) hd (by omega) nO num_empty num_empty
          (by simp [bpush]) hz (by rw [add_nat _ _ (by simp; omega), hz]; rfl) (by simp [bpush]; omega) (by first | omega | (simp; omega))
        exact this.mono (by omega)
      | times lo hi =>
        obtain ⟨w1, h1, h3⟩ := hg
        have c4 := nC.2
        rcases h1 with ⟨h1, rfl, rfl⟩ | ⟨h1, h2⟩
        · rw [h1, if_neg (by decide), if_pos (by decide)]
          have nR : Num (.rep C 0 none) (lc ++ [0, 0, 4]) := ⟨⟨lc, rfl, nC.1⟩, by simp [room]; omega⟩
          have := ih m d 0 g.to p q D A P _ l1 pre la lp _ (loose 2 b) w1 (by omega) (by omega) hd (by omega) nA nP nR (by rw [hb]; simp [loose, bpush]) hp hq (by rw [show loose 2 b = b ++ [0, 0, 4] from by simp [loose, bpush]]; simp; omega) (by first | omega | (simp; omega))
          exact this.mono (by omega)
        · rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
          have hz : (bsize b - q).toNat = lc.length := by rw [sub_nat _ _ (by rw [size_at _ (by omega)]; omega), size_at _ (by omega)]; omega
          have bigger : z.toNat < q.toNat + roundsRoom (lc.length + 4) lo hi → ∀ g' l', readPat k ec f m D 0 A P (.rep C lo hi) l1 = some (g', l') → z.toNat < pre.length + room g' := by
            intro h g' l' hr
            have h5 := room3 _ _ _ _ _ _ _ _ hr; rw [room_rep, ← c4] at h5
            have := nA.2; have := nP.2; omega
          by_cases q1 : 65536 < lc.length
          · rw [if_pos (by rw [Bool.or_eq_true, decide_eq_true_eq, lt64, hz]; exact .inl q1)]
            exact Got.big (bigger (by have := rounds_room (lc.length + 4) lo hi; omega))
          · have h4 : (bsize b - q + 4).toNat = lc.length + 4 := by rw [add_nat _ _ (by simp; omega), hz]; rfl
            obtain ⟨t1, t2⟩ := timesLen_eq h2 (bsize b - q + 4) (by omega)
            rw [h4] at t1 t2
            have t3 : (q + timesLen (bsize b - q + 4) g.a g.c).toNat = q.toNat + roundsRoom (lc.length + 4) lo hi := by rw [add_nat _ _ (by omega), t1]
            by_cases q2 : z.toNat < q.toNat + roundsRoom (lc.length + 4) lo hi
            · rw [if_pos (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt64, lt64, t3]; exact .inr q2)]
              exact Got.big (bigger q2)
            · rw [if_neg (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt64, lt64, hz, t3]; intro h; exact h.elim q1 q2)]
              obtain ⟨lr, r1, r2, r3⟩ := repeated_eq (pre := pre ++ la ++ lp) (b := b) (p := q) ⟨lc, nC.1, rfl, by rw [hb]⟩ (by simp; omega) h2 (by omega) (by simp; omega)
              have r4 := rounds_room (lc.length + 4) lo hi
              have nR : Num (.rep C lo hi) lr := ⟨r1, by rw [r2, room_rep, ← c4]; omega⟩
              have := ih m d 0 g.to p q D A P _ l1 pre la lp lr _ w1 (by omega) (by omega) hd (by omega) nA nP nR r3 hp hq (by rw [r3]; simp; omega) (by first | omega | (simp; omega))
              exact this.mono (by omega)
      | one Q =>
        obtain ⟨h1, h2, h3, h9, h4⟩ := hg
        obtain ⟨c, j, lq, a1, a2, a3, a4, a5, a6⟩ := h4 (after q b) (by omega)
        have ne : ∀ k : UInt64, k.toNat ≤ 6 → (g.t == k) = false := fun k hk => by rw [beq_eq_false_iff_ne]; intro h; rw [h] at h1; omega
        rw [ne 0 (by decide), ne 5 (by decide), ne 6 (by decide), ne 1 (by decide), ne 3 (by decide), ne 4 (by decide), ne 2 (by decide)]
        simp only [Bool.or_false, Bool.false_eq_true, if_false, a1, beq_eq_false_iff_ne.2 a2]
        have h5 : (g.t == 10 && g.a == 1) = false := by rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h2 h
        rw [h5]; simp only [Bool.false_eq_true, if_false]
        have lq9 : lq.length ≤ 5 := by omega
        have := ih m d 0 j p (bsize (after q b)) D A _ Q l1 pre la l2 lq c a3 (by omega) (by omega) hd (by omega) nA nS ⟨a4, a5⟩ (by rw [a6, hS]) hp hSs (by rw [a6, List.length_append, hSl]; omega) (by first | omega | (simp; omega))
        exact this.mono (by omega)
      | hat =>
        obtain ⟨w1, h1, h2, h3, h4⟩ := hg
        rw [h1, h2]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
        have ha : atom x (oneIf ec) (oneIf f) 10 1 g.c g.to e (after q b) = { b := after q b ++ [0, 0, 0, 1, 5], i := g.to } := by simp [atom, small, bpush]
        simp only [ha, beq_eq_false_iff_ne.2 h3, Bool.false_eq_true, if_false]
        rw [if_pos (by decide)]
        have := ih m d 1 g.to p (bsize (after q b)) D A _ .atStart l1 pre la l2 [0, 0, 0, 1, 5] (after q b ++ [0, 0, 0, 1, 5]) w1 (by omega) (by omega) hd (by omega) nA nS ⟨fine_place.2.2.2.2.1, rfl⟩ (by rw [hS]) hp hSs (by rw [List.length_append, hSl]; simp; omega) (by first | omega | (simp; omega))
        exact this.mono (by omega)
      | opens =>
        obtain ⟨w1, h1, h3⟩ := hg
        rw [h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        show Got x e r l.length D M z.toNat pre _ (match readPat k ec f m (D + 1) 2 .nothing .empty .empty l1 with | none => none | some (g, l) => readPat k ec f m D 0 A (.seq P C) (if ec then .seq (.mark (l1.length + 1)) g else g) l)
        cases ec with
        | false =>
          rw [if_pos (by decide)]
          simp only [Bool.false_eq_true, if_false]
          have e1 : (bsize (after q b) + 1).toNat = (after q b).length + 1 := by rw [add_nat _ _ (by simp; omega), hSs, hSl]; rfl
          have e2 : (bsize (after q b) + 2).toNat = (after q b).length + 1 + 1 := by rw [add_nat _ _ (by simp; omega), hSs, hSl]; rfl
          have inner := ih m (d + 1) 2 g.to (bsize (after q b) + 1) (bsize (after q b) + 2) (D + 1) _ _ _ l1 (after q b) [7] [6] [6] (bpush (bpush (bpush (after q b) 7) 6) 6) w1 (by omega) (by omega)
            (by rw [add_nat _ _ (by simp; omega), hd]; rfl) (by omega) num_nothing num_empty num_empty (by simp [bpush]) e1 e2 (by simp [bpush]; omega) (by first | omega | (simp; omega))
          rw [show (2 : UInt64).toNat = 2 from rfl] at inner
          cases q1 : readPat k false f m (D + 1) 2 .nothing .empty .empty l1 with
          | none => rw [q1] at inner; have inner : _ = _ := inner; simp only [inner, beq_self_eq_true, if_true]; exact rfl
          | some g1 =>
            obtain ⟨g1, l4⟩ := g1
            rw [q1] at inner; simp only
            rcases inner with ⟨i1, i2⟩ | ⟨i1, i2, i3, i4, lg, i5, i6⟩
            · simp only [i1, beq_self_eq_true, if_true]
              refine Got.big fun g' l' hr => ?_
              have h5 := room3 _ _ _ _ _ _ _ _ hr
              have := nA.2; have := nS.2; omega
            · simp only [beq_eq_false_iff_ne.2 i1, Bool.false_eq_true, if_false]
              have := ih m d 0 _ p (bsize (after q b)) D A _ g1 l4 pre la l2 lg (reads n x k.code (oneIf false) (oneIf f) z (d + 1) 2 (bsize (after q b) + 1) (bsize (after q b) + 2) g.to e (bpush (bpush (bpush (after q b) 7) 6) 6)).b i2 (by omega) (by omega) hd (by omega) nA nS i5 (by rw [i6, hS]) hp hSs (by omega) (by first | omega | (simp; omega))
              exact this.mono (by omega)
        | true =>
          rw [if_neg (by decide)]
          simp only [if_true]
          have w1s := w1.seg.le
          have h64 : ((l1.length + 1) * 256 + 48) < 2 ^ 64 := by omega
          have tag : (e - g.to) * 256 + 304 = UInt64.ofNat ((l1.length + 1) * 256 + 48) := by
            rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64, add_nat _ _ (by rw [UInt64.toNat_mul, w1.seg.size]; simp; omega), UInt64.toNat_mul, w1.seg.size]; simp; omega
          have nM := num_mark (l1.length + 1) (by omega)
          rw [tag, show small (UInt64.ofNat ((l1.length + 1) * 256 + 48)) 5 (after q b) = after q b ++ [0, 0, 0, UInt64.ofNat ((l1.length + 1) * 256 + 48), 5] by simp [small, bpush]]
          generalize hT : UInt64.ofNat ((l1.length + 1) * 256 + 48) = T at *
          have aL : (after q b ++ [0, 0, 0, T, 5]).length = (after q b).length + 5 := by simp
          have e0 : (bsize (after q b) + 5).toNat = (after q b).length + 5 := by rw [add_nat _ _ (by simp; omega), hSs, hSl]; rfl
          have e1 : (bsize (after q b) + 6).toNat = (after q b ++ [0, 0, 0, T, 5]).length + 1 := by rw [add_nat _ _ (by simp; omega), hSs, aL, hSl]; rfl
          have e2 : (bsize (after q b) + 7).toNat = (after q b ++ [0, 0, 0, T, 5]).length + 1 + 1 := by rw [add_nat _ _ (by simp; omega), hSs, aL, hSl]; rfl
          have inner := ih m (d + 1) 2 g.to (bsize (after q b) + 6) (bsize (after q b) + 7) (D + 1) _ _ _ l1 (after q b ++ [0, 0, 0, T, 5]) [7] [6] [6] (bpush (bpush (bpush (after q b ++ [0, 0, 0, T, 5]) 7) 6) 6) w1 (by omega) (by omega)
            (by rw [add_nat _ _ (by simp; omega), hd]; rfl) (by omega) num_nothing num_empty num_empty (by simp [bpush]) e1 e2 (by simp [bpush]; omega) (by first | omega | (simp; omega))
          rw [show (2 : UInt64).toNat = 2 from rfl] at inner
          cases q1 : readPat k true f m (D + 1) 2 .nothing .empty .empty l1 with
          | none => rw [q1] at inner; have inner : _ = _ := inner; simp only [inner, beq_self_eq_true, if_true]; exact rfl
          | some g1 =>
            obtain ⟨g1, l4⟩ := g1
            rw [q1] at inner; simp only
            rcases inner with ⟨i1, i2⟩ | ⟨i1, i2, i3, i4, lg, i5, i6⟩
            · simp only [i1, beq_self_eq_true, if_true]
              refine Got.big fun g' l' hr => ?_
              have h5 := room3 _ _ _ _ _ _ _ _ hr
              have := nA.2; have := nS.2; simp only [room] at h5 this; omega
            · simp only [beq_eq_false_iff_ne.2 i1, Bool.false_eq_true, if_false]
              generalize reads n x k.code (oneIf true) (oneIf f) z (d + 1) 2 (bsize (after q b) + 6) (bsize (after q b) + 7) g.to e (bpush (bpush (bpush (after q b ++ [0, 0, 0, T, 5]) 7) 6) 6) = u at *
              have ul := congrArg List.length i6; rw [List.length_append, aL] at ul
              obtain ⟨lm, m1, m2⟩ := nM.seq i5 i6 (by rw [e0]; simp) (by omega)
              have ml : (after (bsize (after q b) + 5) u.b).length = u.b.length + 4 := by simp [after, bpush]
              have := ih m d 0 _ p (bsize (after q b)) D A _ (.seq (.mark (l1.length + 1)) g1) l4 pre la l2 lm (after (bsize (after q b) + 5) u.b) i2 (by omega) (by omega) hd (by omega) nA nS m1 (by rw [m2, hS]) hp hSs (by omega) (by first | omega | (simp; omega))
              exact this.mono (by omega)
