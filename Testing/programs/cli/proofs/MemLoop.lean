-- uses: MemArr
/-! ### `for (k in a)`: the keys that a loop still has to come to stand behind the table -/
/-- inside of such a loop; ks: the keys that are still to come, the first one stands last -/
def Ctx.inner (c : Ctx) (ks : List Bytes) : Ctx := { c with hid := c.hid ++ (ks.map fun k => ⟨2 ^ 32 + (c.dep + 1), k, .none⟩).reverse, dep := c.dep + 1 }
theorem Ctx.f_inner (c : Ctx) (ks) : (c.inner ks).f = c.f := by rw [Ctx.f_eq, Ctx.f_eq]; rfl
/-- the table has other hidden elements -/
theorem State.hidden {c s st s' hd dp} {Z Z' : List (Six × Elt)} (S : State c s st) (T : Tabs c s st Z) (hh : s'.h = s.h) (ho : s'.o = s.o) (kv : Keep s.v s'.v 12 c.n) (low : ∀ j, j ≠ 13 → j < c.f - 1 → s'.at j = s.at j)
    (n13 : (s'.at 13).toNat = Z'.length ∧ Z'.length ≤ 50000) (de : (s'.at (c.f - 1)).toNat = dp ∧ dp < 50000 ∧ ∀ e ∈ hd, e.own ≤ 2 ^ 32 + dp)
    (P : sixes s'.v c.f Z'.length = Z'.map (·.1)) (Q : ∀ z ∈ Z', SixIs s z.1 z.2) (vis : (Z'.map (·.2)).filter (·.own < 2 ^ 32) = (Z.map (·.2)).filter (·.own < 2 ^ 32)) (hid : (Z'.map (·.2)).filter (2 ^ 32 ≤ ·.own) = hd) :
    State { c with hid := hd, dep := dp } s' st := by
  have L := S.laid; have fd := c.f_eq; have vf := L.few; have vs := L.vsize
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have rl : ∀ i, i < c.names.length → rel (Z'.map (·.2)) i = rel (Z.map (·.2)) i := by
    intro i hi
    have : ∀ T : List Elt, rel (T.filter (·.own < 2 ^ 32)) i = rel T i := fun T => by
      rw [rel_filter T i _ (fun _ => true) (fun e he => by simp [he]; omega)]; exact List.filter_eq_self.2 fun _ _ => rfl
    rw [← this, vis, this]
  exact (S.arr (s' := s') (Z := Z') (as := st.arrays) (hd := hd) (dp := dp) hh ho kv (low _ (by omega) (by omega)) (low _ (by omega) (by omega)) (fun k hk => low _ (by omega) (by omega))
    (fun j z j0 hz => .inl ⟨fun i hi => low _ (by omega) (by have := L.below hz; omega), rfl⟩) S.arrays.nf de n13 ⟨P, fun z hz => (Q z hz).heap hh fun j hj => low _ (by omega) (by omega)⟩
    (by rw [vis]; exact T.uniq) (fun i x i0 hx => (T.rels i x i0 hx).trans (rl i (L.below hx)).symm) hid).1
def loopSix (g l : UInt64) (r : Six) : Six := ⟨r.t - g + l, r.p, r.q, 1, 0, 0⟩
theorem sixes_last (v : Buf) (b n : Nat) : sixes v b (n + 1) = sixes v b n ++ [sixAt v (b + 6 * n)] := by rw [sixes_add]; rfl
theorem sub6 {j : UInt64} (h : 6 ≤ j.toNat) : (j - 6).toNat = j.toNat - 6 := sub_nat _ _ h
/-- Q: the elements in front of j, backwards -/
theorem snapE_eq {g l f e : UInt64} {G : Nat} : ∀ (Q : List (Six × Elt)) (n : Nat) (j t : UInt64) (v : Buf), Q.length < n → j.toNat = f.toNat + 6 * Q.length → j.toNat ≤ t.toNat → (∃ k, t.toNat + 6 * k = e.toNat) → e.toNat ≤ v.length → v.length < 2 ^ 32 →
    sixes v f.toNat Q.length = Q.reverse.map (·.1) → (∀ z ∈ Q, (z.1.t &&& 8589934591 == g) = decide (z.2.own = G)) → ∀ K : List Six, K = (Q.filter (fun z => decide (z.2.own = G))).map (fun z => loopSix g l z.1) →
    (snapE n g l f j t e v).ok ≠ 1 ∨ (snapE n g l f j t e v).ok = 1 ∧ (snapE n g l f j t e v).t.toNat = t.toNat + 6 * K.length ∧ (snapE n g l f j t e v).t.toNat ≤ e.toNat ∧ Keep v (snapE n g l f j t e v).v t.toNat e.toNat ∧ sixes (snapE n g l f j t e v).v t.toNat K.length = K
  | [], n + 1, j, t, v, _, hj, _, ⟨k, hk⟩, _, _, _, _, K, h => by
    subst h
    have : j = f := UInt64.toNat_inj.1 (by simpa using hj)
    rw [snapE, if_pos (by simpa using this)]; exact .inr ⟨rfl, rfl, by show t.toNat ≤ e.toNat; omega, Keep.refl _ _ _, rfl⟩
  | z :: Q, n + 1, j, t, v, hn, hj, jt, ⟨k, hk⟩, he, hv, P, O, K, h => by
    rw [List.length_cons] at hn hj
    have j6 := sub6 (j := j) (by omega)
    rw [snapE, if_neg (by simp only [beq_iff_eq]; intro e; rw [e] at hj; omega)]; dsimp only
    rw [List.length_cons, sixes_last, List.reverse_cons, List.map_append] at P
    obtain ⟨p1, p2⟩ := List.append_inj P (by rw [sixes_len]; simp)
    have p2 : sixAt v (j - 6).toNat = z.1 := by rw [j6, show j.toNat - 6 = f.toNat + 6 * Q.length by omega]; exact (List.cons.inj p2).1
    obtain ⟨g0, g1, g2, _⟩ := six_get v (j := j - 6) (by omega)
    have o : (owner v (j - 6) != g) = !decide (z.2.own = G) := by rw [owner, g0, p2]; show (!_) = _; rw [O z (by simp)]
    rw [o]; rw [List.filter_cons] at h
    by_cases q : z.2.own = G
    · rw [if_neg (by simpa using q)]
      rw [if_pos (by simpa using q)] at h
      by_cases rm : t < e
      rotate_left
      · rw [if_pos (by simpa using rm)]; exact .inl (by show (0 : UInt64) ≠ 1; decide)
      rw [if_neg (by simpa using rm)]; rw [lt64] at rm
      rw [g0, g1, g2, p2]
      obtain ⟨_, _, _, _, _, t6⟩ := add6 (j := t) (by omega)
      obtain ⟨k1, c1⟩ := six_eq v t (z.1.t - g + l) z.1.p z.1.q 1 0 0 (by omega) hv
      rcases snapE_eq (g := g) (l := l) (f := f) (e := e) Q n (j - 6) (t + 6) (six v t (z.1.t - g + l) z.1.p z.1.q 1 0 0) (by omega) (by omega) (by rw [t6]; omega) ⟨k - 1, by rw [t6]; omega⟩ (by rw [k1.1]; exact he) (by rw [k1.1]; exact hv)
        (by rw [sixes_keep _ _ fun k _ h2 => k1.2 k (.inl (by omega))]; exact p1) (fun y hy => O y (by simp [hy])) _ rfl with w | ⟨w1, w2, w3, w4, w5⟩
      · exact .inl w
      · rw [t6] at w2 w4 w5
        subst h
        refine .inr ⟨w1, by rw [w2, List.map_cons, List.length_cons]; omega, w3, k1.then w4 (by omega) (by omega), ?_⟩
        rw [List.map_cons, List.length_cons, sixes, w5, sixAt_keep fun k _ h2 => w4.2 k (.inl h2), c1]; rfl
    · rw [if_pos (by simpa using q)]
      rw [if_neg (by simpa using q)] at h
      exact snapE_eq (l := l) Q n (j - 6) t v (by omega) (by omega) (by omega) ⟨k, hk⟩ he hv p1 (fun y hy => O y (by simp [hy])) K h
theorem loopSix_is {s r e} {g l : UInt64} (R : SixIs s r e) (hg : e.own = g.toNat) (hl : 3 ≤ l.toNat ∧ l.toNat < 2 ^ 33) : SixIs s (loopSix g l r) ⟨l.toNat, e.key, .none⟩ := by
  refine ⟨hl, ?_, R.key, rfl⟩
  show r.t - g + l = tagIs l.toNat e.key
  rw [R.tag, hg, tagIs, tagIs, show g.toNat.toUInt64 = g by simp, show l.toNat.toUInt64 = l by simp, UInt64.add_comm g, UInt64.add_sub_cancel, UInt64.add_comm]
theorem snapR_eq {c s st x} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) : (snapR s g).e = 21 ∨ ((snapR s g).e = 1 ∧ getArray x st = .error .program) ∨ (snapR s g).e = 0 ∧ ∃ l, getArray x st = .ok (l, st) ∧ State (c.inner (l.map (·.1))) (snapR s g).s st := by
  have L := S.laid; have fd := c.f_eq; have vs := L.vsize; have vf := L.few
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have gl := L.below hx
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, t3⟩ := S.tabEnd T
  have ln := T.count.2
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have g3 : (g + 3).toNat = g.toNat + 3 := (add3 (t := g) (by omega)).2.2
  rw [snapR, isArr_eq S hx, getArray_eq]
  by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
  · rw [if_pos ar, if_pos (by decide), if_pos ar]; exact .inr (.inl ⟨rfl, rfl⟩)
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  rw [if_neg ar, if_neg (by decide), if_neg ar]; dsimp only
  have f1 : (bget s.v 14 - 1).toNat = c.f - 1 := by rw [sub_nat _ _ (by rw [t1]; simp only [UInt64.reduceToNat]; omega), t1]; rfl
  have de := S.arrays.deep
  rw [bget_at' s _ _ f1, hN]
  have d1 := (add3 (t := s.at (c.f - 1)) (by omega)).1
  generalize s.at (c.f - 1) + 1 = d at d1 ⊢
  by_cases dl : d < 50000
  rotate_left
  · rw [if_pos (by simpa using dl)]; exact .inl rfl
  rw [if_neg (by simpa using dl)]
  rw [lt64] at dl; simp only [UInt64.reduceToNat] at dl
  obtain ⟨O, hO, hO'⟩ : ∃ O : UInt64, 4294967296 = O ∧ O.toNat = 2 ^ 32 := ⟨4294967296, rfl, by decide +kernel⟩
  rw [hO]
  have l1 : (d + O).toNat = 2 ^ 32 + (c.dep + 1) := by rw [add_nat _ _ (by omega), d1, de.1, hO']; omega
  obtain ⟨E, hE, hE'⟩ : ∃ E : UInt64, 300000 = E ∧ E.toNat = 300000 := ⟨300000, rfl, by decide +kernel⟩
  rw [hE]
  have e1 : (bget s.v 14 + E).toNat = c.f + 300000 := by rw [add_nat _ _ (by omega), t1, hE']
  rcases snapE_eq (g := g + 3) (l := d + O) (f := bget s.v 14) (e := bget s.v 14 + E) (G := g.toNat + 3) Z.reverse N (_root_.tabEnd s.v) (_root_.tabEnd s.v) s.v (by rw [List.length_reverse]; omega) (by rw [t1, t2, List.length_reverse]) (Nat.le_refl _)
    ⟨50000 - Z.length, by omega⟩ (by omega) (by omega) (by rw [t1, List.length_reverse, List.reverse_reverse]; exact T.pairs.1) (fun z hz => by rw [(T.pairs.2 z (List.mem_reverse.1 hz)).owner, g3]) _ rfl with w | ⟨w1, w2, w3, w4, w5⟩
  · rw [if_pos (by simpa using w)]; exact .inl rfl
  rw [if_neg (by simpa using w1)]
  generalize snapE N (g + 3) (d + O) (bget s.v 14) (_root_.tabEnd s.v) (_root_.tabEnd s.v) (bget s.v 14 + E) s.v = r at w1 w2 w3 w4 w5 ⊢
  rw [List.length_map] at w2 w5
  rw [t2] at w2 w4 w5; rw [e1] at w3 w4
  right; right; refine ⟨rfl, _, rfl, ?_⟩
  let K : List (Six × Elt) := (Z.reverse.filter fun z => decide (z.2.own = g.toNat + 3)).map fun z => (loopSix (g + 3) (d + O) z.1, ⟨(d + O).toNat, z.2.key, .none⟩)
  have Kl : K.length = (Z.reverse.filter fun z => decide (z.2.own = g.toNat + 3)).length := List.length_map _
  have K2 : K.map (·.2) = ((((look st.arrays x).getD []).map (·.1)).map fun k => (⟨2 ^ 32 + (c.dep + 1), k, .none⟩ : Elt)).reverse := by
    rw [T.rels _ _ g0 hx, rel, List.map_map, List.map_map, (filter_pairs (s := s) Z (fun r => r.t &&& 8589934591 == g + 3) (fun e => decide (e.own = g.toNat + 3)) fun z hz => by rw [(T.pairs.2 z hz).owner, g3]).2.symm, List.map_map,
      ← List.map_reverse, List.filter_reverse, ← List.map_reverse, List.map_map, l1]; rfl
  have big : ∀ y ∈ K.map (·.2), y.own = 2 ^ 32 + (c.dep + 1) := by rw [K2]; intro y hy; obtain ⟨k, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy); rfl
  have k13 := bset_keep r.v 13 ((r.t - bget s.v 14) / 6)
  have kf := bset_keep (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) d
  have g13 : (bset r.v 13 ((r.t - bget s.v 14) / 6)).getD 13 0 = (r.t - bget s.v 14) / 6 := bset_get r.v 13 _ (by rw [w4.1]; simp only [UInt64.reduceToNat]; omega)
  have gf : (bset (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) d).getD (c.f - 1) 0 = d := by rw [← f1]; exact bset_get _ _ d (by rw [bset_len, w4.1, f1]; omega)
  rw [f1] at kf; simp only [UInt64.reduceToNat] at k13
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  refine S.hidden (Z' := Z ++ K) (s' := Mem.mk (bset (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) d) s.h s.o) T rfl rfl ⟨by rw [kf.1, k13.1, w4.1], fun j hj => by rw [kf.2 j (by omega), k13.2 j (by omega), w4.2 j (by omega)]⟩
    (fun j h1 h2 => by unfold Mem.at; rw [kf.2 j (by omega), k13.2 j (by omega), w4.2 j (by omega)]) ?_ ⟨by unfold Mem.at; rw [gf]; omega, by omega, ?_⟩ ?_ ?_ ?_ ?_
  · refine ⟨?_, by rw [List.length_append, Kl]; omega⟩
    unfold Mem.at; rw [kf.2 13 (by omega), g13]; exact div6 (by rw [w2, t1, List.length_append, Kl]; omega)
  · intro e he; rcases List.mem_append.1 he with he | he
    · have := de.2.2 e he; omega
    · have := big e (by rw [K2]; exact he); omega
  · show sixes (bset _ _ _) _ _ = _
    rw [sixes_keep _ _ fun k h1 _ => (kf.2 k (by omega)).trans (k13.2 k (by omega)), List.length_append, sixes_add, sixes_keep Z.length c.f fun k h1 h2 => w4.2 k (by omega), T.pairs.1, Kl, w5, List.map_append]
    congr 1; show _ = List.map _ (List.map _ _); rw [List.map_map]; rfl
  · intro z hz; rcases List.mem_append.1 hz with hz | hz
    · exact T.pairs.2 z hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
      exact loopSix_is (T.pairs.2 y (List.mem_reverse.1 y1)) (by rw [g3]; simpa using y2) (by omega)
  · rw [List.map_append, List.filter_append, (List.filter_eq_nil_iff (l := K.map (·.2))).2 fun y hy => by rw [big y hy]; simp, List.append_nil]
  · rw [List.map_append, List.filter_append, T.hid, (List.filter_eq_self (l := K.map (·.2))).2 fun y hy => by rw [big y hy]; simp, K2]
theorem lastG_eq {g f : UInt64} {G : Nat} {v : Buf} (hv : v.length < 2 ^ 32) : ∀ (Q : List (Six × Elt)) (n : Nat) (j : UInt64), Q.length < n → j.toNat = f.toNat + 6 * Q.length → j.toNat ≤ v.length →
    sixes v f.toNat Q.length = Q.reverse.map (·.1) → (∀ z ∈ Q, (z.1.t &&& 8589934591 == g) = decide (z.2.own = G)) →
    (∀ z ∈ Q, z.2.own ≠ G) ∧ lastG n g f j v = f ∨ ∃ B z A, Q = B ++ z :: A ∧ (∀ y ∈ B, y.2.own ≠ G) ∧ z.2.own = G ∧ (lastG n g f j v).toNat = f.toNat + 6 * A.length + 6
  | [], n + 1, j, _, hj, _, _, _ => by
    have : j = f := UInt64.toNat_inj.1 (by simpa using hj)
    rw [lastG, if_pos (by simpa using this)]; exact .inl ⟨fun _ h => absurd h (by simp), rfl⟩
  | z :: Q, n + 1, j, hn, hj, jv, P, O => by
    rw [List.length_cons] at hn hj
    have j6 := sub6 (j := j) (by omega)
    rw [lastG, if_neg (by simp only [beq_iff_eq]; intro e; rw [e] at hj; omega)]
    rw [List.length_cons, sixes_last, List.reverse_cons, List.map_append] at P
    obtain ⟨p1, p2⟩ := List.append_inj P (by rw [sixes_len]; simp)
    have p2 : sixAt v (j - 6).toNat = z.1 := by rw [j6, show j.toNat - 6 = f.toNat + 6 * Q.length by omega]; exact (List.cons.inj p2).1
    obtain ⟨g0, _⟩ := six_get v (j := j - 6) (by omega)
    rw [owner, g0, p2, O z (by simp)]
    by_cases q : z.2.own = G
    · rw [if_pos (by simpa using q)]; exact .inr ⟨[], z, Q, rfl, fun _ h => absurd h (by simp), q, by omega⟩
    · rw [if_neg (by simpa using q)]
      rcases lastG_eq hv Q n (j - 6) (by omega) (by omega) (by omega) p1 (fun y hy => O y (by simp [hy])) with ⟨h1, h2⟩ | ⟨B, y, A, e, h1, h2, h3⟩
      · exact .inl ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact q; exact h1 y hy, h2⟩
      · exact .inr ⟨z :: B, y, A, by rw [e]; rfl, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact q; exact h1 y hy, h2, h3⟩
/-- the cells that a loop works with -/
theorem loop_cells {c : Ctx} {s st ks Z} (S : State (c.inner ks) s st) (T : Tabs (c.inner ks) s st Z) : (bget s.v 14).toNat = c.f ∧ (_root_.tabEnd s.v).toNat = c.f + 6 * Z.length ∧ (bget s.v 14 - 1).toNat = c.f - 1 ∧ (s.at (c.f - 1)).toNat = c.dep + 1 ∧ c.dep + 1 < 50000 ∧
    (s.at (c.f - 1) + 4294967296).toNat = 2 ^ 32 + (c.dep + 1) ∧ (s.at (c.f - 1) - 1).toNat = c.dep ∧ Pairs s c.f Z := by
  have fd := c.f_eq
  obtain ⟨t1, t2, _⟩ := S.tabEnd T
  have de := S.arrays.deep; have P := T.pairs
  rw [Ctx.f_inner] at t1 t2 de P
  have d1 : (s.at (c.f - 1)).toNat = c.dep + 1 := de.1
  have d2 : c.dep + 1 < 50000 := de.2.1
  refine ⟨t1, t2, ?_, d1, d2, ?_, ?_, P⟩
  · rw [sub_nat _ _ (by rw [t1]; simp only [UInt64.reduceToNat]; omega), t1]; rfl
  · have : (4294967296 : UInt64).toNat = 2 ^ 32 := by decide +kernel
    rw [add_nat _ _ (by omega), d1, this]; omega
  · rw [sub_nat _ _ (by rw [d1]; simp only [UInt64.reduceToNat]; omega), d1]; rfl
theorem inner_hid (c : Ctx) (k : Bytes) (ks : List Bytes) : (c.inner (k :: ks)).hid = (c.inner ks).hid ++ [⟨2 ^ 32 + (c.dep + 1), k, .none⟩] := by
  show c.hid ++ _ = (c.hid ++ _) ++ _; rw [List.map_cons, List.reverse_cons, List.append_assoc]
/-- no key is left -/
theorem popR_none {c : Ctx} {s st x} (S : State (c.inner []) s st) (H : ∀ e ∈ c.hid, e.own ≤ 2 ^ 32 + c.dep) : (popR s x).e = 0 ∧ (popR s x).k = 0 ∧ State c (popR s x).s st := by
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, f1, d1, d2, l1, d0, P⟩ := loop_cells S T
  have L := S.laid; have fd := c.f_eq
  have vs : 12 + 3 * c.names.length + (c.r + 300001) < s.v.length := L.vsize
  have vf := L.few; have ln := T.count.2
  have nn : (c.inner []).n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [popR, bget_at' s _ _ f1, hN]; dsimp only
  have none' : ∀ z ∈ Z, z.2.own ≠ 2 ^ 32 + (c.dep + 1) := by
    intro z hz e
    have : z.2 ∈ (c.inner []).hid := by rw [← T.hid]; exact List.mem_filter.2 ⟨List.mem_map.2 ⟨z, hz, rfl⟩, by simp [e]⟩
    have := H z.2 (by simpa [Ctx.inner] using this); omega
  have la := lastG_eq (g := s.at (c.f - 1) + 4294967296) (f := bget s.v 14) (G := 2 ^ 32 + (c.dep + 1)) (v := s.v) (by omega) Z.reverse N (_root_.tabEnd s.v) (by rw [List.length_reverse]; omega) (by rw [t1, t2, List.length_reverse]) (by omega)
    (by rw [t1, List.length_reverse, List.reverse_reverse]; exact P.1) (fun z hz => by rw [(P.2 z (List.mem_reverse.1 hz)).owner, l1])
  rcases la with ⟨_, e⟩ | ⟨B, z, A, e, _, h2, _⟩
  rotate_left
  · exact absurd h2 (none' z (List.mem_reverse.1 (by rw [e]; simp)))
  rw [e, if_pos (by simp)]
  refine ⟨rfl, rfl, ?_⟩
  have kf := bset_keep s.v (bget s.v 14 - 1) (s.at (c.f - 1) - 1)
  have gf : (bset s.v (bget s.v 14 - 1) (s.at (c.f - 1) - 1)).getD (c.f - 1) 0 = s.at (c.f - 1) - 1 := by rw [← f1]; exact bset_get _ _ _ (by rw [f1]; omega)
  rw [f1] at kf
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [show c.names = _ from e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have R : State { c.inner [] with hid := c.hid, dep := c.dep } _ st := S.hidden (Z' := Z) (hd := c.hid) (dp := c.dep) (s' := Mem.mk (bset s.v (bget s.v 14 - 1) (s.at (c.f - 1) - 1)) s.h s.o) T rfl rfl ⟨kf.1, fun j hj => kf.2 j (by omega)⟩
    (fun j h1 h2 => by rw [Ctx.f_inner] at h2; exact kf.2 j (by omega)) ⟨(congrArg UInt64.toNat (kf.2 13 (by omega))).trans T.count.1, ln⟩
    (by rw [Ctx.f_inner]; exact ⟨(congrArg UInt64.toNat gf).trans d0, by omega, H⟩)
    (by rw [Ctx.f_inner]; exact (sixes_keep _ _ fun k h1 _ => kf.2 k (by omega)).trans P.1) P.2 rfl (by rw [T.hid]; simp [Ctx.inner])
  exact R
/-- the loop ends early -/
theorem unsnapR_eq {c : Ctx} {s st ks} (k : UInt64) (S : State (c.inner ks) s st) (H : ∀ e ∈ c.hid, e.own ≤ 2 ^ 32 + c.dep) : (unsnapR s k).e = 0 ∧ (unsnapR s k).k = k ∧ State c (unsnapR s k).s st := by
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, f1, d1, d2, l1, d0, P⟩ := loop_cells S T
  have L := S.laid; have fd := c.f_eq
  have vs : 12 + 3 * c.names.length + (c.r + 300001) < s.v.length := L.vsize
  have vf := L.few; have ln := T.count.2
  have nn : (c.inner ks).n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [unsnapR, bget_at' s _ _ f1, hN]
  refine ⟨rfl, rfl, ?_⟩
  let p : Elt → Bool := fun e => !decide (e.own = 2 ^ 32 + (c.dep + 1))
  obtain ⟨h1, h2⟩ := filter_pairs (s := s) Z (fun r => !(r.t &&& 8589934591 == s.at (c.f - 1) + 4294967296 && ((1 : UInt64) == 1 || equalAt s.h r.p r.q 0 0 == 1))) p (fun z hz => by
    rw [(P.2 z hz).owner, l1]; simp [p])
  obtain ⟨a1, a2, a3⟩ := cutE_eq (h := s.h) 1 (s.at (c.f - 1) + 4294967296) 0 0 (_root_.tabEnd s.v) (Z.map (·.1)) N (bget s.v 14) (bget s.v 14) s.v (by rw [List.length_map]; omega) (by rw [t1, t2, List.length_map]) (Nat.le_refl _) (by omega) (by omega)
    (by rw [t1, List.length_map]; exact P.1) _ rfl
  rw [h1, List.length_map] at a1 a3
  generalize cutE N 1 (s.at (c.f - 1) + 4294967296) 0 0 (bget s.v 14) (_root_.tabEnd s.v) (bget s.v 14) s.v s.h = r at a1 a2 a3 ⊢
  rw [t1] at a2 a3
  have le : (Z.filter fun z => p z.2).length ≤ Z.length := List.length_filter_le _ _
  have k13 := bset_keep r.v 13 ((r.t - bget s.v 14) / 6)
  have kf := bset_keep (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) (s.at (c.f - 1) - 1)
  have g13 : (bset r.v 13 ((r.t - bget s.v 14) / 6)).getD 13 0 = (r.t - bget s.v 14) / 6 := bset_get r.v 13 _ (by rw [a2.1]; simp only [UInt64.reduceToNat]; omega)
  have gf : (bset (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) (s.at (c.f - 1) - 1)).getD (c.f - 1) 0 = s.at (c.f - 1) - 1 := by rw [← f1]; exact bset_get _ _ _ (by rw [bset_len, a2.1, f1]; omega)
  rw [f1] at kf; simp only [UInt64.reduceToNat] at k13
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [show c.names = _ from e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have R : State { c.inner ks with hid := c.hid, dep := c.dep } _ st := S.hidden (Z' := Z.filter fun z => p z.2) (hd := c.hid) (dp := c.dep) (s' := Mem.mk (bset (bset r.v 13 ((r.t - bget s.v 14) / 6)) (bget s.v 14 - 1) (s.at (c.f - 1) - 1)) s.h s.o) T rfl rfl
    ⟨by rw [kf.1, k13.1, a2.1], fun j hj => by rw [kf.2 j (by omega), k13.2 j (by omega), a2.2 j (by omega)]⟩
    (fun j h1 h2 => by rw [Ctx.f_inner] at h2; exact ((kf.2 j (by omega)).trans (k13.2 j (by omega))).trans (a2.2 j (by omega)))
    ⟨(congrArg UInt64.toNat ((kf.2 13 (by omega)).trans g13)).trans (div6 a1), by omega⟩
    (by rw [Ctx.f_inner]; exact ⟨(congrArg UInt64.toNat gf).trans d0, by omega, H⟩)
    (by rw [Ctx.f_inner]; exact (sixes_keep _ _ fun k h1 _ => (kf.2 k (by omega)).trans (k13.2 k (by omega))).trans a3) (fun z hz => P.2 z (List.mem_filter.1 hz).1)
    (by
      rw [h2, List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      by_cases o : e.own < 2 ^ 32
      · have : ¬ e.own = 2 ^ 32 + (c.dep + 1) := by omega
        simp [p, this]
      · simp [o])
    (by
      rw [h2, List.filter_filter]
      have : ∀ e : Elt, (decide (2 ^ 32 ≤ e.own) && p e) = (p e && decide (2 ^ 32 ≤ e.own)) := fun e => Bool.and_comm _ _
      simp only [this]; rw [← List.filter_filter, T.hid]
      show List.filter p (c.hid ++ _) = _
      rw [List.filter_append, List.filter_eq_self.2 fun e he => by have := H e he; have : ¬ e.own = 2 ^ 32 + (c.dep + 1) := by omega
                                                                   simp [p, this],
        (List.filter_eq_nil_iff (l := (ks.map _).reverse)).2 fun e he => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he); simp [p], List.append_nil])
  exact R
/-- the next key -/
theorem popR_some {c : Ctx} {s st k ks x y} (S : State (c.inner (k :: ks)) s st) (hx : c.names[x.toNat]? = some y) : Sim (c.inner ks) (popR s x) (setVar y (.str k) st) (fun _ k _ _ _ => k = 1) := by
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, f1, d1, d2, l1, d0, P⟩ := loop_cells S T
  have L := S.laid; have fd := c.f_eq
  have vs : 12 + 3 * c.names.length + (c.r + 300001) < s.v.length := L.vsize
  have vf := L.few; have ln := T.count.2
  have nn : (c.inner (k :: ks)).n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [popR, bget_at' s _ _ f1, hN]; dsimp only
  have hidZ := T.hid
  rw [inner_hid] at hidZ
  have la := lastG_eq (g := s.at (c.f - 1) + 4294967296) (f := bget s.v 14) (G := 2 ^ 32 + (c.dep + 1)) (v := s.v) (by omega) Z.reverse N (_root_.tabEnd s.v) (by rw [List.length_reverse]; omega) (by rw [t1, t2, List.length_reverse]) (by omega)
    (by rw [t1, List.length_reverse, List.reverse_reverse]; exact P.1) (fun z hz => by rw [(P.2 z (List.mem_reverse.1 hz)).owner, l1])
  rcases la with ⟨h1, _⟩ | ⟨B, z, A, e, h1, h2, h3⟩
  · have : (⟨2 ^ 32 + (c.dep + 1), k, .none⟩ : Elt) ∈ (Z.map (·.2)).filter (2 ^ 32 ≤ ·.own) := by rw [hidZ]; simp
    obtain ⟨z, hz, e⟩ := List.mem_map.1 (List.mem_filter.1 this).1
    exact absurd (by rw [e]) (h1 z (List.mem_reverse.2 hz))
  have eZ : Z = A.reverse ++ z :: B.reverse := by have := congrArg List.reverse e; rw [List.reverse_reverse] at this; rw [this]; simp
  -- the hidden elements without the last one
  have hB : ∀ y ∈ B.reverse, y.2.own ≠ 2 ^ 32 + (c.dep + 1) := fun y hy => h1 y (List.mem_reverse.1 hy)
  have big : decide (2 ^ 32 ≤ z.2.own) = true := by rw [h2]; simp
  have sB : (B.reverse.map (·.2)).filter (2 ^ 32 ≤ ·.own) = [] ∧ z.2 = ⟨2 ^ 32 + (c.dep + 1), k, .none⟩ ∧ (A.reverse.map (·.2)).filter (2 ^ 32 ≤ ·.own) = (c.inner ks).hid := by
    rw [eZ, List.map_append, List.map_cons, List.filter_append, List.filter_cons, if_pos big] at hidZ
    generalize hW : (B.reverse.map (·.2)).filter (2 ^ 32 ≤ ·.own) = W at hidZ ⊢
    rcases List.eq_nil_or_concat W with rfl | ⟨W', w, rfl⟩
    · have := List.append_inj' hidZ rfl; exact ⟨rfl, (List.cons.inj this.2).1, this.1⟩
    · rw [List.concat_eq_append] at hidZ hW
      rw [show ∀ X : List Elt, X ++ z.2 :: (W' ++ [w]) = (X ++ z.2 :: W') ++ [w] from fun X => by simp] at hidZ
      have := (List.cons.inj (List.append_inj' hidZ rfl).2).1
      have mw : w ∈ (B.reverse.map (·.2)).filter (2 ^ 32 ≤ ·.own) := by rw [hW]; simp
      obtain ⟨u, hu, e⟩ := List.mem_map.1 (List.mem_filter.1 mw).1
      exact absurd (by rw [e, this]) (hB u hu)
  obtain ⟨sB, ez, sA⟩ := sB
  have zl : Z.length = A.reverse.length + 1 + B.reverse.length := by rw [eZ]; simp; omega
  rw [List.length_reverse, List.length_reverse] at zl
  have T' := T
  rw [eZ] at P
  obtain ⟨m1, m2, m3⟩ := P.mid
  rw [List.length_reverse] at m1 m2 m3
  rw [t1] at h3
  generalize lastG N (s.at (c.f - 1) + 4294967296) (bget s.v 14) (_root_.tabEnd s.v) s.v = j at h3 ⊢
  rw [if_neg (by simp only [beq_iff_eq]; intro e; rw [e] at h3; omega)]
  have j6 := sub6 (j := j) (by omega)
  obtain ⟨_, g1, g2, _⟩ := six_get s.v (j := j - 6) (by omega)
  have j5 : j - 5 = j - 6 + 1 := UInt64.toNat_inj.1 (by rw [(add3 (t := j - 6) (by omega)).1, j6, sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega)
  have j4 : j - 4 = j - 6 + 2 := UInt64.toNat_inj.1 (by rw [(add3 (t := j - 6) (by omega)).2.1, j6, sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega)
  have jj : (j - 6).toNat = c.f + 6 * A.length := by omega
  rw [j5, j4, g1, g2, jj, m1]
  -- what stands behind it moves forward
  have same : (B.reverse.map (·.1)).filter (fun r => !(r.t &&& 8589934591 == 0 && ((1 : UInt64) == 1 || equalAt s.h r.p r.q 0 0 == 1))) = B.reverse.map (·.1) := by
    refine List.filter_eq_self.2 fun r hr => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    have R := P.2 u (by simp only [List.mem_append, List.mem_cons]; exact .inr (.inr hu))
    rw [R.owner 0, decide_eq_false (by have := R.own.1; simp only [UInt64.reduceToNat]; omega)]; rfl
  obtain ⟨a1, a2, a3⟩ := cutE_eq (h := s.h) 1 0 0 0 (_root_.tabEnd s.v) (B.reverse.map (·.1)) N j (j - 6) s.v (by rw [List.length_map, List.length_reverse]; omega) (by rw [t2, List.length_map, List.length_reverse]; omega) (by omega) (by omega) (by omega)
    (by rw [show j.toNat = c.f + 6 * A.length + 6 from h3, List.length_map]; exact m3) _ same.symm
  rw [List.length_map, List.length_reverse] at a1 a3
  generalize cutE N 1 0 0 0 j (_root_.tabEnd s.v) (j - 6) s.v s.h = r at a1 a2 a3 ⊢
  rw [jj] at a1 a2 a3; rw [t2] at a2
  have k13 := bset_keep r.v 13 ((r.t - bget s.v 14) / 6)
  have g13 : (bset r.v 13 ((r.t - bget s.v 14) / 6)).getD 13 0 = (r.t - bget s.v 14) / 6 := bset_get r.v 13 _ (by rw [a2.1]; simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat] at k13
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [show c.names = _ from e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have S1 : State (c.inner ks) (Mem.mk (bset r.v 13 ((r.t - bget s.v 14) / 6)) s.h s.o) st := by
    suffices R : State { c.inner (k :: ks) with hid := (c.inner ks).hid, dep := c.dep + 1 } (Mem.mk (bset r.v 13 ((r.t - bget s.v 14) / 6)) s.h s.o) st from R
    refine S.hidden (Z' := A.reverse ++ B.reverse) (hd := (c.inner ks).hid) (dp := c.dep + 1) T rfl rfl ⟨by rw [k13.1, a2.1], fun j hj => by rw [k13.2 j (by omega), a2.2 j (by omega)]⟩
      (fun j h1 h2 => by rw [Ctx.f_inner] at h2; exact (k13.2 j (by omega)).trans (a2.2 j (by omega))) ⟨(congrArg UInt64.toNat g13).trans (div6 (by rw [a1, t1]; simp; omega)), by simp; omega⟩
      (by
        rw [Ctx.f_inner]
        refine ⟨(congrArg UInt64.toNat ((k13.2 (c.f - 1) (by omega)).trans (a2.2 (c.f - 1) (by omega)))).trans d1, d2, fun e he => ?_⟩
        exact S.arrays.deep.2.2 e (by rw [inner_hid]; exact List.mem_append_left _ he)) ?_ (fun w hw => P.2 w (by rcases List.mem_append.1 hw with h | h <;> simp only [List.mem_append, List.mem_cons]; exact .inl h; exact .inr (.inr h))) ?_ ?_
    · rw [Ctx.f_inner]
      refine (sixes_keep _ _ fun k h1 _ => k13.2 k (by omega)).trans ?_
      rw [List.length_append, List.length_reverse, List.length_reverse, sixes_add, sixes_keep A.length c.f fun k h1 h2 => a2.2 k (by omega), m2, a3, List.map_append]
    · rw [eZ, List.map_append, List.map_append, List.map_cons, List.filter_append, List.filter_append, List.filter_cons, if_neg (by rw [h2]; simp)]
    · rw [List.map_append, List.filter_append, sB, sA, List.append_nil]
  have R := P.2 z (by simp)
  have V : IsV (Mem.mk (bset r.v 13 ((r.t - bget s.v 14) / 6)) s.h s.o) 3 z.1.p z.1.q (.str k) := by
    have K := R.key; rw [ez] at K
    have c0 : ∀ j, j < 12 → (Mem.mk (bset r.v 13 ((r.t - bget s.v 14) / 6)) s.h s.o).at j = s.at j := fun j hj => (k13.2 j (by omega)).trans (a2.2 j (by omega))
    refine ⟨rfl, K.1, ?_⟩
    have := K.2; unfold Live Mem.lo Mem.p at *; rw [c0 0 (by omega), c0 1 (by omega), c0 7 (by omega), c0 8 (by omega)]; exact this
  have p := setV_eq (c := c.inner ks) S1 (show (c.inner ks).names[x.toNat]? = some y from hx) V
  generalize setV _ x 3 z.1.p z.1.q = u at p ⊢
  by_cases u0 : u.e = 0
  · rw [if_neg (by simpa using u0)]
    rcases p with p | p | p
    · rw [u0] at p; cases p
    · rw [u0] at p; cases p
    · cases h : setVar y (.str k) st with
      | error q => rw [h] at p; have p : Why u q := p; exact absurd p (by cases q <;> simp [Why, u0])
      | ok w => rw [h] at p; exact .inr (.inr ⟨rfl, p.2.1, rfl⟩)
  · rw [if_pos (by simpa using u0)]
    rcases p with p | p | p
    · exact .inl p
    · exact .inr (.inl p)
    · cases h : setVar y (.str k) st with
      | error q => rw [h] at p; exact .inr (.inr p)
      | ok w => rw [h] at p; exact absurd p.1 u0
