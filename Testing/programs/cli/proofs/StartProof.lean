-- uses: FileProof AllOpts Say
/-! ### The start: the values of the options -/
mutual
/-- another heap that has the same constants, and more names -/
theorem IsE.other {names names' : List Bytes} {h h' T : Buf} (hs : ∀ a b w, Str h a b w → Str h' a b w) (hn : ∀ (i : Nat) x, names[i]? = some x → names'[i]? = some x) : ∀ (e : Expr) (k : UInt64), IsE names h T e k → IsE names' h' T e k
  | .num _, _, p => by rw [IsE] at p ⊢; exact p
  | .str _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, hs _ _ _ q⟩
  | .name _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, hn _ _ q⟩
  | .field e, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, IsE.other hs hn e _ q⟩
  | .assign _ x e, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, p, q, r⟩ := p; exact ⟨a, b, p, IsE.other hs hn x _ q, IsE.other hs hn e _ r⟩
  | .incr _ _ x, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, p, q, r⟩ := p; exact ⟨a, b, p, IsE.other hs hn x _ q, r⟩
  | .cond c a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, s⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn c _ q, IsE.other hs hn a _ r, IsE.other hs hn b _ s⟩
  | .or a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
  | .and a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
  | .not a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q⟩
  | .cmp _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
  | .cat a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
  | .calc' _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
  | .neg a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q⟩
  | .pos a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q⟩
  | .paren a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p, IsE.other hs hn a _ q⟩
  | .call _ l, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, ar, s⟩ := p; exact ⟨i, j, m, p, q, r, ar, IsL.other hs hn l _ s⟩
  | .ere _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, s, p, q, r⟩ := p; exact ⟨a, b, d, s, p, hs _ _ _ q, r⟩
  | .index _ l, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, s⟩ := p; exact ⟨i, j, m, p, hn _ _ q, IsL.other hs hn l _ r, s⟩
  | .isIn l _, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, s⟩ := p; exact ⟨i, j, m, p, hn _ _ q, IsL.other hs hn l _ r, s⟩
  | .fits _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p, IsE.other hs hn a _ q, IsE.other hs hn b _ r⟩
theorem IsL.other {names names' : List Bytes} {h h' T : Buf} (hs : ∀ a b w, Str h a b w → Str h' a b w) (hn : ∀ (i : Nat) x, names[i]? = some x → names'[i]? = some x) : ∀ (l : List Expr) (k : UInt64), IsL names h T l k → IsL names' h' T l k
  | [], _, p => by rw [IsL] at p ⊢; exact p
  | e :: l, _, p => by rw [IsL] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p, q, IsE.other hs hn e _ r, IsL.other hs hn l _ s⟩
end
section
variable {names names' : List Bytes} {h h' T : Buf} (hs : ∀ a b w, Str h a b w → Str h' a b w) (hn : ∀ (i : Nat) x, names[i]? = some x → names'[i]? = some x)
include hs hn
mutual
theorem IsS.other : ∀ (s : Stmt) (k : UInt64), IsS names h T s k → IsS names' h' T s k
  | .print es, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, q.other hs hn⟩
  | .expr e, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, q.other hs hn⟩
  | .block l, k, p => by rw [IsS] at p ⊢; exact IsB.other l k p
  | .ite c x y, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p, q.other hs hn, IsS.other x _ r, IsS.other y _ s⟩
  | .loop c x y, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p, q.other hs hn, IsS.other x _ r, IsS.other y _ s⟩
  | .doWhile x c, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p, IsS.other x _ q, r.other hs hn⟩
  | .brk, _, p => by rw [IsS] at p ⊢; exact p
  | .cont, _, p => by rw [IsS] at p ⊢; exact p
  | .next, _, p => by rw [IsS] at p ⊢; exact p
  | .exit none, _, p => by rw [IsS] at p ⊢; exact p
  | .exit (some e), _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p, q.other hs hn⟩
  | .printf es, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p, q.other hs hn, r⟩
  | .forIn _ _ b, _, p => by rw [IsS] at p ⊢; obtain ⟨i, j, d, p, q, r, s⟩ := p; exact ⟨i, j, d, p, hn _ _ q, hn _ _ r, IsS.other b _ s⟩
  | .delete _ none, _, p => by rw [IsS] at p ⊢; obtain ⟨i, j, d, p, q, r⟩ := p; exact ⟨i, j, d, p, hn _ _ q, r.other hs hn⟩
  | .delete _ (some _), _, p => by rw [IsS] at p ⊢; obtain ⟨i, j, d, p, q, r, s⟩ := p; exact ⟨i, j, d, p, hn _ _ q, r.other hs hn, s⟩
theorem IsB.other : ∀ (l : List Stmt) (k : UInt64), IsB names h T l k → IsB names' h' T l k
  | [], _, p => by rw [IsB] at p ⊢; exact p
  | x :: l, _, p => by rw [IsB] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p, IsS.other x _ q, IsB.other l _ r⟩
end
theorem RulesIn.other : ∀ {rs : List Rule} {l}, RulesIn names h T rs l → RulesIn names' h' T rs l
  | [], _, p => p
  | r :: _, _, ⟨c, a, b, k, l', e, ⟨p1, p2⟩, q⟩ => by
    refine ⟨c, a, b, k, l', e, ⟨p1.other hs hn, ?_⟩, RulesIn.other q⟩
    cases hw : r.when' <;> rw [hw] at p2
    · exact p2
    · exact p2
    · exact p2
    · exact ⟨p2.1, p2.2.other hs hn⟩
    · exact ⟨p2.1, p2.2.1.other hs hn, p2.2.2.other hs hn⟩
end
/-- the names of the program and their first values; the texts end at t -/
structure Vals (h v nm : Buf) (t : UInt64) (own : List Bytes) (vs : List (Bytes × Val)) : Prop where
  size : h.length = 2000000
  up : t.toNat ≤ 2000000
  names : Names own h nm t.toNat
  few : nm.length ≤ 2000002
  cells : v.length = 12 + 3 * (12 + own.length)
  low : ∀ j, j < 15 → v.getD j 0 = 0
  known : ∀ (i : Nat) x, 0 < i → (ownVars ++ own)[i]? = some x → (look vs x).isSome = decide (v.getD (12 + 3 * i) 0 ≠ 0)
  base : ∀ (i : Nat) x, 0 < i → i < 12 → ownVars[i]? = some x → (look vs x).isSome = true
  vars : ∀ (i : Nat) x, 0 < i → (ownVars ++ own)[i]? = some x → VarR True h (fun _ b => b.toNat ≤ t.toNat) (v.getD (12 + 3 * i) 0) (v.getD (12 + 3 * i + 1) 0) (v.getD (12 + 3 * i + 2) 0) ((look vs x).getD .none)
/-- a name gets a text -/
theorem Vals.set {h h' v nm t u own vs} (V : Vals h v nm t own vs) (k : Keep h h' t.toNat u.toNat) (up : t.toNat ≤ u.toNat) (hu : u.toNat ≤ 2000000) {i : UInt64} {n : Nat} {x c e y} (hi : i.toNat = 12 + 3 * n) (n0 : 0 < n) (hx : (ownVars ++ own)[n]? = some x)
    (hy : VarR True h' (fun _ b => b.toNat ≤ u.toNat) c e u y) (c0 : c ≠ 0) : Vals h' (put3 v i c e u) nm u own (store vs x y) := by
  have nl := (List.getElem?_eq_some_iff.1 hx).1
  rw [List.length_append, own12] at nl
  have cl := V.cells; have f := V.few; have nn := V.names.1
  obtain ⟨p1, p2, p3, p4⟩ := put3_eq v i c e u (by omega) (by omega)
  rw [hi] at p1 p2 p3 p4
  refine ⟨k.1.trans V.size, hu, V.names.keep k up, f, p1.1.trans cl, fun j hj => (p1.cells (by omega)).trans (V.low j hj), fun j z j0 hz => ?_, fun j z j0 j12 hz => ?_, fun j z j0 hz => ?_⟩
  · rw [look_store]
    by_cases q : j = n
    · subst q; have : x = z := Option.some.inj (hx.symm.trans hz)
      rw [if_pos this, p2]; simp [c0]
    · have ne : x ≠ z := fun e => q ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hz).1 V.names.2.2).1 (hz.trans (e ▸ hx.symm)))
      rw [if_neg ne, p1.cells (by omega)]; exact V.known j z j0 hz
  · rw [look_store]; split; rfl; exact V.base j z j0 j12 hz
  rw [look_store]
  by_cases q : j = n
  · subst q; have : x = z := Option.some.inj (hx.symm.trans hz)
    rw [if_pos this, p2, p3, p4]; exact hy
  · have ne : x ≠ z := fun e => q ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hz).1 V.names.2.2).1 (hz.trans (e ▸ hx.symm)))
    rw [if_neg ne, p1.cells (by omega), p1.cells (by omega), p1.cells (by omega)]
    exact (V.vars j z j0 hz).mono fun w sw o => ⟨k.str sw (.inl o), Nat.le_trans o up⟩
/-- a new name -/
theorem Vals.add {h h' v nm t u own vs} (V : Vals h v nm t own vs) (k : Keep h h' t.toNat u.toNat) (up : t.toNat ≤ u.toNat) (hu : u.toNat ≤ 2000000) {p q e : UInt64} {x y} (hx : Str h' p q x) (hq : q.toNat ≤ u.toNat) (new : x ∉ ownVars ++ own) (room : nm.length ≤ 2000000)
    (hy : VarR True h' (fun _ b => b.toNat ≤ u.toNat) 4 e u y) : Vals h' (bpush (bpush (bpush v 4) e) u) (bpush (bpush nm p) q) u (own ++ [x]) (store vs x y) := by
  have cl := V.cells; have nn := V.names.1
  have ev : bpush (bpush (bpush v 4) e) u = v ++ [4, e, u] := by simp [bpush_eq]
  have en : bpush (bpush nm p) q = nm ++ [p, q] := by simp [bpush_eq]
  rw [ev, en]
  refine ⟨k.1.trans V.size, hu, ⟨by simp [nn]; omega, fun j hj => ?_, ?_⟩, by simp; omega, by simp [cl]; omega, fun j hj => ?_, fun j z j0 hz => ?_, fun j z j0 j12 hz => ?_, fun j z j0 hz => ?_⟩
  · simp at hj
    by_cases q' : j < own.length
    · rw [getD_append, getD_append, if_pos (by omega), if_pos (by omega), List.getElem_append_left q']
      obtain ⟨a1, a2⟩ := V.names.2.1 j q'; exact ⟨k.str a1 (.inl a2), Nat.le_trans a2 up⟩
    · have : j = own.length := by omega
      subst this
      rw [getD_append, getD_append, if_neg (by omega), if_neg (by omega), nn, show 2 * own.length - 2 * own.length = 0 by omega, show 2 * own.length + 1 - 2 * own.length = 1 by omega]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self]; exact ⟨hx, hq⟩
  · rw [← List.append_assoc, List.nodup_append]; exact ⟨V.names.2.2, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact new ha⟩
  · rw [getD_append, if_pos (by omega)]; exact V.low j hj
  · rw [look_store]
    rw [← List.append_assoc] at hz
    have jl := (List.getElem?_eq_some_iff.1 hz).1
    simp only [List.length_append, own12, List.length_cons, List.length_nil] at jl
    by_cases q' : j < 12 + own.length
    · rw [List.getElem?_append_left (by simp [own12]; omega)] at hz
      have ne : x ≠ z := fun e => new (e ▸ List.mem_of_getElem? hz)
      rw [if_neg ne, getD_append, if_pos (by omega)]; exact V.known j z j0 hz
    · have ej : j = 12 + own.length := by omega
      rw [List.getElem?_append_right (by simp [own12]; omega)] at hz
      have : x = z := by simp [own12, ej] at hz; exact hz
      rw [if_pos this, getD_append, if_neg (by omega), cl, ej, show 12 + 3 * (12 + own.length) - (12 + 3 * (12 + own.length)) = 0 by omega]; rfl
  · rw [look_store]; split; rfl; exact V.base j z j0 j12 hz
  · rw [look_store]
    rw [← List.append_assoc] at hz
    have jl := (List.getElem?_eq_some_iff.1 hz).1
    simp only [List.length_append, own12, List.length_cons, List.length_nil] at jl
    by_cases q' : j < 12 + own.length
    · rw [List.getElem?_append_left (by simp [own12]; omega)] at hz
      have ne : x ≠ z := fun e => new (e ▸ List.mem_of_getElem? hz)
      rw [if_neg ne, getD_append, getD_append, getD_append, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact (V.vars j z j0 hz).mono fun w sw o => ⟨k.str sw (.inl o), Nat.le_trans o up⟩
    · have ej : j = 12 + own.length := by omega
      rw [List.getElem?_append_right (by simp [own12]; omega)] at hz
      have : x = z := by simp [own12, ej] at hz; exact hz
      rw [if_pos this, getD_append, getD_append, getD_append, if_neg (by omega), if_neg (by omega), if_neg (by omega), cl, ej, show 12 + 3 * (12 + own.length) - (12 + 3 * (12 + own.length)) = 0 by omega,
        show 12 + 3 * (12 + own.length) + 1 - (12 + 3 * (12 + own.length)) = 1 by omega, show 12 + 3 * (12 + own.length) + 2 - (12 + 3 * (12 + own.length)) = 2 by omega]
      exact hy
/-- what `startV` answers -/
structure Began (h : Buf) (t : UInt64) (own : List Bytes) (o : Option (List (Bytes × Val))) (r : Start) : Prop where
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ vs more, o = some vs ∧ Vals r.h r.v r.nm r.t (own ++ more) vs ∧ Keep h r.h t.toNat r.t.toNat ∧ t.toNat ≤ r.t.toNat
/-- what is wrong with a name for the specification -/
def badName (x : Bytes) : Bool := missing.any (txt · = x) || keywords.any (txt · = x) || functions.any (txt · = x) || decide (x = txt "NF")
theorem given_name (c : UInt8) (a : Bytes) (l : List (UInt8 × Bytes)) (vs : List (Bytes × Val)) (h : c ≠ 70) : given ((c, a) :: l) vs =
    if a.takeWhile (fun d => decide (d ≠ 61)) = [] ∨ a.dropWhile (fun d => decide (d ≠ 61)) = [] ∨ !(a.takeWhile (fun d => decide (d ≠ 61))).all nameChar ∨ ((a.takeWhile (fun d => decide (d ≠ 61))).head?.map isDigit).getD true ∨ badName (a.takeWhile (fun d => decide (d ≠ 61))) = true then none else
    (quoted false maxSteps (a.dropWhile (fun d => decide (d ≠ 61))).tail).bind fun r => given l (store vs (a.takeWhile (fun d => decide (d ≠ 61))) (.field r.1)) := by
  rw [given, if_neg h]; dsimp only; congr 1; apply propext; simp only [badName, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
theorem badName_eq (w : Bytes) (c : UInt64) (h : NameOk w c) : (c != 0 && decide (c < 101)) = badName w := by
  unfold NameOk specName at h
  cases hf : functions.find? (txt · = w) with
  | some f =>
    rw [hf] at h; dsimp only at h
    have : functions.any (txt · = w) = true := List.any_eq_true.2 ⟨f, List.mem_of_find?_eq_some hf, List.find?_some (p := fun x => decide (txt x = w)) hf⟩
    have r : badName w = true := by simp only [badName, this, Bool.or_true, Bool.true_or]
    rw [r]; obtain ⟨_, h1, h2⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, lt64]; exact ⟨fun e => by rw [e] at h1; exact absurd h1 (by decide), by simp only [UInt64.reduceToNat]; omega⟩
  | none =>
    have nf : functions.any (txt · = w) = false := by rw [List.any_eq_false]; exact List.find?_eq_none.1 hf
    rw [hf] at h; dsimp only at h
    cases hk : keywords.find? (txt · = w) with
    | some k =>
      rw [hk] at h; dsimp only at h
      have : keywords.any (txt · = w) = true := List.any_eq_true.2 ⟨k, List.mem_of_find?_eq_some hk, List.find?_some (p := fun x => decide (txt x = w)) hk⟩
      have r : badName w = true := by simp only [badName, this, Bool.or_true, Bool.true_or]
      rw [r]; obtain ⟨_, h1, h2⟩ := h
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, lt64]; exact ⟨fun e => by rw [e] at h1; exact absurd h1 (by decide), by simp only [UInt64.reduceToNat]; omega⟩
    | none =>
      have nk : keywords.any (txt · = w) = false := by rw [List.any_eq_false]; exact List.find?_eq_none.1 hk
      rw [hk] at h; dsimp only at h
      cases hm : missing.any (txt · = w) with
      | true => rw [hm, if_pos rfl] at h; dsimp only at h; subst h; simp only [badName, hm, Bool.true_or]; rfl
      | false =>
        rw [hm, if_neg (by decide)] at h; dsimp only at h
        simp only [badName, hm, nk, nf, Bool.false_or]
        have nf0 : w = txt "NF" ↔ ownVars[0]? = some w := by rw [show ownVars[0]? = some (txt "NF") by decide]; exact ⟨fun e => by rw [e], fun e => (Option.some.inj e).symm⟩
        rcases h with ⟨rfl, h⟩ | ⟨h, h1, h2⟩
        · rw [show ((0 : UInt64) != 0) = false from rfl, Bool.false_and]; symm; rw [decide_eq_false_iff_not]; intro e; exact h (List.mem_of_getElem? (nf0.1 e))
        · have ne : (c != 0) = true := by rw [bne_iff_ne]; intro e; rw [e] at h1; exact absurd h1 (by decide)
          rw [ne, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, nf0, lt64]; simp only [UInt64.reduceToNat]
          constructor
          · intro q; rw [show c.toNat - 100 = 0 by omega] at h; exact h
          · intro q; have := (List.getElem?_inj (by decide : 0 < ownVars.length) (by decide : ownVars.Nodup)).1 (q.trans h.symm); omega
theorem not61 (d : UInt8) : (d.toUInt64 != 61) = decide (d ≠ 61) := by
  rw [bne, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]; exact not_congr (u64_eq d 61)
theorem equalSign_eq {h i e l} (N : Nat) (s : Str h i e l) (hN : l.length ≤ N) : Str h i (equalSign N h i e) (l.takeWhile (fun d => decide (d ≠ 61))) ∧ Str h (equalSign N h i e) e (l.dropWhile (fun d => decide (d ≠ 61))) :=
  passing (fun d => decide (d ≠ 61)) (fun n i => equalSign n h i e) (fun _ => by simp only [equalSign]) (fun n i z => by simp only [equalSign]; rw [if_neg (by simp [z])])
    (fun n i d z g => by simp only [equalSign]; rw [g, not61]; cases decide (d ≠ 61) <;> simp [z]) l N i s hN
theorem drop_none (l : Bytes) : l.dropWhile nameChar = [] ↔ ∀ c ∈ l, nameChar c = true := by
  induction l with
  | nil => simp
  | cons c l ih => rw [List.dropWhile_cons]; cases q : nameChar c <;> simp [q, ih]
theorem startV_eq {x : List UInt8} (opts : List (UInt8 × Bytes)) : ∀ (n : Nat) (k : UInt64) (pre a : Buf) (h v nm : Buf) (t : UInt64) (own : List Bytes) (vs : List (Bytes × Val)), Listed x [] opts a → k.toNat = pre.length → (pre ++ a).length < 2 ^ 60 → opts.length < n →
    x.length < 2 ^ 32 → Vals h v nm t own vs → Began h t own (given opts vs) (startV n x k (pre ++ a) h t v nm) := by
  induction opts with
  | nil =>
    intro n k pre a h v nm t own vs la hk hl hn _ V
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have la : a = [] := la
    subst la
    rw [startV, if_pos (by rw [Bool.not_eq_true', decide_eq_false_iff_not, lt64, size_at _ hl, hk]; simp)]
    exact ⟨.inr (.inl rfl), fun z => absurd (show (1 : UInt64) = 0 from z) (by decide), fun _ => ⟨vs, [], rfl, by simpa using V, Keep.refl _ _ _, Nat.le_refl _⟩⟩
  | cons o opts ih =>
    intro n k pre a h v nm t own vs la hk hl hn hx V
    obtain ⟨f, val⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, a, rfl, hz, la⟩ := la
    obtain ⟨_, z1, j, h2, h3⟩ := hz (by simp)
    have ln : (pre ++ f.toUInt64 :: p :: a).length = pre.length + a.length + 2 := by simp; omega
    have gk : bget (pre ++ f.toUInt64 :: p :: a) k = f.toUInt64 := bget_at pre _ (p :: a) rfl hk
    have k1 : (k + 1).toNat = pre.length + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hk]; rfl
    have k2 : (k + 2).toNat = pre.length + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hk]; rfl
    have gp : bget (pre ++ f.toUInt64 :: p :: a) (k + 1) = p := bget_at (pre ++ [f.toUInt64]) _ a (by simp) (by simpa using k1)
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    have again' : pre ++ f.toUInt64 :: p :: a = (pre ++ [f.toUInt64, p]) ++ a := by simp
    rw [startV, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64, size_at _ hl, hk, ln]; omega)]; dsimp only
    rw [gk, gp, argEnd_eq val z1 (len' x) x p j h2 h3 h2.fuel, hN]
    have hs := V.size; have up := V.up; have nf := V.few; have nn := V.names.1
    have sz := h2.size; have l2 := h2.le
    have te : (t + (j - p)).toNat = t.toNat + val.length := by rw [add_nat _ _ (by omega), sz]
    generalize t + (j - p) = e at te ⊢
    have three : ∀ (h' : Buf) (t' : UInt64) o, Began h t own o { h := h', t := t', v := v, nm := nm, ok := 3 } := fun _ _ _ => ⟨.inr (.inr rfl), fun z => absurd (show (3 : UInt64) = 0 from z) (by decide), fun z => absurd (show (3 : UInt64) = 1 from z) (by decide)⟩
    have zero' : ∀ (h' : Buf) (t' : UInt64) o, o = none → Began h t own o { h := h', t := t', v := v, nm := nm, ok := 0 } := fun _ _ _ e => ⟨.inl rfl, fun _ => e, fun z => absurd (show (0 : UInt64) = 1 from z) (by decide)⟩
    by_cases full : (decide (bsize h ≤ e) || decide (2000000 < bsize nm)) = true
    · rw [if_pos full]; exact three _ _ _
    rw [if_neg full]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.not_le, UInt64.not_lt] at full
    rw [lt64, size_at h (by omega), UInt64.le_iff_toNat_le, size_at nm (by omega)] at full
    simp only [UInt64.reduceToNat] at full
    obtain ⟨m1, m2⟩ := loadAt_eq val N p j t h h2 (by omega) (by omega) (by omega) e te
    generalize loadAt N x p j t h = hb at m1 m2 ⊢
    have hl1 : hb.length = 2000000 := m2.1.trans hs
    -- the rest of the options, with a new state
    have go : ∀ {h' v' nm' : Buf} {u : UInt64} {own' vs'}, Vals h' v' nm' u (own ++ own') vs' → Keep h h' t.toNat u.toNat → t.toNat ≤ u.toNat → Began h t own (given opts vs') (startV n x (k + 2) (pre ++ f.toUInt64 :: p :: a) h' u v' nm') := by
      intro h' v' nm' u own' vs' V' kk uu
      rw [again']
      have r := ih n (k + 2) (pre ++ [f.toUInt64, p]) a h' v' nm' u _ vs' la (by simpa using k2) (by simp; simp at hl; omega) (by simpa using hn) hx V'
      refine ⟨r.small, r.refused, fun z => ?_⟩
      obtain ⟨vs2, more, r1, r2, r3, r4⟩ := r.fine z
      exact ⟨vs2, own' ++ more, r1, by rw [← List.append_assoc]; exact r2, kk.then r3 uu r4, by omega⟩
    by_cases f70 : f = 70
    · -- -F
      subst f70
      simp only [show (((70 : UInt8).toUInt64) == 70) = true from rfl, show (((70 : UInt8).toUInt64) != 70) = false from rfl, if_true, Bool.false_and, Bool.false_eq_true, if_false]
      have q := unquote_eq false N t e e hb val m1 (Nat.le_refl _) (by omega) (by omega)
      have sp : given ((70, val) :: opts) vs = (quoted false N val).bind fun r => given opts (store vs (txt "FS") (.str r.1)) := by rw [given, if_pos rfl, ← hN]; rfl
      rw [sp]
      generalize hu : unquote N (if false = true then 1 else 0) t e e hb = r at q
      have hu : unquote N 0 t e e hb = r := hu
      rw [hu]
      rcases q.small with r0 | r1 | r3
      · rw [r0, if_pos (by decide)]; exact zero' _ _ _ (by rw [q.refused r0]; rfl)
      · rw [r1, if_neg (by decide), if_pos (by decide)]
        obtain ⟨s, w, e1, e2, _⟩ := q.fine r1
        rw [e1]; dsimp only [Option.bind_some]
        have kk := m2.then q.keep (by omega) q.up.1
        have uu := q.up.2
        exact go (own' := []) (by simpa using V.set (n := 3) (x := txt "FS") (y := .str s) kk (by have := q.up.1; omega) (by omega) rfl (by decide) (by rw [List.getElem?_append_left (by decide)]; decide) (.inr ⟨rfl, e2, Nat.le_refl _⟩) (by decide)) kk (by have := q.up.1; omega)
      · rw [r3, if_pos (by decide)]; exact three _ _ _
    · -- -v
      have ne : (f.toUInt64 == 70) = false := by rw [beq_eq_false_iff_ne]; intro z; exact f70 ((u64_eq f 70).1 z)
      rw [bne, ne]; simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]
      rw [given_name f val opts vs f70]
      obtain ⟨q1, q2⟩ := equalSign_eq N m1 (by omega)
      have nmc := List.all_eq_true (p := nameChar) (l := val.takeWhile (fun d => decide (d ≠ 61)))
      have hr : ∀ d r, val.dropWhile (fun d => decide (d ≠ 61)) = d :: r → d = 61 := by
        intro d r e; have := List.head?_dropWhile_not (fun d => decide (d ≠ 61)) val; rw [e] at this; simpa using this
      generalize val.takeWhile (fun d => decide (d ≠ 61)) = w at q1 nmc ⊢
      generalize val.dropWhile (fun d => decide (d ≠ 61)) = r at q2 hr ⊢
      generalize equalSign N hb t e = b at q1 q2 ⊢
      have l1 := q1.le; have l3 := q2.le
      -- the conditions
      have c1 : (b == e) = decide (r = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact ⟨fun z => List.length_eq_zero_iff.1 (by rw [z] at l3; omega), fun z => by rw [z] at q2; exact q2.nil.1⟩
      have c2 : (b == t) = decide (w = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact ⟨fun z => List.length_eq_zero_iff.1 (by rw [z] at l1; omega), fun z => by rw [z] at q1; exact q1.nil.1.symm⟩
      have c3 : (nameEnd N hb t b != b) = !w.all nameChar := by
        obtain ⟨g1, g2⟩ := nameEnd_eq N q1 (by omega)
        rw [bne]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq]
        have wl := congrArg List.length (List.takeWhile_append_dropWhile (p := nameChar) (l := w))
        rw [List.length_append] at wl
        constructor
        · intro z; rw [z] at g2
          have := g2.1; have d0 : w.dropWhile nameChar = [] := List.length_eq_zero_iff.1 (by omega)
          rw [nmc]; intro c hc; exact (drop_none w).1 d0 c hc
        · intro z; rw [nmc] at z
          have d0 : w.dropWhile nameChar = [] := (drop_none w).2 z
          rw [d0] at g2; exact g2.nil.1
      by_cases w0 : w = []
      · rw [if_pos (.inl w0), if_pos (by rw [c2]; simp [w0])]; exact zero' _ _ _ rfl
      by_cases r0 : r = []
      · rw [if_pos (.inr (.inl r0)), if_pos (by rw [c1]; simp [r0])]; exact zero' _ _ _ rfl
      by_cases nc : w.all nameChar = true
      rotate_left
      · rw [if_pos (.inr (.inr (.inl (by simpa using nc)))), if_pos (by rw [c3]; simp [nc])]; exact zero' _ _ _ rfl
      have c4 : (isDig (bget hb t) == 1) = (w.head?.map isDigit).getD true := by
        cases w with
        | nil => exact absurd rfl w0
        | cons c w => rw [q1.cons.2.1, isDig_eq]; rfl
      have ok := nameCode_eq q1 (nmc.1 nc)
      have c5 := badName_eq _ _ ok
      generalize nameCode hb t b = cd at ok c5 ⊢
      have cond : (b == e || b == t || nameEnd N hb t b != b || isDig (bget hb t) == 1 || cd != 0 && decide (cd < 101)) = ((w.head?.map isDigit).getD true || badName w) := by
        rw [c1, c2, c3, c4, c5]; simp [w0, r0, nc]
      rw [cond]
      by_cases dg : ((w.head?.map isDigit).getD true || badName w) = true
      · rw [if_pos (by simp only [Bool.or_eq_true] at dg; exact .inr (.inr (.inr dg))), if_pos dg]; exact zero' _ _ _ rfl
      rw [if_neg (by simp only [Bool.or_eq_true, not_or] at dg; simp only [not_or]; exact ⟨w0, r0, by simp [nc], dg.1, dg.2⟩), if_neg dg]
      have nb : badName w = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at dg; exact dg.2
      cases r with
      | nil => exact absurd rfl r0
      | cons d r =>
      obtain ⟨g1, g2, g3, g4⟩ := q2.cons
      have q := unquote_eq false N (b + 1) e e hb r g3 (Nat.le_refl _) (by omega) (by omega)
      rw [List.tail_cons, ← hN]
      have hq : quoted false maxSteps r = quoted false N r := by rw [← hN]; rfl
      rw [hq, hN]
      generalize hu : unquote N (if false = true then 1 else 0) (b + 1) e e hb = u at q
      have hu : unquote N 0 (b + 1) e e hb = u := hu
      rw [hu]
      rcases q.small with r0 | r1 | r3
      · rw [r0, if_pos (by decide)]; exact zero' _ _ _ (by rw [q.refused r0]; rfl)
      rotate_left
      · rw [r3, if_pos (by decide)]; exact three _ _ _
      rw [r1, if_neg (by decide)]
      obtain ⟨s, rest, e1, e2, _⟩ := q.fine r1
      rw [e1]; dsimp only [Option.bind_some]
      have kk := m2.then q.keep (by omega) q.up.1
      have uu := q.up.2; have uv := q.up.1
      have cellv : VarR True u.h (fun _ b => b.toNat ≤ u.t.toNat) 4 e u.t (.field s) := .inr ⟨rfl, e2, Nat.le_refl _⟩
      -- which name it is
      have ok' : (cd = 0 ∧ w ∉ ownVars) ∨ ownVars[cd.toNat - 100]? = some w ∧ 100 ≤ cd.toNat ∧ cd.toNat < 112 := by
        simp only [badName, Bool.or_eq_false_iff] at nb
        unfold NameOk specName at ok
        rw [List.find?_eq_none.2 (List.any_eq_false.1 nb.1.2), List.find?_eq_none.2 (List.any_eq_false.1 nb.1.1.2), nb.1.1.1] at ok
        exact ok
      rcases ok' with ⟨rfl, own1⟩ | ⟨o1, o2, o3⟩
      · rw [if_neg (by decide)]
        have s1 := q.keep.str q1 (.inl (by omega))
        obtain ⟨j', j1, j2⟩ := nameAt_eq (V.names.keep kk (by omega)) (by rw [kk.1]; omega) (by omega) s1 own.length N 0 0 rfl (by omega) (by omega) (by simp)
        generalize nameAt N u.h t b 0 nm = y at j1 ⊢
        rcases j2 with ⟨j2, j3⟩ | ⟨j2, j3⟩
        · rw [if_pos (by rw [lt64, size_at nm (by omega)]; omega)]
          have at1 : (y / 2 * 3 + 48).toNat = 12 + 3 * (12 + j') := by rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, j1]; simp only [UInt64.reduceToNat]; omega
          have at2 : (ownVars ++ own)[12 + j']? = some w := by rw [List.getElem?_append_right (by rw [own12]; omega), own12]; simpa using j3
          have V2 := V.set (y := .field s) kk (by omega) (by omega) at1 (by omega) at2 cellv (by decide)
          exact go (own' := []) (by simpa using V2) kk (by omega)
        · rw [if_neg (by rw [lt64, size_at nm (by omega)]; omega)]
          exact go (own' := [w]) (V.add kk (by omega) (by omega) s1 (by omega) (by simp [own1, j3]) (by omega) cellv) kk (by omega)
      · have c0 : (cd != 0) = true := by rw [bne_iff_ne]; intro z; rw [z] at o2; exact absurd o2 (by decide)
        rw [if_pos c0]
        have big : 100 < cd.toNat := by
          simp only [badName, Bool.or_eq_false_iff, decide_eq_false_iff_not] at nb
          have : cd.toNat - 100 ≠ 0 := by intro z; rw [z] at o1; exact nb.2 ((Option.some.inj o1).symm.trans rfl)
          omega
        have at1 : (cd * 3 - 288).toNat = 12 + 3 * (cd.toNat - 100) := by
          have m : (cd * 3).toNat = cd.toNat * 3 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
          rw [sub_nat _ _ (by rw [m]; simp only [UInt64.reduceToNat]; omega), m]; simp only [UInt64.reduceToNat]; omega
        have at2 : (ownVars ++ own)[cd.toNat - 100]? = some w := by rw [List.getElem?_append_left (by rw [own12]; omega)]; exact o1
        have V2 := V.set (y := .field s) kk (by omega) (by omega) at1 (by omega) at2 cellv (by decide)
        exact go (own' := []) (by simpa using V2) kk (by omega)
