-- SPDX-License-Identifier: GPL-2.0-only
import NanoWalk
/-! # nano = Lean, 18: which clusters are read next, and the end of the walk: the disk is sound -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
/-- the list behind the marks -/
structure Tail (V : Vol) (b : Buf) (todo : List Nat) : Prop where
  long : b.length = 64 + V.top + todo.length
  item : ∀ j < todo.length, nb b (64 + V.top + j) = todo.getD j 0
theorem push_len (b : Buf) (v : UInt64) : (bpush b v).length = b.length + 1 := by simp [bpush]
theorem push_nb (b : Buf) (v : UInt64) (i : Nat) : nb (bpush b v) i = if i = b.length then v.toNat else nb b i := by
  unfold bpush nb; rw [List.getD_eq_getElem?_getD]; by_cases h : i = b.length
  · subst h; rw [if_pos rfl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [if_neg h]; by_cases q : i < b.length
    · rw [List.getElem?_append_left q, List.getD_eq_getElem?_getD]
    · rw [List.getElem?_eq_none (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
theorem Tail.push {b todo} (T : Tail V b todo) (v : UInt64) : Tail V (bpush b v) (todo ++ [v.toNat]) := by
  refine ⟨by rw [push_len, T.long, List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj; rw [push_nb, T.long, List.getD_eq_getElem?_getD]; by_cases h : j = todo.length
  · subst h; rw [if_pos rfl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [if_neg (by omega), List.getElem?_append_left (by omega), T.item j (by omega), List.getD_eq_getElem?_getD]
theorem Tail.keep {b b' todo} (T : Tail V b todo) (l : b'.length = b.length) (h : ∀ i, 64 + V.top ≤ i → nb b' i = nb b i) : Tail V b' todo := ⟨by rw [l]; exact T.long, fun j hj => by rw [h _ (by omega)]; exact T.item j hj⟩
theorem next_eq (b : Buf) (tp : V.top ≤ 65536) {M : Nat → Nat} (K : Marks V b M) (m : Nat) : ∀ i e : UInt64, e.toNat = V.top → V.top ≤ i.toNat + m → i.toNat ≤ 65536 →
    (Change.next m i e b = 0 ∧ ∀ c, i.toNat ≤ c → c < V.top → c ≠ 0 → M c ≠ 2) ∨ (i.toNat ≤ (Change.next m i e b).toNat ∧ (Change.next m i e b).toNat < V.top ∧ M (Change.next m i e b).toNat = 2 ∧ ∀ c, i.toNat ≤ c → c < (Change.next m i e b).toNat → M c ≠ 2) := by
  induction m with
  | zero => intro i e h k _; exact .inl ⟨rfl, fun c a b => by omega⟩
  | succ m ih =>
    intro i e h k l; unfold Change.next; by_cases q : i.toNat < V.top
    · rw [if_pos (by rw [Fat.lt', h]; exact q)]; have g := K.get tp q
      by_cases r : M i.toNat = 2
      · rw [if_pos (by rw [beq_iff_eq, u64_nat, g]; exact r)]; exact .inr ⟨Nat.le_refl _, q, r, fun c a b => by omega⟩
      · rw [if_neg (by rw [beq_iff_eq, u64_nat, g]; exact r)]
        have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        rcases ih (i + 1) e h (by omega) (by omega) with ⟨a, b⟩ | ⟨a, b, c, d⟩
        · refine .inl ⟨a, fun c c1 c2 c3 => ?_⟩; by_cases z : c = i.toNat
          · rw [z]; exact r
          · exact b c (by omega) c2 c3
        · refine .inr ⟨by omega, b, c, fun c c1 c2 => ?_⟩; by_cases z : c = i.toNat
          · rw [z]; exact r
          · exact d c (by omega) c2
    · rw [if_neg (by rw [Fat.lt', h]; exact q)]; exact .inl ⟨rfl, fun c a b => by omega⟩
/-- **the next directory is begun** -/
theorem Walk.opened (Vw : View x n D V) {b : Buf} {L o G Z Q} (W : Walk D V b L o G Z Q) {h : Nat} (hz : h ∈ Z) (lo : ∀ c ∈ Z, h ≤ c) (z12 : nb b 12 = 0) {b' : Buf} (l : 64 + V.top ≤ b'.length)
    (k : ∀ i < 64, i ≠ 12 → i ≠ 14 → i ≠ 43 → nb b' i = nb b i) (k12 : nb b' 12 = Fat.after D V h + 1) (k14 : nb b' 14 = 1) (k43 : nb b' 43 = h + 1) (mk : ∀ c < V.top, nb b' (64 + c) = if c = h then 1 else nb b (64 + c)) :
    Walk D V b' L o (G ++ [[h]]) (Z.erase h) Q := by
  have tp := Vw.top; have oh := W.okay h (by simp [hz])
  have cz : 0 < Z.count h := List.count_pos_iff.2 hz
  have cnt : ∀ d, (L ++ used o ++ (G ++ [[h]]).flatten ++ Z.erase h).count d = (L ++ used o ++ G.flatten ++ Z).count d := fun d => by
    rw [List.flatten_append]; simp only [List.count_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.count_erase, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases e : h = d
    · subst e; simp only [if_true]; omega
    · simp only [if_neg e]; omega
  have once := W.once
  have hn : h ∉ L ++ used o ++ G.flatten := fun m => (List.nodup_append.1 once).2.2 h m h hz rfl
  have zn : Z.Nodup := (List.nodup_append.1 once).2.1
  refine ⟨⟨l, fun c hc => ?_⟩, by rw [k 9 (by decide) (by decide) (by decide) (by decide)]; exact W.top, by rw [k 4 (by decide) (by decide) (by decide) (by decide)]; exact W.per, nodup_of _ _ cnt once, fun c m => W.okay c ((List.perm_iff_count.2 cnt).mem_iff.1 m), ?_, W.kin, fun c m => ?_, fun g m => ?_, by rw [k 13 (by decide) (by decide) (by decide) (by decide)]; exact W.front, .inr ⟨dirs o G, [h], by simp [dirs], fun a m => ?_, .inr ⟨by omega, ?_, by rw [k14]; rfl, by omega⟩⟩, ?_⟩
  · rw [mk c hc, W.marks.mark c hc, List.flatten_append]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, zn.mem_erase_iff]
    by_cases e : c = h
    · rw [if_pos e, if_pos (by rw [e]; simp)]
    · rw [if_neg e]; simp only [List.mem_append, List.mem_singleton, e, or_false, ne_eq, not_false_eq_true, true_and]
  · refine W.owed.trans (List.perm_iff_count.2 fun d => ?_); unfold heads; rw [List.map_append]
    simp only [List.count_append, List.map_cons, List.map_nil, List.headD_cons, List.count_erase, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases e : h = d
    · subst e; simp only [if_true]; omega
    · simp only [if_neg e]; omega
  · have := zn.mem_erase_iff.1 m; have := lo c this.2; rw [k43]; omega
  · rcases List.mem_append.1 m with m | m
    · exact W.full g m
    · rw [List.mem_singleton.1 m]; simp
  · rcases W.chain with ⟨e, _⟩ | ⟨A, m', a1, a2, ⟨_, a3⟩ | ⟨a3, _⟩⟩
    · rw [e] at m; cases m
    · rw [a1] at m; rcases List.mem_append.1 m with m | m
      · exact a2 a m
      · rw [List.mem_singleton.1 m]; exact a3
    · exact absurd z12 a3
  · rw [k12, Nat.add_sub_cancel]; exact ⟨rfl, oh, rfl⟩
  · rw [k12, k14, k43, k 13 (by decide) (by decide) (by decide) (by decide)]; refine ⟨?_, by decide, by have := oh.2; omega, W.small.2.2.2⟩
    have : Fat.after D V h < 2 ^ 28 := by unfold Fat.after; exact Nat.mod_lt _ (Nat.two_pow_pos 28)
    omega
/-- the last directory was longer: one cluster more -/
def longerBy (d : Nat) (o : Option Desk) (G : List (List Nat)) : Option Desk × List (List Nat) :=
  match G.getLast? with
  | none => (o.map fun f => { f with T := f.T ++ [d] }, [])
  | some g => (o, G.dropLast ++ [g ++ [d]])
theorem Walk.longer (Vw : View x n D V) {b : Buf} {L o G Z Q} (W : Walk D V b L o G Z Q) {d : Nat} (h12 : nb b 12 = d + 1) (od : ok V d) (fr : d ∉ L ++ used o ++ G.flatten ++ Z) (l14 : nb b 14 < 4096) {b' : Buf} (l : 64 + V.top ≤ b'.length)
    (k : ∀ i < 64, i ≠ 12 → i ≠ 14 → nb b' i = nb b i) (k12 : nb b' 12 = Fat.after D V d + 1) (k14 : nb b' 14 = nb b 14 + 1) (mk : ∀ c < V.top, nb b' (64 + c) = if c = d then 1 else nb b (64 + c)) :
    Walk D V b' L (longerBy d o G).1 (longerBy d o G).2 Z Q ∧ waits (longerBy d o G).1 ++ (longerBy d o G).2.flatMap flagged = waits o ++ G.flatMap flagged ++ [d] := by
  have tp := Vw.top
  obtain ⟨A, m, a1, a2, a3⟩ : ∃ A m, dirs o G = A ++ [m] ∧ (∀ a ∈ A, Whole D V a) ∧ Pre D V (m.headD 0) m d ∧ m.length = nb b 14 := by
    rcases W.chain with ⟨_, e⟩ | ⟨A, m, a1, a2, ⟨a3, _⟩ | ⟨_, a3, a4, _⟩⟩
    · omega
    · omega
    · exact ⟨A, m, a1, a2, by rw [h12] at a3; exact a3, a4⟩
  -- what both cases have in common
  have both : ∀ (o' : Option Desk) (G' : List (List Nat)), (∀ c, (used o' ++ G'.flatten).count c = (used o ++ G.flatten).count c + [d].count c) → heads G' = heads G → begun o' = begun o → found D V o' = found D V o → (∀ g ∈ G', g ≠ []) → dirs o' G' = A ++ [m ++ [d]] → m ≠ [] →
      (∀ f, o' = some f → f.P ++ f.T ≠ [] ∧ ((ends D V f.P).filter counts).mapM (own D V) = some f.fs ∧ nb b 13 = if ((places V f.P).map (row D)).all live then 0 else 1) → Walk D V b' L o' G' Z Q := by
    intro o' G' e1 e2 e3 e4 e5 e6 mn e7
    have cnt : ∀ c, (L ++ used o' ++ G'.flatten ++ Z).count c = (L ++ used o ++ G.flatten ++ Z ++ [d]).count c := fun c => by have := e1 c; simp only [List.count_append] at this ⊢; omega
    have mem : ∀ c, c ∈ L ++ used o' ++ G'.flatten ↔ c ∈ L ++ used o ++ G.flatten ∨ c = d := fun c => by
      have p : (L ++ used o' ++ G'.flatten).Perm (L ++ used o ++ G.flatten ++ [d]) := List.perm_iff_count.2 fun c => by have := e1 c; simp only [List.count_append] at this ⊢; omega
      rw [p.mem_iff, List.mem_append, List.mem_singleton]
    refine ⟨⟨l, fun c hc => ?_⟩, by rw [k 9 (by decide) (by decide) (by decide)]; exact W.top, by rw [k 4 (by decide) (by decide) (by decide)]; exact W.per, ?_, fun c h => ?_, by rw [e4, e2]; exact W.owed, by rw [e3]; exact W.kin, by rw [k 43 (by decide) (by decide) (by decide)]; exact W.low, e5, by rw [k 13 (by decide) (by decide) (by decide)]; exact e7, .inr ⟨A, m ++ [d], e6, a2, .inr ⟨by omega, ?_, ?_, by omega⟩⟩, ?_⟩
    · rw [mk c hc, W.marks.mark c hc]; simp only [mem]; by_cases e : c = d
      · simp [e]
      · simp only [e, if_false, or_false]
    · exact nodup_of _ _ cnt (List.nodup_append.2 ⟨W.once, by simp, fun a ha c hc e => fr (by rw [← List.mem_singleton.1 hc, ← e]; exact ha)⟩)
    · rcases List.mem_append.1 ((List.perm_iff_count.2 cnt).mem_iff.1 h) with h | h
      · exact W.okay c h
      · rw [List.mem_singleton.1 h]; exact od
    · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil mn
      rw [k12, Nat.add_sub_cancel]; exact a3.1.next od
    · rw [List.length_append, List.length_singleton, a3.2, k14]
    · rw [k12, k14, k 43 (by decide) (by decide) (by decide), k 13 (by decide) (by decide) (by decide)]; refine ⟨?_, by omega, W.small.2.2⟩
      have : Fat.after D V d < 2 ^ 28 := by unfold Fat.after; exact Nat.mod_lt _ (Nat.two_pow_pos 28)
      omega
  rcases List.eq_nil_or_concat G with e | ⟨G0, g, e⟩
  · subst e; cases o with
    | none => simp [dirs] at a1
    | some f =>
      obtain ⟨f1, f2, f3⟩ := W.front f rfl
      have a1' : f.P ++ f.T = m ∧ A = [] := by
        simp only [dirs, List.append_nil] at a1; have := congrArg List.length a1; rw [List.length_append] at this
        have : A = [] := by simpa using this
        subst this; simpa using a1
      obtain ⟨rfl, rfl⟩ := a1'
      have e : longerBy d (some f) [] = (some { f with T := f.T ++ [d] }, []) := rfl
      rw [e]; dsimp only; refine ⟨both _ _ (fun c => ?_) rfl ?_ rfl (by simp) (by simp [dirs]) f1 fun f' h => ?_, by simp [waits]⟩
      · unfold used; simp only [List.count_append, List.flatten_nil, List.count_nil]; omega
      · unfold begun; dsimp only; rw [← List.append_assoc]; obtain ⟨c, t, h⟩ := List.exists_cons_of_ne_nil f1; rw [h]; rfl
      · injection h with h; subst h; exact ⟨by simp, f2, f3⟩
  · rw [List.concat_eq_append] at e; subst e
    have e : longerBy d o (G0 ++ [g]) = (o, G0 ++ [g ++ [d]]) := by unfold longerBy; simp
    have gn := W.full g (by simp); obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil gn
    rw [show dirs o (G0 ++ [c :: t]) = dirs o G0 ++ [c :: t] by simp [dirs]] at a1
    have a9 := (List.cons.inj (List.append_inj' a1 rfl).2).1; have a8 := (List.append_inj' a1 rfl).1; subst a9; subst a8
    rw [e]; dsimp only; refine ⟨both _ _ (fun c' => ?_) (by simp [heads]) rfl rfl (fun g' h => ?_) (by simp [dirs]) gn W.front, by simp [flagged]⟩
    · simp only [List.count_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]; omega
    · rcases List.mem_append.1 h with h | h
      · exact W.full g' (by simp [h])
      · rw [List.mem_singleton.1 h]; simp
theorem num_set (b : Buf) (i v : UInt64) (h : i.toNat < b.length) : nb (bset b i v) i.toNat = v.toNat := by rw [nb_set _ _ _ _ h, if_pos rfl]
/-- the numbers that `plan` may change -/
def Stays (b b' : Buf) : Prop := ∀ i < 64, i ≠ 12 → i ≠ 14 → i ≠ 43 → nb b' i = nb b i
/-- **What is read next**: the rest of the directory that was begun last, then the next ones. If nothing is read, no directory is left -/
theorem plan_walk (Vw : View x n D V) (m : Nat) : ∀ (k : UInt64) (b : Buf) (L : List Nat) (o : Option Desk) (G : List (List Nat)) (Z Q todo : List Nat), Walk D V b L o G Z Q → Tail V b todo → todo = waits o ++ G.flatMap flagged →
    Bad (Change.plan m x (Change.tAB x) k b) ∨ ∃ o' G' Z' todo', Walk D V (Change.plan m x (Change.tAB x) k b) L o' G' Z' Q ∧ Tail V (Change.plan m x (Change.tAB x) k b) todo' ∧ todo' = waits o' ++ G'.flatMap flagged ∧ todo'.length ≤ todo.length + k.toNat ∧ (todo ≠ [] → todo' ≠ []) ∧
      (2 ≤ m ∨ (1 ≤ m ∧ nb b 12 = 0) → k.toNat ≠ 0 → todo' = [] → nb (Change.plan m x (Change.tAB x) k b) 12 = 0 ∧ Z' = []) ∧ Stays b (Change.plan m x (Change.tAB x) k b) := by
  have tp := Vw.top
  induction m with
  | zero => intro k b L o G Z Q todo W T e; exact .inr ⟨o, G, Z, todo, W, T, e, by omega, id, fun h => by omega, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    intro k b L o G Z Q todo W T e; unfold Change.plan
    have bl := W.marks.long; have T1 := T.long
    by_cases b40 : nb b 40 = 1
    · rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq (a := bget b 40), u64_nat (bget b 40)]; exact .inr b40)]; exact .inl ⟨b40, by rw [W.top]; exact tp, by omega⟩
    by_cases k0 : k.toNat = 0
    · rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat]; exact .inl k0)]; exact .inr ⟨o, G, Z, todo, W, T, e, by omega, id, fun _ h => absurd k0 h, fun _ _ _ _ _ => rfl⟩
    rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq (a := bget b 40), u64_nat (bget b 40)]; rintro (h | h); exact k0 h; exact b40 h)]; dsimp only
    have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
    have s12 := W.small.1
    by_cases z : nb b 12 = 0
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact z)]
      rcases next_eq b tp W.marks 65536 (bget b 43) (bget b 9) W.top (by omega) W.small.2.2.1 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩
      · rw [if_pos (by rw [beq_iff_eq]; exact a1)]
        have Z0 : Z = [] := by
          apply Classical.byContradiction; intro h; obtain ⟨c, t, h⟩ := List.exists_cons_of_ne_nil h
          have m : c ∈ Z := by rw [h]; simp
          have oc := W.okay c (by simp [m])
          refine a2 c (W.low c m) oc.2 (by have := oc.1; omega) ?_
          rw [if_neg fun m' => (List.nodup_append.1 W.once).2.2 c m' c m rfl, if_pos m]
        subst Z0
        have k' : ∀ i, i ≠ 43 → nb (bset b 43 65536) i = nb b i := fun i hi => nb_other _ (by simpa using hi) _
        have W' : Walk D V (bset b 43 65536) L o G [] Q := ⟨⟨by rw [set_len]; exact bl, fun c hc => by rw [k' _ (by omega)]; exact W.marks.mark c hc⟩, by rw [k' 9 (by decide)]; exact W.top, by rw [k' 4 (by decide)]; exact W.per, W.once, W.okay, W.owed, W.kin, by simp, W.full, by rw [k' 13 (by decide)]; exact W.front, by rw [k' 12 (by decide), k' 14 (by decide)]; exact W.chain,
          by rw [k' 12 (by decide), k' 14 (by decide), k' 13 (by decide)]; exact ⟨W.small.1, W.small.2.1, by have := num_set b 43 65536 (by simp only [UInt64.reduceToNat]; omega); rw [show nb (bset b 43 65536) 43 = 65536 from this]; exact Nat.le_refl _, W.small.2.2.2⟩⟩
        exact .inr ⟨o, G, [], todo, W', T.keep (set_len _ _ _) fun i hi => k' i (by omega), e, by omega, id, fun _ _ _ => ⟨by rw [k' 12 (by decide)]; exact z, rfl⟩, fun i _ _ _ h => k' i h⟩
      · have h0 : (Change.next 65536 (bget b 43) (bget b 9) b).toNat ∈ Z := by
          apply Classical.byContradiction; intro h; rw [if_neg h] at a3; split at a3 <;> cases a3
        have oh := W.okay _ (List.mem_append_right _ h0)
        generalize Change.next 65536 (bget b 43) (bget b 9) b = h at a1 a2 a3 a4 h0 oh ⊢
        rw [if_neg (by rw [beq_iff_eq, u64_nat]; have := oh.1; simp only [UInt64.reduceToNat]; omega)]
        have ch := cell_nat tp a2
        have af : Fat.after D V h.toNat < 2 ^ 28 := by unfold Fat.after; exact Nat.mod_lt _ (Nat.two_pow_pos 28)
        have n1 : (Change.nx x (Change.tAB x) h + 1).toNat = Fat.after D V h.toNat + 1 := by rw [UInt64.toNat_add, Vw.nx a2]; simp only [UInt64.reduceToNat]; omega
        have h1 : (h + 1).toNat = h.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have hf : (h + 0x80000000).toNat = h.toNat + 2 ^ 31 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        generalize hb : bset (bset (bset (bset b (64 + h) 1) 43 (h + 1)) 12 (Change.nx x (Change.tAB x) h + 1)) 14 1 = b1
        have l1 : b1.length = b.length := by rw [← hb]; simp only [set_len]
        have at1 : ∀ i, nb b1 i = if i = 14 then 1 else if i = 12 then Fat.after D V h.toNat + 1 else if i = 43 then h.toNat + 1 else if i = 64 + h.toNat then 1 else nb b i := fun i => by
          rw [← hb, nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by rw [ch]; omega), n1, h1, ch]; rfl
        have pu : ∀ i < 64 + V.top, nb (bpush b1 (h + 0x80000000)) i = nb b1 i := fun i hi => by rw [push_nb, if_neg (by omega)]
        have mk : ∀ c < V.top, nb (bpush b1 (h + 0x80000000)) (64 + c) = if c = h.toNat then 1 else nb b (64 + c) := fun c hc => by
          rw [pu _ (by omega), at1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; by_cases q : c = h.toNat
          · rw [if_pos (by omega), if_pos q]
          · rw [if_neg (by omega), if_neg q]
        have W' := W.opened Vw h0 (fun c m => by
            apply Classical.byContradiction; intro q; refine a4 c (W.low c m) (by omega) ?_
            rw [if_neg fun m' => (List.nodup_append.1 W.once).2.2 c m' c m rfl, if_pos m]) z (b' := bpush b1 (h + 0x80000000)) (by rw [push_len]; omega)
          (fun i hi h1 h2 h3 => by rw [pu i (by omega), at1, if_neg h2, if_neg h1, if_neg h3, if_neg (by omega)]) (by rw [pu _ (by omega), at1]; rfl) (by rw [pu _ (by omega), at1]; rfl) (by rw [pu _ (by omega), at1]; rfl)
          mk
        have T' := (T.keep (b' := b1) l1 fun i hi => by rw [at1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]).push (h + 0x80000000)
        rw [hf] at T'
        rcases ih (k - 1) _ _ _ _ _ _ _ W' T' (by rw [e]; simp [flagged]) with a | ⟨o', G', Z', todo', c1, c2, c3, c4, c5, c6, c7⟩
        · exact .inl a
        · have ne := c5 (by simp)
          refine .inr ⟨o', G', Z', todo', c1, c2, c3, by rw [List.length_append, List.length_singleton, k1] at c4; omega, fun _ => ne, fun _ _ h => absurd h ne, fun i hi h1 h2 h3 => ?_⟩
          rw [c7 i hi h1 h2 h3, pu i (by omega), at1, if_neg h2, if_neg h1, if_neg h3, if_neg (by omega)]
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact z)]
      by_cases big : 0x0FFFFFF8 < nb b 12
      · rw [if_pos (by rw [Fat.lt']; exact big)]
        have k' : ∀ i, i ≠ 12 → nb (bset b 12 0) i = nb b i := fun i hi => nb_other _ (by simpa using hi) _
        have z' : nb (bset b 12 0) 12 = 0 := num_set b 12 0 (by simp only [UInt64.reduceToNat]; omega)
        have W' : Walk D V (bset b 12 0) L o G Z Q := by
          refine ⟨⟨by rw [set_len]; exact bl, fun c hc => by rw [k' _ (by omega)]; exact W.marks.mark c hc⟩, by rw [k' 9 (by decide)]; exact W.top, by rw [k' 4 (by decide)]; exact W.per, W.once, W.okay, W.owed, W.kin, by rw [k' 43 (by decide)]; exact W.low, W.full, by rw [k' 13 (by decide)]; exact W.front, ?_,
            by rw [z', k' 14 (by decide), k' 13 (by decide), k' 43 (by decide)]; exact ⟨by omega, W.small.2⟩⟩
          rcases W.chain with ⟨_, a⟩ | ⟨A, m', a1, a2, ⟨a, _⟩ | ⟨_, a3, a4, a5⟩⟩
          · exact absurd a z
          · exact absurd a z
          · refine .inr ⟨A, m', a1, a2, .inl ⟨z', a3.run tp ?_ (by omega) (by omega)⟩⟩
            rintro rfl; have h : nb b 12 - 1 = 0 := a3
            omega
        rcases ih k _ _ _ _ _ _ _ W' (T.keep (set_len _ _ _) fun i hi => k' i (by omega)) e with a | ⟨o', G', Z', todo', c1, c2, c3, c4, c5, c6, c7⟩
        · exact .inl a
        · exact .inr ⟨o', G', Z', todo', c1, c2, c3, c4, c5, fun h => c6 (by have := h.resolve_right (fun h => z h.2); by_cases q : 2 ≤ m; exact .inl q; exact .inr ⟨by omega, z'⟩), fun i hi h1 h2 h3 => by rw [c7 i hi h1 h2 h3, k' i h1]⟩
      · rw [if_neg (by rw [Fat.lt']; exact big)]
        have d1 : (bget b 12 - 1).toNat = nb b 12 - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, bget_nb]; simp only [UInt64.reduceToNat]; omega)]; rfl
        generalize bget b 12 - 1 = d at d1 ⊢
        have b9 : (bget b 9).toNat = V.top := W.top
        by_cases q : ((2 ≤ d.toNat ∧ d.toNat < V.top) ∧ nb b 14 < 4096) ∧ nb b (64 + d.toNat) = 0
        · obtain ⟨⟨⟨d2, dt⟩, d14⟩, dm⟩ := q
          have cd := cell_nat tp dt
          rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat, b9, bget_nb, cd]; exact ⟨⟨⟨d2, dt⟩, d14⟩, dm⟩)]
          have af : Fat.after D V d.toNat < 2 ^ 28 := by unfold Fat.after; exact Nat.mod_lt _ (Nat.two_pow_pos 28)
          have n1 : (Change.nx x (Change.tAB x) d + 1).toNat = Fat.after D V d.toNat + 1 := by rw [UInt64.toNat_add, Vw.nx dt]; simp only [UInt64.reduceToNat]; omega
          have t1 : (bget b 14 + 1).toNat = nb b 14 + 1 := by rw [UInt64.toNat_add, bget_nb]; simp only [UInt64.reduceToNat]; omega
          generalize hb : bset (bset (bset b (64 + d) 1) 12 (Change.nx x (Change.tAB x) d + 1)) 14 (bget b 14 + 1) = b1
          have l1 : b1.length = b.length := by rw [← hb]; simp only [set_len]
          have at1 : ∀ i, nb b1 i = if i = 14 then nb b 14 + 1 else if i = 12 then Fat.after D V d.toNat + 1 else if i = 64 + d.toNat then 1 else nb b i := fun i => by
            rw [← hb, nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by rw [cd]; omega), n1, t1, cd]; rfl
          have pu : ∀ i < 64 + V.top, nb (bpush b1 d) i = nb b1 i := fun i hi => by rw [push_nb, if_neg (by omega)]
          have fr : d.toNat ∉ L ++ used o ++ G.flatten ++ Z := fun m => by
            have := W.marks.mark _ dt; rw [dm] at this; split at this
            · cases this
            · split at this
              · cases this
              · rcases List.mem_append.1 m with m | m
                · contradiction
                · contradiction
          have mk : ∀ c < V.top, nb (bpush b1 d) (64 + c) = if c = d.toNat then 1 else nb b (64 + c) := fun c hc => by
            rw [pu _ (by omega), at1, if_neg (by omega), if_neg (by omega)]; by_cases q : c = d.toNat
            · rw [if_pos (by omega), if_pos q]
            · rw [if_neg (by omega), if_neg q]
          obtain ⟨W', e'⟩ := W.longer Vw (d := d.toNat) (by omega) ⟨d2, dt⟩ fr d14 (b' := bpush b1 d) (by rw [push_len]; omega)
            (fun i hi h1 h2 => by rw [pu i (by omega), at1, if_neg h2, if_neg h1, if_neg (by omega)]) (by rw [pu _ (by omega), at1]; rfl) (by rw [pu _ (by omega), at1]; rfl)
            mk
          have T' := (T.keep (b' := b1) l1 fun i hi => by rw [at1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]).push d
          rcases ih (k - 1) _ _ _ _ _ _ _ W' T' (by rw [e', e]) with a | ⟨o', G', Z', todo', c1, c2, c3, c4, c5, c6, c7⟩
          · exact .inl a
          · have ne := c5 (by simp)
            refine .inr ⟨o', G', Z', todo', c1, c2, c3, by rw [List.length_append, List.length_singleton, k1] at c4; omega, fun _ => ne, fun _ _ h => absurd h ne, fun i hi h1 h2 h3 => ?_⟩
            rw [c7 i hi h1 h2 h3, pu i (by omega), at1, if_neg h2, if_neg h1, if_neg (by omega)]
        · rw [if_neg (fun h => by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat, b9, bget_nb] at h
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h; rw [cell_nat tp h2] at h4; exact q ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)]
          exact .inl (bad_bad (by omega) tp W.top)
/-- **The end of the walk: the disk is sound** -/
theorem Walk.sound (C : Checked n D V) {b : Buf} {L o Q} (W : Walk D V b L o [] [] Q) (w : waits o = []) (z : nb b 12 = 0) : Files.sound n D V = true := by
  -- the last directory is finished
  obtain ⟨L', Q', W'⟩ : ∃ L' Q', Walk D V b L' none [] [] Q' := by
    cases o with
    | none => exact ⟨L, Q, W⟩
    | some f =>
      obtain ⟨P, T, fs⟩ := f; have : T = [] := w; subst this
      have wh : Whole D V P := by
        rcases W.chain with ⟨a, _⟩ | ⟨A, m, a1, a2, ⟨_, a3⟩ | ⟨a3, _⟩⟩
        · simp [dirs] at a
        · have : A = [] ∧ m = P := by
            simp only [dirs, List.append_nil] at a1; have l := congrArg List.length a1; rw [List.length_append] at l
            have : A = [] := by simpa using l
            subst this; simpa using a1.symm
          rw [this.2] at a3; exact a3
        · exact absurd z a3
      exact ⟨_, _, W.finish rfl wh (.inr z)⟩
  have q0 : Q' = [] := by have := W'.owed; simp only [found, heads, List.map_nil, List.append_nil] at this; exact List.perm_nil.1 this
  subst q0
  obtain ⟨k, l, K, p⟩ := W'.kin [] [] .nil
  have nd : l.Nodup := by have := W'.once; simp only [used, List.flatten_nil, List.append_nil] at this; rw [List.append_nil] at p; exact p.nodup_iff.2 this
  obtain ⟨u, u1, u2⟩ := kin_uses _ _ _ _ K (K.few nd)
  unfold Files.sound; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨C.total, C.table⟩, C.copies⟩, C.mirror⟩, (Option.any_eq_true _ _).2 ⟨u, u1, (single_true _ _ fun c m => (uses_busy _ _ _ u1 c m).1.2).2 (u2.nodup_iff.2 nd)⟩⟩
end Files
