-- uses: Text Opts Files
/-- the character behind a backslash: 110 `n`, 116 `t`, 48 `0` (nothing at all), 98 `b`, 102 `f`, 114 `r`, 118 `v`; every other is itself -/
def escaped (c : UInt8) : List UInt8 :=
  if c = 110 then [10] else if c = 116 then [9] else if c = 48 then [] else if c = 98 then [8] else if c = 102 then [12] else if c = 114 then [13] else if c = 118 then [11] else [c]
/-- the separators in LIST; `none` if a backslash is the last character -/
def seps : List UInt8 → Option (List (List UInt8))
  | [] => some []
  | [92] => none
  | 92 :: c :: t => (seps t).map (escaped c :: ·)
  | c :: t => (seps t).map ([c] :: ·)
/-- line k of both texts with `d` between them -/
def side (d : List UInt8) : List (List UInt8) → List (List UInt8) → List UInt8
  | [], [] => []
  | a :: s, [] => a ++ d ++ [10] ++ side d s []
  | [], b :: t => d ++ b ++ [10] ++ side d [] t
  | a :: s, b :: t => a ++ d ++ b ++ [10] ++ side d s t
/-- the lines of one text with the separators `ds` between them, and `D` again and again after those -/
def chain (D : List (List UInt8)) : List (List UInt8) → List (List UInt8) → List UInt8
  | _, [] => []
  | _, [a] => a
  | ds, a :: b :: t => a ++ ds.headD [] ++ chain D (if ds.tail = [] then D else ds.tail) (b :: t)
/-- the lines of one text two by two with `d` between them -/
def pairwise (d : List UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [a] => a ++ d ++ [10]
  | a :: b :: t => a ++ d ++ b ++ [10] ++ pairwise d t
/-- 115 is `s`, 100 `d`; without -d it is a tab. Two file operands; 45 is `-`. Without -s and with `- -` the first file holds all of stdin -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [115] [100] [] args with
  | some (l, [a, b]) =>
    let f := lines (files.getD 0 [])
    let g := lines (files.getD 1 [])
    match seps ((valueOf 100 l).getD [9]) with
    | none => (1, [])
    | some D => (0, if has 115 l then chain D D f ++ [10] ++ chain D D g ++ [10]
        else if a = [45] ∧ b = [45] then pairwise (D.headD []) f else side (D.headD []) f g)
  | _ => (1, [])
/-- `sep` behind a backslash -/
def esc (c : UInt64) : UInt64 := if c == 110 then 10 else if c == 116 then 9 else if c == 48 then 256 else if c == 92 then 92 else if c == 98 then 8 else if c == 102 then 12 else if c == 114 then 13 else if c == 118 then 11 else c
theorem putSep_eq (x : List UInt8) (c : UInt64) (o : List UInt8) : putSep x c o = o ++ if c < 256 then [c.toUInt8] else [] := by unfold putSep; split <;> simp [put]
theorem esc_eq : ∀ c : UInt8, (if esc c.toUInt64 < 256 then [(esc c.toUInt64).toUInt8] else []) = escaped c := allBytes (by decide)
theorem plain_eq : ∀ c : UInt8, (if c.toUInt64 < 256 then [c.toUInt64.toUInt8] else []) = [c] := allBytes (by decide)
/-- the first separator, and where the next one is -/
theorem sep_eq {x p i j u} (hu : u ≠ []) (h0 : 0 ∉ u) (h : Seg x i j u) (hj : rd x j = 0) {ds} (hs : seps u = some ds) :
    ∃ d ds' k u', ds = d :: ds' ∧ (∀ o, putSep x (sep x i) o = o ++ d) ∧ next x p i = (if u' = [] then p else k) ∧ 0 ∉ u' ∧ Seg x k j u' ∧ seps u' = some ds' ∧ u'.length < u.length := by
  have stop : ∀ (k : UInt64) (u' : List UInt8), 0 ∉ u' → Seg x k j u' → (rd x k == 0) = decide (u' = []) := by
    intro k u' h0 h; cases u' with
    | nil => rw [h.nil_eq, hj]; rfl
    | cons b u' => rw [h.cons.2.1]; simp at h0; simp [zero8, Ne.symm h0.1]
  match u, hu with
  | c :: t, _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at h0
    by_cases hc : c = 92
    · subst hc
      cases t with
      | nil => simp [seps] at hs
      | cons b t =>
        simp only [seps, Option.map_eq_some_iff] at hs
        obtain ⟨ds', s1, s2⟩ := hs
        obtain ⟨k1, k2, k3, _⟩ := g3.cons
        have h1 : 0 ∉ t := by have := h0.2; simp at this; exact this.2
        have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
        rw [e2] at k3
        refine ⟨escaped b, ds', i + 2, t, s2.symm, fun o => ?_, ?_, h1, k3, s1, by simp; omega⟩
        · rw [putSep_eq, ← esc_eq]; simp [sep, g2, k2, esc]
        · simp only [next, g2, beq_self_eq_true, if_true, show (UInt8.toUInt64 92 == 92) = true from rfl, stop _ _ h1 k3, decide_eq_true_eq]
    · have hs : (seps t).map ([c] :: ·) = some ds := by rw [← hs, seps]; intro q; exact absurd q hc; intro _ _ q; exact absurd q hc
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨ds', s1, s2⟩ := hs
      have hb : (c.toUInt64 == 92) = false := by simp [eqn, hc]
      refine ⟨[c], ds', i + 1, t, s2.symm, fun o => ?_, ?_, h0.2, g3, s1, by simp⟩
      · rw [putSep_eq, show sep x i = c.toUInt64 by rw [sep, g2, if_pos (by simp [eqn, hc])], plain_eq]
      · simp only [next, g2, hb, Bool.false_eq_true, if_false, stop _ _ h0.2 g3, decide_eq_true_eq]
theorem badList_eq (n : Nat) : ∀ (x : List UInt8) (i j : UInt64) (u : List UInt8), 0 ∉ u → Seg x i j u → rd x j = 0 → u.length ≤ n → (badList n x i == 1) = decide (seps u = none) := by
  induction n with
  | zero => intro x i j u _ h _ hn; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)]; rfl
  | succ n ih =>
    intro x i j u h0 h hj hn
    match u with
    | [] => rw [badList, h.nil_eq, hj]; rfl
    | c :: t =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      simp only [List.mem_cons, not_or] at h0; simp only [List.length_cons] at hn
      rw [badList, g2, if_neg (by simp [zero8, Ne.symm h0.1])]
      by_cases hc : c = 92
      · subst hc; rw [if_neg (by decide)]
        cases t with
        | nil => rw [g3.nil_eq, hj]; rfl
        | cons b t =>
          obtain ⟨k1, k2, k3, _⟩ := g3.cons
          have h1 := h0.2; simp only [List.mem_cons, not_or] at h1; simp only [List.length_cons] at hn
          have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
          rw [e2] at k3
          rw [k2, if_neg (by simp [zero8, Ne.symm h1.1]), ih x _ j t h1.2 k3 hj (by omega)]; simp [seps]
      · rw [if_pos (by simp [eqn, hc]), ih x _ j t h0.2 g3 hj (by omega), seps]
        · simp
        · intro q; exact absurd q hc
        · intro _ _ q; exact absurd q hc
theorem side_eq (c : UInt64) (d : List UInt8) (x : List UInt8) (hd : ∀ o, putSep x c o = o ++ d) (n : Nat) : ∀ (i e k f : UInt64) (s t o : List UInt8), Seg x i e s → Seg x k f t → s.length + t.length ≤ n →
    side0 n x c i e k f o = o ++ side d (lines s) (lines t) := by
  induction n with
  | zero =>
    intro i e k f s t o h h' hn
    have h1 : s = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp [side0, lines_nil, side]
  | succ n ih =>
    intro i e k f s t o h h' hn
    -- a text that has ended: its line is empty and nothing changes
    have over : ∀ (i e : UInt64), Seg x i e [] → Seg x i (lineEnd (len' x) x i e) [] ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e [] := by
      intro i e h; cases h.nil_eq
      rw [(lineEnd_iff h).2 (by simp), nextLine, if_neg (by simp [lt64])]; exact ⟨h, h⟩
    rw [side0]
    by_cases hs : s = [] <;> by_cases ht : t = []
    · subst hs; subst ht; rw [if_neg (by simp [h.nil, h'.nil])]; simp [lines_nil, side]
    · subst hs
      obtain ⟨w', t', g1, _, g3, g4, g5, _⟩ := line_step h' ht
      obtain ⟨u1, u2⟩ := over i e h
      rw [if_pos (by simp [h'.pos ht])]
      simp only [copy_all u1, hd, copy_all g4, put_eq]
      rw [ih _ e _ f [] t' _ u2 g5 (by simp at hn ⊢; omega), g1, lines_nil, side]; simp
    · subst ht
      obtain ⟨w, s', f1, _, f3, f4, f5, _⟩ := line_step h hs
      obtain ⟨u1, u2⟩ := over k f h'
      rw [if_pos (by simp [h.pos hs])]
      simp only [copy_all u1, hd, copy_all f4, put_eq]
      rw [ih _ e _ f s' [] _ f5 u2 (by simp at hn ⊢; omega), f1, lines_nil, side]; simp
    · obtain ⟨w, s', f1, _, f3, f4, f5, _⟩ := line_step h hs
      obtain ⟨w', t', g1, _, g3, g4, g5, _⟩ := line_step h' ht
      rw [if_pos (by simp [h.pos hs])]
      simp only [copy_all f4, hd, copy_all g4, put_eq]
      rw [ih _ e _ f s' t' _ f5 g5 (by omega), f1, g1, side]; simp
/-- q is a place in LIST with the separators `ds` from there on; or it is 0 and there is one separator, `c` -/
def At (x : List UInt8) (c p : UInt64) (D : List (List UInt8)) (q : UInt64) (ds : List (List UInt8)) : Prop :=
  (p = 0 ∧ q = 0 ∧ D.tail = [] ∧ ds = D ∧ ∀ o, putSep x c o = o ++ D.headD []) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ ∃ j u, u ≠ [] ∧ 0 ∉ u ∧ Seg x q j u ∧ rd x j = 0 ∧ seps u = some ds)
theorem serial_eq (x : List UInt8) (c p : UInt64) (D : List (List UInt8)) (hp : At x c p D p D) (n : Nat) : ∀ (q i e : UInt64) (ds : List (List UInt8)) (l o : List UInt8), At x c p D q ds → Seg x i e l → l.length < n →
    serial n x c p q i e o = o ++ chain D ds (lines l) ++ [10] := by
  induction n with
  | zero => intro q i e ds l o _ _ h; omega
  | succ n ih =>
    intro q i e ds l o hq h hn
    rw [serial]
    by_cases hl : l = []
    · subst hl; cases h.nil_eq
      rw [(lineEnd_iff h).2 (by simp), nextLine, if_neg (by simp [lt64])]
      simp [lt64, copy_all h, lines_nil, chain, put]
    · obtain ⟨a, b, h1, _, h3, h4, h5, _⟩ := line_step h hl
      by_cases hb : b = []
      · subst hb; simp only [h5.nil, if_false, copy_all h4, h1, lines_nil, chain, put_eq]; rfl
      · obtain ⟨a', t, hl2⟩ := List.exists_cons_of_ne_nil (lines_ne hb)
        simp only [h5.pos hb, if_true, copy_all h4, h1, beq_iff_eq]
        rcases hq with ⟨p0, q0, d2, d3, d1⟩ | ⟨p0, q0, j, u, u1, u2, u3, u4, u5⟩
        · rw [if_pos q0, d1, ih q _ e ds b _ (.inl ⟨p0, q0, d2, d3, d1⟩) h5 (by omega), hl2]
          subst d3; simp [chain, d2]
        · rw [if_neg q0]
          obtain ⟨d, ds', k, u', v1, v2, v3, v4, v5, v6, v7⟩ := sep_eq (p := p) u1 u2 u3 u4 u5
          have hu : u' = [] ↔ ds' = [] := by
            constructor
            · intro r; subst r; simpa [seps] using v6
            · intro r; subst r
              cases u' with
              | nil => rfl
              | cons b u' => obtain ⟨_, _, _, _, w, _⟩ := sep_eq (p := p) (by simp) v4 v5 u4 v6; simp at w
          rw [v2, v3, hl2]; subst v1; simp only [chain, List.headD_cons, List.tail_cons]
          by_cases hu' : u' = []
          · simp only [hu.1 hu', hu', if_true]; rw [ih p _ e D b _ hp h5 (by omega), hl2]; simp
          · have kn : k ≠ 0 := by
              refine ne_zero_of_seg v5 ?_
              have l1 := v5.le; have l2 := u3.le
              have : 0 < q.toNat := Nat.pos_of_ne_zero fun r => q0 (UInt64.toNat_inj.1 r)
              omega
            have n' : ¬ ds' = [] := fun r => hu' (hu.2 r)
            simp only [n', hu', if_false]; rw [ih k _ e ds' b _ (.inr ⟨p0, kn, j, u', hu', v4, v5, u4, v6⟩) h5 (by omega), hl2]; simp
theorem twos_eq (c : UInt64) (d : List UInt8) (x : List UInt8) (hd : ∀ o, putSep x c o = o ++ d) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → twos n x c i e o = o ++ pairwise d (lines l) := by
  have main : ∀ n, ∀ (l : List UInt8) (i : UInt64) (o : List UInt8), l.length ≤ n → ∀ m, Seg x i e l → l.length ≤ m → twos m x c i e o = o ++ pairwise d (lines l) := by
    intro n
    induction n with
    | zero =>
      intro l i o hn m h _
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; cases m <;> simp [twos, h.nil, lines_nil, pairwise]
    | succ n ih =>
      intro l i o hn m h hm
      by_cases hl : l = []
      · subst hl; cases m <;> simp [twos, h.nil, lines_nil, pairwise]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hm))
        obtain ⟨a, r, h1, _, h3, h4, h5, _⟩ := line_step h hl
        rw [twos, if_pos (h.pos hl)]
        simp only [copy_all h4, hd]
        by_cases hr : r = []
        · subst hr
          have q : nextLine (lineEnd (len' x) x i e) e = e := h5.nil_eq
          have z : Seg x e e [] := by rw [q] at h5; exact h5
          have le : lineEnd (len' x) x e e = e := (lineEnd_iff z).2 (by simp)
          have nl : nextLine e e = e := by rw [nextLine, if_neg (by simp [lt64])]
          have c0 : ∀ o, copy (len' x) x e e o = o := fun o => by rw [copy_all z]; simp
          have t0 : ∀ o, twos m x c e e o = o := fun o => by cases m <;> simp [twos, lt64]
          rw [q, le, nl, c0, t0, h1, lines_nil, pairwise]; simp [put]
        · obtain ⟨b, r', g1, _, g3, g4, g5, _⟩ := line_step h5 hr
          simp only [copy_all g4, put_eq]
          rw [ih r' _ _ (by omega) m g5 (by omega), h1, g1, pairwise]; simp
  intro n i o h hn
  exact main l.length l i o (Nat.le_refl _) n h hn
theorem dash_eq {x i e a as} (h : Seg x i e (words (a :: as))) (ha : 0 ∉ a) : dash x i = if a = [45] then 1 else 0 := by
  obtain ⟨g1, g2, _, _⟩ := arg_step h ha
  match a, g1, ha with
  | [], g1, _ => rw [dash, show rd x i = 0 from g1.nil_eq ▸ g2]; rfl
  | [c], g1, ha =>
    obtain ⟨_, k2, k3, _⟩ := g1.cons
    have z : rd x (i + 1) = 0 := k3.nil_eq ▸ g2
    simp [dash, k2, z, eqn]
  | c :: d :: t, g1, ha =>
    obtain ⟨_, k2, k3, _⟩ := g1.cons
    have hd : d ≠ 0 := by simp at ha; exact Ne.symm ha.2.1
    simp [dash, k2, k3.cons.2.1, zero8, hd]
theorem paste_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0x73) (w := 0x64) (F := [115]) (W := [100]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  have hfu : f.length < len' (block args [f, g] inp) := by
    have l1 := p1.le; have l2 := (block_at h).1.le; rw [UInt64.toNat_add] at l1; simp only [UInt64.reduceToNat] at l1 l2; unfold len'; omega
  have hgu : g.length < len' (block args [f, g] inp) := by
    have l1 := p2.le; have l2 := p1.le; rw [UInt64.toNat_add] at l1; simp only [UInt64.reduceToNat] at l1; unfold len'; omega
  generalize block args [f, g] inp = x at *
  have h1 := (op 100).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 100 = 100 from rfl] at h1
  -- the operands: the program goes on only with exactly two
  have words2 : ∀ (ops : List (List UInt8)) (p : UInt64), p ≠ 0 → Seg x p (argsEnd x) (words ops) → (∀ a ∈ ops, 0 ∉ a) → ops.length ≠ 2 →
      (p == 0 || !(decide (p < argsEnd x)) || !(decide (argEnd (len' x) x p + 1 < argsEnd x)) || argEnd (len' x) x (argEnd (len' x) x p + 1) + 1 != argsEnd x) = true := by
    intro ops p hp h h0 hn
    match ops, h, h0, hn with
    | [], h, _, _ => simp [h.nil_eq, lt64]
    | [a], h, h0, _ =>
      obtain ⟨_, _, g3, _⟩ := arg_step h (h0 a (by simp))
      simp [g3.nil_eq, lt64]
    | [_, _], _, _, hn => exact absurd rfl hn
    | a :: b :: c :: t, h, h0, _ =>
      obtain ⟨_, _, g3, _⟩ := arg_step h (h0 a (by simp))
      obtain ⟨_, _, k3, _⟩ := arg_step g3 (h0 b (by simp))
      have : argEnd (len' x) x (argEnd (len' x) x p + 1) + 1 ≠ argsEnd x := fun q => by simpa using (ops_end k3).1 q
      simp [this]
  match ho : options [115] [100] [] args with
  | none =>
    rw [ho] at h1
    have z : (optOf x 0x73 0x64 100).ops = 0 := by
      have := (op 100); rw [ho] at this; exact this
    rw [if_pos (by simp [z])]
    rfl
  | some (l, []) | some (l, [_]) | some (l, _ :: _ :: _ :: _) =>
    have r := op 100
    rw [ho] at r
    simp only [show UInt8.toUInt64 100 = 100 from rfl] at r
    obtain ⟨p0, pw, pz, _⟩ := r
    rw [if_pos (words2 _ _ p0 pw pz (by simp))]
    rfl
  | some (l, [a, b]) =>
    have r := op 100
    rw [ho] at r
    simp only [show UInt8.toUInt64 100 = 100 from rfl] at r
    obtain ⟨p0, pw, pz, _⟩ := r
    rw [ho] at op
    obtain ⟨q1, _, q3, q4⟩ := arg_step pw (pz a (by simp))
    obtain ⟨_, _, k3, k4⟩ := arg_step q3 (pz b (by simp))
    have last := k3.nil_eq
    have good : ((optOf x 0x73 0x64 100).ops == 0 || !(decide ((optOf x 0x73 0x64 100).ops < argsEnd x)) || !(decide (argEnd (len' x) x (optOf x 0x73 0x64 100).ops + 1 < argsEnd x))
        || argEnd (len' x) x (argEnd (len' x) x (optOf x 0x73 0x64 100).ops + 1) + 1 != argsEnd x) = false := by
      simp [p0, q4, k4, last]
    have d1 := dash_eq pw (pz a (by simp))
    have d2 := dash_eq q3 (pz b (by simp))
    have both : (dash x (optOf x 0x73 0x64 100).ops == 1 && dash x (argEnd (len' x) x (optOf x 0x73 0x64 100).ops + 1) == 1) = decide (a = [45] ∧ b = [45]) := by
      rw [d1, d2]; by_cases u : a = [45] <;> by_cases v : b = [45] <;> simp [u, v]
    have hs := (op 115).given
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at hs
    simp only [good, Bool.false_eq_true, if_false, List.getD_cons_zero, List.getD_cons_succ, both]
    -- what follows once the list of separators is known
    have fin : ∀ (c p : UInt64) (D : List (List UInt8)), At x c p D p D → (∀ o, putSep x (if p == 0 then c else sep x p) o = o ++ D.headD []) →
        (if ((optOf x 0x73 0x64 115).val == 0) = true then
            (if (decide (a = [45] ∧ b = [45])) = true then
              twos (len' x) x (if p == 0 then c else sep x p) (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (put [] 0)
            else side0 (len' x) x (if p == 0 then c else sep x p) (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (argsEnd x + 4 + size x (argsEnd x) + 4) (argsEnd x + 4 + size x (argsEnd x) + 4 + size x (argsEnd x + 4 + size x (argsEnd x))) (put [] 0))
          else serial (len' x) x (if p == 0 then c else sep x p) p p (argsEnd x + 4 + size x (argsEnd x) + 4) (argsEnd x + 4 + size x (argsEnd x) + 4 + size x (argsEnd x + 4 + size x (argsEnd x)))
            (serial (len' x) x (if p == 0 then c else sep x p) p p (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (put [] 0))) =
        0 :: (if has 115 l then chain D D (lines f) ++ [10] ++ chain D D (lines g) ++ [10] else if a = [45] ∧ b = [45] then pairwise (D.headD []) (lines f) else side (D.headD []) (lines f) (lines g)) := by
      intro c p D hA hc
      have hA' : At x (if p == 0 then c else sep x p) p D p D := by
        rcases hA with ⟨p0, r⟩ | r
        · exact .inl ⟨p0, by simpa [p0] using r⟩
        · exact .inr r
      rw [twos_eq _ _ x hc _ f _ _ _ p1 (Nat.le_of_lt hfu), side_eq _ _ x hc _ _ _ _ _ f g _ p1 p2 (two_fit p1 p2), serial_eq x _ p D hA' _ p _ _ D f _ hA' p1 hfu, serial_eq x _ p D hA' _ p _ _ D g _ hA' p2 hgu]
      unfold has; cases hv : valueOf 115 l with
      | none =>
        rw [if_pos (by simp [hs.2 hv])]
        by_cases q : a = [45] ∧ b = [45]
        · simp [q, put]
        · rw [if_neg (by simpa using q)]; simp [q, put]
      | some w =>
        rw [if_neg (by simp [hs, hv])]
        simp [put]
    cases hv : valueOf 100 l with
    | none =>
      have := fin 9 0 [[9]] (.inl ⟨rfl, rfl, rfl, rfl, fun o => rfl⟩) (fun o => rfl)
      have z0 : (optOf x 0x73 0x64 100).val = 0 := (op 100).given.2 hv
      simp only [z0, beq_self_eq_true, Bool.true_or, if_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at this ⊢; exact this
    | some u =>
      obtain ⟨z1, z2, j, z3, z4⟩ := (op 100).value hv (by simp)
      simp only [show UInt8.toUInt64 100 = 100 from rfl] at z1 z3
      by_cases hu : u = []
      · subst hu
        have := fin 256 0 [] (.inl ⟨rfl, rfl, rfl, rfl, fun o => by simp [putSep]⟩) (fun o => by simp [putSep])
        have zj : ¬ j = 0 := z3.nil_eq ▸ z1
        simp only [z1, zj, z3.nil_eq, z4, beq_iff_eq, if_false, beq_self_eq_true, Bool.or_true, if_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true] at this ⊢; exact this
      · have hr : ¬ rd x (optOf x 0x73 0x64 100).val = 0 := by
          cases u with
          | nil => exact absurd rfl hu
          | cons b u => rw [z3.cons.2.1]; simp at z2; simp [zero8, Ne.symm z2.1]
        have hbl := badList_eq _ x _ j u z2 z3 z4 z3.fuel
        simp only [beq_iff_eq, z1, hr, Bool.or_eq_true, or_self, if_false, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true, true_and, Option.getD_some] at hbl ⊢
        cases hD : seps u with
        | none => rw [hD] at hbl; simp only [decide_true, beq_iff_eq] at hbl; rw [if_pos hbl]; rfl
        | some D =>
          rw [hD] at hbl; simp only [reduceCtorEq, decide_false, beq_eq_false_iff_ne, ne_eq] at hbl
          rw [if_neg hbl]
          obtain ⟨d, ds', k, u', v1, v2, _⟩ := sep_eq (p := 0) hu z2 z3 z4 hD
          have := fin 0 (optOf x 0x73 0x64 100).val D (.inr ⟨z1, z1, j, u, hu, z2, z3, z4, hD⟩) (fun o => by rw [if_neg (by simpa using z1), v2, v1]; rfl)
          simp only [beq_iff_eq, z1, if_false] at this ⊢; exact this
