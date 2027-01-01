-- uses: AllOpts Opts Sort Same Print
/-- of lines in a row with the same key the first is kept -/
def once (k : List UInt8 → List Nat) : List (List UInt8) → List (List UInt8)
  | a :: b :: l => if k a = k b then once k (a :: l) else a :: once k (b :: l)
  | l => l
termination_by l => l.length
/-- `-c`: the number of the first line that may not follow the one before it; `u`: nor may it have the same key. `n` is the
number of the first line of the list -/
def disorderAt (o : Opts) (u : Bool) (n : Nat) : List (List UInt8) → Option Nat
  | a :: b :: l => if !lineOrder o a b || u && decide (keyOf o a = keyOf o b) then some (n + 1) else disorderAt o u (n + 1) (b :: l)
  | _ => none
/-- `sort: disorder at line ` -/
def complaintText : List UInt8 := [115, 111, 114, 116, 58, 32, 100, 105, 115, 111, 114, 100, 101, 114, 32, 97, 116, 32, 108, 105, 110, 101, 32]
def optsOf (l : List (UInt8 × List UInt8)) : Opts := ⟨has 100 l, has 102 l, has 105 l, has 110 l, has 98 l, has 114 l⟩
/-- 114 is `r`, 117 `u`, 98 `b`, 100 `d`, 102 `f`, 105 `i`, 110 `n`, 109 `m` (a merge gives what sorting gives, if the input
is sorted), 99 `c`, 67 `C`. The answer is the status, stdout and stderr. `mergeSort` is Lean's; `lineOrder` (Sort.lean)
orders by the key of the options and then by all bytes, or the other way round -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  match only (options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [] [] args) with
  | none => (2, [], [])
  | some l =>
    let o := optsOf l
    if has 99 l ∨ has 67 l then
      match disorderAt o (has 117 l) 1 (lines inp) with
      | none => (0, [], [])
      | some k => (1, [], if has 67 l then [] else complaintText ++ digits k ++ [10])
    else
      let s := (lines inp).mergeSort (lineOrder o)
      (0, (if has 117 l then once (keyOf o) s else s).flatMap (· ++ [10]), [])
def onceFrom (k : List UInt8 → List Nat) (p : Option (List UInt8)) (l : List (List UInt8)) : List (List UInt8) := match p with | none => once k l | some a => (once k (a :: l)).drop 1
theorem once_head (k : List UInt8 → List Nat) (l : List (List UInt8)) : ∀ a, ∃ t, once k (a :: l) = a :: t := by
  induction l with
  | nil => intro a; exact ⟨[], by rw [once.eq_def]⟩
  | cons b l ih =>
    intro a; rw [once]; split
    · exact ih a
    · exact ⟨_, rfl⟩
/-- the first of a run stands for the others: which one it is does not matter behind it -/
theorem once_same (k : List UInt8 → List Nat) (l : List (List UInt8)) : ∀ a b, k a = k b → (once k (a :: l)).drop 1 = (once k (b :: l)).drop 1 := by
  induction l with
  | nil => intro a b _; simp [once]
  | cons c l ih =>
    intro a b h
    rw [once, once.eq_1 k b c l, ← h]
    split
    · exact ih a b h
    · rfl
theorem onceFrom_some (k : List UInt8 → List Nat) (p a : List UInt8) (l) : onceFrom k (some p) (a :: l) = (if k p = k a then [] else [a]) ++ onceFrom k (some a) l := by
  obtain ⟨t, ht⟩ := once_head k l a
  simp only [onceFrom]; rw [once]; split
  · rename_i h; simpa using once_same k l p a h
  · simp [ht]
theorem onceFrom_none (k : List UInt8 → List Nat) (a : List UInt8) (l) : onceFrom k none (a :: l) = [a] ++ onceFrom k (some a) l := by
  obtain ⟨t, ht⟩ := once_head k l a; simp [onceFrom, ht]
theorem print_eq (t : Opts) (u : Bool) (x : List UInt8) (b : Buf) (S : List UInt64) : ∀ (n : Nat) (p k : UInt64) (o : List UInt8), Slice b k (bsize b) S → S.length ≤ n → (∀ i ∈ S, Within x i) → (p = 0 ∨ Within x p) →
    print n x (code t) (if u then 1 else 0) (len x) p k b o = o ++ (if u then onceFrom (keyOf t) (if p = 0 then none else some (lineAt x p)) (S.map (lineAt x)) else S.map (lineAt x)).flatMap (· ++ [10]) := by
  induction S with
  | nil =>
    intro n p k o h _ _ _
    have h1 : onceFrom (keyOf t) (if p = 0 then none else some (lineAt x p)) [] = [] := by split <;> simp [onceFrom, once]
    cases n <;> cases u <;> simp [print, h.nil.1, h1]
  | cons i S ih =>
    intro n p k o h hn hw hp
    obtain ⟨g1, g2, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have wi := hw i (by simp)
      have hi : ¬ i = 0 := fun q => by have := wi.2.2; subst q; simp at this
      have next := fun o => ih n i (k + 1) o g3 (by simpa using hn) (fun j hj => hw j (by simp [hj])) (.inr wi)
      rw [print, if_pos g1]
      simp only [g2, next, copy_all (lineAt_seg wi), bit, if_neg hi]
      cases u
      · simp [put]
      · by_cases p0 : p = 0
        · subst p0; simp [put, onceFrom_none]
        · have wp : Within x p := hp.resolve_left p0
          rw [keyOrder_eq t (lineAt_seg wp) (lineAt_seg wi) wp.2.2]
          have eq : (cmp (keyOf t (lineAt x p)) (keyOf t (lineAt x i)) == 1) = decide (keyOf t (lineAt x p) = keyOf t (lineAt x i)) := by
            unfold cmp; split
            · rename_i q; simp [q]
            · rename_i q; split <;> simp [q]
          simp only [if_neg p0, List.map_cons, onceFrom_some, eq]
          by_cases q : keyOf t (lineAt x p) = keyOf t (lineAt x i) <;> simp [p0, q, put]
theorem disorder_eq (t : Opts) (u : Bool) (x : List UInt8) (b : Buf) (S : List UInt64) (hS : S.length < 2 ^ 59) (slice : Slice b 0 (bsize b) S) (within : ∀ i ∈ S, Within x i) :
    ∀ (n : Nat) (k : Nat), 0 < k → k ≤ S.length → S.length - k ≤ n →
    (disorder n x (code t) (if u then 1 else 0) (len x) k.toUInt64 (bsize b) b).toNat = (disorderAt t u k ((S.drop (k - 1)).map (lineAt x))).getD 0 := by
  have blen : (bsize b).toNat = S.length := by have := slice.len; simp at this; omega
  have rd' : ∀ i (h : i < S.length) (v : UInt64), v.toNat = i → bget b v = S[i] := by
    intro i h v hv
    have z : ∀ (k : Nat) (c : UInt64) (T : List UInt64), c.toNat = k → Slice b 0 (bsize b) T → k ≤ T.length → Slice b c (bsize b) (T.drop k) := by
      intro k
      induction k with
      | zero => intro c T hc h _; have : c = 0 := UInt64.toNat_inj.1 hc; subst this; simpa using h
      | succ k ih =>
        intro c T hc h hk
        have c1 : (c - 1).toNat = k := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hc]; simp
        have p := ih (c - 1) T c1 h (by omega)
        rw [List.drop_eq_getElem_cons (show k < T.length by omega)] at p
        obtain ⟨_, _, g3⟩ := p.cons
        rwa [UInt64.sub_add_cancel] at g3
    have := z i v S hv slice (by omega)
    rw [List.drop_eq_getElem_cons h] at this
    exact this.cons.2.1
  intro n
  induction n with
  | zero =>
    intro k k0 kS hn
    have : k = S.length := by omega
    subst this
    rw [List.drop_eq_getElem_cons (show S.length - 1 < S.length by omega), List.drop_of_length_le (show S.length ≤ S.length - 1 + 1 by omega)]
    simp [disorder, disorderAt]
  | succ n ih =>
    intro k k0 kS hn
    have kn : (k.toUInt64).toNat = k := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have first : S.drop (k - 1) = S[k - 1]'(by omega) :: S.drop k := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
    rw [disorder]
    by_cases q : k < S.length
    · have lt : k.toUInt64 < bsize b := by rw [lt64, kn, blen]; exact q
      have second : S.drop k = S[k] :: S.drop (k + 1) := List.drop_eq_getElem_cons q
      have k1 : (k.toUInt64 - 1).toNat = k - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), kn]; simp
      have gp := rd' (k - 1) (by omega) _ k1
      have gi := rd' k q _ kn
      have wp := within (S[k - 1]'(by omega)) (List.getElem_mem _)
      have wi := within (S[k]) (List.getElem_mem _)
      rw [if_pos lt, first, second]
      simp only [gp, gi, List.map_cons, disorderAt]
      have le := lineLe_eq t wp wi
      have le0 : (lineLe x (code t) (len x) (S[k - 1]'(by omega)) (S[k]) == 0) = !lineOrder t (lineAt x (S[k - 1]'(by omega))) (lineAt x (S[k])) := by
        have ite2 : ∀ (p q r : Bool), (if p then (if q then (0 : UInt64) else 1) else if r then 0 else 1) = 0 ∨ (if p then (if q then (0 : UInt64) else 1) else if r then 0 else 1) = 1 := by
          intro p q r; cases p <;> cases q <;> cases r <;> simp
        have two : ∀ i j, lineLe x (code t) (len x) i j = 0 ∨ lineLe x (code t) (len x) i j = 1 := fun i j => ite2 _ _ _
        rw [← le]; rcases two (S[k - 1]'(by omega)) (S[k]) with h | h <;> rw [h] <;> rfl
      have eq : (keyOrder x (code t) (S[k - 1]'(by omega)) (lineEnd (len' x) x (S[k - 1]'(by omega)) (len x)) (S[k]) (lineEnd (len' x) x (S[k]) (len x)) == 1)
          = decide (keyOf t (lineAt x (S[k - 1]'(by omega))) = keyOf t (lineAt x (S[k]))) := by
        rw [keyOrder_eq t (lineAt_seg wp) (lineAt_seg wi) wp.2.2]
        unfold cmp; split
        · rename_i h; simp [h]
        · rename_i h; split <;> simp [h]
      simp only [le0, eq, bit]
      split
      · rw [UInt64.toNat_add, kn]; simp; omega
      · have succ : k.toUInt64 + 1 = (k + 1).toUInt64 := by
          apply UInt64.toNat_inj.1
          rw [UInt64.toNat_add, kn, Nat.toUInt64_eq, UInt64.toNat_ofNat']; simp
        have := ih (k + 1) (by omega) (by omega) (by omega)
        rw [succ, this, show k + 1 - 1 = k by omega, second, List.map_cons]
    · have ks : k = S.length := by omega
      have : ¬ k.toUInt64 < bsize b := by rw [lt64, kn, blen]; omega
      rw [if_neg this, first, List.drop_of_length_le (show S.length ≤ k by omega)]
      simp [disorderAt]
theorem complaint_eq (x o : List UInt8) : complaint x o = o ++ complaintText := by simp [complaint, complaintText, put]
theorem disorderAt_pos (t : Opts) (u : Bool) (l : List (List UInt8)) : ∀ n k, disorderAt t u n l = some k → 0 < k := by
  induction l with
  | nil => intro n k h; simp [disorderAt] at h
  | cons a l ih =>
    intro n k h
    cases l with
    | nil => simp [disorderAt] at h
    | cons b l =>
      rw [disorderAt] at h; split at h
      · simp at h; omega
      · exact ih _ _ h
theorem sort_correct : ∀ args fs inp, Fine args fs inp → fs.length = 0 →
    m (block args fs inp) = (spec args fs inp).2.1 ++ [0] ++ (spec args fs inp).2.2 ++ [(spec args fs inp).1] := by
  intro args fs inp h hf
  have hg := all_eq (f := 0x24625c00000008) (w := 0) (F := [114, 117, 98, 100, 102, 105, 110, 109, 99, 67]) (W := []) h (masked _ _ (by decide)) (masked _ _ (by decide))
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hc := options_count [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [] [] args
  generalize block args fs inp = x at *
  have hx := hb.le
  simp only [UInt64.reduceToNat] at hx
  rw [m, spec]
  simp only []
  generalize getAll (len' x) x 1 (argsEnd x) 10241246438096904 0 0 bnew = g at *
  have bad : g.ops ≠ argsEnd x → only (options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [] [] args) = none →
      (if (g.ops != argsEnd x) = true then put (put [] 0) 2 else put (put [] 0) 0) = [0, 2] := by
    intro q _; rw [if_pos (by simpa using q)]; rfl
  match ho : options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [] [] args with
  | none =>
    rw [ho] at hg; have hg : g.ops = 0 := hg
    have : ¬ argsEnd x = 0 := fun q => by rw [q] at hx; simp at hx
    rw [if_pos (by rw [hg]; simpa using Ne.symm this)]; rfl
  | some (l, o :: ops) =>
    rw [ho] at hg
    have : g.ops ≠ argsEnd x := fun q => by simpa using (ops_end hg.2.1).1 q
    rw [if_pos (by simpa using this)]; rfl
  | some (l, []) =>
    rw [ho] at hg
    obtain ⟨_, g2, _, t, t1, t2⟩ := hg
    have ge : g.ops = argsEnd x := g2.nil_eq
    have hl : l.length ≤ (words args).length := by have := hc l [] ho; simpa using this
    have tl := listed_len l t t2
    have tb : g.b = t := by rw [t1]; rfl
    have flags : ∀ c : UInt8, flag x c.toUInt64 g.b = if has c l then 1 else 0 := by
      intro c
      have := flagIn_eq c l (len' x) 0 [] t t2 rfl (by simp only [List.nil_append]; have := hx.2.2; have := hx.2.1; omega) (by unfold len'; have := hx.2.1; omega)
      rw [flag, tb]; simpa using this
    have f100 := flags 100; have f102 := flags 102; have f105 := flags 105; have f110 := flags 110; have f98 := flags 98
    have f114 := flags 114; have f117 := flags 117; have f99 := flags 99; have f67 := flags 67
    simp only [show UInt8.toUInt64 100 = 100 from rfl, show UInt8.toUInt64 102 = 102 from rfl, show UInt8.toUInt64 105 = 105 from rfl, show UInt8.toUInt64 110 = 110 from rfl,
      show UInt8.toUInt64 98 = 98 from rfl, show UInt8.toUInt64 114 = 114 from rfl, show UInt8.toUInt64 117 = 117 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 67 = 67 from rfl] at f100 f102 f105 f110 f98 f114 f117 f99 f67
    have mode : flag x 100 g.b + 2 * flag x 102 g.b + 4 * flag x 105 g.b + 8 * flag x 110 g.b + 16 * flag x 98 g.b + 32 * flag x 114 g.b = code (optsOf l) := by
      rw [f100, f102, f105, f110, f98, f114, code, optsOf]
      cases has 100 l <;> cases has 102 l <;> cases has 105 l <;> cases has 110 l <;> cases has 98 l <;> cases has 114 l <;> rfl
    rw [if_neg (by simp [ge]), mode, f117, f99, f67]
    simp only [only]
    generalize optsOf l = opt
    obtain ⟨L, l1, l2, l3⟩ := starts_eq inp (len' x) x (argsEnd x) bnew (by simp at hx; omega) hi hi.fuel
    have hle := hi.le
    have hL : L.length ≤ inp.length := by have := lines_le inp; rw [← l3] at this; simpa using this
    have eL : starts (len' x) x (argsEnd x) (len x) bnew = L := by rw [l1]; rfl
    simp only [eL]
    have hL2 : L.length < 2 ^ 59 := by omega
    have hk := bsize_eq L (show L.length < 2 ^ 60 by omega)
    by_cases chk : has 99 l = true ∨ has 67 l = true
    · rw [if_pos (by simpa using chk), if_pos chk, check]
      have w : (if bsize L == 0 then 0 else disorder (len' x) x (code opt) (if has 117 l then 1 else 0) (len x) 1 (bsize L) L).toNat = (disorderAt opt (has 117 l) 1 (lines inp)).getD 0 := by
        by_cases e : L = []
        · subst e; rw [← l3]; rfl
        · have n0 : 0 < L.length := List.length_pos_iff.2 e
          have : ¬ bsize L = 0 := fun q => by rw [q] at hk; simp at hk; omega
          rw [if_neg (by simpa using this)]
          have := disorder_eq opt (has 117 l) x L L hL2 (Slice.all L (by omega)) l2 (len' x) 1 (by decide) n0 (by have := hi.fuel; omega)
          simpa [l3] using this
      cases d : disorderAt opt (has 117 l) 1 (lines inp) with
      | none =>
        rw [d] at w
        have z : (if bsize L == 0 then 0 else disorder (len' x) x (code opt) (if has 117 l then 1 else 0) (len x) 1 (bsize L) L) = 0 := UInt64.toNat_inj.1 (by simpa using w)
        simp only [z, beq_self_eq_true, if_true]; rfl
      | some k =>
        rw [d] at w; simp only [Option.getD_some] at w
        have k0 := disorderAt_pos _ _ _ _ _ d
        generalize (if bsize L == 0 then 0 else disorder (len' x) x (code opt) (if has 117 l then 1 else 0) (len x) 1 (bsize L) L) = v at w ⊢
        have nz : ¬ v = 0 := fun q => by rw [q] at w; simp at w; omega
        rw [if_neg (by simpa using nz)]
        simp only [bit']
        cases q : has 67 l
        · simp only [Bool.false_eq_true, if_false, dec20, complaint_eq, put, w]; simp
        · simp only [if_true]; rfl
    · rw [if_neg (by simpa using chk), if_neg chk]
      obtain ⟨C, S, s1, s2, s3, s4, s5⟩ := sorted_eq opt x 64 0 (bsize L) _ L L (Slice.all L (by omega)) hk l2 (by omega) (by have := hi.fuel; omega) (by omega)
      simp only [s1]
      have hs := Slice.last (b := L ++ C) (l := S) (k := bsize L) (by simp; omega) (by rw [hk, s2])
      rw [print_eq opt _ x _ S _ 0 _ _ hs (by have := hi.fuel; omega) s4 (.inl rfl), s5.eq, l3]
      simp [put, onceFrom]
