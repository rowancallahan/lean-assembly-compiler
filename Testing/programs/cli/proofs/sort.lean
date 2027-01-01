-- uses: AllOpts Opts Sort Keys Same Print
/-- of lines in a row that compare equal the first is kept -/
def once (f : List UInt8 → List UInt8 → UInt64) : List (List UInt8) → List (List UInt8)
  | a :: b :: l => if f a b = 1 then once f (a :: l) else a :: once f (b :: l)
  | l => l
termination_by l => l.length
/-- `-c`: the number of the first line that may not follow the one before it; `u`: nor may it have the same key. `n` is the
number of the first line of the list -/
def disorderAt (c : Conf) (u : Bool) (n : Nat) : List (List UInt8) → Option Nat
  | a :: b :: l => if !lineOrder c a b || u && decide (byAll c a b = 1) then some (n + 1) else disorderAt c u (n + 1) (b :: l)
  | _ => none
/-- `sort: disorder at line ` -/
def complaintText : List UInt8 := [115, 111, 114, 116, 58, 32, 100, 105, 115, 111, 114, 100, 101, 114, 32, 97, 116, 32, 108, 105, 110, 101, 32]
def optsOf (l : List (UInt8 × List UInt8)) : Opts := ⟨has 100 l, has 102 l, has 105 l, has 110 l, has 98 l, has 114 l⟩
/-- 114 is `r`, 117 `u`, 98 `b`, 100 `d`, 102 `f`, 105 `i`, 110 `n`, 109 `m` (a merge gives what sorting gives, if the input
is sorted), 99 `c`, 67 `C`, 107 `k`, 116 `t`. The answer is the status, stdout and stderr. `mergeSort` is Lean's;
`lineOrder` (Sort.lean) orders by the keys (`byAll`) and then by all bytes -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  match only (options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [107, 116] [] args) with
  | none => (2, [], [])
  | some l =>
    if !goodOpts l then (2, [], []) else
    let c : Conf := ⟨optsOf l, keysOf (optsOf l) l, lastT none l⟩
    if has 99 l ∨ has 67 l then
      match disorderAt c (has 117 l) 1 (lines inp) with
      | none => (0, [], [])
      | some k => (1, [], if has 67 l then [] else complaintText ++ digits k ++ [10])
    else
      let s := (lines inp).mergeSort (lineOrder c)
      (0, (if has 117 l then once (byAll c) s else s).flatMap (· ++ [10]), [])
def onceFrom (f : List UInt8 → List UInt8 → UInt64) (p : Option (List UInt8)) (l : List (List UInt8)) : List (List UInt8) := match p with | none => once f l | some a => (once f (a :: l)).drop 1
theorem once_head (f : List UInt8 → List UInt8 → UInt64) (l : List (List UInt8)) : ∀ a, ∃ t, once f (a :: l) = a :: t := by
  induction l with
  | nil => intro a; exact ⟨[], by rw [once.eq_def]⟩
  | cons b l ih =>
    intro a; rw [once]; split
    · exact ih a
    · exact ⟨_, rfl⟩
/-- lines that compare equal compare alike with every other -/
theorem Cmp3.same {f} (h : Cmp3 f) (a b c : List UInt8) (e : f a b = 1) : f a c = 1 ↔ f b c = 1 := by
  have half : ∀ a b c, f a b = 1 → f b c = 1 → f a c = 1 := by
    intro a b c p q
    have back : ∀ a b, f a b = 1 → f b a = 1 := fun a b q => by rw [h.flip a b, q]; rfl
    have u := (h.trans a b c (by rw [p]; simp) (by rw [q]; simp)).1
    have w := (h.trans c b a (by rw [back _ _ q]; simp) (by rw [back _ _ p]; simp)).1
    rcases h.val a c with r | r | r
    · exact absurd (by rw [h.flip a c, r]; rfl) w
    · exact r
    · exact absurd r u
  exact ⟨fun q => half b a c (by rw [h.flip a b, e]; rfl) q, fun q => half a b c e q⟩
/-- the first of a run stands for the others: which one it is does not matter behind it -/
theorem once_same {f} (h : Cmp3 f) (l : List (List UInt8)) : ∀ a b, f a b = 1 → (once f (a :: l)).drop 1 = (once f (b :: l)).drop 1 := by
  induction l with
  | nil => intro a b _; simp [once]
  | cons c l ih =>
    intro a b e
    rw [once, once.eq_1 f b c l]
    simp only [h.same a b c e]
    split
    · exact ih a b e
    · rfl
theorem onceFrom_some {f} (h : Cmp3 f) (p a : List UInt8) (l) : onceFrom f (some p) (a :: l) = (if f p a = 1 then [] else [a]) ++ onceFrom f (some a) l := by
  obtain ⟨t, ht⟩ := once_head f l a
  simp only [onceFrom]; rw [once]; split
  · rename_i e; simpa using once_same h l p a e
  · simp [ht]
theorem onceFrom_none (f : List UInt8 → List UInt8 → UInt64) (a : List UInt8) (l) : onceFrom f none (a :: l) = [a] ++ onceFrom f (some a) l := by
  obtain ⟨t, ht⟩ := once_head f l a; simp [onceFrom, ht]
theorem print_eq {om tc : UInt64} {g : Buf} {c : Conf} (x : List UInt8) (cmpd : ∀ i j, Within x i → Within x j → compared x om tc i (lineEnd (len' x) x i (len x)) j (lineEnd (len' x) x j (len x)) g = byAll c (lineAt x i) (lineAt x j))
    (u : Bool) (b : Buf) (S : List UInt64) : ∀ (n : Nat) (p k : UInt64) (o : List UInt8), Slice b k (bsize b) S → S.length ≤ n → (∀ i ∈ S, Within x i) → (p = 0 ∨ Within x p) →
    print n x om tc (if u then 1 else 0) (len x) p k g b o = o ++ (if u then onceFrom (byAll c) (if p = 0 then none else some (lineAt x p)) (S.map (lineAt x)) else S.map (lineAt x)).flatMap (· ++ [10]) := by
  induction S with
  | nil =>
    intro n p k o h _ _ _
    have h1 : onceFrom (byAll c) (if p = 0 then none else some (lineAt x p)) [] = [] := by split <;> simp [onceFrom, once]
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
          rw [cmpd p i wp wi]
          simp only [if_neg p0, List.map_cons, onceFrom_some (byAll_good c)]
          by_cases q : byAll c (lineAt x p) (lineAt x i) = 1 <;> simp [p0, q, put]
theorem disorder_eq {o tc : UInt64} {g : Buf} {c : Conf} (x : List UInt8) (fol : Follows x o tc g c) (cmpd : ∀ i j, Within x i → Within x j → compared x o tc i (lineEnd (len' x) x i (len x)) j (lineEnd (len' x) x j (len x)) g = byAll c (lineAt x i) (lineAt x j))
    (u : Bool) (b : Buf) (S : List UInt64) (hS : S.length < 2 ^ 59) (slice : Slice b 0 (bsize b) S) (within : ∀ i ∈ S, Within x i) :
    ∀ (n : Nat) (k : Nat), 0 < k → k ≤ S.length → S.length - k ≤ n →
    (disorder n x o tc (if u then 1 else 0) (len x) k.toUInt64 (bsize b) g b).toNat = (disorderAt c u k ((S.drop (k - 1)).map (lineAt x))).getD 0 := by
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
      have le := fol _ _ wp wi
      have le0 : (lineLe x o tc (len x) (S[k - 1]'(by omega)) (S[k]) g == 0) = !lineOrder c (lineAt x (S[k - 1]'(by omega))) (lineAt x (S[k])) := by
        have two : ∀ i j, lineLe x o tc (len x) i j g = 0 ∨ lineLe x o tc (len x) i j g = 1 := by
          intro i j; rw [lineLe]; split <;> split <;> simp
        rw [← le]; rcases two (S[k - 1]'(by omega)) (S[k]) with h | h <;> rw [h] <;> rfl
      have eq : (compared x o tc (S[k - 1]'(by omega)) (lineEnd (len' x) x (S[k - 1]'(by omega)) (len x)) (S[k]) (lineEnd (len' x) x (S[k]) (len x)) g == 1)
          = decide (byAll c (lineAt x (S[k - 1]'(by omega))) (lineAt x (S[k])) = 1) := by
        rw [cmpd _ _ wp wi]; rfl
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
theorem complaint_eq (x o : List UInt8) : complaint x o = o ++ complaintText := by
  rw [complaint, puts]; congr 1
theorem disorderAt_pos (c : Conf) (u : Bool) (l : List (List UInt8)) : ∀ n k, disorderAt c u n l = some k → 0 < k := by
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
  have hg := all_eq (f := 0x24625c00000008) (w := 0x10080000000000) (F := [114, 117, 98, 100, 102, 105, 110, 109, 99, 67]) (W := [107, 116]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hc := options_count [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [107, 116] [] args
  generalize block args fs inp = x at *
  have hx := hb.le
  simp only [UInt64.reduceToNat] at hx
  rw [m, spec]
  simp only []
  generalize getAll (len' x) x 1 (argsEnd x) 10241246438096904 4512395720392704 0 bnew = g at *
  match ho : options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [107, 116] [] args with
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
    have h107 : (107 : UInt8) ∉ ([114, 117, 98, 100, 102, 105, 110, 109, 99, 67] : List UInt8) := by decide
    have h116 : (116 : UInt8) ∉ ([114, 117, 98, 100, 102, 105, 110, 109, 99, 67] : List UInt8) := by decide
    have tlen : t.length < 2 ^ 60 := by have := hx.2.2; have := hx.2.1; omega
    have ln : l.length < len' x := by unfold len'; have := hx.2.1; omega
    have good := allGood_eq h116 h107 l (len' x) 0 [] t t2 rfl (by simpa using tlen) ln
    simp only [List.nil_append, ← tb] at good
    have mode : flag x 100 g.b + 2 * flag x 102 g.b + 4 * flag x 105 g.b + 8 * flag x 110 g.b + 16 * flag x 98 g.b + 32 * flag x 114 g.b = code (optsOf l) := by
      rw [f100, f102, f105, f110, f98, f114, code, optsOf]
      cases has 100 l <;> cases has 102 l <;> cases has 105 l <;> cases has 110 l <;> cases has 98 l <;> cases has 114 l <;> rfl
    rw [if_neg (by simp [ge]), good]
    simp only [only]
    cases gd : goodOpts l
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, show ((1 : UInt64) == 0) = false from rfl]
    have sep := separator_eq h116 l (len' x) 0 [] t none t2 gd rfl (by simpa using tlen) ln
    simp only [List.nil_append, ← tb, show tcode none = 256 from rfl] at sep
    rw [mode, sep, f117, f99, f67]
    have fol := follows h107 (optsOf l) (lastT none l) l t t2 gd tlen ln
    have cmpd : ∀ i j, Within x i → Within x j → compared x (code (optsOf l)) (tcode (lastT none l)) i (lineEnd (len' x) x i (len x)) j (lineEnd (len' x) x j (len x)) t
        = byAll ⟨optsOf l, keysOf (optsOf l) l, lastT none l⟩ (lineAt x i) (lineAt x j) := fun i j wi wj =>
      compared_eq h107 _ _ l t t2 gd tlen ln (lineAt_seg wi) (lineAt_seg wj) wi.2.2
    simp only [tb]
    generalize (⟨optsOf l, keysOf (optsOf l) l, lastT none l⟩ : Conf) = conf at fol cmpd ⊢
    generalize code (optsOf l) = oc at fol cmpd ⊢
    generalize tcode (lastT none l) = tc at fol cmpd ⊢
    obtain ⟨L, l1, l2, l3⟩ := starts_eq inp (len' x) x (argsEnd x) bnew (by simp at hx; omega) hi hi.fuel
    have hle := hi.le
    have hL : L.length ≤ inp.length := by have := lines_le inp; rw [← l3] at this; simpa using this
    have eL : starts (len' x) x (argsEnd x) (len x) bnew = L := by rw [l1]; rfl
    simp only [eL]
    have hL2 : L.length < 2 ^ 59 := by omega
    have hk := bsize_eq L (show L.length < 2 ^ 60 by omega)
    by_cases chk : has 99 l = true ∨ has 67 l = true
    · rw [if_pos (by simpa using chk), if_pos chk, check]
      have w : (if bsize L == 0 then 0 else disorder (len' x) x oc tc (if has 117 l then 1 else 0) (len x) 1 (bsize L) t L).toNat = (disorderAt conf (has 117 l) 1 (lines inp)).getD 0 := by
        by_cases e : L = []
        · subst e; rw [← l3]; rfl
        · have n0 : 0 < L.length := List.length_pos_iff.2 e
          have : ¬ bsize L = 0 := fun q => by rw [q] at hk; simp at hk; omega
          rw [if_neg (by simpa using this)]
          have := disorder_eq x fol cmpd (has 117 l) L L hL2 (Slice.all L (by omega)) l2 (len' x) 1 (by decide) n0 (by have := hi.fuel; omega)
          simpa [l3] using this
      cases d : disorderAt conf (has 117 l) 1 (lines inp) with
      | none =>
        rw [d] at w
        have z : (if bsize L == 0 then 0 else disorder (len' x) x oc tc (if has 117 l then 1 else 0) (len x) 1 (bsize L) t L) = 0 := UInt64.toNat_inj.1 (by simpa using w)
        simp only [z, beq_self_eq_true, if_true]; rfl
      | some k =>
        rw [d] at w; simp only [Option.getD_some] at w
        have k0 := disorderAt_pos _ _ _ _ _ d
        generalize (if bsize L == 0 then 0 else disorder (len' x) x oc tc (if has 117 l then 1 else 0) (len x) 1 (bsize L) t L) = v at w ⊢
        have nz : ¬ v = 0 := fun q => by rw [q] at w; simp at w; omega
        rw [if_neg (by simpa using nz)]
        simp only [bit']
        cases q : has 67 l
        · simp only [Bool.false_eq_true, if_false, dec20, complaint_eq, put, w]; simp
        · simp only [if_true]; rfl
    · rw [if_neg (by simpa using chk), if_neg chk]
      obtain ⟨C, S, s1, s2, s3, s4, s5⟩ := sorted_eq x fol 64 0 (bsize L) _ L L (Slice.all L (by omega)) hk l2 (by omega) (by have := hi.fuel; omega) (by omega)
      simp only [s1]
      have hs := Slice.last (b := L ++ C) (l := S) (k := bsize L) (by simp; omega) (by rw [hk, s2])
      rw [print_eq x cmpd _ _ S _ 0 _ _ hs (by have := hi.fuel; omega) s4 (.inl rfl), s5.eq, l3]
      simp [put, onceFrom]

/-! examples as theorems on `spec` itself: an ordinary case, an edge (disorder found), and an error, checked by the kernel -/
example : spec [[45, 99]] [] ("apple\nbanana\n".toUTF8.toList) = (0, [], []) := by decide +kernel
example : spec [[45, 99]] [] ("banana\napple\n".toUTF8.toList) = (1, [], "sort: disorder at line 2\n".toUTF8.toList) := by decide +kernel
example : spec [[45, 122]] [] ("x\n".toUTF8.toList) = (2, [], []) := by decide +kernel
/-- the real `mergeSort`, without unfolding it: a sorted permutation is unique (`SortedAs.eq`,
`Sort.lean:662`) -/
theorem sort_example_ms :
    (lines "b\na\nc\n".toUTF8.toList).mergeSort
        (lineOrder ⟨optsOf [(98, [])], keysOf (optsOf [(98, [])]) [(98, [])], lastT none [(98, [])]⟩) =
      ["a".toUTF8.toList, "b".toUTF8.toList, "c".toUTF8.toList] :=
  (SortedAs.eq (c := ⟨optsOf [(98, [])], keysOf (optsOf [(98, [])]) [(98, [])], lastT none [(98, [])]⟩)
    (S := ["a".toUTF8.toList, "b".toUTF8.toList, "c".toUTF8.toList])
    (l := lines "b\na\nc\n".toUTF8.toList)
    ⟨by decide +kernel, by decide +kernel⟩).symm
example : spec [[45, 98]] [] ("b\na\nc\n".toUTF8.toList) = (0, "a\nb\nc\n".toUTF8.toList, []) := by
  unfold spec
  rw [show only (options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [107, 116] [] [[45, 98]]) =
      some [(98, [])] from by decide +kernel]
  simp only [sort_example_ms]
  rw [if_neg (show ¬ has 117 [(98, [])] = true from by decide)]
  decide +kernel
/-- same idea with `-n` (numeric order): `SortedAs.eq` again, no unfolding of `mergeSort` -/
theorem sort_example_ms_n :
    (lines "10\n2\n1\n".toUTF8.toList).mergeSort
        (lineOrder ⟨optsOf [(110, [])], keysOf (optsOf [(110, [])]) [(110, [])], lastT none [(110, [])]⟩) =
      ["1".toUTF8.toList, "2".toUTF8.toList, "10".toUTF8.toList] :=
  (SortedAs.eq (c := ⟨optsOf [(110, [])], keysOf (optsOf [(110, [])]) [(110, [])], lastT none [(110, [])]⟩)
    (S := ["1".toUTF8.toList, "2".toUTF8.toList, "10".toUTF8.toList])
    (l := lines "10\n2\n1\n".toUTF8.toList)
    ⟨by decide +kernel, by decide +kernel⟩).symm
example : spec [[45, 110]] [] ("10\n2\n1\n".toUTF8.toList) = (0, "1\n2\n10\n".toUTF8.toList, []) := by
  unfold spec
  rw [show only (options [114, 117, 98, 100, 102, 105, 110, 109, 99, 67] [107, 116] [] [[45, 110]]) =
      some [(110, [])] from by decide +kernel]
  simp only [sort_example_ms_n]
  rw [if_neg (show ¬ has 117 [(110, [])] = true from by decide)]
  decide +kernel
