-- uses: Text Opts Num Skip Print Same
/-- a blank: space or tab -/
def blank (b : UInt8) : Bool := b == 32 || b == 9
/-- a field is blanks and then what is no blank -/
def dropField (l : List UInt8) : List UInt8 := (l.dropWhile blank).dropWhile (fun b => !blank b)
def dropFields : Nat → List UInt8 → List UInt8
  | 0, l => l
  | f + 1, l => dropFields f (dropField l)
/-- the part of a line that is compared: without `f` fields and then `s` bytes -/
def key (f s : Nat) (l : List UInt8) : List UInt8 := (dropFields f l).drop s
/-- lines in a row with the same key become one, the first, with their number -/
def push (f s k : Nat) (a : List UInt8) : List (Nat × List UInt8) → List (Nat × List UInt8)
  | (n, b) :: r => if key f s a = key f s b then (n + k, a) :: r else (k, a) :: (n, b) :: r
  | [] => [(k, a)]
def runs (f s : Nat) : List (List UInt8) → List (Nat × List UInt8)
  | [] => []
  | a :: t => push f s 1 a (runs f s t)
/-- the number of the option `q`: 0 without it -/
def amountOf (l : List (UInt8 × List UInt8)) (q : UInt8) : Option Nat := match valueOf q l with | none => some 0 | some a => number a
/-- 99 is `c`, 100 `d`, 117 `u`, 102 `f`, 115 `s` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [99, 100, 117] [102, 115] [] args with
  | some (l, []) => match amountOf l 102, amountOf l 115 with
    | some f, some s => (0, (((runs f s (lines inp)).filter fun r => (!has 100 l || 1 < r.1) && (!has 117 l || r.1 == 1))).flatMap fun r => (if has 99 l then padded 7 r.1 ++ [32] else []) ++ r.2 ++ [10])
    | _, _ => (1, [])
  | _ => (1, [])
theorem push_head (f s : Nat) (a : List UInt8) (k : Nat) (r) : ∃ n t, push f s k a r = (n, a) :: t := by
  rcases r with _ | ⟨⟨n, b⟩, r⟩
  · exact ⟨_, _, rfl⟩
  · by_cases h : key f s a = key f s b
    · exact ⟨n + k, r, by simp [push, h]⟩
    · exact ⟨k, (n, b) :: r, by simp [push, h]⟩
theorem push_push (f s k : Nat) (a b : List UInt8) (h : key f s a = key f s b) (r) : push f s k a (push f s 1 b r) = push f s (k + 1) a r := by
  rcases r with _ | ⟨⟨n, c⟩, r⟩
  · simp [push, h, Nat.add_comm]
  · by_cases hc : key f s b = key f s c
    · simp [push, h, hc, Nat.add_comm, Nat.add_left_comm]
    · simp [push, h, hc, Nat.add_comm]
theorem push_other (f s k : Nat) (a b : List UInt8) (h : key f s a ≠ key f s b) (r) : push f s k a (push f s 1 b r) = (k, a) :: push f s 1 b r := by
  obtain ⟨n, t, e⟩ := push_head f s b 1 r
  rw [e]; simp [push, h]
/-- the counts and keys of the runs are the keys of the old lines -/
theorem runs_keys (f s : Nat) (l : List (List UInt8)) : (runs f s l).flatMap (fun r => List.replicate r.1 (key f s r.2)) = l.map (key f s) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [runs, List.map_cons, ← ih]
    rcases runs f s t with _ | ⟨⟨n, b⟩, r⟩
    · simp [push]
    · by_cases h : key f s a = key f s b <;> simp [push, h, List.replicate_succ]
/-- without `-f` and `-s`: after `uniq` with their numbers they are the old lines -/
theorem runs_flat (l : List (List UInt8)) : (runs 0 0 l).flatMap (fun r => List.replicate r.1 r.2) = l := by
  have k : key 0 0 = id := rfl
  have := runs_keys 0 0 l; rwa [k, List.map_id] at this
/-- no two lines in a row have the same key -/
theorem runs_differ (f s : Nat) (l : List (List UInt8)) : ∀ u a b w, runs f s l = u ++ a :: b :: w → key f s a.2 ≠ key f s b.2 := by
  induction l with
  | nil => intro u a b w h; simp [runs] at h
  | cons c t ih =>
    intro u a b w h; rw [runs] at h
    rcases hr : runs f s t with _ | ⟨⟨n, d⟩, r⟩
    · rw [hr] at h; have := congrArg List.length h; simp [push] at this; omega
    · rw [hr] at h ih
      by_cases hc : key f s c = key f s d
      · simp only [push, if_pos hc] at h
        cases u with
        | nil => simp at h; have := ih [] (n, d) b w (by rw [h.2]; rfl); rw [← h.1]; simpa [hc] using this
        | cons e u => simp at h; exact ih ((n, d) :: u) a b w (by rw [h.2]; rfl)
      · simp only [push, if_neg hc] at h
        cases u with
        | nil => simp at h; rw [← h.1, ← h.2.1]; exact hc
        | cons e u => simp at h; exact ih u a b w h.2
def shown (c d u : Bool) (l : List (Nat × List UInt8)) : List UInt8 :=
  (l.filter fun r => (!d || 1 < r.1) && (!u || r.1 == 1)).flatMap fun r => (if c then padded 7 r.1 ++ [32] else []) ++ r.2 ++ [10]
theorem emit_eq (c d u : Bool) {x p q a} (k : UInt64) (h : Seg x p q a) (hk : 0 < k.toNat) (o : List UInt8) :
    emit x (if c then 1 else 0) (if d then 1 else 0) (if u then 1 else 0) p q k o = o ++ shown c d u [(k.toNat, a)] := by
  have k0 : ¬ k = 0 := fun q => by subst q; simp at hk
  have k1 : (k = 1) ↔ k.toNat = 1 := by rw [← UInt64.toNat_inj]; rfl
  have k2 : (1 < k) ↔ 1 < k.toNat := by rw [lt64]; rfl
  simp only [emit, shown, copy_all h, decPad_eq x k 7 o (by decide), put_eq, bit, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, k0, k1, k2, false_or, List.filter_cons, List.filter_nil]
  by_cases h1 : k.toNat = 1
  · cases c <;> cases d <;> cases u <;> simp [h1]
  · have h2 : 1 < k.toNat := by omega
    cases c <;> cases d <;> cases u <;> simp [h1, h2]
theorem shown_cons (c d u r t) : shown c d u (r :: t) = shown c d u [r] ++ shown c d u t := filter_flat _ _ _ _
/-- past the bytes that are blanks (`w = 0`) or that are none (`w = 1`) -/
theorem over_eq (w : Bool) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e l → l.length ≤ n →
    Seg x (over n x i e (if w then 1 else 0)) e (l.dropWhile fun b => blank b != w) := by
  induction l with
  | nil => intro n x i e h _; cases n with
    | zero => exact h
    | succ n => rw [over, if_neg (by simp [h.nil])]; exact h
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have e1 : (b.toUInt64 = 32) = (b = 32) := u8c b 32
      have e2 : (b.toUInt64 = 9) = (b = 9) := u8c b 9
      have c : (if b.toUInt64 == 32 || b.toUInt64 == 9 then (if w then 1 else 0 : UInt64) == 0 else (if w then 1 else 0 : UInt64) == 1) = (blank b != w) := by
        have q : (b.toUInt64 == 32 || b.toUInt64 == 9) = blank b := by rw [Bool.eq_iff_iff]; simp [blank, e1, e2]
        rw [q]; cases blank b <;> cases w <;> rfl
      rw [over, h2, c]
      by_cases q : (blank b != w) = true
      · rw [if_pos (by simp [h1, q]), List.dropWhile_cons_of_pos (p := fun b => blank b != w) q]; exact ih n x _ e h3 (by simpa using hn)
      · rw [if_neg (by simp [q]), List.dropWhile_cons_of_neg (p := fun b => blank b != w) q]; exact h
theorem dropField_len (b : UInt8) (l : List UInt8) : (dropField (b :: l)).length ≤ l.length := by
  have le : ∀ (p : UInt8 → Bool) (l : List UInt8), (l.dropWhile p).length ≤ l.length := fun p l => (List.dropWhile_suffix p).length_le
  unfold dropField
  by_cases q : blank b = true
  · rw [List.dropWhile_cons_of_pos q]; exact Nat.le_trans (le _ _) (le _ _)
  · rw [List.dropWhile_cons_of_neg q, List.dropWhile_cons_of_pos (by simpa using q)]; exact le _ _
theorem dropFields_nil (f : Nat) : dropFields f [] = [] := by induction f with
  | zero => rfl
  | succ f ih => simpa [dropFields, dropField] using ih
theorem fields_eq (n : Nat) : ∀ (l : List UInt8) (x : List UInt8) (i e f : UInt64), Seg x i e l → l.length ≤ n →
    Seg x (fields n x i e f) e (dropFields f.toNat l) := by
  induction n with
  | zero =>
    intro l x i e f h hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [dropFields_nil]; exact h
  | succ n ih =>
    intro l x i e f h hn
    rw [fields]
    by_cases hf : f = 0
    · subst hf; simpa [dropFields] using h
    obtain ⟨ef, f0⟩ := pred_nat f hf
    rw [if_neg (by simpa using hf)]
    cases l with
    | nil => rw [if_neg h.nil, dropFields_nil]; exact h
    | cons b l =>
      rw [if_pos h.cons.1]
      have h1 := over_eq false (b :: l) (len' x) x i e h h.fuel
      have h2 := over_eq true _ (len' x) x _ e h1 h1.fuel
      have p0 : (fun b => blank b != false) = blank := funext fun c => by cases blank c <;> rfl
      have p1 : (fun b => blank b != true) = (fun b => !blank b) := funext fun c => by cases blank c <;> rfl
      rw [p0, p1] at h2
      simp only [Bool.false_eq_true, if_false, if_true] at h2
      have := ih _ x _ e (f - 1) (show Seg x _ e (dropField (b :: l)) from h2) (by have := dropField_len b l; simp at hn; omega)
      obtain ⟨k, hk⟩ : ∃ k, f.toNat = k + 1 := ⟨f.toNat - 1, by omega⟩
      rw [ef, hk, Nat.add_sub_cancel] at this
      rw [hk, dropFields]; exact this
theorem keyAt_eq {x i e l} (h : Seg x i e l) (f s : UInt64) : Seg x (keyAt x i e f s) e (key f.toNat s.toNat l) := by
  have h1 := fields_eq (len' x) l x i e f h h.fuel
  exact (skipBytes_eq s h1).2
theorem go_eq (c d u : Bool) (f s : UInt64) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k i e : UInt64) (a o : List UInt8), Seg x p q a → Seg x i e l → l.length ≤ n → 0 < k.toNat → k.toNat + l.length < 2 ^ 33 →
    go n x (if c then 1 else 0) (if d then 1 else 0) (if u then 1 else 0) f s p q k i e o = o ++ shown c d u (push f.toNat s.toNat k.toNat a (runs f.toNat s.toNat (lines l))) := by
  induction l using byLines with
  | nil => intro n x p q k i e a o h h' _ hk _; cases n <;> simp [go, h'.nil, lines_nil, runs, push, emit_eq c d u k h hk]
  | more l hl ih =>
    intro n x p q k i e a o h h' hn hk ha
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨w, b, h1, _, h3, h4, h5, _⟩ := line_step h' hl
      have k0 : ¬ k = 0 := fun q => by subst q; simp at hk
      rw [go, if_pos (h'.pos hl)]
      simp only [same_seg (keyAt_eq h f s) (keyAt_eq h4 f s), h1, runs]
      by_cases hw : key f.toNat s.toNat a = key f.toNat s.toNat w
      · rw [if_pos (by simp [k0, hw]), ih b h3 n x p q (k + 1) _ e a o h h5 (by omega) (by rw [num_succ _ (by omega)]; omega) (by rw [num_succ _ (by omega)]; omega), num_succ _ (by omega), push_push _ _ _ _ _ hw]
      · rw [if_neg (by simp [hw]), ih b h3 n x i _ 1 _ e w _ h4 h5 (by omega) (by decide) (by simp; omega), emit_eq c d u k h hk, push_other _ _ _ _ _ hw, List.append_assoc, ← shown_cons]; rfl
theorem uniq_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x756463) (w := 0x7366) (F := [99, 100, 117]) (W := [102, 115]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := (op 0).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  match ho : options [99, 100, 117] [102, 115] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x756463 0x7366 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x756463 0x7366 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have hflag : ∀ q : UInt8, q ∈ [99, 100, 117] → flag x q.toUInt64 = if has q l then 1 else 0 := fun q _ => (op q).flag
    have f1 := hflag 99 (by simp); have f2 := hflag 100 (by simp); have f3 := hflag 117 (by simp)
    simp only [show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 100 = 100 from rfl, show UInt8.toUInt64 117 = 117 from rfl] at f1 f2 f3
    have am : ∀ q : UInt8, q ∈ [102, 115] → (1099511627776 < amount x q.toUInt64 ↔ amountOf l q = none) ∧ (∀ n, amountOf l q = some n → (amount x q.toUInt64).toNat = n) := by
      intro q hq
      unfold amount amountOf
      cases v : valueOf q l with
      | none => simp only [(op q).given.2 v, beq_self_eq_true, if_true]; exact ⟨by simp, fun n e => by cases e; rfl⟩
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := Right.value (op q) v (by simp at hq ⊢; rcases hq with rfl | rfl <;> decide)
        have q1 := num_none z3 z4 z5; have q2 := num_eq z3 z4 z5
        simp only [if_neg (show ¬ ((optOf x 0x756463 0x7366 q.toUInt64).val == 0) = true by simpa using z2)]
        refine ⟨q1, fun n e => ?_⟩
        rw [e] at q2; simpa using q2
    have a1 := am 102 (by simp); have a2 := am 115 (by simp)
    simp only [show UInt8.toUInt64 102 = 102 from rfl, show UInt8.toUInt64 115 = 115 from rfl] at a1 a2
    simp only [h1, f1, f2, f3, bne_self_eq_false, Bool.false_eq_true, if_false]
    cases v1 : amountOf l 102 with
    | none => rw [if_pos (by simp [a1.1.2 v1])]; rfl
    | some f => cases v2 : amountOf l 115 with
      | none => rw [if_pos (by simp [a2.1.2 v2])]; rfl
      | some s =>
        have s1 : ¬ 1099511627776 < amount x 102 := fun t => by simpa [v1] using a1.1.1 t
        have s2 : ¬ 1099511627776 < amount x 115 := fun t => by simpa [v2] using a2.1.1 t
        rw [if_neg (by simp [s1, s2]), ← a1.2 f v1, ← a2.2 s v2]
        generalize amount x 102 = af
        generalize amount x 115 = as
        -- the first line
        show go (len' x) x _ _ _ af as 0 0 0 _ _ _ = 0 :: shown (has 99 l) (has 100 l) (has 117 l) (runs af.toNat as.toNat (lines inp))
        have hle := hi.le
        by_cases h0 : inp = []
        · subst h0; cases hc : len' x <;> simp [go, hi.nil, lines_nil, runs, emit, shown, put]
        · obtain ⟨n, hn⟩ : ∃ n, len' x = n + 1 := Nat.exists_eq_succ_of_ne_zero (fun q => h0 (List.eq_nil_of_length_eq_zero (by have := hi.fuel; omega)))
          obtain ⟨w, b, h1, _, h3, h4, h5, _⟩ := line_step hi h0
          have := hi.fuel
          conv => lhs; rw [hn, go]
          rw [if_pos (hi.pos h0)]
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, emit, beq_self_eq_true, Bool.true_or, if_true]
          rw [go_eq _ _ _ _ _ b n x _ _ 1 _ _ w _ h4 h5 (by omega) (by decide) (by simp; omega), h1]; rfl
