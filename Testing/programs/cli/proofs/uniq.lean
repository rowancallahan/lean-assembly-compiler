-- uses: Text Opts Print Same
/-- equal lines in a row become one, with their number -/
def push (k : Nat) (a : List UInt8) : List (Nat × List UInt8) → List (Nat × List UInt8)
  | (n, b) :: r => if a = b then (n + k, b) :: r else (k, a) :: (n, b) :: r
  | [] => [(k, a)]
def runs : List (List UInt8) → List (Nat × List UInt8)
  | [] => []
  | a :: t => push 1 a (runs t)
/-- 99 is `c`, 100 `d`, 117 `u` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [99, 100, 117] [] [] args with
  | some (l, []) => (0, (((runs (lines inp)).filter fun r => (!has 100 l || 1 < r.1) && (!has 117 l || r.1 == 1))).flatMap fun r => (if has 99 l then padded 7 r.1 ++ [32] else []) ++ r.2 ++ [10])
  | _ => (1, [])
theorem push_push (k : Nat) (a : List UInt8) (r) : push k a (push 1 a r) = push (k + 1) a r := by
  rcases r with _ | ⟨⟨n, b⟩, r⟩
  · simp [push, Nat.add_comm]
  · by_cases h : a = b <;> simp [push, h] <;> omega
theorem push_other (k : Nat) (a b : List UInt8) (h : a ≠ b) (r) : push k a (push 1 b r) = (k, a) :: push 1 b r := by
  rcases r with _ | ⟨⟨n, c⟩, r⟩
  · simp [push, h]
  · by_cases hc : b = c
    · subst hc; simp [push, h]
    · simp [push, h, hc]
/-- After `uniq` no two lines in a row are equal, and with their numbers they are the old lines. -/
theorem runs_flat (l : List (List UInt8)) : (runs l).flatMap (fun r => List.replicate r.1 r.2) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [runs]; conv => rhs; rw [← ih]
    rcases runs t with _ | ⟨⟨n, b⟩, r⟩
    · simp [push]
    · by_cases h : a = b <;> simp [push, h, List.replicate_succ]
theorem runs_differ (l : List (List UInt8)) : ∀ u a b w, runs l = u ++ a :: b :: w → a.2 ≠ b.2 := by
  induction l with
  | nil => intro u a b w h; simp [runs] at h
  | cons c t ih =>
    intro u a b w h; rw [runs] at h
    rcases hr : runs t with _ | ⟨⟨n, d⟩, r⟩
    · rw [hr] at h; have := congrArg List.length h; simp [push] at this; omega
    · rw [hr] at h ih
      by_cases hc : c = d
      · simp only [push, if_pos hc] at h
        cases u with
        | nil => simp at h; have := ih [] (n, d) b w (by rw [h.2]; rfl); rw [← h.1]; exact this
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
theorem go_eq (c d u : Bool) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k i e : UInt64) (a o : List UInt8), Seg x p q a → Seg x i e l → l.length ≤ n → 0 < k.toNat → k.toNat + l.length < 2 ^ 33 →
    go n x (if c then 1 else 0) (if d then 1 else 0) (if u then 1 else 0) p q k i e o = o ++ shown c d u (push k.toNat a (runs (lines l))) := by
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
      simp only [same_seg h h4, h1, runs]
      by_cases hw : a = w
      · subst hw
        rw [if_pos (by simp [k0]), ih b h3 n x p q (k + 1) _ e a o h h5 (by omega) (by rw [num_succ _ (by omega)]; omega) (by rw [num_succ _ (by omega)]; omega), num_succ _ (by omega), push_push]
      · rw [if_neg (by simp [hw]), ih b h3 n x i _ 1 _ e w _ h4 h5 (by omega) (by decide) (by simp; omega), emit_eq c d u k h hk, push_other _ _ _ hw, List.append_assoc, ← shown_cons]; rfl
theorem uniq_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x756463) (w := 0) (F := [99, 100, 117]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := (op 0).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  match ho : options [99, 100, 117] [] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x756463 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x756463 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have hflag : ∀ q : UInt8, flag x q.toUInt64 = if has q l then 1 else 0 := fun q => (op q).flag
    have f1 := hflag 99; have f2 := hflag 100; have f3 := hflag 117
    simp only [show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 100 = 100 from rfl, show UInt8.toUInt64 117 = 117 from rfl] at f1 f2 f3
    simp only [h1, f1, f2, f3, bne_self_eq_false, Bool.false_eq_true, if_false]
    -- the first line
    show go (len' x) x _ _ _ 0 0 0 _ _ _ = 0 :: shown (has 99 l) (has 100 l) (has 117 l) (runs (lines inp))
    have hle := hi.le
    by_cases h0 : inp = []
    · subst h0; cases hc : len' x <;> simp [go, hi.nil, lines_nil, runs, emit, shown, put]
    · obtain ⟨n, hn⟩ : ∃ n, len' x = n + 1 := Nat.exists_eq_succ_of_ne_zero (fun q => h0 (List.eq_nil_of_length_eq_zero (by have := hi.fuel; omega)))
      obtain ⟨w, b, h1, _, h3, h4, h5, _⟩ := line_step hi h0
      have := hi.fuel
      conv => lhs; rw [hn, go]
      rw [if_pos (hi.pos h0)]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, emit, beq_self_eq_true, Bool.true_or, if_true]
      rw [go_eq _ _ _ b n x _ _ 1 _ _ w _ h4 h5 (by omega) (by decide) (by simp; omega), h1]; rfl
