-- uses: Opts Files Text Num Skip
def title (a : List UInt8) : List UInt8 := if a = [45] then [115, 116, 97, 110, 100, 97, 114, 100, 32, 105, 110, 112, 117, 116] else a
/-- `==> NAME <==`, with an empty line before all but the first -/
def headingOf (first : Bool) (a : List UInt8) : List UInt8 := (if first then [] else [10]) ++ [61, 61, 62, 32] ++ title a ++ [32, 60, 61, 61, 10]
/-- each file with its heading; an empty name stands for a file that could not be read (the launcher, not proved) -/
def named (part : List UInt8 → List UInt8) (first : Bool) : List (List UInt8) → List (List UInt8) → List UInt8
  | a :: ops, f :: fs => if a = [] then named part first ops fs else headingOf first a ++ part f ++ named part false ops fs
  | _, _ => []
/-- 110 is `n`, 99 is `c`: what is kept of one file -/
def kept (l : List (UInt8 × List UInt8)) : Option (List UInt8 → List UInt8) :=
  match valueOf 110 l, valueOf 99 l with
  | none, none => some (firstLines 10)
  | some a, none => (number a).map firstLines
  | none, some a => (number a).map fun n f => f.take n
  | some _, some _ => none
/-- Without an operand the one file is stdin (the launcher puts it there). Headings only for more than one operand -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [] [110, 99] [] args with
  | some (l, ops) => match kept l with
    | some part => (0, if ops.length ≤ 1 then part (files.headD []) else named part true ops files)
    | none => (1, [])
  | none => (1, [])
/-- `c` and `k` of the program say what is kept -/
def Keeps (c k : UInt64) (part : List UInt8 → List UInt8) : Prop := part = if c = 0 then firstLines k.toNat else fun f => f.take k.toNat
theorem cut_eq {x i e f c k part} (h : Seg x i e f) (hk : Keeps c k part) (o : List UInt8) : cut x i e c k o = o ++ part f := by
  rw [cut, hk]
  by_cases q : c = 0
  · rw [if_pos q, if_pos (by simpa using q)]; exact copy_all (skipLines_eq f _ x _ _ k h h.fuel).1 o
  · rw [if_neg q, if_neg (by simpa using q)]; exact copy_all (skipBytes_eq k h).1 o
theorem heading_eq {x p j a} (h : Seg x p j a) (h0 : rd x j = 0) (ha : 0 ∉ a) (first : Bool) (o : List UInt8) :
    heading x p (if first then 1 else 0) o = o ++ headingOf first a := by
  have hj := argEnd_eq a ha (len' x) x p j h h0 h.fuel
  have d : (rd x p == 45 && rd x (p + 1) == 0) = true ↔ a = [45] := by
    have r := arg_rd a h h0
    have r0 := r 0 (by simp)
    rw [UInt64.add_zero] at r0
    cases a with
    | nil => simp [r0]
    | cons b t =>
      have r1 := r 1 (by simp)
      simp only [UInt64.reduceToNat, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
      have eb : (b.toUInt64 = 45) = (b = 45) := u8c b 45
      simp only [r0, r1, Bool.and_eq_true, beq_iff_eq, eb, zero8, List.cons.injEq]
      cases t with
      | nil => simp
      | cons c t => simp at ha ⊢; intro _; exact Ne.symm ha.2.1
  unfold heading headingOf title
  simp only [hj, copy_all h]
  by_cases q : a = [45]
  · rw [if_pos (d.2 q), if_pos q]; cases first <;> simp [put]
  · rw [if_neg (fun r => q (d.1 r)), if_neg q]; cases first <;> simp [put]
theorem each_eq {x s inp c k part} (hk : Keeps c k part) (ops : List (List UInt8)) : ∀ (fs : List (List UInt8)) (n : Nat) (p q : UInt64) (first : Bool) (o : List UInt8),
    ops.length = fs.length → (∀ a ∈ ops, 0 ∉ a) → Seg x p s (words ops) → Seg x q (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) → ops.length ≤ n →
    each n x p q s (if first then 1 else 0) c k o = o ++ named part first ops fs := by
  induction ops with
  | nil => intro fs n p q first o _ _ h _ _; cases n <;> simp [each, h.nil, named]
  | cons a ops ih =>
    intro fs n p q first o hl h0 h hq hn
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h (h0 a (by simp))
        obtain ⟨f1, f2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (hq.of_eq (by simp))
        have em : (rd x p == 0) = true ↔ a = [] := by
          have r0 := arg_rd a g1 g2 0 (by simp)
          rw [UInt64.add_zero] at r0
          cases a with
          | nil => simp [r0]
          | cons b t =>
            simp only [UInt64.reduceToNat, List.getD_cons_zero] at r0
            have : b ≠ 0 := fun q => h0 (b :: t) (by simp) (by simp [q])
            simp [r0, zero8, this]
        have rest := fun first o => ih fs n _ _ first o (by simpa using hl) (fun b hb => h0 b (by simp [hb])) g3 f2 (by simpa using hn)
        rw [each, if_pos g4]
        by_cases q : a = []
        · rw [if_pos (em.2 q), rest]; simp [named, q]
        · rw [if_neg (fun r => q (em.1 r))]
          simp only [heading_eq g1 g2 (h0 a (by simp)), cut_eq f1 hk]
          rw [show (0 : UInt64) = (if false then 1 else 0) from rfl, rest false]
          simp [named, q]
theorem head_correct : ∀ args fs inp, Fine args fs inp → (∀ l ops, options [] [110, 99] [] args = some (l, ops) → fs.length = max 1 ops.length) →
    m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2 := by
  intro args fs inp h hf
  have hn := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 110
  have hc := opt_eq (f := 0) (w := 0x6e63) (F := []) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 99
  have hfs := (block_at h).2.1
  generalize block args fs inp = x at *
  rw [m, spec]
  simp only [show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 99 = 99 from rfl] at hn hc
  match ho : options [] [110, 99] [] args with
  | none =>
    rw [ho] at hn
    have z : (optOf x 0 0x6e63 110).ops = 0 := hn
    rw [if_pos (by simp [z])]; rfl
  | some (l, ops) =>
    rw [ho] at hn hc
    have g1 := hn.given; have g2 := hc.given
    have vn := fun a v q => Right.value (a := a) hn v q
    have vc := fun a v q => Right.value (a := a) hc v q
    obtain ⟨p0, pw, pz, _⟩ := hn
    have hlen := hf l ops ho
    -- what the options say
    have key : ∀ part, kept l = some part → ¬ ((optOf x 0 0x6e63 110).val != 0 && (optOf x 0 0x6e63 99).val != 0) = true ∧
        ∃ k : UInt64, (if (optOf x 0 0x6e63 110).val != 0 then num x (optOf x 0 0x6e63 110).val
          else if (optOf x 0 0x6e63 99).val != 0 then num x (optOf x 0 0x6e63 99).val else 10) = k ∧ ¬ 1099511627776 < k ∧ Keeps (optOf x 0 0x6e63 99).val k part := by
      intro part hp
      unfold kept at hp
      cases v1 : valueOf 110 l with
      | none =>
        have z1 := g1.2 v1
        cases v2 : valueOf 99 l with
        | none =>
          have z2 := g2.2 v2
          rw [v1, v2] at hp; cases hp
          exact ⟨by simp [z1], 10, by simp [z1, z2], by decide, by simp [Keeps, z2]⟩
        | some a =>
          obtain ⟨z2, z3, j, z4, z5⟩ := vc _ v2 (by simp)
          have q1 := num_none z3 z4 z5; have q2 := num_eq z3 z4 z5
          rw [v1, v2] at hp
          cases hv : number a with
          | none => simp [hv] at hp
          | some n =>
            simp [hv] at hp; subst hp; rw [hv] at q1 q2; simp at q2
            refine ⟨by simp [z1], num x (optOf x 0 0x6e63 99).val, by simp [z1, z2], ?_, by simp [Keeps, z2, q2]⟩
            intro big; simp [big] at q1
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := vn _ v1 (by simp)
        have q1 := num_none z3 z4 z5; have q2 := num_eq z3 z4 z5
        cases v2 : valueOf 99 l with
        | some b => rw [v1, v2] at hp; simp at hp
        | none =>
          have z1 := g2.2 v2
          rw [v1, v2] at hp
          cases hv : number a with
          | none => simp [hv] at hp
          | some n =>
            simp [hv] at hp; subst hp; rw [hv] at q1 q2; simp at q2
            refine ⟨by simp [z1], num x (optOf x 0 0x6e63 110).val, by simp [z2], ?_, by simp [Keeps, z1, q2]⟩
            intro big; simp [big] at q1
    cases hp : kept l with
    | none =>
      simp only [hp]
      unfold kept at hp
      split
      · rfl
      rename_i first
      simp only [Bool.or_eq_true, not_or] at first
      cases v1 : valueOf 110 l with
      | none =>
        have z1 := g1.2 v1
        cases v2 : valueOf 99 l with
        | none => rw [v1, v2] at hp; simp at hp
        | some a =>
          obtain ⟨z2, z3, j, z4, z5⟩ := vc _ v2 (by simp)
          have q1 := num_none z3 z4 z5
          rw [v1, v2] at hp
          cases hv : number a with
          | some n => simp [hv] at hp
          | none => simp [z1, z2, q1.2 hv]; rfl
      | some a =>
        obtain ⟨z2, z3, j, z4, z5⟩ := vn _ v1 (by simp)
        have q1 := num_none z3 z4 z5
        cases v2 : valueOf 99 l with
        | some b => exact absurd first.2 (by simp [z2, (vc _ v2 (by simp)).1])
        | none =>
          rw [v1, v2] at hp
          cases hv : number a with
          | some n => simp [hv] at hp
          | none => simp [z2, q1.2 hv]; rfl
    | some part =>
      obtain ⟨both, k, ek, small, keeps⟩ := key part hp
      simp only [hp]
      rw [if_neg (by rw [Bool.or_eq_true]; exact fun t => t.elim (fun z => p0 (by simpa using z)) both)]
      simp only [ek, if_neg small]
      have one : ∀ f, fs = [f] → cut x (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (optOf x 0 0x6e63 99).val k (put [] 0) = 0 :: part f := by
        intro f e
        obtain ⟨f1, _, _⟩ := file_at (f := f) (l := inp) (hfs.of_eq (by simp [e]))
        rw [cut_eq f1 keeps]; rfl
      match ops, hlen, pw, pz with
      | [], hlen, pw, _ =>
        obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by
          match fs, hlen with | [f], _ => exact ⟨f, rfl⟩
        have q : (optOf x 0 0x6e63 110).ops = argsEnd x := pw.nil_eq
        have e1 : ¬ argsEnd x < argsEnd x := by rw [UInt64.lt_iff_toNat_lt]; omega
        simp only [q, if_neg e1]
        rw [if_pos (by rfl), one f rfl]; simp
      | [a], hlen, pw, pz =>
        obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by
          match fs, hlen with | [f], _ => exact ⟨f, rfl⟩
        obtain ⟨_, _, g3, g4⟩ := arg_step pw (pz a (by simp))
        have e1 : ¬ argEnd (len' x) x (optOf x 0 0x6e63 110).ops + 1 < argsEnd x := by rw [g3.nil_eq, UInt64.lt_iff_toNat_lt]; omega
        simp only [if_pos g4, if_neg e1]
        rw [if_pos (by rfl), one f rfl]; simp
      | a :: b :: rest, hlen, pw, pz =>
        obtain ⟨_, _, g3, g4⟩ := arg_step pw (pz a (by simp))
        have e1 := (arg_step g3 (pz b (by simp))).2.2.2
        have fuel : (a :: b :: rest).length ≤ len' x := by
          have w : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
            intro l; induction l with
            | nil => simp
            | cons b l ih => simp [words] at ih ⊢; omega
          exact Nat.le_trans (w _) pw.fuel
        simp only [if_pos g4, if_pos e1]
        rw [if_neg (by decide), show (1 : UInt64) = (if true then 1 else 0) from rfl,
          each_eq keeps (a :: b :: rest) fs _ _ _ _ _ (by rw [hlen]; simp) pz pw hfs fuel]
        simp [put]
