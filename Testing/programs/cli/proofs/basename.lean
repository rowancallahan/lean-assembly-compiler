-- uses: Text Args Path Same
/-- the last name; 47 is `/` -/
def nameOf (p : List UInt8) : List UInt8 := if p = [] then [] else if noSlashes p = [] then [47] else lastPart (noSlashes p)
/-- without the suffix, if something is left -/
def cutSuffix (s n : List UInt8) : List UInt8 := if s.length < n.length ∧ s <:+ n then n.take (n.length - s.length) else n
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match args with
  | [p] => (0, nameOf p ++ [10])
  | [p, s] => (0, cutSuffix s (nameOf p) ++ [10])
  | _ => (1, [])
/-- one comparison: the last `k` bytes of the name against the suffix -/
theorem cut_eq {x s e u d : UInt64} {y : List UInt8} {n f : List UInt8} (h : Seg y s e n) (h' : Seg y u d f) (o : List UInt8) (hx : x = d - u) :
    copy (len' y) y s (if (decide (x < e - s) && same (len' y) y (e - x) e u (u + x) == 1) = true then e - x else e) o = o ++ cutSuffix f n := by
  have hk : x.toNat = f.length := by rw [hx, h'.size]
  have l1 := h.le; have l2 := h'.le
  have hu : u + x = d := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; omega)
  rw [hu, cutSuffix]
  by_cases hl : f.length < n.length
  · have hn : n = n.take (n.length - f.length) ++ n.drop (n.length - f.length) := (List.take_append_drop _ _).symm
    obtain ⟨k, k1, k2⟩ := (h.of_eq hn).append
    have l3 := k2.le; simp only [List.length_drop] at l3
    have hek : e - x = k := UInt64.toNat_inj.1 (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega)
    have hs : (f <:+ n) ↔ n.drop (n.length - f.length) = f := by
      rw [List.suffix_iff_eq_drop]; exact eq_comm
    rw [hek, same_seg k2 h', decide_eq_true ((lt_size h).2 (by omega))]
    simp only [hl, hs, true_and, Bool.true_and]
    by_cases q : n.drop (n.length - f.length) = f
    · rw [if_pos q, if_pos q, if_pos (by rfl), copy_all k1]
    · rw [if_neg q, if_neg q, if_neg (by decide), copy_all h]
  · rw [decide_eq_false (fun q => hl (by have := (lt_size h).1 q; omega)), Bool.false_and, if_neg (by decide), if_neg (fun q => hl q.1), copy_all h]
theorem cut_nil (n : List UInt8) : cutSuffix [] n = n := by unfold cutSuffix; split <;> simp
theorem cut_short (f n : List UInt8) (h : n.length ≤ 1) : cutSuffix f n = n := by
  unfold cutSuffix; split
  · rw [show f.length = 0 by omega]; simp
  · rfl
/-- the three cases, once the name is cut (`c`) -/
theorem ending (p s : List UInt8) (d e : UInt64) (c : List UInt8) (e1 : d = 1 ↔ p = []) (e2 : e = 1 ↔ noSlashes p = []) (hc : c = put [] 0 ++ cutSuffix s (lastPart (noSlashes p))) :
    (if e = 1 then (if d = 1 then put (put [] 0) 10 else put (put (put [] 0) 47) 10) else put c 10) = 0 :: (cutSuffix s (nameOf p) ++ [10]) := by
  unfold nameOf
  by_cases hp : p = []
  · rw [if_pos (e2.2 (by rw [hp]; rfl)), if_pos (e1.2 hp), if_pos hp, cut_short _ _ (by simp)]; rfl
  · rw [if_neg (fun q => hp (e1.1 q)), if_neg hp]
    by_cases hq : noSlashes p = []
    · rw [if_pos (e2.2 hq), if_pos hq, cut_short _ _ (by simp)]; rfl
    · rw [if_neg (fun q => hq (e2.1 q)), if_neg hq, hc]; rfl
theorem basename_correct : Correct m spec 0 := by
  intro args fs inp _ h
  obtain ⟨h1, _, h3⟩ := block_at h
  generalize block args fs inp = x at *
  rw [m]
  match args, h1, h3, h.zero with
  | [], h1, h3, _ =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 (by simpa using h3)
    rw [if_pos (by simp [hr])]; rfl
  | _ :: _ :: _ :: l, h1, h3, _ =>
    rw [if_pos (by simp only [List.length_cons] at h3; simp [UInt64.lt_iff_toNat_lt]; omega)]; rfl
  | [p], h1, h3, h0 =>
    have hr : rd x 0 = 1 := UInt64.toNat_inj.1 (by simpa using h3)
    obtain ⟨g1, _, _, _⟩ := arg_step h1 (h0 p (by simp))
    have g2 := noSlash_seg g1
    have g3 := (lastName_seg g2).2
    have e1 := g1.empty_iff'; have e2 := g2.empty_iff'
    have hz : Seg x (argEnd (len' x) x 1 + 1) (argEnd (len' x) x 1 + 1) [] := Seg.none g1.1 (by have := (arg_step h1 (h0 p (by simp))).2.2.1.le; omega)
    have hc := cut_eq (x := 0) g3 hz (put [] 0) (by simp)
    rw [if_neg (by simp [hr]), hr]
    simp only [beq_self_eq_true, if_true] at hc ⊢
    simp only [beq_iff_eq]
    exact (ending p [] _ _ _ e1 e2 hc).trans (by rw [cut_nil]; rfl)
  | [p, s], h1, h3, h0 =>
    have hr : rd x 0 = 2 := UInt64.toNat_inj.1 (by simpa using h3)
    obtain ⟨g1, _, g0, _⟩ := arg_step h1 (h0 p (by simp))
    obtain ⟨f1, _, _, _⟩ := arg_step g0 (h0 s (by simp))
    have g2 := noSlash_seg g1
    have g3 := (lastName_seg g2).2
    have e1 := g1.empty_iff'; have e2 := g2.empty_iff'
    have hc := cut_eq g3 f1 (put [] 0) rfl
    rw [if_neg (by simp [hr]), hr]
    simp only [show ((2 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false] at hc ⊢
    simp only [beq_iff_eq]
    exact ending p s _ _ _ e1 e2 hc
