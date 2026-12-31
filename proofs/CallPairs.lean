-- SPDX-License-Identifier: GPL-2.0-only
import CallWc
import CmpView
/-! # nano/next/call.lean: the programs that get files as they are: cmp comm diff join paste -/
namespace Call
/-- each file with its length in front -/
def framed (l : List Text) : Text := l.flatMap fun f => size4 f.length ++ f
/-- the options are read in the same way in each program: the text of these definitions is one text, but Lean has it once for each. This is one step of it -/
def optStep (F W : Text) (o : Text → List Text → Option (List (UInt8 × Text) × List Text)) : Text → List Text → Option (List (UInt8 × Text) × List Text)
  | c :: cs, as =>
    if c ∈ F then add (c, []) (o cs as)
    else if c ∈ W then
      (if cs ≠ [] then add (c, cs) (o [] as) else match as with
        | [] => none
        | a :: as => add (c, a) (o [] as))
    else none
  | [], [] => some ([], [])
  | [], [45, 45] :: as => some ([], as)
  | [], (45 :: c :: cs) :: as => o (c :: cs) as
  | [], a :: as => some ([], a :: as)
theorem options_same (F W : Text) (o : Text → List Text → Option (List (UInt8 × Text) × List Text)) (h : ∀ cs as, o cs as = optStep F W o cs as) (cs : Text) (as : List Text) : o cs as = options F W cs as := by
  have g : ∀ cs as, options F W cs as = optStep F W (options F W) cs as := fun cs as => by rw [options.eq_def]; rfl
  induction cs, as using options.induct F W with
  | case1 c cs as hc ih => rw [h, g]; unfold optStep; dsimp only; rw [if_pos hc, if_pos hc, ih]
  | case2 c cs as hc hw hne ih => rw [h, g]; unfold optStep; dsimp only; rw [if_neg hc, if_neg hc, if_pos hw, if_pos hw, if_pos hne, if_pos hne, ih]
  | case3 c cs hc hw hne => rw [h, g]; unfold optStep; dsimp only; rw [if_neg hc, if_neg hc, if_pos hw, if_pos hw, if_neg hne, if_neg hne]
  | case4 c cs hc hw hne a as ih => rw [h, g]; unfold optStep; dsimp only; rw [if_neg hc, if_neg hc, if_pos hw, if_pos hw, if_neg hne, if_neg hne, ih]
  | case5 c cs as hc hw => rw [h, g]; unfold optStep; dsimp only; rw [if_neg hc, if_neg hc, if_neg hw, if_neg hw]
  | case6 => rw [h, g]; rfl
  | case7 as => rw [h, g]; rfl
  | case8 c cs as hne ih => rw [h, g]; unfold optStep; split <;> simp_all
  | case9 a as h1 h2 => rw [h, g]; unfold optStep; split <;> simp_all
theorem options_comm (F W cs as) : More.comm.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.comm.options.eq_def]; rfl) cs as
theorem options_join (F W cs as) : More.join.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.join.options.eq_def]; rfl) cs as
theorem options_paste (F W cs as) : More.paste.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.paste.options.eq_def]; rfl) cs as
theorem options_diff (F W cs as) : More.diff.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.diff.options.eq_def]; rfl) cs as
/-- the order of the letters does not count -/
theorem options_mem {F F' W W' : Text} (h : ∀ c, c ∈ F ↔ c ∈ F') (h' : ∀ c, c ∈ W ↔ c ∈ W') (cs : Text) (as : List Text) : options F W cs as = options F' W' cs as :=
  options_same F' W' (options F W) (fun cs as => by rw [options.eq_def]; cases cs <;> simp only [optStep, h, h'] <;> rfl) cs as
/-- a wrong option: they say so, whatever files there are -/
theorem wrong_comm {args : List Text} (h : Fine args [] []) (ho : options [49, 50, 51] [] [] args = none) : More.comm.m (block args [] []) = [1] ∧ More.comm.spec args [] [] = (1, []) := by
  have ho : More.comm.options [49, 50, 51] [] [] args = none := (options_comm _ _ _ _).trans ho
  have h' : More.comm.Fine args [] [] := ⟨h.count, h.zero, h.size⟩
  have h1 := (More.comm.opt_eq (f := 0x333231) (w := 0) (F := [49, 50, 51]) (W := []) h' (More.comm.packed _ _ (by decide)) (More.comm.packed _ _ (by decide)) 0).bad (More.comm.block_at h').1 (by decide)
  refine ⟨?_, by rw [More.comm.spec, ho]⟩
  change More.comm.m (More.comm.block args [] []) = _
  generalize More.comm.block args [] [] = x at *
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  rw [ho] at h1; rw [More.comm.m, if_pos (by simp [show ¬ (More.comm.optOf x 0x333231 0 0).ops = More.comm.argsEnd x from fun q => by simpa using h1.1 q])]; rfl
theorem wrong_paste {args : List Text} (h : Fine args [] []) (ho : options [115] [100] [] args = none) : More.paste.m (block args [] []) = [1] ∧ More.paste.spec args [] [] = (1, []) := by
  have ho : More.paste.options [115] [100] [] args = none := (options_paste _ _ _ _).trans ho
  have h' : More.paste.Fine args [] [] := ⟨h.count, h.zero, h.size⟩
  have h1 := (More.paste.opt_eq (f := 0x73) (w := 0x64) (F := [115]) (W := [100]) h' (More.paste.packed _ _ (by decide)) (More.paste.packed _ _ (by decide)) 100).bad (More.paste.block_at h').1 (by decide)
  refine ⟨?_, by rw [More.paste.spec, ho]⟩
  change More.paste.m (More.paste.block args [] []) = _
  generalize More.paste.block args [] [] = x at *
  simp only [show UInt8.toUInt64 100 = 100 from rfl] at h1
  rw [ho] at h1; rw [More.paste.m]; dsimp only; rw [if_pos (by simp [show ¬ (More.paste.optOf x 0x73 0x64 100).ops = More.paste.argsEnd x from fun q => by simpa using h1.1 q])]; rfl
theorem wrong_join {args : List Text} (h : Fine args [] []) (ho : options [] [97, 116, 118] [] args = none) : More.join.m (block args [] []) = [1] ∧ More.join.spec args [] [] = (1, []) := by
  have ho : More.join.options [] [97, 116, 118] [] args = none := (options_join _ _ _ _).trans ho
  have h' : More.join.Fine args [] [] := ⟨h.count, h.zero, h.size⟩
  have h1 := (More.join.opt_eq (f := 0) (w := 0x766174) (F := []) (W := [97, 116, 118]) h' (More.join.packed _ _ (by decide)) (More.join.packed _ _ (by decide)) 0).start (More.join.block_at h').1 (by decide)
  refine ⟨?_, by rw [More.join.spec, ho]; rfl⟩
  change More.join.m (More.join.block args [] []) = _
  generalize More.join.block args [] [] = x at *
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  rcases h1 with ⟨l, o, -⟩ | ⟨h1, -⟩
  · rw [ho] at o; cases o
  · rw [More.join.m]; dsimp only; rw [if_pos (by simpa using h1)]; rfl
theorem wrong_diff {args : List Text} (h : Fine args [] []) (ho : options [97, 100, 113, 117] [85] [] args = none) : More.diff.m (block args [] []) = [2] := by
  have ho : More.diff.options [97, 100, 113, 117] [85] [] args = none := (options_diff _ _ _ _).trans ho
  have h' : More.diff.Fine args [] [] := ⟨h.count, h.zero, h.size⟩
  have h1 := More.diff.opt_eq (f := 0x75716461) (w := 0x55) (F := [97, 100, 113, 117]) (W := [85]) h' (More.diff.packed _ _ (by decide)) (More.diff.packed _ _ (by decide)) 85
  change More.diff.m (More.diff.block args [] []) = _
  generalize More.diff.block args [] [] = x at *
  simp only [show UInt8.toUInt64 85 = 85 from rfl] at h1
  rw [ho] at h1; have h1 : (More.diff.optOf x 0x75716461 0x55 85).ops = 0 := h1
  rw [More.diff.m]; dsimp only; rw [if_pos (by simp [h1])]; rfl
theorem wrong_first {args : List Text} (ho : options [] [] [] args = none) : ∃ w r, args = (45 :: w) :: r := by
  rw [options.eq_def] at ho
  split at ho <;> first | (cases ho; done) | exact ⟨_, _, rfl⟩ | (rename_i h; cases h; done) | (rename_i h _; cases h; done) | (rename_i h _ _; cases h; done)
/-- `cmp` knows no option: it sees that two files do not follow -/
theorem wrong_cmp {args : List Text} (h : Fine args [] []) (short : (block args [] []).length ≤ 1000000) (ho : options [] [] [] args = none) : Tool.cmp.m (block args [] []) = 2 :: (Cmp.spec args [] []).2 ∧ (Cmp.spec args [] []).1 = 2 := by
  obtain ⟨w, r, rfl⟩ := wrong_first ho
  refine ⟨?_, rfl⟩
  have hs := h.size
  generalize hx : block ((45 :: w) :: r) [] [] = x at *
  have r1 : rd x 1 = 45 := by rw [← hx]; rw [show block ((45 :: w) :: r) [] [] = ((45 :: w) :: r).length.toUInt8 :: 45 :: (w ++ [0] ++ _root_.words r) by simp [block, _root_.words]]; rfl
  have ll : (len x).toNat = x.length := Parse.len_eq (by omega)
  have l4 : 3 ≤ x.length := by rw [← hx]; simp [block, _root_.words]; omega
  have b : ∀ i, (rd x i).toNat < 256 := fun i => by unfold rd; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
  have s1 : (size x 1).toNat ≥ 45 * 16777216 ∧ (size x 1).toNat < 2 ^ 32 := by
    have b2 := b (1 + 1); have b3 := b (1 + 2); have b4 := b (1 + 3)
    unfold size; rw [r1]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, show (45 : UInt64).toNat = 45 from rfl, show (256 : UInt64).toNat = 256 from rfl]; omega
  have e5 : (5 + size x 1).toNat = 5 + (size x 1).toNat := by rw [UInt64.toNat_add]; show (5 + _) % _ = _; omega
  have out : ∀ i : UInt64, x.length ≤ i.toNat → rd x i = 0 := fun i h => by simp [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  have s0 : size x (5 + size x 1) = 0 := by
    generalize 5 + size x 1 = q at *
    unfold size; rw [out _ (by omega), out _ (by rw [UInt64.toNat_add]; show _ ≤ (_ + 1) % _; omega), out _ (by rw [UInt64.toNat_add]; show _ ≤ (_ + 2) % _; omega), out _ (by rw [UInt64.toNat_add]; show _ ≤ (_ + 3) % _; omega)]; rfl
  have T := (Tool.cmp.says x (put [] 2)).1
  unfold Tool.cmp.m; dsimp only
  rw [s0, if_neg (by simp only [beq_iff_eq, ← UInt64.toNat_inj, ll]; show ¬ _ = 1; omega), if_neg (by simp only [beq_iff_eq, ← UInt64.toNat_inj, ll]; omega),
    if_neg (by simp only [beq_iff_eq, ← UInt64.toNat_inj, ll, UInt64.toNat_add]; have := s1.1; have := s1.2; show ¬ (((5 + (size x 1).toNat) % 2 ^ 64 + 4) % 2 ^ 64 + 0) % 2 ^ 64 = _; omega), T]; rfl
/-! ## The five -/
/-- **the tool `n` is what the specification calls `t`, and its program gives what `t` says** for two files, and for wrong options -/
structure Pair (n : Text) (t : Tool) : Prop where
  tool : toolFor n = some t
  place : placeOf n = 102 ∨ placeOf n = 108
  gives : ∀ (args : List Text) (f g : Text), args.length ≤ 252 → (∀ a ∈ args, Big a) → Shell.size args ≤ 60000 → f.length + g.length ≤ 900000 → (flagsOf n = [] ∧ valuesOf n = [] → args = []) → Gives n t (front 0 args 0 ++ framed [f, g]) args [f, g] []
  wrong : ∀ args : List Text, args.length ≤ 250 → (∀ a ∈ args, Big a) → Shell.size args ≤ 60000 → options (flagsOf n) (valuesOf n) [] args = none → Gives n t (front (placeOf n).toUInt64 args 0 ++ []) args [] []
theorem framed_len (l : List Text) : (framed l).length = (l.map List.length).sum + 4 * l.length := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [show framed (f :: l) = (size4 f.length ++ f) ++ framed l from rfl, List.length_append, ih, List.length_append, show (size4 f.length).length = 4 from rfl]; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
theorem front_framed (args fs : List Text) : front 0 args 0 ++ framed fs = block args fs [] := by unfold front block framed; rw [if_neg (by decide), if_neg (by decide)]; simp
theorem fine_two {args : List Text} {f g : Text} (h1 : args.length ≤ 252) (h2 : ∀ a ∈ args, Big a) (h3 : Shell.size args ≤ 60000) (h4 : f.length + g.length ≤ 900000) : Fine args [f, g] [] := by
  refine fine_of h1 h2 ?_; have := framed_len [f, g]; unfold framed at this; rw [this]; simp; omega
theorem pair_head {n : Text} {t : Tool} {p : Nat} {m : Text → Text} (h1 : toolFor n = some t) (h2 : placeOf n = 102 ∧ progOf n = p) (h3 : prog p = m) (h4 : ∀ args f g, (flagsOf n = [] ∧ valuesOf n = [] → args = []) → Fine args [f, g] [] → m (block args [f, g] []) = (t args [f, g] []).1 :: (t args [f, g] []).2)
    (h5 : ∀ args, Fine args [] [] → (block args [] []).length ≤ 1000000 → options (flagsOf n) (valuesOf n) [] args = none → m (block args [] []) = (t args [] []).1 :: (t args [] []).2) : Pair n t :=
  ⟨h1, .inl h2.1, fun args f g a b c d e => gives_head h2.1 (by rw [h2.2, h3, front_framed]; exact h4 args f g e (fine_two a b c d)),
    fun args a b c e => gives_head h2.1 (by rw [h2.2, h3, h2.1, front_block (by decide) (by decide)]; exact h5 args (fine_of (by omega) b (by simp; omega)) (by simp only [block, List.length_cons, List.length_append, words_len, List.flatMap_nil, List.length_nil]; omega) e)⟩
theorem pair_cmp : Pair (txt "cmp") Cmp.spec := pair_head (keys_are 16 _ (spot 15 "cmp" 102 20 16 rfl).2 rfl) (p := 20) (spot 15 "cmp" 102 20 16 rfl).1 rfl (fun args f g e h => by have := e ⟨by rfl, by rfl⟩; subst this; exact Tool.cmp.cmp_correct _ h) (fun args h s ho => by obtain ⟨a, b⟩ := wrong_cmp h s ho; exact a.trans (by rw [b]))
theorem pair_comm : Pair (txt "comm") More.comm.spec := pair_head (keys_are 1 _ (spot 1 "comm" 102 42 1 rfl).2 rfl) (p := 42) (spot 1 "comm" 102 42 1 rfl).1 rfl (fun args f g _ h => More.comm.comm_correct args [f, g] [] rfl ⟨h.count, h.zero, h.size⟩) (fun args h _ ho => by obtain ⟨a, b⟩ := wrong_comm h ho; exact a.trans (by rw [b]))
theorem pair_join : Pair (txt "join") More.join.spec := pair_head (keys_are 4 _ (spot 4 "join" 102 44 4 rfl).2 rfl) (p := 44) (spot 4 "join" 102 44 4 rfl).1 rfl (fun args f g _ h => More.join.join_correct args [f, g] [] rfl ⟨h.count, h.zero, h.size⟩) (fun args h _ ho => by obtain ⟨a, b⟩ := wrong_join h ((options_mem (fun _ => Iff.rfl) (fun c => by rw [show valuesOf (txt "join") = [116, 97, 118] from rfl]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_left_comm) _ _).trans ho); exact a.trans (by rw [b]))
theorem pair_paste : Pair (txt "paste") More.paste.spec := pair_head (keys_are 5 _ (spot 5 "paste" 102 45 5 rfl).2 rfl) (p := 45) (spot 5 "paste" 102 45 5 rfl).1 rfl (fun args f g _ h => More.paste.paste_correct args [f, g] [] rfl ⟨h.count, h.zero, h.size⟩) (fun args h _ ho => by obtain ⟨a, b⟩ := wrong_paste h ho; exact a.trans (by rw [b]))
theorem pair_diff : Pair (txt "diff") (fun args files inp => Operands.fromEnd (More.diff.m (More.diff.block args files inp))) := by
  have s := spot 2 "diff" 108 43 2 rfl
  refine ⟨keys_are 2 _ s.2 rfl, .inr s.1.1, fun args f g a b c d _ => ?_, fun args a b c ho => ?_⟩
  · have h := fine_two a b c d
    obtain ⟨o, st, e, -⟩ := More.diff.diff_correct args f g ⟨h.count, h.zero, h.size⟩
    unfold Gives; rw [s.1.1, s.1.2, front_framed]
    exact ⟨by show More.diff.m (More.diff.block args [f, g] []) ≠ []; rw [e]; simp, rfl⟩
  · unfold Gives; rw [s.1.1, s.1.2, front_block (by decide) (by decide)]
    exact ⟨by show More.diff.m (block args [] []) ≠ []; rw [wrong_diff (fine_of (by omega) b (by simp; omega)) ((options_mem (fun c => by rw [show flagsOf (txt "diff") = [97, 100, 117, 113] from rfl]; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_congr Iff.rfl (or_congr Iff.rfl or_comm)) (fun _ => Iff.rfl) _ _).trans ho)]; simp, rfl⟩
end Call
