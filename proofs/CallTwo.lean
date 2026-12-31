-- SPDX-License-Identifier: GPL-2.0-only
import CallFramed
/-! # nano/next/call.lean: the theorem for cmp comm diff join paste -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the specification for them; `ws`: the words that the tool gets -/
def twoGave (n : Text) (t : Tool) (bad : UInt8) (fl : Text → Except Text Text) (opts ws names : List Text) : Gave :=
  if 250 < opts.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if names.length ≠ 2 then Operands.no "two files are wanted" else
  if missingOf fl names ≠ [] then ⟨bad, [], (missingOf fl names).flatten, workOf fl 9 names⟩ else
  if 900000 < bytesOf (thereOf fl names) then Operands.big n (workOf fl 9 names) else Operands.ofPair (t ws ((thereOf fl names).map (·.2)) []) (workOf fl 9 names)
theorem two_eq {n : Text} {t : Tool} {k : Takes} {b : Bool} (hk : k.how = .two b) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (inp : Option Text) :
    Operands.gave n t k fl args inp = twoGave n t k.bad fl (if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) (if b = true then args else if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) ops := by
  unfold Operands.gave twoGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at hk; subst hk; dsimp only [How.gets]; simp only [if_false, Bool.false_eq_true]; rfl
theorem reads_two {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 117 ∨ kIND g = 118) : reads x e v g s = if mANY g ≠ 2 then no x e 5 s else file x e (fST g) (place (kIND g) 0 0) 0 3 s := by
  unfold reads; dsimp only
  by_cases q : mANY g = 2
  · rw [if_neg (by simp [q]), if_neg (by rcases h with h | h <;> simp [h]), if_neg (by rcases h with h | h <;> simp [h]), if_neg (by simp [q]), if_pos (by rcases h with h | h <;> simp [h]), if_neg (not_not_intro q)]
  · rw [if_pos (by rcases h with h | h <;> simp [h, q]), if_pos q]
theorem collected_two {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 117 ∨ kIND g = 118) : collected x e v g s = if s.mi ≠ 0 then none' x e (bAD g) s else if 900000 < s.co then big x e s else runs x e (pROG g) (fROM g) (if kIND g = 117 then tO g else oWN g) cOL (s.co + 8) 4 0 s := by
  unfold collected; dsimp only
  rw [if_neg (by rcases h with h | h <;> simp [h])]
  have z : (s.co + if (kIND g == 112) = true then v - 1 else 0) = s.co := by rw [if_neg (by rcases h with h | h <;> simp [h]), UInt64.add_zero]
  by_cases q : s.mi = 0
  · rw [if_neg (by simp [q]), if_neg (by rcases h with h | h <;> simp [h]), z, if_neg (not_not_intro q)]
    by_cases r : 900000 < s.co
    · rw [if_pos r, if_pos r]
    · rw [if_neg r, if_neg r, if_neg (by rcases h with h | h <;> simp [h]), if_neg (by rcases h with h | h <;> simp [h]), if_pos (by rcases h with h | h <;> simp [h])]; simp only [beq_iff_eq]
  · rw [if_pos (by rcases h with h | h <;> simp [h, q]), if_pos q, if_neg (by simpa using q)]
theorem two_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} (F : Filed n t tk) (O : Pair n t) {b : Bool} (hw : tk.how = .two b) (hc : letter n = if b = true then 117 else 118) (hb : b = true → ¬ (flagsOf n = [] ∧ valuesOf n = [])) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have h78 : letter J.n = 117 ∨ letter J.n = 118 := by rw [hc]; cases b; exact .inr rfl; exact .inl rfl
  have fk : Framed (letter J.n) := h78.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr (.inl h))))
  have p3 : Place3 (placeOf J.n) := O.place.elim .inl fun h => .inr (.inl h)
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => by have := (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q); rcases h78 with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => O.wrong J.args h k.big (size_args k hT) (by rw [t3, t4]; exact ho)) (fun h => absurd h nc) p3 hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, two_eq hw _ ho, ← t2, ← t3, ← t4] at W
    change Wants D P R J (lim J.n (twoGave J.n t (kindOf J.n).2.1 (Prompt.file D) (optsOf J.n J.args ops) (if b = true then J.args else optsOf J.n J.args ops) ops)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [if_neg (by rcases h78 with h | h <;> rw [h] <;> decide), if_neg (by rcases h78 with h | h <;> rw [h] <;> decide)]
    rw [nn] at S'
    have gets : tk.how.gets = false := by rw [hw]; rfl
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -, gg⟩ := S'.know x e s.a hx S.same.at_
    unfold twoGave at W
    simp only [Bool.false_eq_true, if_false] at hm
    by_cases c1 : 250 < (optsOf J.n J.args ops).length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed ops
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    have nl : ops.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    rw [reads_two (by rw [g1]; exact h78), g7] at hm
    have m2 : UInt64.ofNat ops.length ≠ 2 ↔ ops.length ≠ 2 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
    by_cases c3 : ops.length ≠ 2
    · rw [if_pos (m2.2 c3)] at hm; rw [if_pos c3] at W
      exact no_ok hx S 5 hm (congrArg _ (no_is 5 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg (fun q => c3 (m2.1 q)), g1] at hm; rw [if_neg c3] at W
    have c4 : ops ≠ [] := fun q => c3 (by rw [q]; decide)
    obtain ⟨f1, f2, f3, f4, f5⟩ := S.fresh
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c4
    have ht : target 3 (letter J.n) s = place (letter J.n) 0 0 := by unfold target; rw [if_neg (by decide), f2, f3]
    have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
    generalize hg : (if missingOf (Prompt.file D) ops ≠ [] then _ else _ : Gave) = gg' at W
    have wk : gg'.work = workOf (Prompt.file D) 9 ops := by rw [← hg]; split; rfl; split <;> rfl
    unfold Wants at W; rw [lim_work, wk] at W
    have l0 : ∀ q, q + workOf (Prompt.file D) 9 ops = s.lf.toNat → s.lf.toNat - workOf (Prompt.file D) 9 ops = q := fun q h => by omega
    refine loop_ok G short k S'.args (.inl rfl) (frames_keeps fk) (fun x e a hx ha => ?_) W.1 (came_framed k S'.args fk (fun x e a hx ha => (S'.know x e a hx ha).1) lb) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx (S.mid k S'.args f1 _ 9) ⟨by rw [f2]; rfl, Nat.zero_le _, by rw [f3]; rfl, by rw [f4, if_neg (by rcases h78 with h | h <;> rw [h] <;> decide)], fun _ => rfl⟩ (by rw [List.append_nil]; exact (gg c4).1) (by rw [ht]; exact hm)
    · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c4).2.1⟩
    · obtain ⟨g1, g2, -, g4, -, -, -, g8, g9, -⟩ := S'.know x e s.a hx md.same.at_
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI
      have ml := md.lf
      rw [finish_3, collected_two (by rw [g1]; exact h78), g2, g4, g1] at hm
      have K := W.2 (by omega); rw [l0 _ ml] at K
      have ca := count_all (Prompt.file D) ops
      have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
      have pot : Pot (J.said ++ (missingOf (Prompt.file D) ops).flatten).length s.lf.toNat J.y := by
        have a := md.pot; have b := pos_le k (a := fr ++ ops) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
        exact a.mono (by omega) (Nat.le_refl _) (by omega)
      have co : (900000 < s.co) ↔ 900000 < bytesOf (thereOf (Prompt.file D) ops) := by rw [UInt64.lt_iff_toNat_lt, i3]; exact Iff.rfl
      simp only [co] at hm
      rw [← hg] at K
      by_cases c5 : missingOf (Prompt.file D) ops = []
      · rw [if_neg (not_not_intro (mi0.2 c5))] at hm; rw [if_neg (not_not_intro c5)] at K
        have sd := md.said; rw [c5, List.flatten_nil, List.append_nil] at sd pot
        by_cases c6 : 900000 < bytesOf (thereOf (Prompt.file D) ops)
        · rw [if_pos c6] at hm K; rw [lim_big] at K
          exact K x e M _ j N hx hm rfl (ends_big md.same md.made md.few md.room (ms := []) (by rw [List.append_nil]; exact sd) 900001 (by decide) (by decide) _)
        rw [if_neg c6] at hm K
        have two : (thereOf (Prompt.file D) ops).length = 2 := by rw [c5] at ca; simp at ca; omega
        have FL := frames_len (thereOf (Prompt.file D) ops)
        have i5 := i5 (by omega)
        obtain ⟨f, g, hfg⟩ : ∃ f g, (thereOf (Prompt.file D) ops).map (·.2) = [f, g] := by
          match h : thereOf (Prompt.file D) ops, two with | [p, q], _ => exact ⟨p.2, q.2, rfl⟩
        have bo : bytesOf (thereOf (Prompt.file D) ops) = f.length + g.length := by
          have := framed_len ((thereOf (Prompt.file D) ops).map (·.2)); rw [FL, List.length_map] at this; have z : bytesOf (thereOf (Prompt.file D) ops) = _ := Nat.add_right_cancel this; rw [z, hfg]; simp
        rw [hfg] at K i5 FL
        have cv : (s.co + 8).toNat = (framed [f, g]).length := by rw [FL, UInt64.toNat_add, i3]; show (_ + 8) % _ = _; omega
        have ol := opts_big k ops
        have os := opts_size k hT ops
        have gw : ∀ ws : List Text, ws.length ≤ 252 → (∀ a ∈ ws, Big a) → Shell.size ws ≤ 60000 → (flagsOf J.n = [] ∧ valuesOf J.n = [] → ws = []) → prog (progOf J.n) (front 0 ws (framed [f, g]).length ++ framed [f, g]) ≠ [] ∧ decode (placeOf J.n) (prog (progOf J.n) (front 0 ws (framed [f, g]).length ++ framed [f, g])) = t ws [f, g] [] := fun ws a b c d => O.gives ws f g a b c (by omega) d
        cases hbb : b with
        | false =>
          rw [hbb] at hc K; simp only [Bool.false_eq_true, if_false] at hc K
          rw [if_neg (by rw [hc]; decide)] at hm
          exact run_4 hP k (by rw [hc]; decide) p3 hx md.same md.made md.few md.room sd g9 ol os (r := cOL) (by decide) cv (by omega) i5 (w := 0) (gw _ (by omega) ol os (fun q => if_pos q)) _ hm K
        | true =>
          rw [hbb] at hc K; simp only [if_true] at hc K
          rw [if_pos hc] at hm
          have ln : J.args.length ≤ 252 := by
            have a : (optsOf J.n J.args ops).length = J.args.length - ops.length := by unfold optsOf; rw [if_neg (hb hbb)]; simp
            omega
          exact run_4 hP k (by rw [hc]; decide) p3 hx md.same md.made md.few md.room sd g8 k.big (size_args k hT) (r := cOL) (by decide) cv (by omega) i5 (w := 0) (gw _ ln k.big (size_args k hT) (fun q => absurd q (hb hbb))) _ hm K
      · rw [if_pos (fun q => c5 (mi0.1 q))] at hm; rw [if_pos c5, lim_nil] at K
        exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot _ _)
def five : List Text := [txt "cmp", txt "comm", txt "diff", txt "join", txt "paste"]
def isTwo : How → Option Bool | .two b => some b | _ => none
theorem five_are : ∀ n ∈ five, n ∈ Prompt.toolNames [] ∧ (takes.lookup n).isSome ∧ (((takes.lookup n).bind fun k => isTwo k.how) = some (decide (n = txt "diff"))) ∧ (letter n = if n = txt "diff" then 117 else 118) ∧ (n = txt "diff" → ¬ (flagsOf n = [] ∧ valuesOf n = [])) := by decide +kernel
theorem five_pair : ∀ n ∈ five, ∃ t, Pair n t := by
  intro n h; simp only [five, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, pair_cmp⟩
  · exact ⟨_, pair_comm⟩
  · exact ⟨_, pair_diff⟩
  · exact ⟨_, pair_join⟩
  · exact ⟨_, pair_paste⟩
/-- **these five** -/
theorem two_tools {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ∀ n ∈ five, ToolOk D P n := by
  intro n h
  obtain ⟨t, O⟩ := five_pair n h
  obtain ⟨a1, a2, a3, a4, a5⟩ := five_are n h
  obtain ⟨tk, hk⟩ := Option.isSome_iff_exists.1 a2
  have hw : tk.how = .two (decide (n = txt "diff")) := by
    rw [hk] at a3; dsimp only [Option.bind_some] at a3; unfold isTwo at a3; split at a3
    · rename_i b q; rw [q, Option.some.inj a3]
    · cases a3
  exact two_tool hP short ⟨O.tool, hk, a1⟩ O hw (by simpa using a4) (fun q => a5 (by simpa using q))
end Call
