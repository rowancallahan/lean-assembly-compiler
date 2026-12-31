-- SPDX-License-Identifier: GPL-2.0-only
import CallMany
/-! # nano/next/call.lean: the theorem for `grep` and `sed` -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the specification for them. `gr`: it is `grep`; `fr`: what stands in front of the files -/
def givenGave (n : Text) (t : Tool) (gr : Bool) (bad : UInt8) (fl : Text → Except Text Text) (l : List (UInt8 × Text)) (args fr ops names : List Text) (inp : Option Text) : Gave :=
  if 250 < args.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if ops = [] ∧ (valueOf 101 l).isNone then Operands.ofPair (t args [] []) 0 else
  if names = [] then (match inp with | some i => Operands.ofPair (t args [i] []) 0 | none => Operands.no "an input is wanted: a file, or |") else
  let there := thereOf fl names
  let r := t (manyWords gr (decide (1 < names.length)) fr there) (filesThere there) []
  if 900000 < bytesOf there then Operands.big n (workOf fl 9 names) else
  if missingOf fl names = [] then Operands.ofPair r (workOf fl 9 names) else
  if Counts gr (valueOf 113 l).isSome r.1 then ⟨r.1, r.2, (missingOf fl names).flatten, workOf fl 9 names⟩ else ⟨bad, if there = [] then [] else r.2, (missingOf fl names).flatten, workOf fl 9 names⟩
theorem given_eq {n : Text} {t : Tool} {k : Takes} {gr : Bool} (hk : k.how = .given gr) (fl : Text → Except Text Text) {args fr names : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (hn : names = if (valueOf 101 l).isSome then ops else ops.drop 1) (ha : names ≠ [] → args = fr ++ names) (inp : Option Text) :
    Operands.gave n t k fl args inp = givenGave n t gr k.bad fl l args fr ops names inp := by
  unfold Operands.gave givenGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at hk; subst hk; dsimp only [How.gets]; rw [← hn]; simp only [if_true]
  have a1 : ∀ sv : Bool, (if How.given gr = How.given true ∧ sv = true then [txt "-H"] else [] : List Text) ++ fr ++ (thereOf fl names).map (·.1) = manyWords gr sv fr (thereOf fl names) := fun sv => by
    unfold manyWords; rw [List.append_assoc]; congr 1; cases gr <;> simp
  have a2 : ∀ ws : List Text, (if thereOf fl names = [] then t ws [[]] [] else t ws ((thereOf fl names).map (·.2)) []) = t ws (filesThere (thereOf fl names)) [] := fun ws => by unfold filesThere; split <;> rfl
  have a3 : ∀ st : UInt8, (st > 1 ∨ (st = 0 ∧ How.given gr = How.given true ∧ (valueOf 113 l).isSome = true)) = Counts gr (valueOf 113 l).isSome st := fun st => by unfold Counts; cases gr <;> simp
  by_cases c1 : Operands.mostWords < args.length
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : Operands.dashed names
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : ops = [] ∧ (valueOf 101 l).isNone
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  by_cases c4 : names = []
  · rw [if_pos c4, if_pos c4]; cases inp <;> rfl
  have tk : args.take (args.length - names.length) = fr := by rw [ha c4]; simp
  rw [if_neg c4, if_neg c4, tk]
  change (if Operands.limit < bytesOf (thereOf fl names) then Operands.big n (((thereOf fl names).map fun p => Shell.reading p.2 + p.2.length).sum + (missingOf fl names).length * Shell.look) else
    let r := if thereOf fl names = [] then t ((if How.given gr = How.given true ∧ decide (1 < names.length) = true then [txt "-H"] else [] : List Text) ++ fr ++ (thereOf fl names).map (·.1)) [[]] [] else t ((if How.given gr = How.given true ∧ decide (1 < names.length) = true then [txt "-H"] else [] : List Text) ++ fr ++ (thereOf fl names).map (·.1)) ((thereOf fl names).map (·.2)) []
    if missingOf fl names = [] then Operands.ofPair r (((thereOf fl names).map fun p => Shell.reading p.2 + p.2.length).sum + (missingOf fl names).length * Shell.look) else
    if (r.1 > 1 ∨ (r.1 = 0 ∧ How.given gr = How.given true ∧ (valueOf 113 l).isSome = true)) then (⟨r.1, r.2, (missingOf fl names).flatten, ((thereOf fl names).map fun p => Shell.reading p.2 + p.2.length).sum + (missingOf fl names).length * Shell.look⟩ : Gave) else
    ⟨bad, if thereOf fl names = [] then [] else r.2, (missingOf fl names).flatten, ((thereOf fl names).map fun p => Shell.reading p.2 + p.2.length).sum + (missingOf fl names).length * Shell.look⟩) = _
  rw [a1, a2]; dsimp only; simp only [a3]
/-- **the words that are left mean the same**: the files that are not there were taken out, and `-H` was put in front -/
theorem still {F W : Text} {gr sev : Bool} (hH : gr = true → 72 ∈ F) {args fr names : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options F W [] args = some (l, ops)) (hn : names = if (valueOf 101 l).isSome then ops else ops.drop 1) (ha : args = fr ++ names) (ne : names ≠ []) (there : List (Text × Text)) (hd : ∀ p ∈ there, p.1.head? ≠ some 45) :
    ∃ l' ops', options F W [] (manyWords gr sev fr there) = some (l', ops') ∧ if (valueOf 101 l').isSome then ops' = there.map (·.1) else ∃ p, ops' = p :: there.map (·.1) := by
  have key : ∃ ops', options F W [] (fr ++ there.map (·.1)) = some (l, ops') ∧ if (valueOf 101 l).isSome then ops' = there.map (·.1) else ∃ p, ops' = p :: there.map (·.1) := by
    by_cases e : (valueOf 101 l).isSome = true
    · rw [if_pos e] at hn; simp only [if_pos e]; subst hn
      refine ⟨_, options_rest F W [] args l names ho fr ha _ (.inr fun a h => ?_), rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? h); exact hd p hp
    · rw [if_neg e] at hn; simp only [if_neg e]
      cases ops with
      | nil => exact absurd hn ne
      | cons q r =>
        simp only [List.drop_succ_cons, List.drop_zero] at hn; subst hn
        obtain ⟨p, hp⟩ := options_suffix _ _ _ _ _ _ ho
        have fe : fr = p ++ [q] := by rw [ha] at hp; exact (List.append_cancel_right (by rw [← hp]; simp)).symm
        have := options_rest F W [] args l (q :: names) ho p hp.symm (q :: there.map (·.1)) (.inl rfl)
        exact ⟨_, by rw [fe, List.append_assoc]; exact this, _, rfl⟩
  obtain ⟨ops', k1, k2⟩ := key
  unfold manyWords
  by_cases c : gr = true ∧ sev = true
  · rw [if_pos c]; refine ⟨(72, []) :: l, ops', options_H (hH c.1) _ k1, ?_⟩
    have : (valueOf 101 ((72, []) :: l)).isSome = (valueOf 101 l).isSome := by rw [valueOf]; cases valueOf 101 l <;> rfl
    rw [this]; exact k2
  · rw [if_neg c]; exact ⟨l, ops', k1, k2⟩
theorem reads_given {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 103 ∨ kIND g = 104) : reads x e v g s = if mANY g ≠ 0 then file x e (fST g) (place (kIND g) 0 0) 0 3 s else if oPS g = tO g ∧ lET g &&& 1 = 0 then runs x e (pROG g) (fROM g) (tO g) iNP 0 4 0 s else if v = 0 then no x e 4 s else runs x e (pROG g) (fROM g) (tO g) iNP (v - 1) 4 4 s := by
  unfold reads; dsimp only
  rw [if_neg (by rcases h with h | h <;> simp [h]), if_neg (by rcases h with h | h <;> simp [h]), if_neg (by rcases h with h | h <;> simp [h])]
  by_cases q : mANY g = 0
  · rw [if_pos (by rw [q]; rfl), if_neg (not_not_intro q)]; unfold input; dsimp only; rw [if_pos (by rcases h with h | h <;> simp [h])]
    simp only [Bool.and_eq_true, beq_iff_eq]
  · rw [if_neg (by simpa using q), if_pos (by rcases h with h | h <;> simp [h]), if_pos q]
theorem collected_given {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 103 ∨ kIND g = 104) : collected x e v g s = if 900000 < s.co then big x e s else finds x e g s := by
  unfold collected; dsimp only; rw [if_pos (by rcases h with h | h <;> simp [h])]
theorem there_sub (fl : Text → Except Text Text) (names : List Text) : ((thereOf fl names).map (·.1)).Sublist names := by
  induction names with
  | nil => exact .slnil
  | cons n l ih => unfold thereOf at *; cases h : fl n <;> simp only [List.filterMap_cons, h, List.map_cons]; exact ih.cons _; exact ih.cons_cons _
theorem size_sub {a b : List Text} (h : a.Sublist b) : Shell.size a ≤ Shell.size b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => have := size_app [x] ‹_›; simp only [List.singleton_append] at this; omega
  | cons_cons x _ ih => rename_i l1 l2 _; have a := size_app [x] l1; have b := size_app [x] l2; simp only [List.singleton_append] at a b; omega
theorem given_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} {fit : List Text → Nat → Prop} (F : Filed n t tk) (O : Given n t fit) {gr : Bool} (hw : tk.how = .given gr) (hc : letter n = if gr = true then 103 else 104) (hH : gr = true → 72 ∈ flagsOf n) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have h34 : letter J.n = 103 ∨ letter J.n = 104 := by rw [hc]; cases gr; exact .inr rfl; exact .inl rfl
  have fk : Framed (letter J.n) := h34.elim (fun h => .inl h) (fun h => .inr (.inl h))
  have pl := O.place
  have p3 : Place3 (placeOf J.n) := .inr (.inl pl)
  have ngo : letter J.n ≠ 76 ∧ letter J.n ≠ 70 := by rcases h34 with h | h <;> rw [h] <;> decide
  have sa := size_args k hT
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => by have := (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q); rcases h34 with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  -- a run on words alone
  have alone : J.args.length ≤ 250 → fit J.args 0 → prog (progOf J.n) (block J.args [] []) ≠ [] ∧ decode 108 (prog (progOf J.n) (block J.args [] [])) = t J.args [] [] := fun a b => O.gives J.args [] (by omega) k.big (by show _ + 0 ≤ _; omega) b
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => ?_) (fun h => absurd h nc) p3 hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
    have := alone h (O.none _ (by rw [t3, t4]; exact ho))
    unfold Gives; rw [pl]; simpa [front, block] using this
  | some r =>
    obtain ⟨l, ops⟩ := r
    have ho' : options (flagsOf J.n) (valuesOf J.n) [] J.args = some (l, ops) := by rw [t3, t4]; exact ho
    obtain ⟨fr, bk, S'⟩ := setup k hT ho'
    have hn : namesOf (letter J.n) l ops = if (valueOf 101 l).isSome then ops else ops.drop 1 := by unfold namesOf; rw [if_pos h34]
    generalize namesOf (letter J.n) l ops = names at S' hn
    have gets : tk.how.gets = true := by rw [hw]; rfl
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, gg⟩ := S'.know x e s.a hx S.same.at_
    have bk0 : names ≠ [] → J.args = fr ++ names := fun h => by have a := S'.back h; rw [if_neg (by rcases h34 with h | h <;> rw [h] <;> decide)] at a; rw [S'.args, a, List.append_nil]
    rw [filed_eq F, given_eq hw _ ho hn bk0, ← t2] at W
    change Wants D P R J (lim J.n (givenGave J.n t gr (kindOf J.n).2.1 (Prompt.file D) l J.args fr ops names J.inp)) s.lf.toNat at W
    unfold givenGave at W
    simp only [if_true] at hm
    by_cases c1 : 250 < J.args.length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed names
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    have nl : names.length ≤ 60000 := by have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    rw [reads_given (by rw [g1]; exact h34), g4, g6] at hm
    have m0 : mANY (about x (wORDS + s.a) e) ≠ 0 ↔ names ≠ [] := by rw [g7, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact not_congr List.length_eq_zero_iff
    have op : oPS (about x (wORDS + s.a) e) = tO (about x (wORDS + s.a) e) ↔ ops = [] := by
      have a := g10.le; rw [codeW_len] at a; rw [← UInt64.toNat_inj]
      constructor
      · intro h; have := size_ge ops; exact List.length_eq_zero_iff.1 (by omega)
      · rintro rfl; exact UInt64.toNat_inj.2 (Seg.nil_eq g10)
    have e1 : (bits l 0 &&& 1 = 0) ↔ (valueOf 101 l).isNone = true := by rw [bit_of 101 1 (masks (101, 1) (by simp))]; cases valueOf 101 l <;> simp
    simp only [op, e1] at hm
    have nn : names ≠ [] → ¬ (ops = [] ∧ (valueOf 101 l).isNone = true) := fun h q => h (by rw [hn, q.1]; split <;> rfl)
    by_cases c3 : ops = [] ∧ (valueOf 101 l).isNone = true
    · have c4 : ¬ names ≠ [] := fun h => nn h c3
      rw [if_pos c3] at W; rw [if_neg (fun h => c4 (m0.1 h)), if_pos c3] at hm
      have G := alone (by omega) (O.bare _ l (by rw [ho', c3.1]) (by cases h : valueOf 101 l <;> simp [h] at c3 ⊢))
      exact run_4 hP k ngo p3 hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g8 k.big sa (r := iNP) (v := 0) (f := []) (by decide) rfl (by decide) rfl (w := 0) (by rw [pl]; simpa [front, block] using G) 0 hm (W.free (by rw [lim_work]; rfl))
    rw [if_neg c3] at W
    by_cases c4 : names = []
    · rw [if_pos c4] at W; rw [if_neg (fun h => m0.1 h c4), if_neg c3] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm
        have li := k.small i hi
        have ft : fit J.args 1 := O.names _ l ops [] ho' (by
          rw [c4] at hn
          by_cases h : (valueOf 101 l).isSome = true
          · rw [if_pos h] at hn ⊢; exact hn.symm
          · rw [if_neg h] at hn ⊢
            match ops, hn, c3 with
            | [], _, c => exact absurd ⟨rfl, by simpa using h⟩ c
            | [p], _, _ => exact ⟨p, rfl⟩
            | _ :: _ :: _, a, _ => cases a)
        have G := O.gives J.args [i] (by omega) k.big (by rw [framed_len]; simp; omega) ft
        exact run_4 hP k ngo p3 hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g8 k.big sa (r := iNP) (by decide) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) (by omega) I.2 (w := 4) (by rw [pl]; simpa [front, block] using G) 0 hm (W.free (by rw [lim_work]; rfl))
    rw [if_neg c4] at W; rw [if_pos (m0.2 c4), g1] at hm
    obtain ⟨f1, f2, f3, f4, f5⟩ := S.fresh
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c4
    have ht : target 3 (letter J.n) s = place (letter J.n) 0 0 := by unfold target; rw [if_neg (by decide), f2, f3]
    have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
    dsimp only at W
    generalize hg : (if 900000 < bytesOf (thereOf (Prompt.file D) names) then _ else _ : Gave) = gg' at W
    have wk : gg'.work = workOf (Prompt.file D) 9 names := by rw [← hg]; split; rfl; split; rfl; split <;> rfl
    unfold Wants at W; rw [lim_work, wk] at W
    have l0 : ∀ q, q + workOf (Prompt.file D) 9 names = s.lf.toNat → s.lf.toNat - workOf (Prompt.file D) 9 names = q := fun q h => by omega
    refine loop_ok G short k S'.args (.inl rfl) (frames_keeps fk) (fun x e a hx ha => ?_) W.1 (came_framed k S'.args fk (fun x e a hx ha => (S'.know x e a hx ha).1) lb) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx (S.mid k S'.args f1 _ 9) ⟨by rw [f2]; rfl, Nat.zero_le _, by rw [f3]; rfl, by rw [f4, if_pos h34]; rfl, fun _ => rfl⟩ (by rw [List.append_nil]; exact (gg c4).1) (by rw [ht]; exact hm)
    · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c4).2.1⟩
    · obtain ⟨g1, g2, -, g4, -, g6, g7, -, -, -, -, g12⟩ := S'.know x e s.a hx md.same.at_
      have ml := md.lf
      rw [finish_3, collected_given (by rw [g1]; exact h34)] at hm
      have K := W.2 (by omega); rw [l0 _ ml] at K
      have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) names = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
      have pot : Pot (J.said ++ (missingOf (Prompt.file D) names).flatten).length s.lf.toNat J.y := by
        have a := md.pot; have b := pos_le k (a := fr ++ names) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
        exact a.mono (by omega) (Nat.le_refl _) (by omega)
      have co : (900000 < s.co) ↔ 900000 < bytesOf (thereOf (Prompt.file D) names) := by rw [UInt64.lt_iff_toNat_lt, hI.2.2.1]; exact Iff.rfl
      simp only [co] at hm
      rw [← hg] at K
      by_cases c6 : 900000 < bytesOf (thereOf (Prompt.file D) names)
      · rw [if_pos c6] at hm K; rw [lim_big] at K
        exact K x e M _ j N hx hm rfl (ends_big md.same md.made md.few md.room md.said 900001 (by decide) (by decide) _)
      rw [if_neg c6] at hm K
      have ts := there_sub (Prompt.file D) names
      have ar := bk0 c4
      have sz1 : Shell.size (fr ++ (thereOf (Prompt.file D) names).map (·.1)) ≤ Shell.size J.args := by rw [ar]; exact size_sub ((List.Sublist.refl fr).append ts)
      have ln1 : (fr ++ (thereOf (Prompt.file D) names).map (·.1)).length ≤ J.args.length := by rw [ar]; exact ((List.Sublist.refl fr).append ts).length_le
      have Hs : ∀ sv : Bool, Shell.size (if gr = true ∧ sv = true then [txt "-H"] else [] : List Text) ≤ 3 ∧ (if gr = true ∧ sv = true then [txt "-H"] else [] : List Text).length ≤ 1 ∧ ∀ a ∈ (if gr = true ∧ sv = true then [txt "-H"] else [] : List Text), Big a := fun sv => by
        split
        · exact ⟨by decide, by decide, fun a h => by rw [List.mem_singleton.1 h]; exact fun b hb => .inl ((show ∀ b ∈ txt "-H", 32 ≤ b by decide) b hb)⟩
        · exact ⟨by decide, by decide, by simp⟩
      obtain ⟨h1, h2, h3⟩ := Hs (decide (1 < names.length))
      have sz : Shell.size (manyWords gr (decide (1 < names.length)) fr (thereOf (Prompt.file D) names)) ≤ 60003 := by unfold manyWords; rw [size_app]; omega
      have ln : (manyWords gr (decide (1 < names.length)) fr (thereOf (Prompt.file D) names)).length ≤ 252 := by unfold manyWords; rw [List.length_append]; omega
      have bgf : ∀ w ∈ fr, Big w := fun w hw => k.big w (by rw [ar]; simp [hw])
      have bg : ∀ a ∈ manyWords gr (decide (1 < names.length)) fr (thereOf (Prompt.file D) names), Big a := fun a ha => by
        unfold manyWords at ha; rcases List.mem_append.1 ha with ha | ha
        · exact h3 a ha
        · rcases List.mem_append.1 ha with ha | ha
          · exact bgf a ha
          · exact k.big a (by rw [ar]; exact List.mem_append_right _ (ts.mem ha))
      obtain ⟨l', ops', q1, q2⟩ := still (sev := decide (1 < names.length)) hH ho' hn ar c4 (thereOf (Prompt.file D) names) (fun p hp q => c2 ⟨p.1, ts.mem (List.mem_map_of_mem hp), q⟩)
      have nt : (if (thereOf (Prompt.file D) names).map (·.1) = [] then 1 else ((thereOf (Prompt.file D) names).map (·.1)).length) = (filesThere (thereOf (Prompt.file D) names)).length := by unfold filesThere; cases thereOf (Prompt.file D) names <;> simp
      have ft := O.names _ _ _ _ q1 q2; rw [nt] at ft
      have FL : (framed (filesThere (thereOf (Prompt.file D) names))).length ≤ 910000 := by
        unfold filesThere; split
        · decide
        · have := frames_len (thereOf (Prompt.file D) names); have := hI.2.1; omega
      have Gv := O.gives _ _ ln bg (by omega) ft
      refine finds_ok hP k (gr := gr) (q := (valueOf 113 l).isSome) (sev := decide (1 < names.length)) hc pl hx md.same md.made md.few md.room md.said pot (fun x' e' hx' => ?_) g1 g4 ?_ (g12 c4).2.2.1 bgf hI (by omega) sz (fun h => by rw [mi0.1 h]; rfl) Gv (fun h => ?_) (workOf (Prompt.file D) 9 names) hm (by simp only [mi0]; exact K)
      · obtain ⟨-, b2, -, -, -, b6, -⟩ := S'.know x' e' s.a hx' md.same.at_
        refine ⟨?_, b2⟩; rw [b6, bit_of 113 2 (masks (113, 2) (by simp))]; cases valueOf 113 l <;> simp
      · rw [g7, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simp
      · rw [h] at q1 q2 ⊢; exact O.small _ _ _ q1 q2
def isGiven : How → Option Bool | .given b => some b | _ => none
/-- **`grep` and `sed`** -/
theorem given_tools {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ∀ n ∈ [txt "grep", txt "sed"], ToolOk D P n := by
  have a : ∀ n ∈ [txt "grep", txt "sed"], n ∈ Prompt.toolNames [] ∧ (takes.lookup n).isSome ∧ (((takes.lookup n).bind fun k => isGiven k.how) = some (decide (n = txt "grep"))) ∧ (letter n = if n = txt "grep" then 103 else 104) ∧ (n = txt "grep" → 72 ∈ flagsOf n) := by decide +kernel
  intro n h
  obtain ⟨a1, a2, a3, a4, a5⟩ := a n h
  obtain ⟨tk, hk⟩ := Option.isSome_iff_exists.1 a2
  have hw : tk.how = .given (decide (n = txt "grep")) := by
    rw [hk] at a3; dsimp only [Option.bind_some] at a3; unfold isGiven at a3; split at a3
    · rename_i b q; rw [q, Option.some.inj a3]
    · cases a3
  obtain ⟨t, fit, O⟩ : ∃ t fit, Given n t fit := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl
    · exact ⟨_, _, given_grep⟩
    · exact ⟨_, _, given_sed⟩
  exact given_tool hP short ⟨O.tool, hk, a1⟩ O hw (by simpa using a4) (fun q => a5 (by simpa using q))
end Call
