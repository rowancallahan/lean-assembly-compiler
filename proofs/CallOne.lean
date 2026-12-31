-- SPDX-License-Identifier: GPL-2.0-only
import CallTrial
/-! # nano/next/call.lean: the tools whose files are one input: expand nl od sort unexpand uniq -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the specification for them, `opts` its options, `names` its files; `c` its letter -/
def oneGave (n : Text) (t : Tool) (c : UInt64) (bad : UInt8) (fl : Text → Except Text Text) (opts names : List Text) (inp : Option Text) : Gave :=
  if 250 < opts.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if names = [] then (match inp with | some i => Operands.ofPair (t opts [] i) 0 | none => Operands.no "an input is wanted: a file, or |") else
  if (t opts [] []).1 ≠ 0 ∨ 900000 < (t opts [] []).2.length then Operands.ofPair (t opts [] []) 0 else
  if c = 111 ∧ 1 < names.length then Operands.no "only one file" else
  if c = 97 ∧ missingOf fl names ≠ [] then ⟨bad, [], (missingOf fl names).flatten, workOf fl 9 names⟩ else
  if 900000 < (coll c (thereOf fl names)).length then Operands.big n (workOf fl 9 names) else
  ⟨if missingOf fl names = [] then 0 else bad, if thereOf fl names = [] then [] else (t opts [] (coll c (thereOf fl names))).2, (missingOf fl names).flatten, workOf fl 9 names⟩
abbrev OneInput (c : UInt64) : Prop := c = 98 ∨ c = 108 ∨ c = 97 ∨ c = 111
theorem work_spec (fl : Text → Except Text Text) (names : List Text) : ((thereOf fl names).map fun (_, i) => Shell.reading i + i.length).sum + (missingOf fl names).length * Shell.look = workOf fl 9 names := by
  unfold workOf; congr 2; refine List.map_congr_left fun p _ => ?_; show Shell.look + 8 * _ + _ = _; omega
theorem one_eq {n : Text} {t : Tool} {k : Takes} {c : UInt64} (hc : UInt64.ofNat (letterOf k).toNat = c) (h : OneInput c) (ha : k.all = true → c = 97) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (inp : Option Text) :
    Operands.gave n t k fl args inp = oneGave n t c k.bad fl (if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) ops inp := by
  unfold Operands.gave oneGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at ha
  cases how with
  | behind =>
    cases hc; have : all = false := by cases all; rfl; exact absurd (ha rfl) (by show ¬ UInt64.ofNat 'b'.toNat = 97; decide)
    subst this; dsimp only [How.gets, letterOf]
    simp only [show (UInt64.ofNat 'b'.toNat = 111) = False from eq_false (by decide), show (UInt64.ofNat 'b'.toNat = 97) = False from eq_false (by decide), show (How.behind = How.one) = False from eq_false (by decide), false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
  | lines =>
    cases all <;> cases hc <;> dsimp only [How.gets, letterOf]
    · simp only [show (UInt64.ofNat 'l'.toNat = 111) = False from eq_false (by decide), show (UInt64.ofNat 'l'.toNat = 97) = False from eq_false (by decide), show (How.lines = How.one) = False from eq_false (by decide), false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
    · simp only [show (UInt64.ofNat 'a'.toNat = 111) = False from eq_false (by decide), show (UInt64.ofNat 'a'.toNat = 97) = True from eq_true (by decide), show (How.lines = How.one) = False from eq_false (by decide), false_and, if_false, true_and]; rfl
  | one =>
    cases hc; have : all = false := by cases all; rfl; exact absurd (ha rfl) (by show ¬ UInt64.ofNat 'o'.toNat = 97; decide)
    subst this; dsimp only [How.gets, letterOf]
    simp only [show (UInt64.ofNat 'o'.toNat = 111) = True from eq_true (by decide), show (UInt64.ofNat 'o'.toNat = 97) = False from eq_false (by decide), true_and, false_and, if_false, Bool.false_eq_true, decide_eq_true_eq]; rfl
  | each => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | titled => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | named _ b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | counted => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | given b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | two b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | patch => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | before => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
theorem collected_one {x : List UInt8} {e v c : UInt64} {g : Buf} {s : C} (hc : OneInput c) (kg : kIND g = c) : collected x e v g s =
    if s.mi ≠ 0 ∧ c = 97 then none' x e (if s.mi = 0 then 0 else bAD g) s else if 900000 < s.co then big x e s else if s.th = 0 then none' x e (if s.mi = 0 then 0 else bAD g) s else runs x e (pROG g) (fROM g) (oWN g) cOL s.co 34 0 { s with st := if s.mi = 0 then 0 else bAD g } := by
  unfold collected; dsimp only; rw [kg]
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [show ((98 : UInt64) == 103) = false from rfl, show ((98 : UInt64) == 104) = false from rfl, show ((98 : UInt64) == 118) = false from rfl, show ((98 : UInt64) == 117) = false from rfl, show ((98 : UInt64) == 112) = false from rfl, show ((98 : UInt64) == 102) = false from rfl, show ((98 : UInt64) == 97) = false from rfl, show ((98 : UInt64) == 99) = false from rfl,
    show ((108 : UInt64) == 103) = false from rfl, show ((108 : UInt64) == 104) = false from rfl, show ((108 : UInt64) == 118) = false from rfl, show ((108 : UInt64) == 117) = false from rfl, show ((108 : UInt64) == 112) = false from rfl, show ((108 : UInt64) == 102) = false from rfl, show ((108 : UInt64) == 97) = false from rfl, show ((108 : UInt64) == 99) = false from rfl,
    show ((97 : UInt64) == 103) = false from rfl, show ((97 : UInt64) == 104) = false from rfl, show ((97 : UInt64) == 118) = false from rfl, show ((97 : UInt64) == 117) = false from rfl, show ((97 : UInt64) == 112) = false from rfl, show ((97 : UInt64) == 102) = false from rfl, show ((97 : UInt64) == 97) = true from rfl, show ((97 : UInt64) == 99) = false from rfl,
    show ((111 : UInt64) == 103) = false from rfl, show ((111 : UInt64) == 104) = false from rfl, show ((111 : UInt64) == 118) = false from rfl, show ((111 : UInt64) == 117) = false from rfl, show ((111 : UInt64) == 112) = false from rfl, show ((111 : UInt64) == 102) = false from rfl, show ((111 : UInt64) == 97) = false from rfl, show ((111 : UInt64) == 99) = false from rfl,
    show ((98 : UInt64) = 97) = False from eq_false (by decide), show ((108 : UInt64) = 97) = False from eq_false (by decide), show ((111 : UInt64) = 97) = False from eq_false (by decide), Bool.or_false, Bool.false_or, Bool.or_true, Bool.and_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, if_false, and_false, and_true, UInt64.add_zero, bne_iff_ne, beq_iff_eq]
theorem finish_3 {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} : finish x e v 3 g s = collected x e v g s := by unfold finish; rw [if_pos (by decide)]
/-- **all files were asked for**: what the tool makes of them, or only messages -/
theorem fin_one {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {c : UInt64} (hl : letter J.n = c) (hc : OneInput c) (pl : placeOf J.n = 102) {l : List (UInt8 × Text)} {ops fr names bk : List Text} (S' : Set' J l ops fr names bk) {t : Tool} {lf0 : Nat} (fl : Text → Except Text Text) (nn : names ≠ []) (o250 : (optsOf J.n J.args ops).length ≤ 250)
    (gv : ∀ i : Text, i.length ≤ 900000 → Gives J.n t (front 0 (optsOf J.n J.args ops) 0 ++ i) (optsOf J.n J.args ops) [] i)
    (K : Ends D P R J (lim J.n (if c = 97 ∧ missingOf fl names ≠ [] then ⟨(kindOf J.n).2.1, [], (missingOf fl names).flatten, workOf fl 9 names⟩ else
      if 900000 < (coll c (thereOf fl names)).length then Operands.big J.n (workOf fl 9 names) else
      ⟨if missingOf fl names = [] then 0 else (kindOf J.n).2.1, if thereOf fl names = [] then [] else (t (optsOf J.n J.args ops) [] (coll c (thereOf fl names))).2, (missingOf fl names).flatten, workOf fl 9 names⟩)) (lf0 - workOf fl 9 names)) (l32 : lf0 < 2 ^ 32) (nl : names.length ≤ 60000) :
    ∀ x e M (s : C) j N, Seg x wORDS e J.T → Mid J fl 9 fr names lf0 M s j N → Lies (letter J.n) (thereOf fl names) s N → m x = finish x e s.ni 3 (about x (wORDS + s.a) e) s → Goes D P J.T R false x M := by
  intro x e M s j N hx md hI hm
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx md.same.at_
  rw [hl] at g1 hI
  obtain ⟨i1, i2, i3, i4⟩ := hI
  have ml := md.lf
  rw [finish_3, collected_one hc g1, g2, g4] at hm
  have lfe : lf0 - workOf fl 9 names = s.lf.toNat := by omega
  rw [lfe] at K
  have ca := count_all fl names
  have mi0 : s.mi = 0 ↔ missingOf fl names = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
  have th0 : s.th = 0 ↔ thereOf fl names = [] := by rw [← UInt64.toNat_inj, i1]; exact List.length_eq_zero_iff
  have w : (if s.mi = 0 then 0 else (kindOf J.n).2.1.toUInt64) = (if missingOf fl names = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64 := by
    by_cases q : s.mi = 0
    · rw [if_pos q, if_pos (mi0.1 q)]; rfl
    · rw [if_neg q, if_neg (fun z => q (mi0.2 z))]
  have pot : Pot (J.said ++ (missingOf fl names).flatten).length s.lf.toNat J.y := by
    have a := md.pot; have b := pos_le k (a := fr ++ names) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
    exact a.mono (by omega) (Nat.le_refl _) (by omega)
  have co : (900000 < s.co) ↔ 900000 < (coll c (thereOf fl names)).length := by rw [UInt64.lt_iff_toNat_lt, i2]; exact Iff.rfl
  simp only [w, co] at hm
  by_cases c1 : c = 97 ∧ missingOf fl names ≠ []
  · rw [if_pos ⟨fun q => c1.2 (mi0.1 q), c1.1⟩, if_neg c1.2] at hm
    rw [if_pos c1, lim_nil] at K
    exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot _ _)
  · rw [if_neg (fun q => c1 ⟨q.2, fun z => q.1 (mi0.2 z)⟩)] at hm
    rw [if_neg c1] at K
    by_cases c2 : 900000 < (coll c (thereOf fl names)).length
    · rw [if_pos c2] at hm K; rw [lim_big] at K
      exact K x e M _ j N hx hm rfl (ends_big md.same md.made md.few md.room md.said 900001 (by decide) (by decide) _)
    · rw [if_neg c2] at hm K
      by_cases c3 : thereOf fl names = []
      · rw [if_pos (th0.2 c3)] at hm; rw [if_pos c3, lim_nil] at K
        exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot _ _)
      · rw [if_neg (fun q => c3 (th0.1 q))] at hm; rw [if_neg c3] at K
        have bo : ∀ w ∈ optsOf J.n J.args ops, Big w := fun w hw => k.big w (by unfold optsOf at hw; split at hw; simp at hw; exact List.mem_of_mem_take hw)
        have so : Shell.size (optsOf J.n J.args ops) ≤ 60000 := by
          have := g9.fuel; have := g9.le; have a := size_args k md.same.fits.words; unfold optsOf; split
          · exact Nat.zero_le _
          · have : Shell.size J.args = Shell.size (J.args.take (J.args.length - ops.length)) + Shell.size (J.args.drop (J.args.length - ops.length)) := by rw [← size_app, List.take_append_drop]
            omega
        refine run_34 hP k (by rw [hl]; rcases hc with rfl | rfl | rfl | rfl <;> decide) (.inl pl) (by rw [pl]; decide) hx md.same md.made md.few md.room md.said pot g9 bo so (r := cOL) (by decide) i2 (by omega) (i4 (by omega)) (gv _ (by omega)) _ hm K
theorem opts_len {J : Job} (ops : List Text) : (optsOf J.n J.args ops).length ≤ J.args.length := by unfold optsOf; split; exact Nat.zero_le _; simp
theorem opts_big {J : Job} (k : J.Ok) (ops : List Text) : ∀ w ∈ optsOf J.n J.args ops, Big w := fun w hw => k.big w (by unfold optsOf at hw; split at hw; simp at hw; exact List.mem_of_mem_take hw)
theorem opts_size {J : Job} (k : J.Ok) (hT : J.T.length ≤ 60000) (ops : List Text) : Shell.size (optsOf J.n J.args ops) ≤ 60000 := by
  have a := size_args k hT; unfold optsOf; split
  · exact Nat.zero_le _
  · have : Shell.size J.args = Shell.size (J.args.take (J.args.length - ops.length)) + Shell.size (J.args.drop (J.args.length - ops.length)) := by rw [← size_app, List.take_append_drop]
    omega
theorem reads_plain {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : Plain (kIND g)) : reads x e v g s = if mANY g = 0 then input x e v g s else runs x e (pROG g) (fROM g) (oWN g) iNP 0 2 0 s := by
  have n := h.no; unfold reads; dsimp only; rw [if_neg (by simp [n]), if_neg (by simp [n]), if_neg (by simp [n])]; by_cases q : mANY g = 0
  · rw [if_pos q, if_pos (by rw [q]; rfl)]
  · rw [if_neg q, if_neg (by simpa using q), if_neg (by simp [n])]
theorem input_plain {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : Plain (kIND g)) : input x e v g s = if v = 0 then no x e 4 s else runs x e (pROG g) (fROM g) (oWN g) iNP (v - 1) (if kIND g = 115 then 14 else 4) 0 s := by
  have n := h.no; unfold input; dsimp only; rw [if_neg (by simp [n])]
  by_cases q : v = 0
  · rw [if_pos q, if_pos (by rw [q]; rfl)]
  · rw [if_neg q, if_neg (by simpa using q), if_neg (by simp [n]), if_neg (by simp [n])]; simp only [beq_iff_eq]
theorem plain_gets (k : Takes) (h : Plain (UInt64.ofNat (letterOf k).toNat)) : k.how.gets = false := by
  obtain ⟨a, b, how, c, d⟩ := k
  cases how with
  | given b => cases b <;> (simp [letterOf, Plain] at h)
  | patch => simp [letterOf, Plain] at h
  | before => simp [letterOf, Plain] at h
  | _ => rfl
/-- **such a tool does what the specification says** -/
theorem one_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} (F : Filed n t tk) (O : Only n t) (hc : OneInput (letter n)) (pl : placeOf n = 102) (al : tk.all = true → letter n = 97) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have pk : Plain (letter J.n) := by unfold Plain; rcases hc with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => pk.no.2.2.2.2.2.2.2.2.2.2.2 (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q)
  rw [if_neg nc] at t1
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => O.gives J.args [] h k.big (size_args k hT) (by decide) (fun _ => rfl)) (fun h => absurd h nc) (.inl pl) hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, one_eq t1.symm hc al _ ho, ← t2, ← t3, ← t4] at W
    change Wants D P R J (lim J.n (oneGave J.n t (letter J.n) (kindOf J.n).2.1 (Prompt.file D) (optsOf J.n J.args ops) ops J.inp)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [if_neg (fun q => q.elim pk.no.2.2.2.2.2.1 pk.no.2.2.2.2.2.2.1), if_neg pk.no.2.2.2.2.2.2.2.2.1]
    rw [nn] at S'
    have gets : tk.how.gets = false := plain_gets tk (by rw [← t1]; exact pk)
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx S.same.at_
    unfold oneGave at W
    have ol := opts_big k ops
    have os := opts_size k hT ops
    simp only [Bool.false_eq_true, if_false] at hm
    by_cases c1 : 250 < (optsOf J.n J.args ops).length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed ops
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    rw [reads_plain (by rw [g1]; exact pk), g7] at hm
    have nl : ops.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    have gv : ∀ i : Text, i.length ≤ 900000 → Gives J.n t (front 0 (optsOf J.n J.args ops) 0 ++ i) (optsOf J.n J.args ops) [] i := fun i li => by
      have := O.gives (optsOf J.n J.args ops) i (by omega) ol os li (fun q => absurd (pl.symm.trans q) (by decide)); rw [pl] at this; exact this
    by_cases c3 : ops = []
    · rw [if_pos c3] at W; rw [if_pos (by rw [c3]; rfl), input_plain (by rw [g1]; exact pk), g1, if_neg (show letter J.n ≠ 115 by rcases hc with h | h | h | h <;> rw [h] <;> decide), g4] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm
        have li := k.small i hi
        refine run_4 hP k ⟨pk.no.1, pk.no.2.1⟩ (.inl pl) hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g9 ol os (r := iNP) (by decide) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) (by omega) I.2 (w := 0) (gv i li) 0 hm (W.free (by rw [lim_work]; rfl))
    rw [if_neg c3] at W
    have m0 : UInt64.ofNat ops.length ≠ 0 := fun q => c3 (List.length_eq_zero_iff.1 (by have := congrArg UInt64.toNat q; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this))
    rw [if_neg m0] at hm
    have three : one (letter J.n) = 3 := by rcases hc with h | h | h | h <;> rw [h] <;> decide
    have jo : Joined (letter J.n) := by unfold Joined; rcases hc with h | h | h | h <;> simp [h]
    refine trial_ok hP k pk pl S' hx S nl (gv [] (by decide)) hm (fun q => ?_) (fun q q1 q2 => ?_) (fun q q2 => ?_)
    · rw [if_pos q] at W; exact W.free (by rw [lim_work]; rfl)
    · rw [if_neg q, if_pos ⟨q1, q2⟩, show Operands.no "only one file" = ⟨2, [], sayT 7, 0⟩ from no_is 7 _ (by decide +kernel)] at W; exact W.free (by rw [lim_work])
    · rw [if_neg q, if_neg q2] at W
      intro x e M s' hx S2 e1 _ _ _ _ _ hm
      rw [three] at hm
      obtain ⟨f1, f2, f3, f4, -⟩ := S2.fresh
      obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c3
      have ht : target 3 (letter J.n) s' = cOL := UInt64.toNat_inj.1 (by rw [show target 3 (letter J.n) s' = place (letter J.n) s'.co s'.th from rfl, place_joined jo, f3]; rfl)
      have l32 := S.same.fits.small.lf
      have wk : (lim J.n (if letter J.n = 97 ∧ missingOf (Prompt.file D) ops ≠ [] then ⟨(kindOf J.n).2.1, [], (missingOf (Prompt.file D) ops).flatten, workOf (Prompt.file D) 9 ops⟩ else
          if 900000 < (coll (letter J.n) (thereOf (Prompt.file D) ops)).length then Operands.big J.n (workOf (Prompt.file D) 9 ops) else
          ⟨if missingOf (Prompt.file D) ops = [] then 0 else (kindOf J.n).2.1, if thereOf (Prompt.file D) ops = [] then [] else (t (optsOf J.n J.args ops) [] (coll (letter J.n) (thereOf (Prompt.file D) ops))).2, (missingOf (Prompt.file D) ops).flatten, workOf (Prompt.file D) 9 ops⟩)).work = workOf (Prompt.file D) 9 ops := by
        rw [lim_work]; split; rfl; split <;> rfl
      unfold Wants at W; rw [wk] at W
      have md : Mid J (Prompt.file D) 9 fr [] s.lf.toNat M s' 0 M := by rw [← e1]; exact S2.mid k S'.args f1 _ 9
      refine loop_ok G short k S'.args (.inl rfl) (lies_keeps jo) (fun x e a hx ha => ?_) W.1 (came_joined k S'.args jo (fun x e a hx ha => (S'.know x e a hx ha).1) l32) (fun x e M s j N a1 a2 a3 a4 => ?_) rest [] nm hr hx md ⟨by rw [f2]; rfl, by rw [f3]; rfl, f4, fun _ => rfl⟩ ?_ (by rw [ht]; exact hm)
      · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c3).2.1⟩
      · exact fin_one hP k rfl hc pl S' _ c3 (by omega) gv (W.2 (by have := a2.lf; omega)) l32 nl x e M s j N a1 a2 a3 a4
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e s'.a hx S2.same.at_; rw [List.append_nil]; exact (a2 c3).1
def six : List Text := [txt "expand", txt "nl", txt "od", txt "sort", txt "unexpand", txt "uniq"]
theorem six_are : ∀ n ∈ six, n ∈ Prompt.toolNames [] ∧ (takes.lookup n).isSome ∧ (letter n = 98 ∨ letter n = 108 ∨ letter n = 97 ∨ letter n = 111) ∧ placeOf n = 102 ∧ (((takes.lookup n).map (·.all)).getD false = true → letter n = 97) := by decide +kernel
theorem six_only : ∀ n ∈ six, ∃ t, Only n t := by
  intro n h; simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, only_expand⟩
  · exact ⟨_, only_nl⟩
  · exact ⟨_, only_od⟩
  · exact ⟨_, only_sort⟩
  · exact ⟨_, only_unexpand⟩
  · exact ⟨_, only_uniq⟩
/-- **these six** -/
theorem one_tools {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ∀ n ∈ six, ToolOk D P n := by
  intro n h
  obtain ⟨t, O⟩ := six_only n h
  obtain ⟨a1, a2, a3, a4, a5⟩ := six_are n h
  obtain ⟨tk, hk⟩ := Option.isSome_iff_exists.1 a2
  exact one_tool hP short ⟨O.tool, hk, a1⟩ O a3 a4 (by rw [hk] at a5; exact a5)
end Call
