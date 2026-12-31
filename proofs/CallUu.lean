-- SPDX-License-Identifier: GPL-2.0-only
import CallPatch
/-! # nano/next/call.lean: `uuencode`: a file in front of the name -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
theorem file_small {D : Disk} {p f : Text} (h : Prompt.file D p = .ok f) : f.length ≤ 900000 := by
  unfold Prompt.file at h; split at h
  · cases h
  · split at h
    · rename_i q; cases h; exact q
    · cases h
def uuGave (t : Tool) (bad : UInt8) (fl : Text → Except Text Text) (args opts more names : List Text) (inp : Option Text) : Gave :=
  if 250 < args.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if 1 < names.length then Operands.no "only one file" else
  if names = [] then (match inp with | some i => Operands.ofPair (t args [] i) 0 | none => Operands.no "an input is wanted: a file, or |") else
  if missingOf fl names ≠ [] then ⟨bad, [], (missingOf fl names).flatten, workOf fl 9 names⟩ else Operands.ofPair (t (opts ++ more) [] ((thereOf fl names).flatMap (·.2))) (workOf fl 9 names)
theorem uu_eq {n : Text} {t : Tool} {k : Takes} (hk : k.how = .before) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (inp : Option Text) :
    Operands.gave n t k fl args inp = uuGave t k.bad fl args (if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) (ops.drop 1) (if ops.length < 2 then [] else ops.take (ops.length - 1)) inp := by
  unfold Operands.gave uuGave; rw [ho]; dsimp only
  rw [← work_spec, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at hk; subst hk; dsimp only [How.gets]; simp only [if_true, decide_eq_true_eq]; rfl
theorem reads_uu {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 102) : reads x e v g s = if 1 < mANY g then no x e 7 s else if mANY g = 0 then (if v = 0 then no x e 4 s else runs x e (pROG g) (fROM g) (tO g) iNP (v - 1) 4 0 s) else file x e (fST g) (place 102 0 0) 0 3 s := by
  unfold reads input; dsimp only; rw [h, if_neg (by simp), if_neg (by simp)]
  by_cases q : 1 < mANY g
  · rw [if_pos (by simp [q]), if_pos q]
  · rw [if_neg (by simp [q]), if_neg q]
    by_cases r : mANY g = 0
    · rw [if_pos (by simp [r]), if_pos r, if_neg (by decide)]
      by_cases z : v = 0
      · rw [if_pos (by simp [z]), if_pos z]
      · rw [if_neg (by simpa using z), if_neg z, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    · rw [if_neg (by simpa using r), if_neg r, if_pos (by decide)]
theorem collected_uu {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 102) : collected x e v g s = if s.mi ≠ 0 then none' x e (bAD g) s else if 900000 < s.co then big x e s else named x e g s := by
  unfold collected; dsimp only; rw [h, if_neg (by decide)]
  have z : (s.co + if ((102 : UInt64) == 112) = true then v - 1 else 0) = s.co := by rw [if_neg (by decide), UInt64.add_zero]
  by_cases q : s.mi = 0
  · rw [if_neg (by simp [q]), if_neg (by simp), z, if_neg (not_not_intro q)]
    by_cases r : 900000 < s.co
    · rw [if_pos r, if_pos r]
    · rw [if_neg r, if_neg r, if_neg (by decide), if_pos (by decide)]
  · rw [if_pos (by simp [q]), if_pos q, if_neg (by simpa using q)]
theorem named_eq {x : List UInt8} {e : UInt64} {g : Buf} {s : C} {a b : List Text} (ha : Seg x (fROM g) (oPS g) (codeW a)) (hb : Seg x (lST g) (tO g) (codeW b)) (h : ∀ w ∈ a ++ b, Big w) : named x e g s =
    (let hd := (a ++ b).length.toUInt8 :: _root_.words (a ++ b)
     let l := len (s.b ++ hd) - len s.b
     out x e 2 (pROG g) (l + s.co) { s with ph := 4, o := cp cOL l s.co (cp (bODY + len s.b) 0 l s.o), b := s.b ++ hd }) := by
  have h1 : ∀ w ∈ a, Big w := fun w q => h w (by simp [q])
  have h2 : ∀ w ∈ b, Big w := fun w q => h w (by simp [q])
  unfold named; dsimp only
  rw [words_eq ha h1, words_eq hb h2, count_eq ha h1, count_eq hb h2, put_eq, ← UInt64.ofNat_add, u8_nat, show s.b ++ [(a.length + b.length).toUInt8] ++ _root_.words a ++ _root_.words b = s.b ++ ((a ++ b).length.toUInt8 :: _root_.words (a ++ b)) by simp [_root_.words]]
/-- **the run of `uuencode`** -/
theorem named_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (hc : letter J.n = 102) (pl : placeOf J.n = 102) {t : Tool} (O : Only J.n t) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (hM : Made j M s N) (few : j ≤ 6) (room : s.b.length ≤ 0x40000) (sd : Said N s J.said)
    {g : Buf} {a b : List Text} (ha : Seg x (fROM g) (oPS g) (codeW a)) (hb : Seg x (lST g) (tO g) (codeW b)) (pg : pROG g = UInt64.ofNat (progOf J.n)) (bz : ∀ w ∈ a ++ b, Big w) (lz : (a ++ b).length ≤ 250) (sz : Shell.size (a ++ b) ≤ 60000) {f : Text} (cv : s.co.toNat = f.length) (i4 : slice N cOL.toNat f.length = f) (lf : f.length ≤ 900000) (work : Nat)
    (hm : m x = named x e g s) (K : Ends D P R J (lim J.n (Operands.ofPair (t (a ++ b) [] f) work)) s.lf.toNat) : Goes D P J.T R false x M := by
  have hdl : ((a ++ b).length.toUInt8 :: _root_.words (a ++ b)).length = 1 + Shell.size (a ++ b) := by rw [List.length_cons, words_len]; omega
  rw [named_eq ha hb bz, pg] at hm; dsimp only at hm
  obtain ⟨p1, N1, p2, p4, p5⟩ := two_part hM ((a ++ b).length.toUInt8 :: _root_.words (a ++ b)) room (by omega) (r := cOL) (n := s.co) (by decide) (by omega) 4 s.e
  generalize hB : len (s.b ++ ((a ++ b).length.toUInt8 :: _root_.words (a ++ b))) - len s.b = B at *
  have bk4 : (B + s.co).toNat = ((a ++ b).length.toUInt8 :: _root_.words (a ++ b)).length + s.co.toNat := by rw [UInt64.toNat_add, p1, cv, hdl]; omega
  have G := O.gives (a ++ b) f lz bz sz lf (fun q => absurd (pl.symm.trans q) (by decide))
  rw [pl, show front (102 : UInt8).toUInt64 (a ++ b) 0 = (a ++ b).length.toUInt8 :: _root_.words (a ++ b) by unfold front; rw [if_neg (by decide), if_neg (by decide)]; simp] at G
  exact run_4q hP k (by rw [hc]; decide) (.inl pl) hx (S.other (ph := 4) (cu := s.cu) _ _ (by decide) S.fits.small.cu) p2 (by omega) (said_low sd rfl fun a ha => p5 a (by omega)) rfl (by rw [bk4, p4, cv, i4]) (by rw [bk4, hdl, cv]; omega) G _ hm K
/-- **`uuencode` does what the specification says** -/
theorem uu_tool' {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} (F : Filed n t tk) (O : Only n t) (pl : placeOf n = 102) (hw : tk.how = .before) (hc : letter n = 102) (hf' : ¬ (flagsOf n = [] ∧ valuesOf n = [])) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have fk : Joined (letter J.n) := .inr (.inr (.inr (.inr (.inr hc))))
  have p3 : Place3 (placeOf J.n) := .inl pl
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => by have := (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q); rw [hc] at this; exact absurd this (by decide)
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => O.gives J.args [] h k.big (size_args k hT) (by decide) (fun _ => rfl)) (fun h => absurd h nc) p3 hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, uu_eq hw _ ho, ← t2, ← t3, ← t4] at W
    change Wants D P R J (lim J.n (uuGave t (kindOf J.n).2.1 (Prompt.file D) J.args (optsOf J.n J.args ops) (ops.drop 1) (if ops.length < 2 then [] else ops.take (ops.length - 1)) J.inp)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : (if ops.length < 2 then [] else ops.take (ops.length - 1)) = namesOf (letter J.n) l ops := by
      rw [show namesOf (letter J.n) l ops = ops.take (ops.length - 1) by unfold namesOf; rw [hc, if_neg (by decide), if_pos rfl]]; split
      · rw [show ops.length - 1 = 0 by omega]; rfl
      · rfl
    rw [nn] at W
    have ho2 := S'.back
    generalize hnames : namesOf (letter J.n) l ops = names at *
    have gets : tk.how.gets = true := by rw [hw]; rfl
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -, gg⟩ := S'.know x e s.a hx S.same.at_
    unfold uuGave at W
    simp only [if_true] at hm
    by_cases c1 : 250 < J.args.length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed names
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    have nl : names.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    rw [reads_uu (by rw [g1]; exact hc), g7] at hm
    have m1 : 1 < UInt64.ofNat names.length ↔ 1 < names.length := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
    by_cases c3 : 1 < names.length
    · rw [if_pos (m1.2 c3)] at hm; rw [if_pos c3] at W
      exact no_ok hx S 7 hm (congrArg _ (no_is 7 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg (fun q => c3 (m1.1 q))] at hm; rw [if_neg c3] at W
    by_cases c4 : names = []
    · rw [if_pos c4] at W; rw [if_pos (by rw [c4]; rfl)] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp)), g4] at hm
        have li := k.small i hi
        have gi := O.gives J.args i (by omega) k.big (size_args k hT) li (fun q => absurd (pl.symm.trans q) (by decide))
        rw [pl] at gi
        exact run_4 hP k (by rw [hc]; decide) (.inl pl) hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g8 k.big (size_args k hT) (r := iNP) (by decide) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) (by omega) I.2 (w := 0) gi 0 hm (W.free (by rw [lim_work]; rfl))
    have m0 : UInt64.ofNat names.length ≠ 0 := fun q => c4 (List.length_eq_zero_iff.1 (by have := congrArg UInt64.toNat q; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this))
    rw [if_neg m0, ← hc] at hm; rw [if_neg c4] at W
    obtain ⟨f1, f2, f3, f4, f5⟩ := S.fresh
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c4
    have ht : target 3 (letter J.n) s = place (letter J.n) 0 0 := by unfold target; rw [if_neg (by decide), f2, f3]
    have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
    generalize hg : (if missingOf (Prompt.file D) names ≠ [] then _ else _ : Gave) = gg' at W
    have wk : gg'.work = workOf (Prompt.file D) 9 names := by rw [← hg]; split <;> rfl
    unfold Wants at W; rw [lim_work, wk] at W
    have l0 : ∀ q, q + workOf (Prompt.file D) 9 names = s.lf.toNat → s.lf.toNat - workOf (Prompt.file D) 9 names = q := fun q h => by omega
    refine loop_ok G short k S'.args (.inl rfl) (lies_keeps fk) (fun x e a hx ha => ?_) W.1 (came_joined k S'.args fk (fun x e a hx ha => (S'.know x e a hx ha).1) S.same.fits.small.lf) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx (S.mid k S'.args f1 _ 9) ⟨by rw [f2]; rfl, by rw [f3]; rfl, f4, fun _ => rfl⟩ (by rw [List.append_nil]; exact (gg c4).1) (by rw [ht]; exact hm)
    · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c4).2.1⟩
    · obtain ⟨g1, g2, -, g4, -, -, -, g8, g9, g10, -, g12⟩ := S'.know x e s.a hx md.same.at_
      obtain ⟨i1, i2, i3, i4⟩ := hI
      have ml := md.lf
      rw [finish_3, collected_uu (by rw [g1]; exact hc), g2] at hm
      have K := W.2 (by omega); rw [l0 _ ml] at K
      have ca := count_all (Prompt.file D) names
      have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) names = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
      have pot : Pot (J.said ++ (missingOf (Prompt.file D) names).flatten).length s.lf.toNat J.y := by
        have a := md.pot; have b := pos_le k (a := fr ++ names) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
        exact a.mono (by omega) (Nat.le_refl _) (by omega)
      rw [← hg] at K
      by_cases c5 : missingOf (Prompt.file D) names = []
      · rw [if_neg (not_not_intro (mi0.2 c5))] at hm; rw [if_neg (not_not_intro c5)] at K
        have sd := md.said; rw [c5, List.flatten_nil, List.append_nil] at sd pot
        obtain ⟨p, hp⟩ : ∃ p, names = [p] := by
          match names, c4, c3 with | [p], _, _ => exact ⟨p, rfl⟩ | [], a, _ => exact absurd rfl a | a :: b :: l, _, c => exact absurd (by simp) c
        obtain ⟨f, hf⟩ : ∃ f, Prompt.file D p = .ok f := by
          cases hq : Prompt.file D p with
          | ok f => exact ⟨f, rfl⟩
          | error w => rw [hp] at c5; simp [missingOf, hq] at c5
        have lf := file_small hf
        have th : thereOf (Prompt.file D) names = [(p, f)] := by rw [hp]; simp [thereOf, hf]
        have cl : coll (letter J.n) [(p, f)] = f := by rw [hc]; simp [coll, adding]
        rw [th, cl] at i2 i4; rw [th] at K
        rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, i2]; show ¬ 900000 < _; omega)] at hm
        obtain ⟨n1, n2, n3, n4⟩ := g12 c4
        have ob : bk = ops.drop 1 := by
          have a := ho2 c4; rw [if_pos hc] at a; rw [a]
          have : ops.length = 2 := by
            have b := nn; rw [hp] at b
            split at b
            · cases b
            · have := congrArg List.length b; simp at this; omega
          rw [this]
        have od : ops = names ++ bk := by
          have a := ho2 c4; rw [if_pos hc] at a
          rw [a, ← hnames, show namesOf (letter J.n) l ops = ops.take (ops.length - 1) by unfold namesOf; rw [hc, if_neg (by decide), if_pos rfl], List.take_append_drop]
        have oo : optsOf J.n J.args ops = fr := by
          unfold optsOf; rw [if_neg hf', S'.args, ← od]; simp
        have a0 : oPS (about x (wORDS + s.a) e) = fST (about x (wORDS + s.a) e) := by
          have a := g10.le.1; have b := n4.le.1; rw [codeW_len] at a b; rw [od, size_app] at a; rw [pos_app] at n2
          exact UInt64.toNat_inj.1 (by omega)
        rw [oo, ← ob, show [(p, f)].flatMap (·.2) = f by simp] at K
        have sz : Shell.size (fr ++ bk) ≤ 60000 := by have a := size_args k hT; rw [S'.args, size_app, size_app] at a; rw [size_app]; omega
        have lz : (fr ++ bk).length ≤ 250 := by have a := congrArg List.length S'.args; simp only [List.length_append] at a ⊢; omega
        have bz : ∀ w ∈ fr ++ bk, Big w := fun w hw => k.big w (by rw [S'.args]; rcases List.mem_append.1 hw with h | h <;> simp [h])
        exact named_ok hP k hc pl O hx md.same md.made md.few md.room sd (by rw [a0]; exact n3) n4 g4 bz lz sz i2 (i4 (by omega)) lf _ hm K
      · rw [if_pos (fun q => c5 (mi0.1 q))] at hm; rw [if_pos c5, lim_nil] at K
        exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot _ _)
theorem uu_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ToolOk D P (txt "uuencode") :=
  uu_tool' hP short (tk := { flags := txt "m", how := .before }) ⟨only_uuencode.tool, rfl, by decide +kernel⟩ only_uuencode (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
end Call
