-- SPDX-License-Identifier: GPL-2.0-only
import CallBoth
/-! # nano/next/call.lean: `patch`: its words, the file with its length, and the patch, which is the input -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- one of the messages of `call`, with records that are there already -/
theorem ends_no {T n : Text} {e : UInt64} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) {M N : Mem} {j} (h : Made j M s N) (hj : j ≤ 6) (sb : s.b.length ≤ 0x40000) (hs : Said N s said) (k : Fin 11) (work : Nat) {x : List UInt8} (hx : x.length < 2 ^ 32) :
    ∃ s' N', no x e (UInt64.ofNat k.val) s = ready x e s' ∧ s'.lf = s.lf ∧ Exit T n a y said ⟨2, [], sayT k.val, work⟩ M s' (j + 1) N' := by
  have f := S.fits; have L := sayT_len k; have p1 := S.low.1; have p2 := S.low.2; have en := S.ends; have fw := f.words
  obtain ⟨l, o, b, e1, e2, e3, e4, e5⟩ := say_ok (x := x) (s := { s with ne := 0, st := 2 }) (said := said) (Seg.none hx (Nat.zero_le _)) (nm := []) (i := 0) k (h.same rfl rfl) (by show s.b.length + 0 + 70 ≤ _; omega) ⟨hs.ng, hs.at_⟩ (by show said.length + 0 + 70 ≤ _; omega)
  rw [List.nil_append] at e2 e3 e5
  refine ⟨{ s with ne := 0, ng := l, st := 2, o := o, b := b }, _, by unfold no; rw [e1], rfl, ⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), by show l.toNat < _; rw [e3]; omega, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, (show (2 : UInt64).toNat < 2 ^ 32 by decide)⟩, f.words, f.own⟩,
    e4, by omega, by show b.length ≤ _; rw [e2, show ({ s with ne := 0, st := 2 } : C).b = s.b from rfl]; omega, S.at_, S.ends, S.g0, S.low, .inl ⟨rfl, by show 0 ≤ _; omega, rfl, rfl, e5, ?_⟩⟩
  refine ⟨?_, by omega⟩
  show 65536 * (said ++ sayT k.val).length + _ ≤ _; rw [List.length_append]; show _ + 80 * s.lf.toNat ≤ _; omega
theorem options_patch (F W cs as) : More.patch.options F W cs as = options F W cs as := options_same F W _ (fun cs as => by rw [More.patch.options.eq_def]; rfl) cs as
theorem wrong_patch {args : List Text} (h : Fine args [] []) (ho : options [110, 115, 117] [111] [] args = none) : More.patch.m (block args [] []) = [2] ∧ More.patch.spec args [] [] = (2, []) := by
  have ho : More.patch.options [110, 115, 117] [111] [] args = none := (options_patch _ _ _ _).trans ho
  have h' : More.patch.Fine args [] [] := ⟨h.count, h.zero, h.size⟩
  have h1 := More.patch.opt_eq (f := 0x75736e) (w := 0x6f) (F := [110, 115, 117]) (W := [111]) h' (More.patch.packed _ _ (by decide)) (More.patch.packed _ _ (by decide)) 111
  refine ⟨?_, by rw [More.patch.spec, ho]; rfl⟩
  change More.patch.m (More.patch.block args [] []) = _
  generalize More.patch.block args [] [] = x at *
  simp only [show UInt8.toUInt64 111 = 111 from rfl] at h1
  rw [ho] at h1; have h1 : (More.patch.optOf x 0x75736e 0x6f 111).ops = 0 := h1
  rw [More.patch.m]; dsimp only; rw [if_pos (by simp [h1])]; rfl
/-- the tool, its program, and the specification -/
structure Alone (n : Text) (t : Tool) : Prop where
  tool : toolFor n = some t
  place : placeOf n = 108
  gives : ∀ (args : List Text) (f i : Text), args.length ≤ 250 → (∀ a ∈ args, Big a) → Shell.size args ≤ 60000 → f.length + i.length ≤ 900000 → prog (progOf n) (block args [f] i) ≠ [] ∧ decode (placeOf n) (prog (progOf n) (block args [f] i)) = t args [f] i
  wrong : ∀ args : List Text, args.length ≤ 250 → (∀ a ∈ args, Big a) → Shell.size args ≤ 60000 → options (flagsOf n) (valuesOf n) [] args = none → Gives n t (front (placeOf n).toUInt64 args 0 ++ []) args [] []
theorem alone_patch : Alone (txt "patch") More.patch.spec := by
  have s := spot 6 "patch" 108 46 6 rfl
  refine ⟨keys_are 6 _ s.2 rfl, s.1.1, fun args f i a b c d => ?_, fun args a b c ho => ?_⟩
  · have h : Fine args [f] i := fine_of (by omega) b (by have := framed_len [f]; unfold framed at this; rw [this]; simp; omega)
    rw [s.1.1, s.1.2]
    have e := More.patch.patch_correct args f i ⟨h.count, h.zero, h.size⟩
    have e : prog 46 (block args [f] i) = (More.patch.spec args [f] i).2 ++ [(More.patch.spec args [f] i).1] := e
    rw [e]; exact ⟨by simp, decode_end _ _⟩
  · have h := fine_of (args := args) (files := []) (inp := []) (by omega) b (by simp; omega)
    unfold Gives; rw [s.1.1, s.1.2, front_block (by decide) (by decide)]
    obtain ⟨p, q⟩ := wrong_patch h ((options_mem (fun c => by rw [show flagsOf (txt "patch") = [110, 115, 117] from rfl]) (fun _ => Iff.rfl) _ _).trans ho)
    have p : prog 46 (block args [] []) = [2] := p
    rw [p, q]; exact ⟨by simp, rfl⟩
def patchGave (n : Text) (t : Tool) (bad : UInt8) (fl : Text → Except Text Text) (args names : List Text) (inp : Option Text) : Gave :=
  if 250 < args.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if names.length ≠ 1 then Operands.no "one file is wanted, and the patch as the input" else
  if missingOf fl names ≠ [] then ⟨bad, [], (missingOf fl names).flatten, workOf fl 9 names⟩ else
  match inp with
  | none => { Operands.no "an input is wanted: a file, or |" with work := workOf fl 9 names }
  | some i => if 900000 < bytesOf (thereOf fl names) + i.length then Operands.big n (workOf fl 9 names) else Operands.ofPair (t args ((thereOf fl names).map (·.2)) i) (workOf fl 9 names)
theorem patch_eq {n : Text} {t : Tool} {k : Takes} (hk : k.how = .patch) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (inp : Option Text) :
    Operands.gave n t k fl args inp = patchGave n t k.bad fl args ops inp := by
  unfold Operands.gave patchGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at hk; subst hk; dsimp only [How.gets]; simp only [if_true]; rfl
theorem reads_patch {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 112) : reads x e v g s = if mANY g ≠ 1 then no x e 6 s else file x e (fST g) (place 112 0 0) 0 3 s := by
  unfold reads; dsimp only; rw [h]
  by_cases q : mANY g = 1
  · rw [if_neg (by simp), if_neg (by simp [q]), if_neg (by simp), if_neg (by simp [q]), if_pos (by simp), if_neg (not_not_intro q)]
  · rw [if_neg (by simp), if_pos (by simp [q]), if_pos q]
theorem collected_patch {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 112) : collected x e v g s = if s.mi ≠ 0 then none' x e (bAD g) s else if v = 0 then no x e 4 s else if 900000 < s.co + (v - 1) then big x e s else both x e (v - 1) g s := by
  unfold collected; dsimp only; rw [h, if_neg (by decide)]
  by_cases q : s.mi = 0
  · rw [if_neg (by simp [q]), if_neg (not_not_intro q)]
    by_cases r : v = 0
    · rw [if_pos (by simp [r]), if_pos r]
    · rw [if_neg (by simp [r]), if_neg r, if_pos (show ((112 : UInt64) == 112) = true from rfl)]; rfl
  · rw [if_pos (by simp [q]), if_pos q, if_neg (by simpa using q)]
theorem both_eq {x : List UInt8} {e n : UInt64} {g : Buf} {s : C} {ws : List Text} (hw : Seg x (fROM g) (tO g) (codeW ws)) (hb : ∀ w ∈ ws, Big w) : both x e n g s =
    (let hd := ws.length.toUInt8 :: _root_.words ws
     let l := len (s.b ++ hd) - len s.b
     out x e 2 (pROG g) (l + (s.co + 4) + n) { s with ph := 4, o := cp iNP (l + (s.co + 4)) n (cp cOL l (s.co + 4) (cp (bODY + len s.b) 0 l s.o)), b := s.b ++ hd }) := by
  unfold both; dsimp only; rw [words_eq hw hb, count_eq hw hb, put_eq, u8_nat, show s.b ++ [ws.length.toUInt8] ++ _root_.words ws = s.b ++ (ws.length.toUInt8 :: _root_.words ws) by simp]
/-- **the run of `patch`** -/
theorem both_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (hc : letter J.n = 112) {t : Tool} (O : Alone J.n t) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (hM : Made j M s N) (few : j ≤ 6) (room : s.b.length ≤ 0x40000) (sd : Said N s J.said)
    {g : Buf} (hw : Seg x (fROM g) (tO g) (codeW J.args)) (pg : pROG g = UInt64.ofNat (progOf J.n)) {f i : Text} (cv : (s.co + 4).toNat = (framed [f]).length) (i5 : slice N cOL.toNat (framed [f]).length = framed [f]) (ni : (s.ni - 1).toNat = i.length) (si : slice N iNP.toNat i.length = i) (c6 : f.length + i.length ≤ 900000 ∧ J.args.length ≤ 250) (work : Nat)
    (hm : m x = both x e (s.ni - 1) g s) (K : Ends D P R J (lim J.n (Operands.ofPair (t J.args [f] i) work)) s.lf.toNat) : Goes D P J.T R false x M := by
  have p3 : Place3 (placeOf J.n) := .inr (.inl O.place)
  have ln := c6.2
  have FL : (framed [f]).length = f.length + 4 := by rw [framed_len]; simp
  have sa := size_args k S.fits.words
  have hdl : (J.args.length.toUInt8 :: _root_.words J.args).length = 1 + Shell.size J.args := by rw [List.length_cons, words_len]; omega
  rw [both_eq hw k.big, pg] at hm; dsimp only at hm
  obtain ⟨p1, N1, p2, p4, p5⟩ := two_part hM (J.args.length.toUInt8 :: _root_.words J.args) room (by omega) (r := cOL) (n := s.co + 4) (by decide) (by omega) 4 s.e
  generalize hB : len (s.b ++ (J.args.length.toUInt8 :: _root_.words J.args)) - len s.b = B at *
  have bk4 : (B + (s.co + 4)).toNat = 1 + Shell.size J.args + (framed [f]).length := by rw [UInt64.toNat_add, p1, cv, hdl]; omega
  have G2 := p2.copy iNP (B + (s.co + 4)) (s.ni - 1) (s' := { s with ph := 4, o := cp iNP (B + (s.co + 4)) (s.ni - 1) (cp cOL B (s.co + 4) (cp (bODY + len s.b) 0 B s.o)), b := s.b ++ (J.args.length.toUInt8 :: _root_.words J.args) }) rfl rfl (by rw [ni]; show 0x300000 + _ ≤ _; omega) (.inr (by rw [bk4, ni]; show _ ≤ 0x300000; omega)) (.inl (by rw [bk4, ni]; omega))
  have r3 : iNP.toNat = 0x300000 := rfl
  have s1 : slice N1 iNP.toNat i.length = i := by rw [Base.slice_congr (a := iNP.toNat) (w := N) (w' := N1) (fun a a1 _ => p5 a (by omega))]; exact si
  rw [ni, s1, bk4] at G2
  have q0 : slice N1 0 (1 + Shell.size J.args + (framed [f]).length) = (J.args.length.toUInt8 :: _root_.words J.args) ++ framed [f] := by rw [← hdl, ← cv, p4, cv, i5]
  have Ln : (B + (s.co + 4) + (s.ni - 1)).toNat = 1 + Shell.size J.args + (framed [f]).length + i.length := by rw [UInt64.toNat_add, bk4, ni]; omega
  have Q : slice (write N1 (1 + Shell.size J.args + (framed [f]).length) i) 0 (1 + Shell.size J.args + (framed [f]).length + i.length) = block J.args [f] i := by
    rw [Base.slice_append, Nat.zero_add, Base.slice_other _ _ _ _ _ (.inl (by omega)), q0, Base.slice_write]; simp [block, framed]
  have S5 : Same J.T J.n J.pre.length J.y J.said { s with ph := 4, o := cp iNP (B + (s.co + 4)) (s.ni - 1) (cp cOL B (s.co + 4) (cp (bODY + len s.b) 0 B s.o)), b := s.b ++ (J.args.length.toUInt8 :: _root_.words J.args) } := S.other (ph := 4) (cu := s.cu) _ _ (by decide) S.fits.small.cu
  have sd5 : Said (write N1 (1 + Shell.size J.args + (framed [f]).length) i) { s with ph := 4, o := cp iNP (B + (s.co + 4)) (s.ni - 1) (cp cOL B (s.co + 4) (cp (bODY + len s.b) 0 B s.o)), b := s.b ++ (J.args.length.toUInt8 :: _root_.words J.args) } J.said :=
    said_low sd rfl fun a ha => by rw [Base.write_off _ _ _ _ (by omega), p5 a (by omega)]
  exact run_4q hP k (by rw [hc]; decide) p3 hx S5 G2 (by have := few; omega) sd5 rfl (by rw [Ln]; exact Q) (by rw [Ln]; omega) (O.gives J.args f i ln k.big sa (by omega)) _ hm K
/-- **`patch` does what the specification says** -/
theorem patch_tool' {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} (F : Filed n t tk) (O : Alone n t) (hw : tk.how = .patch) (hc : letter n = 112) : ToolOk D P n := by
  intro R J x e M s k q G hx S hm Kw Ke
  subst q
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have fk : Framed (letter J.n) := .inr (.inr (.inr (.inr hc)))
  have p3 : Place3 (placeOf J.n) := .inr (.inl O.place)
  obtain ⟨t1, t2, t3, t4, -⟩ := takes_are _ F.known tk F.takes
  have nc : J.n ≠ txt "cat" := fun q => by have := (((letter_vals _ F.known (by rw [F.takes]; rfl)).2.2.2.2.2.1).2 q); rw [hc] at this; exact absurd this (by decide)
  cases ho : options tk.flags tk.values [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun _ h => O.wrong J.args h k.big (size_args k hT) (by rw [t3, t4]; exact ho)) (fun h => absurd h nc) p3 hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, patch_eq hw _ ho, ← t2] at W
    change Wants D P R J (lim J.n (patchGave J.n t (kindOf J.n).2.1 (Prompt.file D) J.args ops J.inp)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [hc]; rfl
    rw [nn] at S'
    have gets : tk.how.gets = true := by rw [hw]; rfl
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -, gg⟩ := S'.know x e s.a hx S.same.at_
    unfold patchGave at W
    simp only [if_true] at hm
    by_cases c1 : 250 < J.args.length
    · rw [if_pos c1] at hm W
      exact no_ok hx S 2 hm (congrArg _ (no_is 2 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c1] at hm W
    by_cases c2 : Operands.dashed ops
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    have nl : ops.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    rw [reads_patch (by rw [g1]; exact hc), g7] at hm
    have m2 : UInt64.ofNat ops.length ≠ 1 ↔ ops.length ≠ 1 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
    by_cases c3 : ops.length ≠ 1
    · rw [if_pos (m2.2 c3)] at hm; rw [if_pos c3] at W
      exact no_ok hx S 6 hm (congrArg _ (no_is 6 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg (fun q => c3 (m2.1 q)), ← hc] at hm; rw [if_neg c3] at W
    have c4 : ops ≠ [] := fun q => c3 (by rw [q]; decide)
    obtain ⟨f1, f2, f3, f4, f5⟩ := S.fresh
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c4
    have ht : target 3 (letter J.n) s = place (letter J.n) 0 0 := by unfold target; rw [if_neg (by decide), f2, f3]
    have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
    generalize hg : (if missingOf (Prompt.file D) ops ≠ [] then _ else _ : Gave) = gg' at W
    have wk : gg'.work = workOf (Prompt.file D) 9 ops := by rw [← hg]; split; rfl; split; rfl; split <;> rfl
    unfold Wants at W; rw [lim_work, wk] at W
    have l0 : ∀ q, q + workOf (Prompt.file D) 9 ops = s.lf.toNat → s.lf.toNat - workOf (Prompt.file D) 9 ops = q := fun q h => by omega
    refine loop_ok G short k S'.args (.inl rfl) (frames_keeps fk) (fun x e a hx ha => ?_) W.1 (came_framed k S'.args fk (fun x e a hx ha => (S'.know x e a hx ha).1) lb) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx (S.mid k S'.args f1 _ 9) ⟨by rw [f2]; rfl, Nat.zero_le _, by rw [f3]; rfl, by rw [f4, if_neg (by rw [hc]; decide)], fun _ => rfl⟩ (by rw [List.append_nil]; exact (gg c4).1) (by rw [ht]; exact hm)
    · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c4).2.1⟩
    · obtain ⟨g1, g2, -, g4, -, -, -, g8, g9, -⟩ := S'.know x e s.a hx md.same.at_
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI
      have ml := md.lf
      rw [finish_3, collected_patch (by rw [g1]; exact hc), g2] at hm
      have K := W.2 (by omega); rw [l0 _ ml] at K
      have ca := count_all (Prompt.file D) ops
      have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
      have pot : Pot (J.said ++ (missingOf (Prompt.file D) ops).flatten).length s.lf.toNat J.y := by
        have a := md.pot; have b := pos_le k (a := fr ++ ops) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
        exact a.mono (by omega) (Nat.le_refl _) (by omega)
      rw [← hg] at K
      by_cases c5 : missingOf (Prompt.file D) ops = []
      · rw [if_neg (not_not_intro (mi0.2 c5))] at hm; rw [if_neg (not_not_intro c5)] at K
        have sd := md.said; rw [c5, List.flatten_nil, List.append_nil] at sd pot
        have I := md.inp; unfold Inp at I
        cases hi : J.inp with
        | none =>
          rw [hi] at I K; rw [if_pos I] at hm
          obtain ⟨s', N', e1, e2, e3⟩ := ends_no (x := x) (e := e) md.same md.made md.few md.room sd 4 (workOf (Prompt.file D) 9 ops) hx.1
          exact K x e M s' _ N' hx (hm.trans e1) (by rw [e2]) (by dsimp only; rw [show ({ Operands.no "an input is wanted: a file, or |" with work := workOf (Prompt.file D) 9 ops } : Gave) = ⟨2, [], sayT 4, workOf (Prompt.file D) 9 ops⟩ by rw [show Operands.no "an input is wanted: a file, or |" = ⟨2, [], sayT 4, 0⟩ from no_is 4 _ (by decide +kernel)], lim_nil]; exact e3)
        | some i =>
          rw [hi] at I K; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm; dsimp only at K
          have li := k.small i hi
          have ni : (s.ni - 1).toNat = i.length := by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl
          have bw := bytes_work (Prompt.file D) ops
          have bo : bytesOf (thereOf (Prompt.file D) ops) ≤ 20000000 := by unfold bytesOf; omega
          have co : (900000 < s.co + (s.ni - 1)) ↔ 900000 < bytesOf (thereOf (Prompt.file D) ops) + i.length := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, i3, ni, Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
          simp only [co] at hm
          by_cases c6 : 900000 < bytesOf (thereOf (Prompt.file D) ops) + i.length
          · rw [if_pos c6] at hm K; rw [lim_big] at K
            exact K x e M _ j N hx hm rfl (ends_big md.same md.made md.few md.room (ms := []) (by rw [List.append_nil]; exact sd) 900001 (by decide) (by decide) _)
          rw [if_neg c6] at hm K
          have one : (thereOf (Prompt.file D) ops).length = 1 := by rw [c5] at ca; simp at ca; omega
          have FL := frames_len (thereOf (Prompt.file D) ops)
          have i5 := i5 (by omega)
          obtain ⟨f, hfg⟩ : ∃ f, (thereOf (Prompt.file D) ops).map (·.2) = [f] := by
            match h : thereOf (Prompt.file D) ops, one with | [p], _ => exact ⟨p.2, rfl⟩
          have bf : bytesOf (thereOf (Prompt.file D) ops) = f.length := by
            have := framed_len ((thereOf (Prompt.file D) ops).map (·.2)); rw [FL, List.length_map] at this; have z : bytesOf (thereOf (Prompt.file D) ops) = _ := Nat.add_right_cancel this; rw [z, hfg]; simp
          rw [hfg] at K i5 FL
          have cv : (s.co + 4).toNat = (framed [f]).length := by rw [FL, UInt64.toNat_add, i3]; show (_ + 4) % _ = _; omega
          exact both_ok hP k hc O hx md.same md.made md.few md.room sd g8 g4 cv i5 ni I.2 (by omega) _ hm K
      · rw [if_pos (fun q => c5 (mi0.1 q))] at hm; rw [if_pos c5, lim_nil] at K
        exact K x e M _ j N hx hm rfl (ends_none md.same md.made md.few md.room md.said pot _ _)
theorem patch_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ToolOk D P (txt "patch") :=
  patch_tool' hP short (tk := { flags := txt "nsu", values := txt "o", how := .patch, bad := 2 }) ⟨alone_patch.tool, rfl, by decide +kernel⟩ alone_patch rfl (by decide +kernel)
end Call
