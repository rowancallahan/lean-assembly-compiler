-- SPDX-License-Identifier: GPL-2.0-only
import CallEach
/-! # nano/next/call.lean: the theorem for the tools that run once for each file, but for `wc` -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
theorem each_eq {n : Text} {t : Tool} {k : Takes} {c : UInt64} (hc : UInt64.ofNat (letterOf k).toNat = c) (h : Each c) (ha : k.all = false) (fl : Text → Except Text Text) {args : List Text} {l : List (UInt8 × Text)} {ops : List Text} (ho : options k.flags k.values [] args = some (l, ops)) (gap : ∀ g b, k.how = .named g b → g = gapOf c) (inp : Option Text) :
    Operands.gave n t k fl args inp = eachGave t c k.bad fl (if k.flags = [] ∧ k.values = [] then [] else args.take (args.length - ops.length)) ops inp := by
  unfold Operands.gave eachGave; rw [ho]; dsimp only
  rw [← work_spec, show (900000 : Nat) = Operands.limit from rfl, show (250 : Nat) = Operands.mostWords from rfl]
  obtain ⟨fs, vs, how, bad, all⟩ := k
  dsimp only at ha; subst ha
  cases how with
  | each =>
    cases hc; dsimp only [How.gets, letterOf]
    simp only [show (UInt64.ofNat 'e'.toNat = 115) = False from eq_false (by decide), show (How.each = How.one) = False from eq_false (by decide), show pieces (UInt64.ofNat 'e'.toNat) = pieces 101 from rfl, pieces_e, false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
  | titled =>
    cases hc; dsimp only [How.gets, letterOf]
    simp only [show (UInt64.ofNat 't'.toNat = 115) = False from eq_false (by decide), show (How.titled = How.one) = False from eq_false (by decide), show pieces (UInt64.ofNat 't'.toNat) = pieces 116 from rfl, pieces_t, false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
  | named g b =>
    have gg := gap g b rfl; subst gg
    cases b
    · have c' : c = 110 := hc.symm; subst c'; dsimp only [How.gets, letterOf]
      simp only [show ((110 : UInt64) = 115) = False from eq_false (by decide), pieces_n (.inl rfl), show ∀ g b, (How.named g b = How.one) = False from fun _ _ => eq_false (by simp), false_and, if_false, Bool.false_eq_true, Bool.false_and]; rfl
    · have c' : c = 115 := hc.symm; subst c'; dsimp only [How.gets, letterOf]
      simp only [show ((115 : UInt64) = 115) = True from eq_true (by decide), pieces_n (.inr rfl), show ∀ g b, (How.named g b = How.one) = False from fun _ _ => eq_false (by simp), false_and, true_and, if_false, Bool.false_eq_true, Bool.true_and, decide_eq_true_eq]
      have e : ∀ r : UInt8 × Text, (if r.1 = 0 then (⟨r.1, r.2.dropLast ++ txt "  -\n", [], 0⟩ : Gave) else Operands.ofPair r 0) = if r.1 = 0 then ⟨0, r.2.dropLast ++ txt "  -\n", [], 0⟩ else Operands.ofPair r 0 := fun r => by by_cases q : r.1 = 0 <;> simp [q]
      simp only [e]; rfl
  | lines => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | behind => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | one => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | counted => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | given b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | two b => cases b <;> cases hc <;> (dsimp only [letterOf] at h; exact absurd h (by decide))
  | patch => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
  | before => cases hc; (dsimp only [letterOf] at h; exact absurd h (by decide))
/-! ## `sha256sum` on an input: the name is `-` -/
theorem event_14 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 14) : event x e 1 n l 14 g s = gives x e 14 n l (e + l4 x 60) g s ∧ event x e 0 n l 14 g s = big x e s := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((14 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((14 : UInt64) == 0) = false from rfl, show ((14 : UInt64) == 1) = false from rfl, show ((14 : UInt64) == 7) = false from rfl, show ((14 : UInt64) == 3) = false from rfl, show ((14 : UInt64) == 5) = false from rfl, show ((14 : UInt64) == 8) = false from rfl, show ((14 : UInt64) == 6) = false from rfl,
    show ((1 : UInt64) != 1) = false from rfl, show ((0 : UInt64) != 1) = true from rfl, show ((14 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, if_true, Bool.false_and])
theorem gives_14 {x : List UInt8} {e n l q : UInt64} {g : Buf} {s : C} (kg : kIND g ≠ 76 ∧ kIND g ≠ 70) (pg : pLACE g = 102) : gives x e 14 n l q g s =
    if rd x q = 0 then ready x e { s with ne := n - 1 + 3, st := 0, o := cp (bODY + len s.b) (rES + (n - 1 - 1)) 4 (cp (rAW + 1) rES (n - 1 - 1) s.o), b := puts s.b "  -\n" } else ready x e { s with ne := n - 1, st := rd x q, o := cp (rAW + 1) rES (n - 1) s.o } := by
  unfold gives; dsimp only; rw [if_neg (show ¬ (kIND g == 76 || kIND g == 70) = true by simp [kg.1, kg.2]), pg]
  simp only [show ((102 : UInt64) == 102) = true from rfl, show ((102 : UInt64) == 110) = false from rfl, show ((14 : UInt64) == 14) = true from rfl, show ((14 : UInt64) == 34) = false from rfl, show ((14 : UInt64) == 24) = false from rfl, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true, beq_iff_eq]
/-- **its only run is on the input**: `  -` comes behind the number; else it is as with `run_4` -/
theorem run_14 {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (kg : letter J.n ≠ 76 ∧ letter J.n ≠ 70) (pl : placeOf J.n = 102) {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s)
    {i i' r v : UInt64} {ws : List Text} {f : Text} (hw : Seg x i i' (codeW ws)) (bw : ∀ w ∈ ws, Big w) (sw : Shell.size ws ≤ 60000) (hr : 0x300000 ≤ r.toNat ∧ r.toNat ≤ 0x800000) (hv : v.toNat = f.length) (lf : f.length ≤ 900000) (hf : slice M r.toNat f.length = f)
    {t : Tool} (G : Gives J.n t (front 0 ws 0 ++ f) ws [] f) (ne : (t ws [] f).2 ≠ [])
    (hm : m x = runs x e (UInt64.ofNat (progOf J.n)) i i' r v 14 0 s) (K : Ends D P R J (lim J.n (if (t ws [] f).1 = 0 then ⟨0, (t ws [] f).2.dropLast ++ txt "  -\n", [], 0⟩ else Operands.ofPair (t ws [] f) 0)) s.lf.toNat) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  have S4 := S.same.other (ph := 14) (cu := s.cu) [] [] (by decide) S.same.fits.small.cu
  have sl : J.said.length ≤ 900000 := by have := S.same.low; unfold Pot at this; omega
  have hd : prog (progOf J.n) (front 0 ws 0 ++ f) = (t ws [] f).1 :: (t ws [] f).2 := by
    obtain ⟨a, b⟩ := G; rw [pl] at b
    cases h : prog (progOf J.n) (front 0 ws 0 ++ f) with
    | nil => exact absurd h a
    | cons st o => rw [h] at b; rw [← b]; rfl
  generalize t ws [] f = q at *
  obtain ⟨st, o⟩ := q; dsimp only at *
  have Q : front 0 ws v.toNat ++ slice M r.toNat v.toNat = front 0 ws 0 ++ f := by rw [hv, hf]; rfl
  have o1 := List.length_pos_iff.2 ne
  refine runs_ok hx S.same.fits (Made.none M s S.o S.b) (by decide) hP hw bw sw hr (by omega) (by rw [S.b]; decide) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inr (.inr (.inl rfl)))) hm ?_ ?_
  · rw [Q, pg, hd]; intro x' e' M' h1 h2 h3 h4 h5 h6
    simp only [List.length_cons] at h1
    have A' := k.knows h2 S.same.at_
    have hs' := S.said.kept (s' := { s with ph := 14, o := [], b := [] }) h4 sl (.inr (by decide)) rfl
    have n0 : (UInt64.ofNat (st :: o).length).toNat = o.length + 1 := by rw [UInt64.toNat_ofNat', List.length_cons]; omega
    have n1 : (UInt64.ofNat (st :: o).length - 1).toNat = o.length := by rw [sub_nat (by rw [n0]; show 1 ≤ _; omega), n0]; rfl
    have n2 : (UInt64.ofNat (st :: o).length - 1 - 1).toNat = o.length - 1 := by rw [sub_nat (by rw [n1]; exact o1), n1]; rfl
    have so : slice M' 0x200001 o.length = o := by
      have := h5; rw [show rAW.toNat = 0x200000 from rfl, show (st :: o).length = 1 + o.length by simp; omega, Base.slice_append] at this
      exact (List.cons.inj (this : [M' 0x200000] ++ _ = st :: o)).2
    have rd1 : rd x' (e' + l4 x' 60) = st.toUInt64 := seen_head (by simp) h3
    rw [(event_14 rfl).1, gives_14 (by rw [A'.kind]; exact kg) (by rw [A'.place, pl]; rfl), rd1] at h6
    by_cases c : st = 0
    · rw [if_pos (by rw [c]; rfl)] at h6; rw [if_pos c] at K
      have d1 : o.dropLast.length = o.length - 1 := List.length_dropLast
      have sd : slice M' (rAW + 1).toNat (o.length - 1) = o.dropLast := by
        have := so; rw [show o.length = (o.length - 1) + 1 by omega, Base.slice_append] at this
        have k := congrArg (List.take (o.length - 1)) this
        rw [List.take_left' (Base.slice_len _ _ _)] at k
        rw [show (rAW + 1).toNat = 0x200001 from rfl, k, ← List.dropLast_eq_take]
      have r6 : rES.toNat = 0x600000 := rfl
      have at_ : (rES + (UInt64.ofNat (st :: o).length - 1 - 1)).toNat = 0x600000 + (o.length - 1) := by rw [UInt64.toNat_add, n2, r6]; omega
      have m1 := (Made.none M' { s with ph := 14, o := [], b := [] } rfl rfl).copy (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) (s' := { s with ph := 14, b := [], o := cp (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) [] }) rfl rfl (by rw [n2]; show 0x200001 + _ ≤ _; omega) (.inl (by rw [n2]; show 0x200001 + _ ≤ 0x600000; omega)) (.inr (.inl (by rw [n2, r6]; omega)))
      rw [n2, sd] at m1
      have L4 : (txt "  -\n").length = 4 := by decide
      have m2 := m1.put (rES + (UInt64.ofNat (st :: o).length - 1 - 1)) 4 (txt "  -\n") (s' := { s with ph := 14, ne := UInt64.ofNat (st :: o).length - 1 + 3, st := 0, b := txt "  -\n", o := cp (bODY + len ([] : Text)) (rES + (UInt64.ofNat (st :: o).length - 1 - 1)) 4 (cp (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) []) }) (show (4 : Nat) ≤ 0x100000 by decide) (by decide) rfl rfl
        (.inr (.inl (by rw [at_]; show _ ∧ _ + 4 ≤ _; omega)))
      rw [at_, show (txt "  -\n").take (4 : UInt64).toNat = txt "  -\n" from rfl] at m2
      have ne3 : (UInt64.ofNat (st :: o).length - 1 + 3).toNat = (o.dropLast ++ txt "  -\n").length := by rw [UInt64.toNat_add, n1, List.length_append, d1, L4]; show (_ + 3) % _ = _; omega
      have ac : Acc { s with ph := 14, ne := UInt64.ofNat (st :: o).length - 1 + 3, st := 0, b := txt "  -\n", o := cp (bODY + len ([] : Text)) (rES + (UInt64.ofNat (st :: o).length - 1 - 1)) 4 (cp (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) []) } (write (write M' rES.toNat o.dropLast) (0x600000 + (o.length - 1)) (txt "  -\n")) (o.dropLast ++ txt "  -\n") := by
        by_cases z : (o.dropLast ++ txt "  -\n").length ≤ 900000
        · refine .inl ⟨z, ne3, ?_⟩
          rw [List.length_append, r6, Base.slice_append, Base.slice_other _ _ _ _ _ (.inl (by omega)), Base.slice_write, d1, Base.slice_write]
        · exact .inr ⟨by omega, by dsimp only; omega⟩
      have fs := S.same.fits
      have S5 : Same J.T J.n J.pre.length J.y J.said { s with ph := 14, ne := UInt64.ofNat (st :: o).length - 1 + 3, st := 0, b := txt "  -\n", o := cp (bODY + len ([] : Text)) (rES + (UInt64.ofNat (st :: o).length - 1 - 1)) 4 (cp (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) []) } :=
        ⟨⟨⟨(show (14 : UInt64).toNat < 2 ^ 32 by decide), fs.small.lf, fs.small.a, fs.small.ni, by dsimp only; rw [ne3, List.length_append, d1, L4]; omega, fs.small.ng, fs.small.g0, fs.small.cu, fs.small.mi, fs.small.th, fs.small.co, (show (0 : UInt64).toNat < 2 ^ 32 by decide)⟩, fs.words, fs.own⟩, S.same.at_, S.same.ends, S.same.g0, S.same.low⟩
      have sd2 : Said (write (write M' rES.toNat o.dropLast) (0x600000 + (o.length - 1)) (txt "  -\n")) { s with ph := 14, ne := UInt64.ofNat (st :: o).length - 1 + 3, st := 0, b := txt "  -\n", o := cp (bODY + len ([] : Text)) (rES + (UInt64.ofNat (st :: o).length - 1 - 1)) 4 (cp (rAW + 1) rES (UInt64.ofNat (st :: o).length - 1 - 1) []) } J.said :=
        said_low hs' rfl fun i hi => by rw [Base.write_off _ _ _ _ (by rw [L4]; omega), Base.write_off _ _ _ _ (by rw [r6, d1]; omega)]
      have E := exit_acc S5 m2 (by decide) (by show (4 : Nat) ≤ _; decide) (ms := []) (by rw [List.append_nil]; exact sd2) (by rw [List.append_nil]; exact pot_of S5) (st := 0) rfl ac 0
      exact K x' e' M' _ _ _ h2 h6 rfl E
    · rw [if_neg (fun q => c (UInt8.toNat_inj.1 (by have := congrArg UInt64.toNat q; simpa using this)))] at h6; rw [if_neg c] at K
      have E := ends_copy S4 (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (ms := []) (by rw [List.append_nil]; exact hs') (by rw [List.append_nil]; exact pot_of S4) (rAW + 1) (UInt64.ofNat (st :: o).length - 1) st (out := o) 0 (by decide) n1 (by omega) so
      exact K x' e' M' _ _ _ h2 h6 rfl E
  · rw [Q, pg, hd]; intro x' e' M' k' l h1 h2 h3 h4
    simp only [List.length_cons] at h1
    have hs' := S.said.kept (s' := { s with ph := 14, o := [], b := [] }) h3 sl (.inr (by decide)) rfl
    have E := ends_big S4 (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (ms := []) (by rw [List.append_nil]; exact hs') 900001 (by decide) (by decide) 0
    refine K x' e' M' _ 0 M' h2 (h4.trans ((event_14 rfl).2.trans rfl)) rfl ?_
    have : lim J.n (if st = 0 then ⟨0, o.dropLast ++ txt "  -\n", [], 0⟩ else Operands.ofPair (st, o) 0) = Operands.big J.n 0 := by
      unfold lim; rw [if_neg]; split <;> rfl
      split
      · show ¬ (o.dropLast ++ txt "  -\n").length ≤ 900000; rw [List.length_append, List.length_dropLast]; have : (txt "  -\n").length = 4 := by decide
        omega
      · show ¬ o.length ≤ 900000; omega
    rw [this]; exact E
theorem Same.status {T n : Text} {a y : Nat} {said : Text} {s : C} (S : Same T n a y said s) (st : UInt8) : Same T n a y said { s with st := st.toUInt64 } :=
  ⟨⟨⟨S.fits.small.ph, S.fits.small.lf, S.fits.small.a, S.fits.small.ni, S.fits.small.ne, S.fits.small.ng, S.fits.small.g0, S.fits.small.cu, S.fits.small.mi, S.fits.small.th, S.fits.small.co, by show st.toUInt64.toNat < _; rw [UInt8.toNat_toUInt64]; exact Nat.lt_trans st.toNat_lt (by decide)⟩, S.fits.words, S.fits.own⟩, S.at_, S.ends, S.g0, S.low⟩
theorem finish_5 {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g ≠ 119) : finish x e v 5 g s = ready x e { s with st := if s.mi = 0 then 0 else bAD g } := by
  unfold finish; rw [if_neg (by decide), if_neg (by simpa using h)]; simp only [beq_iff_eq]
/-- **such a tool does what the specification says** -/
theorem each_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) {n : Text} {t : Tool} {tk : Takes} (F : Filed n t tk) (O : Only n t) (hc : Each (letter n)) (pl : placeOf n = 102) (al : tk.all = false) (gap : ∀ g b, tk.how = .named g b → g = gapOf (letter n))
    (ne : letter n = 110 ∨ letter n = 115 → (flagsOf n = [] ∧ valuesOf n = []) ∧ ∀ i, (t [] [] i).2 ≠ []) : ToolOk D P n := by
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
    rw [filed_eq F, each_eq t1.symm hc al _ ho gap, ← t2, ← t3, ← t4] at W
    change Wants D P R J (lim J.n (eachGave t (letter J.n) (kindOf J.n).2.1 (Prompt.file D) (optsOf J.n J.args ops) ops J.inp)) s.lf.toNat at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [if_neg (fun q => q.elim pk.no.2.2.2.2.2.1 pk.no.2.2.2.2.2.2.1), if_neg pk.no.2.2.2.2.2.2.2.2.1]
    rw [nn] at S'
    have gets : tk.how.gets = false := plain_gets tk (by rw [← t1]; exact pk)
    rw [start_right k hT F S' hx S.same.at_, gets] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx S.same.at_
    unfold eachGave at W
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
    have ne0 : letter J.n = 110 ∨ letter J.n = 115 → ∀ i, (t (optsOf J.n J.args ops) [] i).2 ≠ [] := fun q i => by
      rw [show optsOf J.n J.args ops = [] from if_pos (ne q).1]; exact (ne q).2 i
    by_cases c3 : ops = []
    · rw [if_pos c3] at W; rw [if_pos (by rw [c3]; rfl), input_plain (by rw [g1]; exact pk), g1, g4] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm
        have li := k.small i hi
        have ni : (s.ni - 1).toNat = i.length := by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl
        dsimp only at W
        have W := W.free (by rw [lim_work]; split <;> rfl)
        by_cases c5 : letter J.n = 115
        · rw [if_pos c5] at hm; simp only [c5, true_and] at W
          exact run_14 hP k ⟨pk.no.1, pk.no.2.1⟩ pl hx S g9 ol os (r := iNP) (by decide) ni li I.2 (gv i li) (ne0 (.inr c5) i) hm W
        · rw [if_neg c5] at hm; rw [if_neg (fun q => c5 q.1)] at W
          exact run_4 hP k ⟨pk.no.1, pk.no.2.1⟩ (.inl pl) hx S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) S.said g9 ol os (r := iNP) (by decide) ni (by omega) I.2 (w := 0) (gv i li) 0 hm W
    rw [if_neg c3] at W
    have m0 : UInt64.ofNat ops.length ≠ 0 := fun q => c3 (List.length_eq_zero_iff.1 (by have := congrArg UInt64.toNat q; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this))
    rw [if_neg m0] at hm
    have five : one (letter J.n) = 5 := by rcases hc with h | h | h | h <;> rw [h] <;> decide
    have n119 : letter J.n ≠ 119 := by rcases hc with h | h | h | h <;> rw [h] <;> decide
    refine trial_ok hP k pk pl S' hx S nl (gv [] (by decide)) hm (fun q => ?_) (fun q q1 q2 => ?_) (fun q q2 => ?_)
    · rw [if_pos q] at W; exact W.free (by rw [lim_work]; rfl)
    · exact absurd q1 (by rcases hc with h | h | h | h <;> rw [h] <;> decide)
    · rw [if_neg q] at W
      intro x e M s' hx S2 e1 _ _ _ _ _ hm
      rw [five] at hm
      obtain ⟨f1, f2, f3, f4, f5⟩ := S2.fresh
      obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c3
      have lb : s.lf.toNat ≤ 120000000 := by have := S.same.low.1; have := S.same.ends; omega
      unfold Wants at W; rw [lim_work] at W; dsimp only at W
      have md : Mid J (Prompt.file D) 9 fr [] s.lf.toNat M s' 0 M := by rw [← e1]; exact S2.mid k S'.args f1 _ 9
      refine loop_ok G short k S'.args (.inr rfl) (grows_keeps _ _ _ t _) (fun x e a hx ha => ?_) W.1 (came_each hP k pl hc S' nl gv ne0 lb) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx md ⟨by rw [f2]; rfl, f4, by rw [f5]; exact Nat.zero_le _, .inl ⟨Nat.zero_le _, by rw [f5]; rfl, rfl⟩⟩ ?_ hm
      · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c3).2.1⟩
      · obtain ⟨g1, g2, -⟩ := S'.know x e s.a hx md.same.at_
        obtain ⟨i1, i2, i3, i4⟩ := hI
        have ml := md.lf
        rw [finish_5 (by rw [g1]; exact n119), g2] at hm
        have K := W.2 (by omega)
        have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
        have w : (if s.mi = 0 then 0 else (kindOf J.n).2.1.toUInt64) = (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else (kindOf J.n).2.1).toUInt64 := by
          by_cases q : s.mi = 0
          · rw [if_pos q, if_pos (mi0.1 q)]; rfl
          · rw [if_neg q, if_neg (fun z => q (mi0.2 z))]
        have pot : Pot (J.said ++ (missingOf (Prompt.file D) ops).flatten).length s.lf.toNat J.y := by
          have a := md.pot; have b := pos_le k (a := fr ++ ops) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
          exact a.mono (by omega) (Nat.le_refl _) (by omega)
        rw [w] at hm
        refine K x e M _ j N hx hm (by dsimp only; omega) (exit_acc (md.same.status _) (md.made.same rfl rfl) (by have := md.few; omega) (by have := md.room; show s.b.length ≤ _; omega) ⟨md.said.ng, md.said.at_⟩ pot rfl (i4.same rfl (fun _ _ _ => rfl)) _)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e s'.a hx S2.same.at_; rw [List.append_nil]; exact (a2 c3).1
def gapFits : How → Text → Bool | .named g _, h => g == h | _, _ => true
def ten : List Text := [txt "asa", txt "cksum", txt "cut", txt "fold", txt "head", txt "hex", txt "iconv", txt "sha256sum", txt "strings", txt "tail"]
theorem ten_are : ∀ n ∈ ten, n ∈ Prompt.toolNames [] ∧ (takes.lookup n).isSome ∧ (letter n = 101 ∨ letter n = 116 ∨ letter n = 110 ∨ letter n = 115) ∧ placeOf n = 102 ∧ ((takes.lookup n).map (·.all)).getD false = false ∧ (letter n = 110 ∨ letter n = 115 → (flagsOf n = [] ∧ valuesOf n = []) ∧ (n = txt "cksum" ∨ n = txt "sha256sum")) ∧
    ((takes.lookup n).all fun k => gapFits k.how (gapOf (letter n))) = true := by decide +kernel
theorem ten_only : ∀ n ∈ ten, ∃ t, Only n t ∧ (n = txt "cksum" ∨ n = txt "sha256sum" → ∀ i, (t [] [] i).2 ≠ []) := by
  intro n h; simp only [ten, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, only_asa, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_cksum, fun _ i => by simp [Tool.cksum.spec]⟩
  · exact ⟨_, only_cut, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_fold, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_head, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_hex, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_iconv, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_sha256sum, fun _ i => by simp [Fips.spec]⟩
  · exact ⟨_, only_strings, fun q => absurd q (by decide)⟩
  · exact ⟨_, only_tail, fun q => absurd q (by decide)⟩
/-- **these ten** -/
theorem ten_tools {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ∀ n ∈ ten, ToolOk D P n := by
  intro n h
  obtain ⟨t, O, z⟩ := ten_only n h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ten_are n h
  obtain ⟨tk, hk⟩ := Option.isSome_iff_exists.1 a2
  rw [hk] at a5 a7
  exact each_tool hP short ⟨O.tool, hk, a1⟩ O a3 a4 a5 (fun g b q => by simp only [Option.all_some, q, gapFits, beq_iff_eq] at a7; exact a7) (fun q => ⟨(a6 q).1, z (a6 q).2⟩)
end Call
