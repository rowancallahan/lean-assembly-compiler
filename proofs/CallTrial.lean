-- SPDX-License-Identifier: GPL-2.0-only
import CallJoined
/-! # nano/next/call.lean: a tool whose files are one input, or have a run each: the input, the trial run on nothing, and then the files -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- **what is wanted**: too much work is said, or `ready` is called and the work is paid -/
def Wants (D : Disk) (P : Nat → Text → Option Text) (R : Bool → End → Prop) (J : Job) (g : Gave) (lf : Nat) : Prop := (lf < g.work → R false .much) ∧ (g.work ≤ lf → Ends D P R J g (lf - g.work))
theorem Wants.free {D P R J g lf} (W : Wants D P R J g lf) (h : g.work = 0) : Ends D P R J g lf := by have := W.2 (by omega); rwa [h] at this
theorem lim_work (n : Text) (g : Gave) : (lim n g).work = g.work := by unfold lim; split <;> rfl
/-- **a run whose status counts**, phase 4: any words, any input that lies in the memory -/
theorem run_4 {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (kg : letter J.n ≠ 76 ∧ letter J.n ≠ 70) (pl : Place3 (placeOf J.n)) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (h : Made j M s N) (hj : j ≤ 6) (hb : s.b.length ≤ 0x40000) (hs : Said N s J.said)
    {i i' r v w : UInt64} {ws : List Text} {f : Text} (hw : Seg x i i' (codeW ws)) (bw : ∀ w ∈ ws, Big w) (sw : Shell.size ws ≤ 60000) (hr : 0x300000 ≤ r.toNat ∧ r.toNat ≤ 0x800000) (hv : v.toNat = f.length) (lf : f.length ≤ 920000) (hf : slice N r.toNat f.length = f)
    {o : UInt8 × Text} (G : prog (progOf J.n) (front w ws f.length ++ f) ≠ [] ∧ decode (placeOf J.n) (prog (progOf J.n) (front w ws f.length ++ f)) = o) (work : Nat)
    (hm : m x = runs x e (UInt64.ofNat (progOf J.n)) i i' r v 4 w s) (K : Ends D P R J (lim J.n (Operands.ofPair o work)) s.lf.toNat) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  have S4 := S.other (ph := 4) (cu := s.cu) [] [] (by decide) S.fits.small.cu
  have sl : J.said.length ≤ 900000 := by have := S.low; unfold Pot at this; omega
  have Q : front w ws v.toNat ++ slice N r.toNat v.toNat = front w ws f.length ++ f := by rw [hv, hf]
  refine runs_ok hx S.fits h (by omega) hP hw bw sw hr (by omega) (by omega) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inl rfl)) hm ?_ ?_
  · rw [Q, pg]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have A' := k.knows h2 S.at_
    obtain ⟨s', N', e1, e2, e3⟩ := gives_4 S4 rfl rfl rfl (hs.kept (s' := { s with ph := 4, o := [], b := [] }) h4 sl (.inr (by decide)) rfl) (pot_of S4) pl (by rw [A'.kind]; exact kg) A'.place G.1 h1 h5 h3 work
    rw [G.2] at e3
    exact K x' e' M' s' _ N' h2 (h6.trans e1) (by rw [e2]) e3
  · rw [Q, pg]; intro x' e' M' k' l h1 h2 h3 h4
    obtain ⟨s', N', e1, e2, e3⟩ := big_4 (e := e') (k := k') (l := l) (b := about x' (wORDS + s.a) e') (x := x') S4 rfl rfl rfl (hs.kept (s' := { s with ph := 4, o := [], b := [] }) h3 sl (.inr (by decide)) rfl) (g := Operands.ofPair o work) (by
      rw [← G.2]; show 900000 < (decode _ _).2.length; rw [decode_len pl G.1]; split <;> omega)
    exact K x' e' M' s' _ N' h2 (h4.trans e1) (by rw [e2]) e3
/-! ## Phase 2 -/
theorem event_2 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 2) : event x e 1 n l 2 g s = (if rd x (e + l4 x 60) = 0 then (if kIND g = 111 ∧ 1 < mANY g then no x e 7 s else file x e (fST g) cOL 0 (one (kIND g)) s) else gives x e 2 n l (e + l4 x 60) g s) ∧ event x e 0 n l 2 g s = big x e s := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((2 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((2 : UInt64) == 7) = false from rfl,
    show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 8) = false from rfl, show ((2 : UInt64) == 6) = false from rfl, show ((1 : UInt64) != 1) = false from rfl, show ((0 : UInt64) != 1) = true from rfl, show ((2 : UInt64) == 2) = true from rfl, Bool.false_eq_true, if_false, if_true, Bool.true_and, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq])
/-- the letters of these tools -/
def Plain (k : UInt64) : Prop := k = 98 ∨ k = 108 ∨ k = 97 ∨ k = 111 ∨ k = 101 ∨ k = 116 ∨ k = 110 ∨ k = 119 ∨ k = 115
theorem Plain.no {k : UInt64} (h : Plain k) : k ≠ 76 ∧ k ≠ 70 ∧ k ≠ 68 ∧ k ≠ 87 ∧ k ≠ 73 ∧ k ≠ 103 ∧ k ≠ 104 ∧ k ≠ 112 ∧ k ≠ 102 ∧ k ≠ 117 ∧ k ≠ 118 ∧ k ≠ 99 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
/-- **the trial run on nothing**: it says at once that the options are wrong; else the first file is asked for -/
theorem trial_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (pk : Plain (letter J.n)) (pl : placeOf J.n = 102) {l : List (UInt8 × Text)} {ops fr names bk : List Text} (S' : Set' J l ops fr names bk) {t : Tool} {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s)
    (n250 : names.length ≤ 60000) (G : Gives J.n t (front 0 (optsOf J.n J.args ops) 0 ++ []) (optsOf J.n J.args ops) [] [])
    (hm : m x = runs x e (pROG (about x (wORDS + s.a) e)) (fROM (about x (wORDS + s.a) e)) (oWN (about x (wORDS + s.a) e)) iNP 0 2 0 s)
    (bad : (t (optsOf J.n J.args ops) [] []).1 ≠ 0 ∨ 900000 < (t (optsOf J.n J.args ops) [] []).2.length → Ends D P R J (lim J.n (Operands.ofPair (t (optsOf J.n J.args ops) [] []) 0)) s.lf.toNat)
    (two : ¬ ((t (optsOf J.n J.args ops) [] []).1 ≠ 0 ∨ 900000 < (t (optsOf J.n J.args ops) [] []).2.length) → letter J.n = 111 → 1 < names.length → Ends D P R J (lim J.n ⟨2, [], sayT 7, 0⟩) s.lf.toNat)
    (go : ¬ ((t (optsOf J.n J.args ops) [] []).1 ≠ 0 ∨ 900000 < (t (optsOf J.n J.args ops) [] []).2.length) → ¬ (letter J.n = 111 ∧ 1 < names.length) → ∀ x e M (s' : C), Seg x wORDS e J.T → Start J M s' → s'.lf = s.lf → s'.mi = s.mi → s'.th = s.th → s'.co = s.co → s'.e = s.e → s'.ne = s.ne → m x = file x e (fST (about x (wORDS + s'.a) e)) cOL 0 (one (letter J.n)) s' → Goes D P J.T R false x M) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx S.same.at_
  rw [g4] at hm
  have bo : ∀ w ∈ optsOf J.n J.args ops, Big w := fun w hw => k.big w (by unfold optsOf at hw; split at hw; simp at hw; exact List.mem_of_mem_take hw)
  have so : Shell.size (optsOf J.n J.args ops) ≤ 60000 := by
    have a := size_args k S.same.fits.words; unfold optsOf; split
    · exact Nat.zero_le _
    · have : Shell.size J.args = Shell.size (J.args.take (J.args.length - ops.length)) + Shell.size (J.args.drop (J.args.length - ops.length)) := by rw [← size_app, List.take_append_drop]
      omega
  have S4 := S.same.other (ph := 2) (cu := s.cu) [] [] (by decide) S.same.fits.small.cu
  have sl : J.said.length ≤ 900000 := by have := S.same.low; unfold Pot at this; omega
  have p3 : Place3 (placeOf J.n) := .inl pl
  have no := pk.no
  generalize optsOf J.n J.args ops = opts at *
  have Q : front 0 opts (0 : UInt64).toNat ++ slice M iNP.toNat (0 : UInt64).toNat = front 0 opts 0 ++ [] := rfl
  have dl := decode_len p3 G.1; rw [G.2, pl, if_neg (by decide)] at dl
  have gg := fun (x : List UInt8) (q : UInt64) => @gives_sees x q _ _ rfl p3 _ G.1
  refine runs_ok hx S.same.fits (Made.none M s S.o S.b) (by decide) hP g9 bo so (by decide) (by decide) (by rw [S.b]; decide) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inl rfl) hm ?_ ?_
  · rw [Q, pg]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have w1 : 1 ≤ (prog (progOf J.n) (front 0 opts 0 ++ [])).length := List.length_pos_iff.2 G.1
    have hs' := S.said.kept (s' := { s with ph := 2, o := [], b := [] }) h4 (by omega) (.inr (by decide)) rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := S'.know x' e' s.a h2 S.same.at_
    have zero : rd x' (e' + l4 x' 60) = (t opts [] []).1.toUInt64 := by
      have := (gg _ _ (by omega) h3).1; rw [G.2, pl] at this; exact this
    rw [(event_2 rfl).1, zero, a1, a7] at h6
    by_cases c : (t opts [] []).1 = 0
    · rw [if_pos (by rw [c]; rfl)] at h6
      have nb : ¬ ((t opts [] []).1 ≠ 0 ∨ 900000 < (t opts [] []).2.length) := fun h => h.elim (fun h => h c) (fun h => by omega)
      have lt : (1 < UInt64.ofNat names.length) ↔ 1 < names.length := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl
      have S2 : Start J M' { s with ph := 2, o := [], b := [] } := ⟨S4, rfl, rfl, hs', by
        have a := S.inp; unfold Inp at a ⊢; split at a
        · exact a
        · rename_i i q; exact ⟨a.1, by rw [h4.slice _ _ (by decide) (by have := k.small _ q; show 0x300000 + _ ≤ _; omega) (.inr (by decide))]; exact a.2⟩, S.fresh⟩
      simp only [lt] at h6
      by_cases c2 : letter J.n = 111 ∧ 1 < names.length
      · rw [if_pos c2] at h6
        exact no_ok h2 S2 7 h6 rfl (two nb c2.1 c2.2)
      · rw [if_neg c2] at h6
        exact go nb c2 x' e' M' _ h2 S2 rfl rfl rfl rfl rfl rfl h6
    · rw [if_neg (fun q => c (UInt8.toNat_inj.1 (by have := congrArg UInt64.toNat q; simpa using this)))] at h6
      obtain ⟨s', N', e1, e2, e3⟩ := gives_as S4 rfl rfl hs' (pot_of S4) (.inl rfl) p3 (by rw [a1]; exact ⟨no.1, no.2.1⟩) a3 G.1 h1 h5 h3 0
      rw [G.2] at e3
      exact bad (.inl c) x' e' M' s' _ N' h2 (h6.trans e1) (by rw [e2]) e3
  · rw [Q, pg]; intro x' e' M' k' l' h1 h2 h3 h4
    have hs' := S.said.kept (s' := { s with ph := 2, o := [], b := [] }) h3 (by omega) (.inr (by decide)) rfl
    have L : 900000 < (Operands.ofPair (t opts [] []) 0).output.length := by show _ < (t opts [] []).2.length; omega
    obtain ⟨N', hN⟩ := exit_big S4 rfl rfl (ms := []) (by rwa [List.append_nil]) L
    exact bad (.inr L) x' e' M' _ _ N' h2 (h4.trans ((event_2 rfl).2.trans rfl)) rfl hN
/-- nothing but messages, with records that are there already -/
theorem ends_none {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) {M N : Mem} {j} (h : Made j M s N) (hj : j ≤ 6) (hb : s.b.length ≤ 0x40000) (hs : Said N s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) (st : UInt8) (work : Nat) : Exit T n a y said ⟨st, [], ms, work⟩ M { s with ne := 0, st := st.toUInt64 } j N := by
  have f := S.fits
  exact ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, (show (0 : UInt64).toNat < 2 ^ 32 by decide), f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, f.words, f.own⟩, h.same rfl rfl, by omega, by show s.b.length ≤ _; omega, S.at_, S.ends, S.g0, S.low,
    .inl ⟨rfl, Nat.zero_le _, rfl, rfl, ⟨hs.ng, hs.at_⟩, pot⟩⟩
/-- the state in which the first file is asked for -/
theorem Start.mid {J : Job} (k : J.Ok) {fr rest : List Text} (am : J.args = fr ++ rest) {M : Mem} {s : C} (S : Start J M s) (hm : s.mi = 0) (fl : Text → Except Text Text) (c : Nat) : Mid J fl c fr [] s.lf.toNat M s 0 M := by
  have p := pos_le k am; have l := S.same.low.1; have w := S.same.fits.words; have y := k.ends.2
  refine ⟨S.same, Made.none M s S.o S.b, by decide, by rw [S.b]; exact Nat.zero_le _, S.inp, by simp [workOf, thereOf, missingOf], by rw [hm]; rfl, by rw [show J.said ++ (missingOf fl []).flatten = J.said by simp [missingOf]]; exact S.said, ?_⟩
  rw [show J.said ++ (missingOf fl []).flatten = J.said by simp [missingOf], List.append_nil]
  refine ⟨?_, by omega⟩; unfold posOf; omega
end Call
