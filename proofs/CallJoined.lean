-- SPDX-License-Identifier: GPL-2.0-only
import CallTogether
/-! # nano/next/call.lean: the run on all files, and how such a tool ends -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-! ## Ends with records that are there already -/
theorem said_low {N N' : Mem} {s s' : C} {m : Text} (h : Said N s m) (q : s'.ng = s.ng) (e : ∀ i, 0x800000 ≤ i → N' i = N i) : Said N' s' m := ⟨by rw [q]; exact h.ng, by rw [Base.slice_congr (a := mSG.toNat) (fun i i1 _ => e i i1)]; exact h.at_⟩
theorem ends_copy {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) {M N : Mem} {j} (h : Made j M s N) (hj : j ≤ 6) (hb : s.b.length ≤ 0x40000) (hs : Said N s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) (r k : UInt64) (st : UInt8) {out : Text} (work : Nat) (hr : 0x200000 ≤ r.toNat ∧ r.toNat ≤ 0x500000)
    (hk : k.toNat = out.length) (ln : out.length ≤ 900001) (hN : slice N r.toNat out.length = out) : Exit T n a y said (lim n ⟨st, out, ms, work⟩) M { s with ne := k, st := st.toUInt64, o := cp r rES k s.o } (j + 1) (write N rES.toNat out) := by
  have G := h.copy r rES k (s' := { s with ne := k, st := st.toUInt64, o := cp r rES k s.o }) rfl rfl (by omega) (.inl (by show _ ≤ 0x600000; omega)) (.inr (.inl (by show 0x300000 ≤ 0x600000 ∧ 0x600000 + _ ≤ _; omega)))
  rw [hk, hN] at G
  have f := S.fits
  refine ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, by show k.toNat < _; omega, f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, f.words, f.own⟩, G, by omega, by show s.b.length ≤ _; omega, S.at_, S.ends, S.g0, S.low, ?_⟩
  have sd : ∀ s' : C, s'.ng = s.ng → Said (write N rES.toNat out) s' (said ++ ms) := fun s' q => said_low hs q fun i hi => Base.write_off _ _ _ _ (by show ¬(0x600000 ≤ i ∧ i < 0x600000 + _); omega)
  unfold lim; by_cases q : out.length ≤ Operands.limit
  · rw [if_pos q]; exact .inl ⟨hk, q, Base.slice_write _ _ _, rfl, sd _ rfl, pot⟩
  · rw [if_neg q]; exact .inr ⟨by show 900000 < k.toNat; rw [hk]; exact Nat.lt_of_not_le q, rfl, rfl, List.append_assoc _ _ _, ms, sd _ rfl⟩
/-- too much for one run, or in the end: only a message, however the outputs were -/
theorem ends_big {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) {M N : Mem} {j} (h : Made j M s N) (hj : j ≤ 6) (hb : s.b.length ≤ 0x40000) (hs : Said N s (said ++ ms)) (k : UInt64) (hk : 900000 < k.toNat) (hk' : k.toNat < 2 ^ 32) (work : Nat) : Exit T n a y said (Operands.big n work) M { s with ne := k } j N := by
  have f := S.fits
  exact ⟨⟨⟨f.small.ph, f.small.lf, f.small.a, f.small.ni, hk', f.small.ng, f.small.g0, f.small.cu, f.small.mi, f.small.th, f.small.co, f.small.st⟩, f.words, f.own⟩, h.same rfl rfl, by omega, by show s.b.length ≤ _; omega, S.at_, S.ends, S.g0, S.low, .inr ⟨hk, rfl, rfl, List.append_assoc _ _ _, ms, ⟨hs.ng, hs.at_⟩⟩⟩
theorem lim_big (n : Text) (w : Nat) : lim n (Operands.big n w) = Operands.big n w := if_pos (Nat.zero_le _)
theorem lim_nil (n : Text) (st : UInt8) (ms : Text) (w : Nat) : lim n ⟨st, [], ms, w⟩ = ⟨st, [], ms, w⟩ := if_pos (Nat.zero_le _)
/-! ## Phase 34: the only run, whose status does not count -/
theorem event_34 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 34) : event x e 1 n l 34 g s = gives x e 34 n l (e + l4 x 60) g s ∧ event x e 0 n l 34 g s = big x e s := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((34 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((34 : UInt64) == 0) = false from rfl, show ((34 : UInt64) == 1) = false from rfl, show ((34 : UInt64) == 7) = false from rfl,
    show ((34 : UInt64) == 3) = false from rfl, show ((34 : UInt64) == 5) = false from rfl, show ((34 : UInt64) == 8) = false from rfl, show ((34 : UInt64) == 6) = false from rfl, show ((1 : UInt64) != 1) = false from rfl, show ((0 : UInt64) != 1) = true from rfl, show ((34 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, if_true, Bool.false_and])
/-- **the only run**, of the options and the `n` bytes at `r`: its output counts, and the status is `st` already -/
theorem run_34 {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (kg : letter J.n ≠ 76 ∧ letter J.n ≠ 70) (pl : Place3 (placeOf J.n)) (np : placeOf J.n ≠ 110) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} {ms : Text} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (h : Made j M s N) (hj : j ≤ 6) (hb : s.b.length ≤ 0x40000) (hs : Said N s (J.said ++ ms)) (pot : Pot (J.said ++ ms).length s.lf.toNat J.y)
    {i i' r v : UInt64} {ws : List Text} {f : Text} {t : Tool} (hw : Seg x i i' (codeW ws)) (bw : ∀ w ∈ ws, Big w) (sw : Shell.size ws ≤ 60000) (hr : 0x300000 ≤ r.toNat ∧ r.toNat ≤ 0x800000) (hv : v.toNat = f.length) (lf : f.length ≤ 900000) (hf : slice N r.toNat f.length = f) (G : Gives J.n t (front 0 ws 0 ++ f) ws [] f) {st : UInt8} (work : Nat)
    (hm : m x = runs x e (UInt64.ofNat (progOf J.n)) i i' r v 34 0 { s with st := st.toUInt64 }) (K : Ends D P R J (lim J.n ⟨st, (t ws [] f).2, ms, work⟩) s.lf.toNat) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  have ff : front 0 ws v.toNat = front 0 ws 0 := rfl
  have fs := S.fits
  have S0 : ∀ o b, Same J.T J.n J.pre.length J.y J.said { s with st := st.toUInt64, ph := 34, o := o, b := b } := fun o b => ⟨⟨⟨(show (34 : UInt64).toNat < 2 ^ 32 by decide), fs.small.lf, fs.small.a, fs.small.ni, fs.small.ne, fs.small.ng, fs.small.g0, fs.small.cu, fs.small.mi, fs.small.th, fs.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, fs.words, fs.own⟩, S.at_, S.ends, S.g0, S.low⟩
  have sl : (J.said ++ ms).length ≤ 900000 := by have := pot.1; have := pot.2; omega
  have F1 : Fits { s with st := st.toUInt64 } J.T := ⟨⟨fs.small.ph, fs.small.lf, fs.small.a, fs.small.ni, fs.small.ne, fs.small.ng, fs.small.g0, fs.small.cu, fs.small.mi, fs.small.th, fs.small.co, by show st.toUInt64.toNat < _; have := st.toNat_lt; simp; omega⟩, fs.words, fs.own⟩
  have Q : front 0 ws v.toNat ++ slice N r.toNat v.toNat = front 0 ws 0 ++ f := by rw [ff, hv, hf]
  have dl := decode_len pl G.1
  rw [if_neg np] at dl
  refine runs_ok hx F1 (h.same (s' := { s with st := st.toUInt64 }) rfl rfl) (by omega) hP hw bw sw hr (by omega) (by show s.b.length ≤ _; omega) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inr (.inr (.inr (.inr rfl))))) hm ?_ ?_
  · rw [Q, pg]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have A' := k.knows h2 S.at_
    have w1 : 1 ≤ (prog (progOf J.n) (front 0 ws 0 ++ f)).length := List.length_pos_iff.2 G.1
    have n1 : (UInt64.ofNat (prog (progOf J.n) (front 0 ws 0 ++ f)).length - 1).toNat = (prog (progOf J.n) (front 0 ws 0 ++ f)).length - 1 := by
      have q : (UInt64.ofNat (prog (progOf J.n) (front 0 ws 0 ++ f)).length).toNat = (prog (progOf J.n) (front 0 ws 0 ++ f)).length := by rw [UInt64.toNat_ofNat']; omega
      rw [sub_nat (by rw [q]; exact w1), q]; rfl
    have E := ends_copy (S0 [] []) (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (hs.kept h4 sl (.inr (by decide)) rfl) pot (fromOf (placeOf J.n)) (UInt64.ofNat (prog (progOf J.n) (front 0 ws 0 ++ f)).length - 1) st (out := (decode (placeOf J.n) (prog (progOf J.n) (front 0 ws 0 ++ f))).2) work (by unfold fromOf; split <;> decide) (by rw [n1, dl]) (by rw [dl]; omega) (decode_at pl G.1 h5)
    rw [G.2] at E
    refine K x' e' M' _ _ _ h2 ?_ ?_ E
    case refine_2 => rfl
    refine h6.trans ?_
    rw [(event_34 rfl).1]; unfold gives; dsimp only
    rw [A'.kind, A'.place, if_neg (show ¬ (letter J.n == 76 || letter J.n == 70) = true by simp [kg.1, kg.2])]
    simp only [show ((34 : UInt64) == 14) = false from rfl, show ((34 : UInt64) == 34) = true from rfl, show ((34 : UInt64) == 24) = false from rfl, Bool.false_and, Bool.false_eq_true, if_false, if_true]
    rcases pl with p | p | p
    · rw [p]; rfl
    · rw [p]; rfl
    · exact absurd p np
  · rw [Q, pg]; intro x' e' M' k' l h1 h2 h3 h4
    have E := ends_big (S0 [] []) (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (ms := ms) (hs.kept h3 sl (.inr (by decide)) rfl) 900001 (by decide) (by decide) work
    have : lim J.n ⟨st, (t ws [] f).2, ms, work⟩ = Operands.big J.n work := by unfold lim; rw [if_neg]; rw [← G.2, dl]; show ¬ _ - 1 ≤ 900000; omega
    rw [← this] at E
    refine K x' e' M' _ _ _ h2 ?_ ?_ E
    · exact h4.trans ((event_34 rfl).2.trans rfl)
    · rfl
end Call
