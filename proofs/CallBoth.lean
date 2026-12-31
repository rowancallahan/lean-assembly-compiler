-- SPDX-License-Identifier: GPL-2.0-only
import CallTwo
/-! # nano/next/call.lean: a run whose input is put together from several pieces -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- **a run whose status counts**, whatever its input `q` is made of -/
theorem run_4q {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (kg : letter J.n ≠ 76 ∧ letter J.n ≠ 70) (pl : Place3 (placeOf J.n)) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (h : Made j M s N) (hj : j ≤ 16) (hs : Said N s J.said) (h4 : s.ph = 4)
    {n : UInt64} {q : Text} (hq : slice N 0 n.toNat = q) (hn : n.toNat ≤ 0x100000) {o : UInt8 × Text} (G : prog (progOf J.n) q ≠ [] ∧ decode (placeOf J.n) (prog (progOf J.n) q) = o) (work : Nat)
    (hm : m x = out x e 2 (UInt64.ofNat (progOf J.n)) n s) (K : Ends D P R J (lim J.n (Operands.ofPair o work)) s.lf.toNat) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  have S4 : Same J.T J.n J.pre.length J.y J.said s.bare := S.other (ph := s.ph) (cu := s.cu) [] [] S.fits.small.ph S.fits.small.cu
  have sl : J.said.length ≤ 900000 := by have := S.low; unfold Pot at this; omega
  refine run_ok hx S.fits h hj hP hq hn (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inl h4)) hm ?_ ?_
  · rw [pg, h4]; intro x' e' M' h1 h2 h3 h4' h5 h6
    have A' := k.knows h2 S.at_
    obtain ⟨s', N', e1, e2, e3⟩ := gives_4 S4 rfl rfl h4 (hs.kept (s' := s.bare) h4' sl (.inr (by decide)) rfl) (pot_of S4) pl (by rw [A'.kind]; exact kg) A'.place G.1 h1 h5 h3 work
    rw [G.2] at e3
    exact K x' e' M' s' _ N' h2 (h6.trans e1) (by rw [e2]; rfl) e3
  · rw [pg, h4]; intro x' e' M' k' l h1 h2 h3 h4'
    obtain ⟨s', N', e1, e2, e3⟩ := big_4 (e := e') (k := k') (l := l) (b := about x' (wORDS + s.a) e') (x := x') S4 rfl rfl h4 (hs.kept (s' := s.bare) h3 sl (.inr (by decide)) rfl) (g := Operands.ofPair o work) (by
      rw [← G.2]; show 900000 < (decode _ _).2.length; rw [decode_len pl G.1]; split <;> omega)
    exact K x' e' M' s' _ N' h2 (h4'.trans e1) (by rw [e2]; rfl) e3
/-- **bytes of its own, then `n` bytes from `r`**: they lie at 0 -/
theorem two_part {j M s N} (hM : Made j M s N) (hd : Text) (sb : s.b.length ≤ 0x40000) (hl : hd.length ≤ 140000) {r n : UInt64} (hr : 0x300000 ≤ r.toNat ∧ r.toNat ≤ 0x800000) (hn : hd.length + n.toNat ≤ 0x100000) (h : UInt64) (e : Text) :
    (len (s.b ++ hd) - len s.b).toNat = hd.length ∧ ∃ N', Made (j + 2) M { s with ph := h, e := e, o := cp r (len (s.b ++ hd) - len s.b) n (cp (bODY + len s.b) 0 (len (s.b ++ hd) - len s.b) s.o), b := s.b ++ hd } N' ∧ slice N' 0 (hd.length + n.toNat) = hd ++ slice N r.toNat n.toNat ∧ ∀ i, 0x100000 ≤ i → N' i = N i := by
  have ll : (s.b ++ hd).length < 2 ^ 32 := by simp only [List.length_append]; omega
  have lb : (len (s.b ++ hd) - len s.b).toNat = hd.length := by
    rw [sub_nat (by rw [Parse.len_eq ll, Parse.len_eq (by omega)]; simp), Parse.len_eq ll, Parse.len_eq (by omega)]; simp
  have G1 := hM.put' 0 hd (s' := { s with o := cp (bODY + len s.b) 0 (len (s.b ++ hd) - len s.b) s.o, b := s.b ++ hd }) (by simp only [List.length_append]; omega) rfl rfl (.inl (by show 0 + _ ≤ _; omega))
  have G2 := G1.copy r (len (s.b ++ hd) - len s.b) n (s' := { s with ph := h, e := e, o := cp r (len (s.b ++ hd) - len s.b) n (cp (bODY + len s.b) 0 (len (s.b ++ hd) - len s.b) s.o), b := s.b ++ hd }) rfl rfl (by omega) (.inr (by rw [lb]; omega)) (.inl (by rw [lb]; omega))
  rw [lb] at G2
  refine ⟨lb, _, G2, slice_low N hd _ _ (by omega) (by omega), fun i hi => ?_⟩
  rw [Base.write_off _ _ _ _ (by rw [Base.slice_len]; omega), Base.write_off _ _ _ _ (by show ¬(0 ≤ i ∧ i < 0 + _); omega)]
end Call
