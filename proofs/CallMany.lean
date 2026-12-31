-- SPDX-License-Identifier: GPL-2.0-only
import CallGiven
/-! # nano/next/call.lean: `grep` and `sed`: one run on all files that are there -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-! ## Phase 24: not all files were there -/
theorem event_24 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 24) : event x e 1 n l 24 g s = gives x e 24 n l (e + l4 x 60) g s ∧ event x e 0 n l 24 g s = big x e s := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((24 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((24 : UInt64) == 0) = false from rfl, show ((24 : UInt64) == 1) = false from rfl, show ((24 : UInt64) == 7) = false from rfl, show ((24 : UInt64) == 3) = false from rfl, show ((24 : UInt64) == 5) = false from rfl, show ((24 : UInt64) == 8) = false from rfl, show ((24 : UInt64) == 6) = false from rfl,
    show ((1 : UInt64) != 1) = false from rfl, show ((0 : UInt64) != 1) = true from rfl, show ((24 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false, if_true, Bool.false_and])
/-- the status of the program counts more than that a file was not there: it said that something is wrong, or `grep -q` found a line -/
def Counts (g q : Bool) (st : UInt8) : Prop := st > 1 ∨ (st = 0 ∧ g = true ∧ q = true)
instance (g q st) : Decidable (Counts g q st) := inferInstanceAs (Decidable (_ ∨ _))
theorem gives_24 {x : List UInt8} {e n p : UInt64} {g : Buf} {s : C} {gr q : Bool} {st : UInt8} (kg : kIND g = if gr = true then 103 else 104) (pg : pLACE g = 108) (lt : lET g &&& 2 = 0 ↔ q = false) : gives x e 24 n st.toUInt64 p g s =
    if Counts gr q st then ready x e { s with ne := n - 1, st := st.toUInt64, o := cp rAW rES (n - 1) s.o } else if s.th = 0 then none' x e (bAD g) s else ready x e { s with ne := n - 1, st := bAD g, o := cp rAW rES (n - 1) s.o } := by
  have z : (decide (st.toUInt64 < 2) && (st.toUInt64 == 1 || kIND g != 103 || lET g &&& 2 == 0)) = !decide (Counts gr q st) := by
    have a : (st.toUInt64 < 2) ↔ st.toNat < 2 := by rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; exact Iff.rfl
    have b : (st.toUInt64 = 1) ↔ st.toNat = 1 := by rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64]; exact Iff.rfl
    have c : (st > 1) ↔ 1 < st.toNat := UInt8.lt_iff_toNat_lt
    have d : (st = 0) ↔ st.toNat = 0 := by rw [← UInt8.toNat_inj]; exact Iff.rfl
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, a, b, lt]
    unfold Counts; rw [c, d, kg]
    cases gr <;> cases q <;> simp <;> omega
  unfold gives; dsimp only
  rw [if_neg (show ¬ (kIND g == 76 || kIND g == 70) = true by rw [kg]; cases gr <;> decide), pg]
  simp only [show ((108 : UInt64) == 102) = false from rfl, show ((108 : UInt64) == 108) = true from rfl, show ((108 : UInt64) == 110) = false from rfl, show ((24 : UInt64) == 14) = false from rfl, show ((24 : UInt64) == 34) = false from rfl, show ((24 : UInt64) == 24) = true from rfl, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true]
  have z' : (decide (st.toUInt64 < 2) && (st.toUInt64 == 1 || kIND g != 103 || lET g &&& 2 == 0)) = true ↔ ¬ Counts gr q st := by rw [z]; simp
  by_cases c : Counts gr q st
  · rw [if_pos c, if_neg (fun h => by rw [Bool.and_assoc, Bool.and_eq_true] at h; exact z'.1 h.2 c), if_neg (fun h => z'.1 h c)]
  · rw [if_neg c]
    by_cases t : s.th = 0
    · rw [if_pos t, if_pos (by rw [Bool.and_assoc, Bool.and_eq_true]; exact ⟨by simpa using t, z'.2 c⟩), if_pos (z'.2 c)]
    · rw [if_neg t, if_neg (fun h => t (by rw [Bool.and_assoc, Bool.and_eq_true] at h; simpa using h.1)), if_pos (z'.2 c)]
/-- **the run**, if not all files were there; `ms`: the messages about them -/
theorem run_24 {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {gr q : Bool} (kg : letter J.n = if gr = true then 103 else 104) (pl : placeOf J.n = 108) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} {ms : Text} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (h : Made j M s N) (hj : j ≤ 16) (hs : Said N s (J.said ++ ms)) (pot : Pot (J.said ++ ms).length s.lf.toNat J.y) (h24 : s.ph = 24)
    (lt : ∀ x e, Seg x wORDS e J.T → (lET (about x (wORDS + s.a) e) &&& 2 = 0 ↔ q = false) ∧ bAD (about x (wORDS + s.a) e) = (kindOf J.n).2.1.toUInt64)
    {n : UInt64} {z : Text} (hq : slice N 0 n.toNat = z) (hn : n.toNat ≤ 0x100000) {r : UInt8 × Text} (G : prog (progOf J.n) z ≠ [] ∧ decode 108 (prog (progOf J.n) z) = r) (sm : s.th = 0 → r.2.length ≤ 1000) (work : Nat)
    (hm : m x = out x e 2 (UInt64.ofNat (progOf J.n)) n s) (K : Ends D P R J (lim J.n (if Counts gr q r.1 then ⟨r.1, r.2, ms, work⟩ else ⟨(kindOf J.n).2.1, if s.th = 0 then [] else r.2, ms, work⟩)) s.lf.toNat) : Goes D P J.T R false x M := by
  have pg := prog_nat k.known
  have Sb : Same J.T J.n J.pre.length J.y J.said s.bare := S.other (ph := s.ph) (cu := s.cu) [] [] S.fits.small.ph S.fits.small.cu
  have sl : (J.said ++ ms).length ≤ 900000 := by have := pot.1; have := pot.2; omega
  have dl := decode_len (.inr (.inl rfl) : Place3 108) G.1; rw [G.2, if_neg (by decide)] at dl
  have la : lastOf (prog (progOf J.n) z) = r.1 := by rw [← G.2]; rfl
  refine run_ok hx S.fits h hj hP hq hn (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inr (.inr (.inr (.inl h24))))) hm ?_ ?_
  · rw [pg, h24]; intro x' e' M' h1 h2 h3 h4 h5 h6
    have A' := k.knows h2 S.at_
    have w1 : 1 ≤ (prog (progOf J.n) z).length := List.length_pos_iff.2 G.1
    have hs' := hs.kept (s' := s.bare) h4 sl (.inr (by decide)) rfl
    have n1 : (UInt64.ofNat (prog (progOf J.n) z).length - 1).toNat = r.2.length := by
      have a : (UInt64.ofNat (prog (progOf J.n) z).length).toNat = (prog (progOf J.n) z).length := by rw [UInt64.toNat_ofNat']; omega
      rw [sub_nat (by rw [a]; exact w1), a, dl]; rfl
    have so : slice M' rAW.toNat r.2.length = r.2 := by have := decode_at (.inr (.inl rfl) : Place3 108) G.1 h5; rw [G.2] at this; exact this
    rw [la, (event_24 (s := s.bare) h24).1, gives_24 (by rw [A'.kind]; exact kg) (by rw [A'.place, pl]; rfl) (lt x' e' h2).1, (lt x' e' h2).2] at h6
    have E := fun st => ends_copy Sb (Made.none M' s.bare rfl rfl) (by decide) (Nat.zero_le _) hs' pot rAW (UInt64.ofNat (prog (progOf J.n) z).length - 1) st (out := r.2) work (by decide) n1 (by omega) so
    by_cases c : Counts gr q r.1
    · rw [if_pos c] at h6 K; exact K x' e' M' _ _ _ h2 h6 rfl (E r.1)
    · rw [if_neg c] at h6 K
      by_cases t : s.th = 0
      · rw [if_pos (show s.bare.th = 0 from t)] at h6; rw [if_pos t, lim_nil] at K
        exact K x' e' M' _ _ _ h2 h6 rfl (ends_none Sb (Made.none M' s.bare rfl rfl) (by decide) (Nat.zero_le _) hs' pot _ _)
      · rw [if_neg (show ¬ s.bare.th = 0 from t)] at h6; rw [if_neg t] at K; exact K x' e' M' _ _ _ h2 h6 rfl (E _)
  · rw [pg, h24]; intro x' e' M' k' l' h1 h2 h3 h4
    have hs' := hs.kept (s' := s.bare) h3 sl (.inr (by decide)) rfl
    have E := ends_big Sb (Made.none M' s.bare rfl rfl) (by decide) (Nat.zero_le _) (ms := ms) hs' 900001 (by decide) (by decide) work
    refine K x' e' M' _ 0 M' h2 (h4.trans ((event_24 (s := s.bare) h24).2.trans rfl)) rfl ?_
    have t : ¬ s.th = 0 := fun t => by have := sm t; omega
    have : lim J.n (if Counts gr q r.1 then ⟨r.1, r.2, ms, work⟩ else ⟨(kindOf J.n).2.1, if s.th = 0 then [] else r.2, ms, work⟩) = Operands.big J.n work := by
      rw [if_neg t]; unfold lim; rw [if_neg]; split <;> rfl
      split <;> (show ¬ r.2.length ≤ 900000; omega)
    rw [this]; exact E
/-! ## What it puts together -/
/-- the words that the program gets: `-H` if there are several files; what stood in front of the files; the files that are there -/
def manyWords (gr sev : Bool) (fr : List Text) (there : List (Text × Text)) : List Text := (if gr = true ∧ sev = true then [txt "-H"] else []) ++ (fr ++ there.map (·.1))
theorem finds_eq {x : List UInt8} {e : UInt64} {g : Buf} {s : C} {gr sev : Bool} {fr : List Text} {there : List (Text × Text)} (kg : kIND g = if gr = true then 103 else 104) (ms : (1 < mANY g) ↔ sev = true) (hw : Seg x (fROM g) (fST g) (codeW fr)) (hb : ∀ w ∈ fr, Big w) (he : s.e = _root_.words (there.map (·.1))) (ht : s.th.toNat = there.length) (sz : s.e.length ≤ 100000) :
    finds x e g s = (let hd := (manyWords gr sev fr there).length.toUInt8 :: (_root_.words (manyWords gr sev fr there) ++ if there = [] then size4 0 else [])
      let n := if there = [] then 0 else s.co + 4 * s.th
      let l := len (s.b ++ hd) - len s.b
      out x e 2 (pROG g) (l + n) { s with ph := if s.mi = 0 then 4 else 24, e := [], o := cp cOL l n (cp (bODY + len s.b) 0 l s.o), b := s.b ++ hd }) := by
  have t0 : (s.th = 0) ↔ there = [] := by rw [← UInt64.toNat_inj, ht]; exact List.length_eq_zero_iff
  have wa : ∀ a b : List Text, _root_.words (a ++ b) = _root_.words a ++ _root_.words b := fun a b => by simp [_root_.words]
  have h1 : (if (kIND g == 103 && decide (1 < mANY g)) = true then (1 : UInt64) else 0) = UInt64.ofNat (if gr = true ∧ sev = true then [txt "-H"] else [] : List Text).length := by
    rw [kg]; by_cases q : gr = true ∧ sev = true
    · rw [if_pos q, if_pos (by rw [q.1]; simp [ms.2 q.2])]; rfl
    · rw [if_neg q, if_neg (by cases gr; simp; simp at q ⊢; exact UInt64.not_lt.1 fun h => absurd (ms.1 h) (by simp [q]))]; rfl
  have hd : head x (if (kIND g == 103 && decide (1 < mANY g)) = true then 1 else 0) s.th g s.e s.b = s.b ++ ((manyWords gr sev fr there).length.toUInt8 :: (_root_.words (manyWords gr sev fr there) ++ if there = [] then size4 0 else [])) := by
    unfold head; dsimp only
    rw [count_eq hw hb, h1, show s.th = UInt64.ofNat there.length by rw [← ht, UInt64.ofNat_toNat], ← UInt64.ofNat_add, ← UInt64.ofNat_add]
    have hh : ∀ b : Text, (if (UInt64.ofNat (if gr = true ∧ sev = true then [txt "-H"] else [] : List Text).length == 1) = true then put (puts b "-H") 0 else b) = b ++ _root_.words (if gr = true ∧ sev = true then [txt "-H"] else []) := fun b => by
      by_cases q : gr = true ∧ sev = true
      · rw [if_pos q, if_pos (by rfl), puts_eq _ _ (txt "-H") rfl, put_eq]; simp [_root_.words]
      · rw [if_neg q, if_neg (by decide)]; simp [_root_.words]
    rw [hh, put_eq, u8_nat, words_eq hw hb, Script.app_all _ _ (by omega), he]
    have ln : (if gr = true ∧ sev = true then [txt "-H"] else [] : List Text).length + fr.length + there.length = (manyWords gr sev fr there).length := by unfold manyWords; simp; omega
    rw [ln]
    by_cases q : there = []
    · rw [if_pos (by rw [q]; rfl), if_pos q, app4_eq]; unfold manyWords; rw [wa, wa]; simp
    · rw [if_neg (by rw [beq_iff_eq]; intro z; exact q (t0.1 (by rw [← UInt64.ofNat_toNat (x := s.th), ht]; exact z))), if_neg q]; unfold manyWords; rw [wa, wa]; simp
  unfold finds; dsimp only; rw [hd]
  simp only [beq_iff_eq, t0]
def filesThere (there : List (Text × Text)) : List Text := if there = [] then [[]] else there.map (·.2)
/-- **the run of `grep` or `sed`** on the files that are there -/
theorem finds_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {gr q sev : Bool} (kg : letter J.n = if gr = true then 103 else 104) (pl : placeOf J.n = 108) {x : List UInt8} {e : UInt64} {M N : Mem} {s : C} {j : Nat} {ms : Text} (hx : Seg x wORDS e J.T) (S : Same J.T J.n J.pre.length J.y J.said s) (hM : Made j M s N) (few : j ≤ 6) (room : s.b.length ≤ 0x40000) (hs : Said N s (J.said ++ ms)) (pot : Pot (J.said ++ ms).length s.lf.toNat J.y)
    (lt : ∀ x e, Seg x wORDS e J.T → (lET (about x (wORDS + s.a) e) &&& 2 = 0 ↔ q = false) ∧ bAD (about x (wORDS + s.a) e) = (kindOf J.n).2.1.toUInt64)
    {g : Buf} {fr : List Text} {there : List (Text × Text)} (kg' : kIND g = letter J.n) (pg : pROG g = UInt64.ofNat (progOf J.n)) (many : (1 < mANY g) ↔ sev = true) (hw : Seg x (fROM g) (fST g) (codeW fr)) (hb : ∀ w ∈ fr, Big w) (I : Frames (letter J.n) there s N) (c6 : bytesOf there ≤ 900000) (sz : Shell.size (manyWords gr sev fr there) ≤ 60003)
    (m0 : s.mi = 0 → ms = []) {r : UInt8 × Text} (G : prog (progOf J.n) (block (manyWords gr sev fr there) (filesThere there) []) ≠ [] ∧ decode 108 (prog (progOf J.n) (block (manyWords gr sev fr there) (filesThere there) [])) = r) (sm : there = [] → r.2.length ≤ 1000) (work : Nat)
    (hm : m x = finds x e g s) (K : Ends D P R J (lim J.n (if s.mi = 0 then Operands.ofPair r work else if Counts gr q r.1 then ⟨r.1, r.2, ms, work⟩ else ⟨(kindOf J.n).2.1, if there = [] then [] else r.2, ms, work⟩)) s.lf.toNat) : Goes D P J.T R false x M := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := I
  have i5 := i5 c6
  have k34 : letter J.n = 103 ∨ letter J.n = 104 := by rw [kg]; cases gr; exact .inr rfl; exact .inl rfl
  rw [if_pos k34] at i4
  have t0 : (s.th = 0) ↔ there = [] := by rw [← UInt64.toNat_inj, i1]; exact List.length_eq_zero_iff
  rw [finds_eq (kg'.trans kg) many hw hb i4 i1 S.fits.own, pg] at hm; dsimp only at hm
  have FL := frames_len there
  have z4 : (if there = [] then size4 0 else [] : Text).length ≤ 4 := by split; exact Nat.le_refl 4; exact Nat.zero_le _
  have hdl : ((manyWords gr sev fr there).length.toUInt8 :: (_root_.words (manyWords gr sev fr there) ++ if there = [] then size4 0 else [])).length ≤ 1 + 60003 + 4 := by rw [List.length_cons, List.length_append, words_len]; omega
  have nn : (if there = [] then 0 else s.co + 4 * s.th).toNat = if there = [] then 0 else (framed (there.map (·.2))).length := by
    split
    · rfl
    · rw [FL, UInt64.toNat_add, UInt64.toNat_mul, i1, i3]; show (_ + (4 * _) % _) % _ = _; omega
  have n9 : (if there = [] then 0 else s.co + 4 * s.th).toNat ≤ 908000 := by rw [nn]; split; exact Nat.zero_le _; omega
  have Q0 : ((manyWords gr sev fr there).length.toUInt8 :: (_root_.words (manyWords gr sev fr there) ++ if there = [] then size4 0 else [])) ++ slice N cOL.toNat (if there = [] then 0 else s.co + 4 * s.th).toNat = block (manyWords gr sev fr there) (filesThere there) [] := by
    rw [nn]; unfold filesThere; by_cases h : there = []
    · rw [if_pos h, if_pos h, if_pos h]; simp [block, slice]
    · rw [if_neg h, if_neg h, if_neg h, i5]; simp [block, framed]
  generalize ((manyWords gr sev fr there).length.toUInt8 :: (_root_.words (manyWords gr sev fr there) ++ if there = [] then size4 0 else [])) = hd at *
  generalize (if there = [] then 0 else s.co + 4 * s.th) = n at *
  obtain ⟨p1, N1, p2, p4, p5⟩ := two_part hM hd room (by omega) (r := cOL) (n := n) (by decide) (by omega) (if s.mi = 0 then 4 else 24) []
  generalize hB : len (s.b ++ hd) - len s.b = B at *
  have bk4 : (B + n).toNat = hd.length + n.toNat := by rw [UInt64.toNat_add, p1]; omega
  have fs := S.fits
  have S5 : Same J.T J.n J.pre.length J.y J.said { s with ph := if s.mi = 0 then 4 else 24, e := [], o := cp cOL B n (cp (bODY + len s.b) 0 B s.o), b := s.b ++ hd } :=
    ⟨⟨⟨by show (if s.mi = 0 then (4 : UInt64) else 24).toNat < _; split <;> decide, fs.small.lf, fs.small.a, fs.small.ni, fs.small.ne, fs.small.ng, fs.small.g0, fs.small.cu, fs.small.mi, fs.small.th, fs.small.co, fs.small.st⟩, fs.words, Nat.zero_le _⟩, S.at_, S.ends, S.g0, S.low⟩
  have hs5 : Said N1 { s with ph := if s.mi = 0 then 4 else 24, e := [], o := cp cOL B n (cp (bODY + len s.b) 0 B s.o), b := s.b ++ hd } (J.said ++ ms) := said_low hs rfl fun a ha => p5 a (by omega)
  have hq : slice N1 0 (B + n).toNat = block (manyWords gr sev fr there) (filesThere there) [] := by rw [bk4, p4, Q0]
  have hn : (B + n).toNat ≤ 0x100000 := by rw [bk4]; omega
  by_cases m : s.mi = 0
  · rw [if_pos m] at K
    have ms0 := m0 m; subst ms0; rw [List.append_nil] at hs5
    exact run_4q hP k (by rw [kg]; cases gr <;> decide) (.inr (.inl pl)) hx S5 p2 (by omega) hs5 (if_pos m) hq hn (by rw [pl]; exact G) _ hm K
  · rw [if_neg m] at K
    exact run_24 hP k kg pl hx S5 p2 (by omega) hs5 pot (if_neg m) lt hq hn G (fun h => sm (t0.1 h)) _ hm (by simp only [t0]; exact K)
end Call
