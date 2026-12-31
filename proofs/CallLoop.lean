-- SPDX-License-Identifier: GPL-2.0-only
import CallNames
/-! # nano/next/call.lean: the loop over the files of a tool -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- what `call` keeps of the files so far; it is not disturbed by a file that is only half there, or by other numbers -/
structure Keeps (h k : UInt64) (I : List (Text × Text) → C → Mem → Prop) : Prop where
  stay : ∀ {l s N s' N'}, I l s N → s'.ne = s.ne → s'.th = s.th → s'.co = s.co → s'.st = s.st → s'.e = s.e → (∀ i, 0x400000 ≤ i → i < 0x800000 → i < (target h k s).toNat ∨ (target h k s).toNat + 900000 ≤ i → N' i = N i) → I l s' N'
  place : ∀ {l s N}, I l s N → 0x400000 ≤ (target h k s).toNat ∧ (target h k s).toNat + 900000 ≤ 0x800000
/-- the start of `call` after a file has come -/
def Came (J : Job) (D : Disk) (fr : List Text) (P : Nat → Text → Option Text) (R : Bool → End → Prop) (h : UInt64) (names : List Text) (lf0 : Nat) (I : List (Text × Text) → C → Mem → Prop) : Prop :=
  ∀ ps nm rest f, names = ps ++ nm :: rest → Prompt.file D nm = .ok f → f.length ≤ 900000 → ∀ x e M (s : C), Seg x wORDS e J.T → Mid J (Prompt.file D) 9 fr ps (lf0 - (Shell.look + 9 * f.length)) M s 0 M → Shell.look + 9 * f.length ≤ lf0 → s.o = [] → s.b = [] → s.ph = h → s.cu.toNat = 64 + posOf J (fr ++ ps) →
    I (thereOf (Prompt.file D) ps) s M → slice M (target h (letter J.n) s).toNat f.length = f → m x = event x e 1 (UInt64.ofNat f.length) (lastOf f).toUInt64 h (about x (wORDS + s.a) e) s →
    (∀ x' e' M' (s' : C) j N, Seg x' wORDS e' J.T → Mid J (Prompt.file D) 9 fr (ps ++ [nm]) lf0 M' s' j N → I (thereOf (Prompt.file D) ps ++ [(nm, f)]) s' N → s'.cu = s.cu → m x' = follow x' e' s'.ni h (about x' (wORDS + s'.a) e') s' → Goes D P J.T R false x' M') → Goes D P J.T R false x M
/-- **one file is asked for**: it comes, or there is a message; `cont`: then -/
theorem ask_one {D P R} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {J : Job} (k : J.Ok) {fr names bk : List Text} (am : J.args = fr ++ (names ++ bk)) {h : UInt64} (hh : h = 3 ∨ h = 5) {lf0 : Nat} {I : List (Text × Text) → C → Mem → Prop} (K : Keeps h (letter J.n) I)
    (mu : lf0 < workOf (Prompt.file D) 9 names → R false .much) (came : Came J D fr P R h names lf0 I) {rest ps : List Text} {nm : Text} (hn : names = ps ++ nm :: rest) {x e i M} {s : C} {j N} (hx : Seg x wORDS e J.T) (md : Mid J (Prompt.file D) 9 fr ps lf0 M s j N) (hI : I (thereOf (Prompt.file D) ps) s N) (hi : i.toNat = 64 + posOf J (fr ++ ps))
    (hm : m x = file x e i (target h (letter J.n) s) 0 h s)
    (cont : ∀ x' e' M' (s' : C) j N, Seg x' wORDS e' J.T → Mid J (Prompt.file D) 9 fr (ps ++ [nm]) lf0 M' s' j N → I (thereOf (Prompt.file D) (ps ++ [nm])) s' N → s'.cu = i → m x' = follow x' e' s'.ni h (about x' (wORDS + s'.a) e') s' → Goes D P J.T R false x' M') : Goes D P J.T R false x M := by
  have am1 : J.args = (fr ++ ps) ++ nm :: (rest ++ bk) := by rw [am, hn]; simp
  have am2 : J.args = (fr ++ (ps ++ [nm])) ++ (rest ++ bk) := by rw [am, hn]; simp
  have T6 := md.same.fits.words
  have y6 : J.y ≤ 60000 := by have := k.ends; omega
  have ple := pos_le k am2
  have pnm : posOf J (fr ++ (ps ++ [nm])) = posOf J (fr ++ ps) + (nm.length + 1) := by rw [← List.append_assoc, pos_app J (fr ++ ps)]; simp [Shell.size]
  have rd : Reads h := by rcases hh with rfl | rfl; exact .inr (.inl rfl); exact .inr (.inr (.inl rfl))
  have f9 : factor h = 9 := by rcases hh with rfl | rfl <;> rfl
  have h32 : h.toNat < 2 ^ 32 := by rcases hh with rfl | rfl <;> decide
  obtain ⟨pl1, pl2⟩ := K.place hI
  have hf := file_reads D nm
  have wn : ∀ {c}, workOf (Prompt.file D) 9 (ps ++ [nm]) = workOf (Prompt.file D) 9 ps + c → s.lf.toNat < c → R false .much := fun {c} q z => by
    refine mu ?_; rw [show names = (ps ++ [nm]) ++ rest by rw [hn]; simp, work_app, q]; have := md.lf; omega
  have lk : Shell.look = 65536 := rfl
  have cu32 : i.toNat < 2 ^ 32 := by omega
  -- what stays when a file, or a part of one, is put to its place
  have sd : ∀ {n M'} {s' : C}, Kept (target h (letter J.n) s).toNat n N M' → n ≤ 900000 → s'.ng = s.ng → Said M' s' (J.said ++ (missingOf (Prompt.file D) ps).flatten) := fun K' q hs => md.said.kept K' (by have := md.pot.1; have := md.pot.2; omega) (.inr (by omega)) hs
  have ip : ∀ {n M'}, Kept (target h (letter J.n) s).toNat n N M' → Inp J.inp M' s.ni := fun K' => by
    have a := md.inp; unfold Inp at a ⊢; split at a
    · exact a
    · rename_i t q; exact ⟨a.1, by rw [K'.slice iNP.toNat _ (by decide) (by have := k.small _ q; show 0x300000 + _ ≤ _; omega) (.inl (by have := k.small _ q; show 0x300000 + _ ≤ _; omega))]; exact a.2⟩
  have S1 : ∀ lf : UInt64, lf.toNat ≤ s.lf.toNat → Same J.T J.n J.pre.length J.y J.said { s with ph := h, lf := lf, cu := i, o := [], b := [] } := fun lf hl =>
    ⟨md.same.fits.other [] [] h32 (by have := md.same.fits.small.lf; omega) cu32, md.same.at_, md.same.ends, md.same.g0, ⟨by have := md.same.low.1; show _ + 80 * lf.toNat ≤ _; omega, md.same.low.2⟩⟩
  refine file_ok hx md.same.fits md.made (by have := md.few; omega) G short (0 : Fin 3) (word_at k am1 hx hi).1 (by have := md.room; omega) ⟨by omega, pl2⟩ rd hm ?_ ?_ ?_ ?_
  · intro q
    cases hD : Prompt.file D nm with
    | ok f => exact wn (work_ok hD ps) (by omega)
    | error w => exact wn (work_no hD ps) q
  · intro f h1 h2 q; rw [f9] at q; exact wn (work_ok (hf.2.1 f h1 h2) ps) q
  · intro x' e' M' f lf z h1 h2 a1 a2 a3 a4 a5 a6
    rw [f9] at a3
    have hD := hf.2.1 f h1 h2
    have l0 := md.lf
    refine came ps nm rest f hn hD h2 x' e' M' _ a1 ⟨S1 lf (by omega), Made.none M' _ rfl rfl, by decide, by show 0 ≤ _; omega, ip a4, by show lf.toNat + _ = _; omega, md.mi, sd a4 h2 rfl, md.pot.mono (Nat.le_refl _) (by show lf.toNat ≤ _; omega) md.pot.2⟩ (by omega) rfl rfl rfl hi (K.stay hI rfl rfl rfl rfl rfl (fun i i1 i2 i3 => a4 i (by omega) (by omega) (by omega))) a5 a6 ?_
    intro x'' e'' M'' s'' j'' N'' b1 b2 b3 b4 b5
    exact cont x'' e'' M'' s'' j'' N'' b1 b2 (by rw [(there_ok hD ps).1]; exact b3) b4 b5
  · intro x' e' M' k' n l lf h1 h2 a1 a3 a4 a6
    obtain ⟨why, w1, w2⟩ := why_ok D nm nm k' h1 h2
    have pp := md.pot
    simp only [List.length_append] at pp
    have := pp.1; have := pp.2; have mi := md.mi
    have mc := count_all (Prompt.file D) ps; have wg := work_ge (Prompt.file D) 9 ps; have l0 := md.lf; have sz := size_ge (J.n :: (fr ++ ps))
    have psz : ps.length ≤ 60000 := by unfold posOf at this; simp only [List.length_cons, List.length_append] at sz; omega
    obtain ⟨u, o, b, N', e1, e2, e3, e4, e5, e6⟩ := lacks_ok (S1 lf (by omega)) rfl rfl (sd a4 (Nat.le_refl _) rfl) (((word_at k am1 a1 (u := i) hi).1).seg a1.1) (by omega) (by show s.mi.toNat + 1 < _; rw [mi]; omega) (by omega) k'
    have N8 : ∀ i, 0x400000 ≤ i → i < 0x800000 → i < (target h (letter J.n) s).toNat ∨ (target h (letter J.n) s).toNat + 900000 ≤ i → N' i = N i := fun i i1 i2 i3 => by rw [e6 i i2]; exact a4 i (by omega) (by omega) i3
    have ip' : Inp J.inp N' s.ni := by
      have a := ip a4; unfold Inp at a ⊢; split at a
      · exact a
      · rename_i t q; exact ⟨a.1, by rw [Base.slice_congr (fun i i1 i2 => e6 i (by have := k.small _ q; have : iNP.toNat = 0x300000 := rfl; omega))]; exact a.2⟩
    have no := there_no w1 ps
    have L := sayT_len (Fin.castLE (by decide) k' : Fin 11); have L : (sayT k'.val).length ≤ 70 := L
    refine cont x' e' M' _ 1 N' a1 ⟨e5, e3, by decide, by show b.length ≤ _; omega, ip', ?_, ?_, ?_, ?_⟩ (by rw [no.1]; exact K.stay hI rfl rfl rfl rfl rfl N8) rfl ((a6.trans (event_35 hh rfl k')).trans (by rw [e1]))
    · show lf.toNat + _ = _; rw [work_no w1]; omega
    · show (s.mi + 1).toNat = _; rw [no.2, List.length_append, UInt64.toNat_add, mi]; show (_ + 1) % _ = _ + 1; omega
    · rw [no.2, List.flatten_append, show [nm ++ why ++ [10]].flatten = nm ++ why ++ [10] by simp, w2]; exact e4
    · rw [no.2, List.flatten_append, show [nm ++ why ++ [10]].flatten = nm ++ why ++ [10] by simp, w2]
      refine ⟨?_, by omega⟩
      show 65536 * _ + 80 * lf.toNat ≤ _; simp only [List.length_append] at *; omega
/-- **the loop**: `came`: what happens with a file; `fin`: when there is none left -/
theorem loop_ok {D P R} (G : Gone R) (short : ∀ p, 254 < p.length → D p = none) {J : Job} (k : J.Ok) {fr names bk : List Text} (am : J.args = fr ++ (names ++ bk)) {h : UInt64} (hh : h = 3 ∨ h = 5) {lf0 : Nat} {I : List (Text × Text) → C → Mem → Prop} (K : Keeps h (letter J.n) I) (kg : ∀ x e a, Seg x wORDS e J.T → a.toNat = J.pre.length → kIND (about x (wORDS + a) e) = letter J.n ∧ (lST (about x (wORDS + a) e)).toNat = 64 + posOf J (fr ++ names))
    (mu : lf0 < workOf (Prompt.file D) 9 names → R false .much) (came : Came J D fr P R h names lf0 I)
    (fin : ∀ x e M (s : C) j N, Seg x wORDS e J.T → Mid J (Prompt.file D) 9 fr names lf0 M s j N → I (thereOf (Prompt.file D) names) s N → m x = finish x e s.ni h (about x (wORDS + s.a) e) s → Goes D P J.T R false x M) :
    ∀ (rest ps : List Text) (nm : Text), names = ps ++ nm :: rest → ∀ {x e i M} {s : C} {j N}, Seg x wORDS e J.T → Mid J (Prompt.file D) 9 fr ps lf0 M s j N → I (thereOf (Prompt.file D) ps) s N → i.toNat = 64 + posOf J (fr ++ ps) → m x = file x e i (target h (letter J.n) s) 0 h s → Goes D P J.T R false x M := by
  intro rest; induction rest with
  | nil =>
    intro ps nm hn x e i M s j N hx md hI hi hm
    refine ask_one G short k am hh K mu came hn hx md hI hi hm ?_
    intro x' e' M' s' j' N' hx' md' hI' hc hm'
    have q := (word_at k (a := fr ++ ps) (w := nm) (b := bk) (by rw [am, hn]; simp) hx' (u := s'.cu) (by rw [hc]; exact hi)).2
    have lt : ¬ past x' s'.cu < lST (about x' (wORDS + s'.a) e') := by rw [UInt64.lt_iff_toNat_lt, q, (kg x' e' s'.a hx' md'.same.at_).2, hn, List.append_assoc]; exact Nat.lt_irrefl _
    exact fin x' e' M' s' j' N' hx' (by rw [hn]; exact md') (by rw [hn]; exact hI') (hm'.trans ((follow_next hh).2 lt))
  | cons nm' rest ih =>
    intro ps nm hn x e i M s j N hx md hI hi hm
    refine ask_one G short k am hh K mu came hn hx md hI hi hm ?_
    intro x' e' M' s' j' N' hx' md' hI' hc hm'
    have q := (word_at k (a := fr ++ ps) (w := nm) (b := nm' :: rest ++ bk) (by rw [am, hn]; simp) hx' (u := s'.cu) (by rw [hc]; exact hi)).2
    rw [List.append_assoc] at q
    obtain ⟨g1, g2⟩ := kg x' e' s'.a hx' md'.same.at_
    have lt : past x' s'.cu < lST (about x' (wORDS + s'.a) e') := by
      rw [UInt64.lt_iff_toNat_lt, q, g2, hn, show fr ++ (ps ++ nm :: nm' :: rest) = (fr ++ (ps ++ [nm])) ++ (nm' :: rest) by simp, pos_app J (fr ++ (ps ++ [nm]))]; simp [Shell.size]; omega
    rw [(follow_next hh).1 lt, g1] at hm'
    exact ih (ps ++ [nm]) nm' (by rw [hn]; simp) hx' md' hI' q hm'
end Call
