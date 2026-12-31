-- SPDX-License-Identifier: GPL-2.0-only
import CallPieces
/-! # nano/next/call.lean: the tools that run once for each file: asa cksum cut fold head hex iconv sha256sum strings tail -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- the outputs -/
def outs (t : Tool) (opts : List Text) (l : List (Text × Text)) : List (Text × Text) := l.map fun p => (p.1, (t opts [] p.2).2)
/-- the specification for them -/
def eachGave (t : Tool) (c : UInt64) (bad : UInt8) (fl : Text → Except Text Text) (opts names : List Text) (inp : Option Text) : Gave :=
  if 250 < opts.length then Operands.tooMany else if Operands.dashed names then Operands.no "no name may begin with - here: write /NAME, or < FILE for the input" else
  if names = [] then (match inp with | some i => if c = 115 ∧ (t opts [] i).1 = 0 then ⟨0, (t opts [] i).2.dropLast ++ txt "  -\n", [], 0⟩ else Operands.ofPair (t opts [] i) 0 | none => Operands.no "an input is wanted: a file, or |") else
  if (t opts [] []).1 ≠ 0 ∨ 900000 < (t opts [] []).2.length then Operands.ofPair (t opts [] []) 0 else
  ⟨if missingOf fl names = [] then 0 else bad, pieces c (decide (1 < names.length)) (outs t opts (thereOf fl names)) true, (missingOf fl names).flatten, workOf fl 9 names⟩
theorem pieces_e (sev : Bool) (l : List (Text × Text)) : ∀ fst, pieces 101 sev l fst = l.flatMap (·.2) := by
  induction l with
  | nil => intro _; rfl
  | cons p l ih => intro fst; rw [pieces, ih]; unfold piece; rw [if_neg (fun q => absurd q.1 (by decide)), if_neg (by decide)]; rfl
theorem pieces_t (sev : Bool) (l : List (Text × Text)) : ∀ fst, pieces 116 sev l fst = Operands.title sev l fst := by
  induction l with
  | nil => intro _; rfl
  | cons p l ih => intro fst; rw [pieces, ih, Operands.title]; unfold piece; cases sev <;> simp
theorem pieces_n {c : UInt64} (hc : c = 110 ∨ c = 115) (sev : Bool) (l : List (Text × Text)) : ∀ fst, pieces c sev l fst = l.flatMap fun (n, o) => o.dropLast ++ gapOf c ++ n ++ [10] := by
  induction l with
  | nil => intro _; rfl
  | cons p l ih => intro fst; rw [pieces, ih]; unfold piece; rw [if_neg (fun q => by rcases hc with h | h <;> rw [h] at q <;> exact absurd q.1 (by decide)), if_pos hc]; simp
theorem exit_acc {T n : Text} {a y : Nat} {said ms : Text} {s : C} (S : Same T n a y said s) {M N : Mem} {j} (h : Made j M s N) (hj : j ≤ 10) (hb : s.b.length ≤ 0x80000) (hs : Said N s (said ++ ms)) (pot : Pot (said ++ ms).length s.lf.toNat y) {st : UInt8} (hst : s.st = st.toUInt64) {out : Text} (A : Acc s N out) (work : Nat) :
    Exit T n a y said (lim n ⟨st, out, ms, work⟩) M s j N := by
  refine ⟨S.fits, h, hj, hb, S.at_, S.ends, S.g0, S.low, ?_⟩
  rcases A with ⟨q, b, c⟩ | ⟨q, b⟩ <;> unfold lim
  · rw [if_pos (by exact q)]; exact .inl ⟨b, q, c, hst, hs, pot⟩
  · rw [if_neg (by exact Nat.not_le.2 q)]; exact .inr ⟨b, rfl, rfl, List.append_assoc _ _ _, ms, hs⟩
/-- an event: the records are done, and only `t .. t + n` was written since -/
theorem Mid.over {J fl c fr ps lf0 M s j N} (m : Mid J fl c fr ps lf0 M s j N) {t n M'} (K : Kept t n N M') (ht : 0x400000 ≤ t ∧ t + n ≤ 0x800000 ∨ n = 0 ∧ t = 0) (small : ∀ i, J.inp = some i → i.length ≤ 900000) {ph : UInt64} (hp : ph.toNat < 2 ^ 32) : Mid J fl c fr ps lf0 M' { s with ph := ph, o := [], b := [] } 0 M' := by
  have p := m.pot
  refine ⟨m.same.other [] [] hp m.same.fits.small.cu, Made.none M' _ rfl rfl, by decide, Nat.zero_le _, ?_, m.lf, m.mi, m.said.kept K (by have := p.1; have := p.2; omega) (.inr (by omega)) rfl, p⟩
  have a := m.inp; unfold Inp at a ⊢; split at a
  · exact a
  · rename_i i q; exact ⟨a.1, by have := small _ q; have i3 : iNP.toNat = 0x300000 := rfl; rw [K.slice _ _ (by decide) (by omega) (by omega)]; exact a.2⟩
theorem event_5 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 5) : event x e 1 n l 5 g s = runs x e (pROG g) (fROM g) (if kIND g = 119 then fROM g else oWN g) cOL n 6 0 s := by
  unfold event; dsimp only; rw [h]; simp only [show ((5 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, show ((1 : UInt64) == 1) = true from rfl, Bool.false_eq_true, if_false, if_true, beq_iff_eq]
theorem event_6 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 6) : event x e 1 n l 6 g s = follow x e s.ni 5 g (part x n (e + l4 x 60) g s) ∧ event x e 0 n l 6 g s = follow x e s.ni 5 g { s with ne := s.ne + 900001, th := s.th + 1 } := by
  constructor <;> (unfold event; dsimp only; rw [h]; simp only [show ((6 : UInt64) == 9) = false from rfl, show ((1 : UInt64) == 6) = false from rfl, show ((0 : UInt64) == 6) = false from rfl, show ((6 : UInt64) == 0) = false from rfl, show ((6 : UInt64) == 1) = false from rfl, show ((6 : UInt64) == 7) = false from rfl, show ((6 : UInt64) == 3) = false from rfl, show ((6 : UInt64) == 5) = false from rfl, show ((6 : UInt64) == 8) = false from rfl, show ((6 : UInt64) == 6) = true from rfl, show ((1 : UInt64) == 1) = true from rfl, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, if_true])
/-- the outputs of the files so far -/
def Grows (c : UInt64) (sev : Bool) (t : Tool) (opts : List Text) (l : List (Text × Text)) (s : C) (N : Mem) : Prop := s.th.toNat = l.length ∧ s.e = [] ∧ s.ne.toNat ≤ l.length * 960100 ∧ Acc s N (pieces c sev (outs t opts l) true)
theorem grows_keeps (k c : UInt64) (sev t opts) : Keeps 5 k (Grows c sev t opts) :=
  ⟨fun {l s N s' N'} ⟨a, b, d, e⟩ e1 e2 _ _ e5 K => ⟨by rw [e2]; exact a, by rw [e5]; exact b, by rw [e1]; exact d, e.same e1 (fun i i1 i2 => K i (by omega) (by omega) (.inr (by show 0x400000 + 900000 ≤ i; omega)))⟩, fun _ => by show 0x400000 ≤ 0x400000 ∧ 0x400000 + 900000 ≤ 0x800000; omega⟩
theorem coded {t : Tool} {n : Text} {ws : List Text} {f : Text} (pl : placeOf n = 102) (G : Gives n t (front 0 ws 0 ++ f) ws [] f) : ∃ st, prog (progOf n) (front 0 ws 0 ++ f) = st :: (t ws [] f).2 := by
  obtain ⟨a, b⟩ := G; rw [pl] at b
  cases h : prog (progOf n) (front 0 ws 0 ++ f) with
  | nil => exact absurd h a
  | cons st o => rw [h] at b; exact ⟨st, by rw [← b]; rfl⟩
/-- **a file has come and has its run** -/
theorem came_each {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) (pl : placeOf J.n = 102) (hc : Each (letter J.n)) {l : List (UInt8 × Text)} {ops fr names bk : List Text} (S' : Set' J l ops fr names bk) {t : Tool} (nl : names.length ≤ 60000) (gv : ∀ i : Text, i.length ≤ 900000 → Gives J.n t (front 0 (optsOf J.n J.args ops) 0 ++ i) (optsOf J.n J.args ops) [] i)
    (ne : letter J.n = 110 ∨ letter J.n = 115 → ∀ i, (t (optsOf J.n J.args ops) [] i).2 ≠ []) {lf0 : Nat} (lb : lf0 ≤ 120000000) : Came J D fr P R 5 names lf0 (Grows (letter J.n) (decide (1 < names.length)) t (optsOf J.n J.args ops)) := by
  intro ps nm rest f hn hD hf x e M s hx md hl ho hb hph hcu hI sl hm go
  have am := S'.args
  have am1 : J.args = (fr ++ ps) ++ nm :: (rest ++ bk) := by rw [am, hn]; simp
  have hT := md.same.fits.words
  have ol := opts_big k ops
  have os := opts_size k hT ops
  have pg := prog_nat k.known
  obtain ⟨i1, i2, i3, i4⟩ := hI
  have fn : (UInt64.ofNat f.length).toNat = f.length := by rw [UInt64.toNat_ofNat']; omega
  have le : posOf J (fr ++ (ps ++ [nm])) ≤ 60000 := by
    have := pos_le k (a := fr ++ (ps ++ [nm])) (b := rest ++ bk) (by rw [am, hn]; simp); have := k.ends.2; omega
  have lE : lf0 - (Shell.look + 9 * f.length) + (Shell.look + 9 * f.length) = lf0 := by omega
  have few : (thereOf (Prompt.file D) ps).length ≤ 2000 := by
    have a : ps.length * 65536 ≤ workOf (Prompt.file D) 9 ps := work_ge (Prompt.file D) 9 ps; have b := count_all (Prompt.file D) ps; have c := md.lf; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx md.same.at_
  have n119 : letter J.n ≠ 119 := by rcases hc with h | h | h | h <;> rw [h] <;> decide
  rw [event_5 hph, g1, if_neg n119, g4] at hm
  have cu32 := md.same.fits.small.cu
  have w1 := word_at k am1 hx (u := s.cu) hcu
  have Lnm : nm.length ≤ 60000 := by have := pos_app J (fr ++ ps) [nm]; rw [List.append_assoc] at this; simp [Shell.size] at this; omega
  have there := (there_ok hD ps).1
  have oc : outs t (optsOf J.n J.args ops) (thereOf (Prompt.file D) ps ++ [(nm, f)]) = outs t (optsOf J.n J.args ops) (thereOf (Prompt.file D) ps) ++ [(nm, (t (optsOf J.n J.args ops) [] f).2)] := by simp [outs]
  have fst0 : decide (s.th = 0) = (true && (outs t (optsOf J.n J.args ops) (thereOf (Prompt.file D) ps)).isEmpty) := by
    rw [Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, List.isEmpty_iff, ← UInt64.toNat_inj, i1]; unfold outs; simp
  have Gf := gv f hf
  have ne' := fun q => ne q f
  generalize hopts : optsOf J.n J.args ops = opts at *
  obtain ⟨st, hr⟩ := coded pl Gf
  generalize hout : (t opts [] f).2 = o at *
  have ff : front 0 opts (UInt64.ofNat f.length).toNat ++ slice M cOL.toNat (UInt64.ofNat f.length).toNat = front 0 opts 0 ++ f := by
    rw [fn]; rw [show slice M cOL.toNat f.length = f from sl]; rfl
  refine runs_ok hx md.same.fits md.made (by have := md.few; omega) hP g9 ol os (r := cOL) (by decide) (by omega) (by have := md.room; omega) (by rw [pg]; have := prog_small _ k.known; omega) (by rw [pg]; exact k.own) (.inr (.inr (.inl rfl))) hm ?_ ?_
  · rw [ff, pg, hr]; intro x' e' M' h1 h2 h3 h4 h5 h6
    simp only [List.length_cons] at h1
    have mo := md.over (t := 0) (n := 0) (fun i a b _ => h4 i a b (.inr (Nat.zero_le _))) (.inr ⟨rfl, rfl⟩) k.small (ph := 6) (by decide)
    obtain ⟨a1, -, -, -, -, -, a7, -⟩ := S'.know x' e' s.a h2 md.same.at_
    have ac : Acc { s with ph := 6, o := [], b := [] } M' (pieces (letter J.n) (decide (1 < names.length)) (outs t opts (thereOf (Prompt.file D) ps)) true) := i4.same rfl (fun i _ _ => h4 i (by omega) (by omega) (.inr (by omega)))
    obtain ⟨ne1, o1, b1, N', p1, p2, p3, p4, p5, p6⟩ := part_ok (s := { s with ph := 6, o := [], b := [] }) (n := UInt64.ofNat (st :: o).length) (q := e' + l4 x' 60) hc a1 h2.1 (w1.1.shift hx h2) (by show s.cu ≠ 0; intro q; rw [q] at hcu; exact absurd hcu (by show 0 ≠ _; omega)) Lnm mo.made rfl ac h5 (by omega) (by rw [UInt64.toNat_ofNat', List.length_cons]; omega) ne' (by show s.ne.toNat + _ < _; omega)
    rw [(event_6 rfl).1] at h6
    have sev : decide (1 < mANY (about x' (wORDS + s.a) e')) = decide (1 < names.length) := by rw [a7]; exact decide_eq_decide.2 (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Iff.rfl)
    rw [sev] at p3
    have p3 := p3; rw [show decide (({ s with ph := 6, o := [], b := [] } : C).th = 0) = _ from fst0, ← pieces_snoc, ← oc] at p3
    rw [p1] at p2 p3 h6
    have th1 : (s.th + 1).toNat = (thereOf (Prompt.file D) ps).length + 1 := by rw [UInt64.toNat_add, i1]; show (_ + 1) % _ = _; omega
    have p5 : ne1.toNat ≤ s.ne.toNat + 960100 := p5
    have M1 := (mo.change (s' := { s with ph := 6, th := s.th + 1, ne := ne1, o := o1, b := b1 }) (j' := 2) (N' := N') rfl rfl rfl rfl rfl rfl rfl rfl (by show ne1.toNat < _; omega) (by show (s.th + 1).toNat < _; omega) md.same.fits.small.co md.same.fits.small.st md.same.fits.own p2 (by decide) (by show b1.length ≤ _; omega) (fun i hi => p4 i (by omega)) k.small).got hD le
    rw [lE] at M1
    refine go x' e' M' _ 2 N' h2 M1 ⟨by rw [List.length_append]; exact th1, i2, by show ne1.toNat ≤ _; rw [List.length_append]; show _ ≤ (_ + 1) * _; omega, p3⟩ rfl h6
  · rw [ff, pg, hr]; intro x' e' M' k' l' h1 h2 h3 h4
    simp only [List.length_cons] at h1
    have mo := md.over (t := 0) (n := 0) (fun i a b _ => h3 i a b (.inr (Nat.zero_le _))) (.inr ⟨rfl, rfl⟩) k.small (ph := 6) (by decide)
    rw [(event_6 rfl).2] at h4
    have ne1 : (s.ne + 900001).toNat = s.ne.toNat + 900001 := by rw [UInt64.toNat_add]; show (_ + 900001) % _ = _; omega
    have th1 : (s.th + 1).toNat = (thereOf (Prompt.file D) ps).length + 1 := by rw [UInt64.toNat_add, i1]; show (_ + 1) % _ = _; omega
    have M1 := (mo.change (s' := { s with ph := 6, o := [], b := [], ne := s.ne + 900001, th := s.th + 1 }) (N' := M') rfl rfl rfl rfl rfl rfl rfl rfl (by show (s.ne + 900001).toNat < _; omega) (by show (s.th + 1).toNat < _; omega) md.same.fits.small.co md.same.fits.small.st md.same.fits.own (Made.none M' _ rfl rfl) (by decide) (Nat.zero_le _) (fun i hi => rfl) k.small).got hD le
    rw [lE] at M1
    refine go x' e' M' _ 0 M' h2 M1 ⟨by rw [List.length_append]; exact th1, i2, by show (s.ne + 900001).toNat ≤ _; rw [List.length_append]; show _ ≤ (_ + 1) * _; omega, ?_⟩ rfl h4
    rw [oc, pieces_snoc]
    have := piece_ge (letter J.n) (decide (1 < names.length)) (true && (outs t opts (thereOf (Prompt.file D) ps)).isEmpty) nm o
    exact .inr ⟨by rw [List.length_append]; omega, by show 900000 < (s.ne + 900001).toNat; omega⟩
end Call
