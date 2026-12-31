-- SPDX-License-Identifier: GPL-2.0-only
import CallStart
/-! # nano/next/call.lean: all files of a tool are one input: cat expand nl od sort unexpand uniq -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- other numbers, and other bytes where files and outputs lie -/
theorem Mid.change {J fl c fr ps lf0 M s j N} (m : Mid J fl c fr ps lf0 M s j N) {s' : C} {j' N'} (h1 : s'.ph = s.ph) (h2 : s'.lf = s.lf) (h3 : s'.a = s.a) (h4 : s'.ni = s.ni) (h5 : s'.ng = s.ng) (h6 : s'.g0 = s.g0) (h7 : s'.cu = s.cu) (h8 : s'.mi = s.mi) (n1 : s'.ne.toNat < 2 ^ 32) (n2 : s'.th.toNat < 2 ^ 32) (n3 : s'.co.toNat < 2 ^ 32) (n4 : s'.st.toNat < 2 ^ 32)
    (e : s'.e.length ≤ 100000) (md : Made j' M s' N') (hj : j' ≤ 6) (hb : s'.b.length ≤ 0x40000) (keep : ∀ i, i < 0x400000 ∨ 0x800000 ≤ i → N' i = N i) (small : ∀ i, J.inp = some i → i.length ≤ 900000) : Mid J fl c fr ps lf0 M s' j' N' := by
  have f := m.same.fits
  refine ⟨⟨⟨⟨by rw [h1]; exact f.small.ph, by rw [h2]; exact f.small.lf, by rw [h3]; exact f.small.a, by rw [h4]; exact f.small.ni, n1, by rw [h5]; exact f.small.ng, by rw [h6]; exact f.small.g0, by rw [h7]; exact f.small.cu, by rw [h8]; exact f.small.mi, n2, n3, n4⟩, f.words, e⟩, by rw [h3]; exact m.same.at_, m.same.ends, by rw [h6]; exact m.same.g0, by rw [h2]; exact m.same.low⟩,
    md, hj, hb, ?_, by rw [h2]; exact m.lf, by rw [h8]; exact m.mi, ⟨by rw [h5]; exact m.said.ng, ?_⟩, by rw [h2]; exact m.pot⟩
  · have a := m.inp; rw [h4]; unfold Inp at a ⊢; split at a
    · exact a
    · rename_i t q; exact ⟨a.1, by rw [Base.slice_congr (fun i i1 i2 => keep i (.inl (by have := small _ q; have : iNP.toNat = 0x300000 := rfl; omega)))]; exact a.2⟩
  · rw [Base.slice_congr (a := mSG.toNat) (fun i i1 i2 => keep i (.inr i1))]; exact m.said.at_
/-- what a file adds to the input: for `sort` and `nl` each one ends a line -/
def adding (k : UInt64) (f : Text) : Text := if k = 108 ∨ k = 97 then Operands.whole f else f
def coll (k : UInt64) (l : List (Text × Text)) : Text := l.flatMap fun p => adding k p.2
theorem adding_len (k : UInt64) (f : Text) : (adding k f).length ≤ f.length + 1 := by unfold adding Operands.whole; split; split; omega; simp; omega
/-- the files so far lie one behind the other, if they are not too long -/
def Lies (k : UInt64) (l : List (Text × Text)) (s : C) (N : Mem) : Prop := s.th.toNat = l.length ∧ s.co.toNat = (coll k l).length ∧ s.e = [] ∧ ((coll k l).length ≤ 900000 → slice N cOL.toNat (coll k l).length = coll k l)
def Joined (k : UInt64) : Prop := k = 98 ∨ k = 99 ∨ k = 108 ∨ k = 97 ∨ k = 111 ∨ k = 102
theorem place_joined {k : UInt64} (hk : Joined k) (c t : UInt64) : (place k c t).toNat = 0x400000 + if 900000 < c.toNat then 0 else c.toNat := by
  have : place k c t = cOL + if 900000 < c then 0 else c := by unfold place; dsimp only; rw [if_neg (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [this, UInt64.toNat_add]; show (0x400000 + _) % _ = _
  by_cases q : 900000 < c.toNat
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_pos q]; rfl
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_neg q]; omega
theorem lies_keeps {k : UInt64} (hk : Joined k) : Keeps 3 k (Lies k) := by
  have t : ∀ s : C, (target 3 k s).toNat = 0x400000 + if 900000 < s.co.toNat then 0 else s.co.toNat := fun s => place_joined hk _ _
  refine ⟨fun {l s N s' N'} h _ e2 e3 _ e5 K => ⟨by rw [e2]; exact h.1, by rw [e3]; exact h.2.1, by rw [e5]; exact h.2.2.1, fun q => ?_⟩, fun {l s N} h => ?_⟩
  · rw [Base.slice_congr (a := cOL.toNat) (n := (coll k l).length) (fun i i1 i2 => K i i1 (by have : cOL.toNat = 0x400000 := rfl; omega) (.inl (by rw [t, h.2.1, if_neg (by omega)]; have : cOL.toNat = 0x400000 := rfl; omega)))]; exact h.2.2.2 q
  · rw [t]; split <;> omega
/-- all of it is less than the work that was paid for it -/
theorem coll_work (D : Disk) (k : UInt64) (ps : List Text) : (coll k (thereOf (Prompt.file D) ps)).length + (thereOf (Prompt.file D) ps).length ≤ workOf (Prompt.file D) 9 ps := by
  unfold workOf; generalize thereOf (Prompt.file D) ps = l
  have : ∀ l : List (Text × Text), (coll k l).length + l.length ≤ (l.map fun p => Shell.look + 9 * p.2.length).sum := by
    intro l; induction l with
    | nil => simp [coll]
    | cons p l ih => have a := adding_len k p.2; have lk : Shell.look = 65536 := rfl; simp only [coll, List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons] at *; omega
  have := this l; omega
theorem event_3 {x : List UInt8} {e n l : UInt64} {g : Buf} {s : C} (h : s.ph = 3) : event x e 1 n l 3 g s = follow x e s.ni 3 g (adds x (kIND g) n l s) := by unfold event; dsimp only; rw [h]; rfl
theorem adds_joined {x : List UInt8} {k n l : UInt64} {s : C} (hk : Joined k) : adds x k n l s = if (k = 108 ∨ k = 97) ∧ n ≠ 0 ∧ l ≠ 10 then { s with th := s.th + 1, co := s.co + n + 1, o := cp (bODY + len s.b) (place k s.co s.th + n) 1 s.o, b := put s.b 10 } else { s with th := s.th + 1, co := s.co + n } := by
  unfold adds; dsimp only; rw [if_neg (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  by_cases c : (k = 108 ∨ k = 97) ∧ n ≠ 0 ∧ l ≠ 10
  · rw [if_pos c, if_pos (by simpa [and_assoc] using c)]
  · rw [if_neg c, if_neg (by simpa [and_assoc] using c)]
theorem last_10 {f : Text} : (f ≠ [] ∧ lastOf f ≠ 10) ↔ ¬ (f = [] ∨ f.getLast? = some 10) := by
  rcases List.eq_nil_or_concat f with rfl | ⟨a, b, rfl⟩
  · simp
  · simp [lastOf]
/-- one file more, and what `call` puts behind it: nothing, or a newline -/
theorem lies_next {k : UInt64} {l : List (Text × Text)} {s s' : C} {N N' : Mem} (h : Lies k l s N) (nm : Text) {f ex : Text} (ad : adding k f = f ++ ex) (sl : (coll k l).length ≤ 900000 → slice N (0x400000 + (coll k l).length) f.length = f) (e1 : s'.th.toNat = l.length + 1) (e2 : s'.co.toNat = (coll k l).length + (f.length + ex.length)) (e3 : s'.e = [])
    (same : ∀ i, 0x400000 ≤ i → i < 0x400000 + (coll k l).length + f.length → (coll k l).length ≤ 900000 → N' i = N i) (new : (coll k l).length ≤ 900000 → slice N' (0x400000 + (coll k l).length + f.length) ex.length = ex) : Lies k (l ++ [(nm, f)]) s' N' := by
  have cl : coll k (l ++ [(nm, f)]) = coll k l ++ (f ++ ex) := by rw [← ad]; simp [coll]
  refine ⟨by rw [List.length_append]; exact e1, by rw [cl, List.length_append, List.length_append]; exact e2, e3, fun q => ?_⟩
  rw [cl, List.length_append, List.length_append] at q; rw [cl, List.length_append, List.length_append, show cOL.toNat = 0x400000 from rfl, Base.slice_append, Base.slice_append, new (by omega),
    Base.slice_congr (w := N) (w' := N') (a := 0x400000 + (coll k l).length) (n := f.length) (fun i i1 i2 => same i (by omega) (by omega) (by omega)), sl (by omega), Base.slice_congr (w := N) (w' := N') (a := 0x400000) (n := (coll k l).length) (fun i i1 i2 => same i i1 (by omega) (by omega))]
  rw [show slice N 0x400000 _ = _ from h.2.2.2 (by omega)]
theorem put_10 {M : Mem} {s : C} (ho : s.o = []) (hb : s.b = []) (t a b : UInt64) (h1 : 0x300000 ≤ t.toNat) (h2 : t.toNat + 1 ≤ 0xA00000) : Made 1 M { s with th := a, co := b, o := cp (bODY + len s.b) t 1 s.o, b := put s.b 10 } (write M t.toNat [10]) :=
  (Made.none M s ho hb).put t 1 [10] (by rw [hb]; decide) (by decide) rfl rfl (.inr (.inl ⟨h1, h2⟩))
/-- **a file is put behind the others** -/
theorem came_joined {D P R} {J : Job} (k : J.Ok) {fr names bk : List Text} (am : J.args = fr ++ (names ++ bk)) (hk : Joined (letter J.n)) (kg : ∀ x e a, Seg x wORDS e J.T → a.toNat = J.pre.length → kIND (about x (wORDS + a) e) = letter J.n) {lf0 : Nat} (l32 : lf0 < 2 ^ 32) : Came J D fr P R 3 names lf0 (Lies (letter J.n)) := by
  intro ps nm rest f hn hD hf x e M s hx md hl ho hb hph hcu hI sl hm go
  have w := coll_work D (letter J.n) (ps ++ [nm]); rw [work_ok hD ps, (there_ok hD ps).1] at w
  have ml := md.lf
  have hI' := hI; obtain ⟨i1, i2, i3, i4⟩ := hI
  have fn : (UInt64.ofNat f.length).toNat = f.length := by rw [UInt64.toNat_ofNat']; omega
  have cl : coll (letter J.n) (thereOf (Prompt.file D) ps ++ [(nm, f)]) = coll (letter J.n) (thereOf (Prompt.file D) ps) ++ adding (letter J.n) f := by simp [coll]
  rw [cl] at w; simp only [List.length_append, List.length_cons, List.length_nil] at w
  have tg : (target 3 (letter J.n) s).toNat = 0x400000 + if 900000 < s.co.toNat then 0 else s.co.toNat := place_joined hk _ _
  have fs := md.same.fits
  have th1 : (s.th + 1).toNat = (thereOf (Prompt.file D) ps).length + 1 := by rw [UInt64.toNat_add, i1]; show (_ + 1) % _ = _; omega
  have le : posOf J (fr ++ (ps ++ [nm])) ≤ 60000 := by
    have := pos_le k (a := fr ++ (ps ++ [nm])) (b := rest ++ bk) (by rw [am, hn]; simp); have := k.ends.2; have := fs.words; omega
  have lE : lf0 - (Shell.look + 9 * f.length) + (Shell.look + 9 * f.length) = lf0 := by omega
  rw [event_3 hph, kg x e s.a hx md.same.at_, adds_joined hk] at hm
  by_cases c : (letter J.n = 108 ∨ letter J.n = 97) ∧ UInt64.ofNat f.length ≠ 0 ∧ (lastOf f).toUInt64 ≠ 10
  · rw [if_pos c] at hm
    have c1 : f ≠ [] ∧ lastOf f ≠ 10 := ⟨fun q => c.2.1 (by rw [q]; rfl), fun q => c.2.2 (by rw [q]; rfl)⟩
    have ad : adding (letter J.n) f = f ++ [10] := by unfold adding Operands.whole; rw [if_pos c.1, if_neg (last_10.1 c1)]
    rw [ad] at cl w; simp only [List.length_append, List.length_cons, List.length_nil] at w
    have co1 : (s.co + UInt64.ofNat f.length + 1).toNat = (coll (letter J.n) (thereOf (Prompt.file D) ps)).length + (f.length + 1) := by
      rw [UInt64.toNat_add, UInt64.toNat_add, fn, i2]; show ((_ + _) % _ + 1) % _ = _; omega
    have at_ : (place (letter J.n) s.co s.th + UInt64.ofNat f.length).toNat = (target 3 (letter J.n) s).toNat + f.length := by
      rw [UInt64.toNat_add, fn, show place (letter J.n) s.co s.th = target 3 (letter J.n) s from rfl, tg]; split <;> omega
    have rg : 0x400000 ≤ (target 3 (letter J.n) s).toNat ∧ (target 3 (letter J.n) s).toNat ≤ 0x400000 + 900000 := by rw [tg]; split <;> omega
    have G := put_10 (M := M) ho hb (place (letter J.n) s.co s.th + UInt64.ofNat f.length) (s.th + 1) (s.co + UInt64.ofNat f.length + 1) (by omega) (by omega)
    have M1 := (md.change (s' := { s with th := s.th + 1, co := s.co + UInt64.ofNat f.length + 1, o := cp (bODY + len s.b) (place (letter J.n) s.co s.th + UInt64.ofNat f.length) 1 s.o, b := put s.b 10 }) rfl rfl rfl rfl rfl rfl rfl rfl fs.small.ne (by show (s.th + 1).toNat < _; omega) (by show (s.co + UInt64.ofNat f.length + 1).toNat < _; omega) fs.small.st fs.own G (by decide) (by rw [show (put s.b 10).length = s.b.length + 1 by simp [put_eq], hb]; decide)
      (fun i hi => Base.write_off _ _ _ _ (by rw [at_]; show ¬(_ ≤ i ∧ i < _ + 1); omega)) k.small).got hD le; rw [lE] at M1
    refine go x e M _ 1 _ hx M1 ?_ rfl hm
    have t0 : (coll (letter J.n) (thereOf (Prompt.file D) ps)).length ≤ 900000 → (target 3 (letter J.n) s).toNat = 0x400000 + (coll (letter J.n) (thereOf (Prompt.file D) ps)).length := fun q => by rw [tg, i2, if_neg (by omega)]
    refine lies_next hI' nm ad (fun q => by rw [← t0 q]; exact sl) th1 co1 i3 (fun i j1 j2 q => Base.write_off _ _ _ _ (by rw [at_, t0 q]; omega)) (fun q => ?_)
    rw [← t0 q, ← at_]; exact Base.slice_write _ _ [10]
  · rw [if_neg c] at hm
    have ad : adding (letter J.n) f = f := by
      unfold adding Operands.whole; split
      · rename_i c1; rw [if_pos (Decidable.byContradiction fun q => c ⟨c1, by
          have := last_10.2 q; exact ⟨fun z => this.1 (List.length_eq_zero_iff.1 (by rw [← fn, z]; rfl)), fun z => this.2 ((eqn _ 10 (by decide)).mp z)⟩⟩)]
      · rfl
    rw [ad] at cl w
    have co1 : (s.co + UInt64.ofNat f.length).toNat = (coll (letter J.n) (thereOf (Prompt.file D) ps)).length + f.length := by rw [UInt64.toNat_add, fn, i2]; omega
    have M1 := (md.change (s' := { s with th := s.th + 1, co := s.co + UInt64.ofNat f.length }) rfl rfl rfl rfl rfl rfl rfl rfl fs.small.ne (by show (s.th + 1).toNat < _; omega) (by show (s.co + UInt64.ofNat f.length).toNat < _; omega) fs.small.st fs.own (md.made.same rfl rfl) (by decide) md.room (fun _ _ => rfl) k.small).got hD le; rw [lE] at M1
    refine go x e M _ 0 M hx M1 ?_ rfl hm
    have t0 : (coll (letter J.n) (thereOf (Prompt.file D) ps)).length ≤ 900000 → (target 3 (letter J.n) s).toNat = 0x400000 + (coll (letter J.n) (thereOf (Prompt.file D) ps)).length := fun q => by rw [tg, i2, if_neg (by omega)]
    exact lies_next hI' nm (ad.trans (List.append_nil f).symm) (fun q => by rw [← t0 q]; exact sl) th1 co1 i3 (fun _ _ _ _ => rfl) (fun _ => rfl)
end Call
