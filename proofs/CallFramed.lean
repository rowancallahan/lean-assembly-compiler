-- SPDX-License-Identifier: GPL-2.0-only
import CallPairs
/-! # nano/next/call.lean: files that a program gets as they are, each with its length in front: cmp comm diff join paste, patch, grep sed -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
abbrev Framed (k : UInt64) : Prop := k = 103 ∨ k = 104 ∨ k = 117 ∨ k = 118 ∨ k = 112
def bytesOf (l : List (Text × Text)) : Nat := (l.map fun p => p.2.length).sum
/-- the files so far; for `grep` and `sed` also their names -/
def Frames (k : UInt64) (l : List (Text × Text)) (s : C) (N : Mem) : Prop := s.th.toNat = l.length ∧ l.length ≤ 2000 ∧ s.co.toNat = bytesOf l ∧ s.e = (if k = 103 ∨ k = 104 then _root_.words (l.map (·.1)) else []) ∧ (bytesOf l ≤ 900000 → slice N cOL.toNat (framed (l.map (·.2))).length = framed (l.map (·.2)))
theorem frames_len (l : List (Text × Text)) : (framed (l.map (·.2))).length = bytesOf l + 4 * l.length := by rw [framed_len, List.map_map, List.length_map]; rfl
theorem place_framed {k : UInt64} (hk : Framed k) {c t : UInt64} (ht : t.toNat ≤ 2000) : (place k c t).toNat = 0x400004 + (if 900000 < c.toNat then 0 else c.toNat) + 4 * t.toNat := by
  have : place k c t = cOL + 4 + (if 900000 < c then 0 else c) + 4 * t := by unfold place; dsimp only; rw [if_pos (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [this, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; show ((0x400004 + _) % _ + (4 * _) % _) % _ = _
  by_cases q : 900000 < c.toNat
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_pos q]; show ((0x400004 + 0) % _ + (4 * _) % _) % _ = _; omega
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; exact q), if_neg q]; omega
theorem frames_keeps {k : UInt64} (hk : Framed k) : Keeps 3 k (Frames k) := by
  refine ⟨fun {l s N s' N'} ⟨a, b, c, d, f⟩ _ e2 e3 _ e5 K => ⟨by rw [e2]; exact a, b, by rw [e3]; exact c, by rw [e5]; exact d, fun q => ?_⟩, fun {l s N} ⟨a, b, c, d, f⟩ => ?_⟩
  · have t : (target 3 k s).toNat = _ := place_framed hk (c := s.co) (t := s.th) (by omega)
    rw [Base.slice_congr (a := cOL.toNat) (n := (framed (l.map (·.2))).length) (fun i i1 i2 => K i i1 (by rw [frames_len] at i2; have : cOL.toNat = 0x400000 := rfl; omega) (.inl (by rw [t, c, a, if_neg (by omega)]; rw [frames_len] at i2; have : cOL.toNat = 0x400000 := rfl; omega)))]; exact f q
  · have t : (target 3 k s).toNat = _ := place_framed hk (c := s.co) (t := s.th) (by omega)
    rw [t]; split <;> omega
theorem adds_framed {x : List UInt8} {k n l : UInt64} {s : C} (hk : Framed k) : adds x k n l s = { s with th := s.th + 1, co := s.co + n, e := if k = 103 ∨ k = 104 then words (len' x) x s.cu (past x s.cu) s.e else s.e, o := cp (bODY + len s.b) (place k s.co s.th - 4) 4 s.o, b := app4 n s.b } := by
  unfold adds; dsimp only; rw [if_pos (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)]
  simp only [Bool.or_eq_true, beq_iff_eq]
theorem put_size {M : Mem} {s : C} (ho : s.o = []) (hb : s.b = []) (t n : UInt64) {th co : UInt64} {e : Text} (h1 : 0x300000 ≤ t.toNat) (h2 : t.toNat + 4 ≤ 0xA00000) : Made 1 M { s with th := th, co := co, e := e, o := cp (bODY + len s.b) t 4 s.o, b := app4 n s.b } (write M t.toNat (size4 n.toNat)) :=
  (Made.none M s ho hb).put t 4 (size4 n.toNat) (by rw [hb]; show (4 : Nat) ≤ _; decide) (show (4 : Nat) ≤ 4 from Nat.le_refl _) rfl (app4_eq _ _) (.inr (.inl ⟨h1, h2⟩))
/-- **a file is put behind the others, with its length in front** -/
theorem came_framed {D P R} {J : Job} (k : J.Ok) {fr names bk : List Text} (am : J.args = fr ++ (names ++ bk)) (hk : Framed (letter J.n)) (kg : ∀ x e a, Seg x wORDS e J.T → a.toNat = J.pre.length → kIND (about x (wORDS + a) e) = letter J.n) {lf0 : Nat} (lb : lf0 ≤ 120000000) : Came J D fr P R 3 names lf0 (Frames (letter J.n)) := by
  intro ps nm rest f hn hD hf x e M s hx md hl ho hb hph hcu hI sl hm go
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  have ml := md.lf
  have am1 : J.args = (fr ++ ps) ++ nm :: (rest ++ bk) := by rw [am, hn]; simp
  have there := (there_ok hD ps).1
  have fn : (UInt64.ofNat f.length).toNat = f.length := by rw [UInt64.toNat_ofNat']; omega
  have tg : (target 3 (letter J.n) s).toNat = _ := place_framed hk (c := s.co) (t := s.th) (by omega)
  have fs := md.same.fits
  have le : posOf J (fr ++ (ps ++ [nm])) ≤ 60000 := by
    have := pos_le k (a := fr ++ (ps ++ [nm])) (b := rest ++ bk) (by rw [am, hn]; simp); have := k.ends.2; have := fs.words; omega
  have lE : lf0 - (Shell.look + 9 * f.length) + (Shell.look + 9 * f.length) = lf0 := by omega
  have few : (thereOf (Prompt.file D) (ps ++ [nm])).length ≤ 1900 := by
    have a : (ps ++ [nm]).length * 65536 ≤ workOf (Prompt.file D) 9 (ps ++ [nm]) := work_ge (Prompt.file D) 9 _; have b := count_all (Prompt.file D) (ps ++ [nm]); rw [work_ok hD] at a; omega
  have bw := bytes_work (Prompt.file D) ps
  have bo : bytesOf (thereOf (Prompt.file D) ps) ≤ 20000000 := by unfold bytesOf; omega
  have bn : bytesOf (thereOf (Prompt.file D) ps ++ [(nm, f)]) = bytesOf (thereOf (Prompt.file D) ps) + f.length := by unfold bytesOf; simp
  have ln : (thereOf (Prompt.file D) ps ++ [(nm, f)]).length = (thereOf (Prompt.file D) ps).length + 1 := by simp
  have th1 : (s.th + 1).toNat = (thereOf (Prompt.file D) ps).length + 1 := by rw [UInt64.toNat_add, i1]; show (_ + 1) % _ = _; omega
  have co1 : (s.co + UInt64.ofNat f.length).toNat = bytesOf (thereOf (Prompt.file D) ps) + f.length := by rw [UInt64.toNat_add, fn, i3]; omega
  rw [event_3 hph, kg x e s.a hx md.same.at_, adds_framed hk] at hm
  have t4 : (place (letter J.n) s.co s.th - 4).toNat = (target 3 (letter J.n) s).toNat - 4 := by rw [sub_nat (by show 4 ≤ (target 3 (letter J.n) s).toNat; rw [tg]; omega)]; rfl
  have en : (if letter J.n = 103 ∨ letter J.n = 104 then words (len' x) x s.cu (past x s.cu) s.e else s.e) = if letter J.n = 103 ∨ letter J.n = 104 then _root_.words ((thereOf (Prompt.file D) ps ++ [(nm, f)]).map (·.1)) else [] := by
    by_cases c : letter J.n = 103 ∨ letter J.n = 104
    · rw [if_pos c, if_pos c, i4, if_pos c]
      have bw : Big nm := k.big nm (by rw [am1]; simp)
      have w := tape_at k am1 hx hcu; rw [codeW_cons, List.append_assoc, List.cons_append] at w
      have w := (past_word w bw).of_eq (show nm ++ [15] = codeW [nm] by rw [codeW_cons]; rfl)
      rw [words_eq w (fun u hu => by rw [List.mem_singleton.1 hu]; exact bw), List.map_append]; simp [_root_.words]
    · rw [if_neg c, if_neg c, i4, if_neg c]
  have el : (if letter J.n = 103 ∨ letter J.n = 104 then _root_.words ((thereOf (Prompt.file D) ps ++ [(nm, f)]).map (·.1)) else []).length ≤ 100000 := by
    split
    · have a := names_size (Prompt.file D) (ps ++ [nm]); have b := pos_app J fr (ps ++ [nm])
      rw [words_len, ← there, show ∀ q : List Text, Shell.size q = (q.map fun a => a.length + 1).sum from fun _ => rfl, List.map_map]
      have c : ∀ l : List (Text × Text), (l.map ((fun a => a.length + 1) ∘ fun p => p.1)).sum = (l.map fun p => p.1.length).sum + l.length := fun l => by induction l with | nil => rfl | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Function.comp]; omega
      rw [c]; omega
    · exact Nat.zero_le _
  rw [en] at hm
  have G := put_size (M := M) ho hb (place (letter J.n) s.co s.th - 4) (UInt64.ofNat f.length) (th := s.th + 1) (co := s.co + UInt64.ofNat f.length) (e := if letter J.n = 103 ∨ letter J.n = 104 then _root_.words ((thereOf (Prompt.file D) ps ++ [(nm, f)]).map (·.1)) else []) (by rw [t4, tg]; omega) (by rw [t4, tg]; split <;> omega)
  rw [fn] at G
  have z4 : (size4 f.length).length = 4 := rfl
  have M1 := (md.change (s' := { s with th := s.th + 1, co := s.co + UInt64.ofNat f.length, e := if letter J.n = 103 ∨ letter J.n = 104 then _root_.words ((thereOf (Prompt.file D) ps ++ [(nm, f)]).map (·.1)) else [], o := cp (bODY + len s.b) (place (letter J.n) s.co s.th - 4) 4 s.o, b := app4 (UInt64.ofNat f.length) s.b }) (j' := 1) rfl rfl rfl rfl rfl rfl rfl rfl fs.small.ne (by show (s.th + 1).toNat < _; omega) (by show (s.co + UInt64.ofNat f.length).toNat < _; omega) fs.small.st el G (by decide) (by rw [show (app4 (UInt64.ofNat f.length) s.b).length = (s.b ++ size4 (UInt64.ofNat f.length).toNat).length by rw [app4_eq], hb]; show (4 : Nat) ≤ _; decide)
    (fun i hi => Base.write_off _ _ _ _ (by rw [z4, t4, tg]; split <;> omega)) k.small).got hD le
  rw [lE] at M1
  refine go x e M _ 1 _ hx M1 ⟨by rw [ln]; exact th1, by rw [ln, ← ln, ← there]; omega, by rw [bn]; exact co1, rfl, fun q => ?_⟩ rfl hm
  rw [bn] at q
  have tg : (target 3 (letter J.n) s).toNat = 0x400004 + bytesOf (thereOf (Prompt.file D) ps) + 4 * (thereOf (Prompt.file D) ps).length := by rw [tg, i3, i1, if_neg (by omega)]
  have fr0 : framed ((thereOf (Prompt.file D) ps ++ [(nm, f)]).map (·.2)) = framed ((thereOf (Prompt.file D) ps).map (·.2)) ++ (size4 f.length ++ f) := by simp [framed]
  have L := frames_len (thereOf (Prompt.file D) ps)
  have c4 : cOL.toNat = 0x400000 := rfl
  have a4 : (place (letter J.n) s.co s.th - 4).toNat = 0x400000 + (framed ((thereOf (Prompt.file D) ps).map (·.2))).length := by rw [t4, tg, L]; omega
  rw [fr0, List.length_append, List.length_append, c4, Base.slice_append, Base.slice_append, a4, Base.slice_other _ _ _ _ _ (.inl (by omega)), Base.slice_write, Base.slice_other _ _ _ _ _ (.inr (by omega)), z4]
  rw [show slice M 0x400000 _ = _ from i5 (by omega), show 0x400000 + (framed ((thereOf (Prompt.file D) ps).map (·.2))).length + 4 = (target 3 (letter J.n) s).toNat by rw [tg, L]; omega, sl]
end Call
