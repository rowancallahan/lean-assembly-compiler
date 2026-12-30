-- SPDX-License-Identifier: GPL-2.0-only
import Finds
/-! # `find` in `drive`: all its directories -/
namespace Base
open Volumes (Volume)
open Tree (enc question Path one_ok)
/-- the places and cells that hold what `During` speaks of have not changed -/
theorem During.quiet {L M d st cmd lim C w c w' c'} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (h : During L M d st cmd lim C w c) (q : Quiet w c w' c') (q11 : c' 11 = c 11) (e : ∀ i, CACHE ≤ i → i < CACHE + 4194304 → w' i = w i) : During L M d st cmd lim C w' c' := by
  have hr := h.room
  refine ⟨h.fixed.stay K hv q, by rw [q.2 7 (by decide)]; exact h.long, h.room, ?_, by rw [q.2 9 (by decide)]; exact h.nine, by rw [q11]; exact h.most, h.rel.stay e⟩
  rw [slice_congr (w := w) fun i i1 i2 => q.1 i (.inr (by simp only [ST, FONT, EV] at *; omega))]; exact h.state
/-- before the next directory of `find`: `k` more may come, `room` bytes are left, `ls` are to be looked into, `done` is written -/
structure Walking (k room : Nat) (ls : List Text) (done : Text) (ca : UInt64) (w : Mem) (c : Cells) (v : List UInt8) : Prop where
  phase : c 4 = 18
  left : (c 26).toNat = k
  room : (c 27).toNat = room
  at' : (c 28).toNat = done.length
  long : (c 29).toNat = (enc ls).length
  work : c 10 = ca
  todo : slice w TOD (enc ls).length = enc ls
  done : slice w (EV + 1) done.length = done
  view : v = slice w TOD 256
/-- as `Off`, but the place of the path may have changed too -/
def Off' (t : Nat) (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop :=
  (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < PTH ∨ HED ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → i < CACHE → i < t ∨ t + 1048576 ≤ i → w' i = w i) ∧ ∀ i ∈ keep, c' i = c i
theorem Off'.trans {t a b c d e f} (h : Off' t a b c d) (h' : Off t c d e f) : Off' t a b e f := ⟨fun i h1 h2 h3 h4 h5 h6 h7 => (h'.1 i h1 h2 (h3.imp (fun h => Nat.lt_trans h (by decide)) id) h4 h5 h6 h7).trans (h.1 i h1 h2 h3 h4 h5 h6 h7), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem TXT_place : Place TXT := ⟨by decide, by decide⟩
/-- the next directory is looked at; then comes `tree` -/
theorem dirs_look {O L M st cmd lim n s c v C out k room p todo done ca} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (hr : Goes O n out s c v) (Dr : During L M s.drawn st cmd lim C s.mem c)
    (W : Walking k room (p :: todo) done ca s.mem c v) (hp : Path M.vols p) :
    ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ During L M s.drawn st cmd lim (lookAt O M lim p ca C).2.2 s2.mem c2 ∧ Off' TXT s.mem c s2.mem c2 ∧ Sees x c2 ∧ c2 10 = (lookAt O M lim p ca C).2.1 ∧
      slice s2.mem TXT ((seenText (lookAt O M lim p ca C).1).getD []).length = (seenText (lookAt O M lim p ca C).1).getD [] ∧
      Comes O m s2 (Drive.tree x (if (seenText (lookAt O M lim p ca C).1).isSome then 1 else 0) (UInt64.ofNat ((seenText (lookAt O M lim p ca C).1).getD []).length) []) out := by
  obtain ⟨H, hr⟩ := hr
  have np := hp.1.no.1; have pl := hp.2.1
  have ne : enc (p :: todo) = p ++ 10 :: enc todo := by simp [enc]
  have vl : v.length = 256 := by rw [W.view, slice_len]
  have S := seen_seg c v (by omega) 640 (by rw [vl]; rfl)
  have fu : v.length ≤ len' (seen c v) := by rw [len', seen_len]; omega
  obtain ⟨u1, -⟩ := Path.upto_eq 10 v _ _ _ _ S fu
  rw [show (10 : UInt8).toUInt64 = 10 from rfl, ← upto_same] at u1
  have e : v.takeWhile (· != 10) = p := by
    have e1 : v = p ++ 10 :: v.drop (p.length + 1) := by
      have w1 : v.take (p.length + 1) = p ++ [10] := by
        have h := W.todo; rw [ne] at h
        have h2 := congrArg (List.take (p.length + 1)) h
        rw [slice_take _ _ _ _ (by simp)] at h2; rw [W.view, slice_take _ _ _ _ (by omega), h2, List.take_append, List.take_of_length_le (by omega)]; simp
      have := List.take_append_drop (p.length + 1) v; rw [w1] at this; rw [List.append_assoc] at this; exact this.symm
    rw [e1, List.takeWhile_append_of_pos, List.takeWhile_cons, if_neg (by decide), List.append_nil]
    intro q hq; simp only [bne_iff_ne]; rintro rfl; exact np hq
  rw [m_dirs _ _ W.phase] at hr; dsimp only at hr
  generalize Drive.upto (len' (seen c v)) (seen c v) 10 384 640 = i at hr u1
  rw [e] at u1; have i1 := u1.le
  have ip : i - 384 = UInt64.ofNat p.length := UInt64.toNat_inj.1 (by
    rw [show UInt64.toNat 384 = 384 from rfl] at i1
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [show UInt64.toNat 384 = 384 from rfl]; omega)), show UInt64.toNat 384 = 384 from rfl]; simp; omega)
  have nlp : (UInt64.ofNat p.length).toNat = p.length := by simp; omega
  rw [ip, look_app, tXT_eq, tOD_eq, pTH_eq, cp_0] at hr
  have lD : low 0x1A00000 = TOD := rfl
  have lP : low 0x1310000 = PTH := rfl
  have a1 : low (UInt64.ofNat p.length) = p.length := by rw [low_of _ (by omega), nlp]
  have tp : slice s.mem TOD p.length = p := by
    have h := W.todo; rw [ne] at h; have h2 := congrArg (List.take p.length) h
    rw [slice_take _ _ _ _ (by simp)] at h2; rw [h2]; simp
  obtain ⟨H1, m1, hm1, g1⟩ := run_more (d := s.drawn) R.short (.cp 0x1A00000 0x1310000 (UInt64.ofNat p.length)) [] H ⟨⟨.inl (by rw [lP]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lD, lP, a1]; simp only [TOD, PTH, size] at *; omega⟩, trivial⟩ hr
  have ef : effect O (s.mem, c) [.cp 0x1A00000 0x1310000 (UInt64.ofNat p.length)] = (write s.mem PTH p, c) := by simp only [effect, Act.on, lD, lP, a1, tp]
  rw [ef] at H1 g1; dsimp only at H1 g1
  have g1 : Comes O m1 ⟨write s.mem PTH p, s.drawn⟩ (Drive.look (seen c v) (UInt64.ofNat p.length) 2 500000 0x1800000 []) out := g1
  have X : ∀ i, i < PTH ∨ PTH + 255 ≤ i → write s.mem PTH p i = s.mem i := fun i hi => write_off _ _ _ _ (by omega)
  have O1 : Off' TXT s.mem c (write s.mem PTH p) c := ⟨fun i _ _ i3 _ _ _ _ => X i (by simp only [PTH, HED] at *; omega), fun _ _ => rfl⟩
  have D1 : During L M s.drawn st cmd lim C (write s.mem PTH p) c := Dr.quiet K hv ⟨fun i hi => X i (by simp only [PTH, HED, SEC, FONT, EV] at *; omega), fun _ _ => rfl⟩ rfl fun i i1 _ => X i (by simp only [PTH, CACHE] at *; omega)
  have m5 : UInt64.toNat 500000 = 500000 := by simp only [UInt64.reduceToNat]
  have LK := look_ok (s := ⟨write s.mem PTH p, s.drawn⟩) (t := TXT) K R T hv TXT_place hcmd H1 D1 W.work (g_seen _ _ 31 (by decide)) pl (slice_write ..) 2 500000 0x1800000 rfl (by rw [m5]; omega) g1
  rcases LK with ⟨bad, -⟩ | ⟨-, m2, hm2, s2, c2, x, d2, H2, D2, O2, S2, c12, c13, c14, c15, an⟩
  · exact absurd bad (not_list hp)
  have O3 := O1.trans O2
  have g15 : Drive.g x 15 = 2 := by rw [S2 15 (by decide)]; exact c15
  rw [m5] at an
  generalize lookAt O M lim p ca C = r at an D2
  obtain ⟨r1, r2, r3⟩ := r
  cases r1 with
  | no =>
    have an : Comes O m2 s2 (Drive.fail x r2 []) out := an
    unfold Drive.fail at an; rw [if_pos (by rw [g15]; rfl), tree_app, ce_0] at an
    obtain ⟨H3, m3, hm3, g3⟩ := run_more (d := s2.drawn) R.short (.ce 10 r2) [] H2 ⟨⟨by show UInt64.toNat 10 < 48; decide, trivial⟩, trivial⟩ an
    have O4 : Off TXT s2.mem c2 (write s2.mem (CELLS + 80) (word r2)) (set c2 10 r2) := ⟨fun i _ i2 _ _ _ _ _ => write_off _ _ _ _ (by rw [word_len]; omega), fun i hi => set_other _ _ _ _ fun z => by rw [z] at hi; exact absurd hi (by decide)⟩
    have ef : effect O (s2.mem, c2) [.ce 10 r2] = (write s2.mem (CELLS + 80) (word r2), set c2 10 r2) := rfl
    rw [ef] at H3 g3; dsimp only at H3 g3
    exact ⟨m3, by omega, ⟨write s2.mem (CELLS + 80) (word r2), s2.drawn⟩, set c2 10 r2, x, d2, H3, D2.off K hv TXT_place O4 fun i i1 _ => write_off _ _ _ _ (by rw [word_len]; simp only [CACHE, CELLS] at *; omega), O3.trans O4,
      fun j hj => by rw [set_other _ _ _ _ fun z => by rw [z] at hj; exact absurd hj (by decide)]; exact S2 j hj, set_same .., rfl, g3⟩
  | big => 
    have an : (c2 10 = r2 ∧ Drive.g x 10 = r2) ∧ Comes O m2 s2 (Drive.big x []) out := an
    obtain ⟨⟨h10, -⟩, an⟩ := an
    unfold Drive.big at an; rw [if_neg (by rw [g15]; decide), if_neg (by rw [g15]; decide)] at an
    exact ⟨m2, by omega, s2, c2, x, d2, H2, D2, O3, S2, h10, rfl, an⟩
  | yes a =>
    have an : (c2 10 = r2 ∧ Drive.g x 10 = r2) ∧ if 500000 < a.length then Comes O m2 s2 (Drive.big x []) out else slice s2.mem TXT a.length = a ∧ Comes O m2 s2 (Drive.found x (UInt64.ofNat a.length) []) out := an
    obtain ⟨⟨h10, -⟩, an⟩ := an
    by_cases b : 500000 < a.length
    · rw [if_pos b] at an
      unfold Drive.big at an; rw [if_neg (by rw [g15]; decide), if_neg (by rw [g15]; decide)] at an
      have e : seenText (.yes a) = none := if_neg (by omega)
      dsimp only; rw [e]
      exact ⟨m2, by omega, s2, c2, x, d2, H2, D2, O3, S2, h10, rfl, an⟩
    · rw [if_neg b] at an
      unfold Drive.found at an; rw [if_neg (by rw [g15]; decide), if_neg (by rw [g15]; decide)] at an
      have e : seenText (.yes a) = some a := if_pos (by omega)
      dsimp only; rw [e]
      exact ⟨m2, by omega, s2, c2, x, d2, H2, D2, O3, S2, h10, an.1, an.2⟩
/-- the text is put behind the others, and the list to its place -/
theorem goOn_ok {O n s c v out} (R : Ours O) (a b done : List UInt8) (H : Holds s.mem c) (ho : slice s.mem OUT (a.length + 1 + b.length) = a ++ 0 :: b) (h28 : (c 28).toNat = done.length) (hd : slice s.mem (EV + 1) done.length = done)
    (la : a.length ≤ 501000) (lb : done.length + b.length ≤ 500058) (hr : Comes O n s (goOn (seen c v) c a.length b.length) out) :
    ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < EV ∨ EV + 1048576 ≤ i → i < TOD ∨ TOD + 1048576 ≤ i → s2.mem i = s.mem i) ∧
      (∀ i, i ∉ [0, 1, 4, 26, 27, 28, 29] → c2 i = c i) ∧ slice s2.mem (EV + 1) (done ++ b).length = done ++ b ∧ slice s2.mem TOD a.length = a ∧
      if a.length = 0 then Drive.g x 7 = c2 7 ∧ Comes O m s2 (if (c 32).toNat < (done ++ b).length then Drive.tell x 1 [] else Drive.came x (UInt64.ofNat (done ++ b).length) []) out else
        Goes O m out s2 c2 (slice s2.mem TOD 256) ∧ c2 4 = 18 ∧ c2 26 = c 26 - 1 ∧ (c2 27).toNat = (c 27).toNat - b.length ∧ (c2 28).toNat = (done ++ b).length ∧ (c2 29).toNat = a.length := by
  have na : (UInt64.ofNat a.length).toNat = a.length := by simp; omega
  have nb : (UInt64.ofNat b.length).toNat = b.length := by simp; omega
  have A : c 28 + UInt64.ofNat b.length = UInt64.ofNat (done ++ b).length := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, h28, nb, List.length_append]; simp)
  have nA : (UInt64.ofNat (done ++ b).length).toNat = done.length + b.length := by rw [List.length_append]; simp; omega
  unfold goOn at hr; dsimp only at hr
  rw [A] at hr
  have lO : low 0x200000 = OUT := rfl
  have lD : low 0x1A00000 = TOD := rfl
  have a1 : low (UInt64.ofNat a.length) = a.length := by rw [low_of _ (by omega), na]
  have b1 : low (UInt64.ofNat b.length) = b.length := by rw [low_of _ (by omega), nb]
  have s1 : (0x200000 + UInt64.ofNat a.length + 1).toNat = OUT + (a.length + 1) := by
    rw [UInt64.toNat_add, UInt64.toNat_add, na, show UInt64.toNat 0x200000 = 2097152 by decide, show UInt64.toNat 1 = 1 from rfl]; simp only [OUT]; omega
  have s2 : (0x1500000 + 1 + c 28).toNat = EV + 1 + done.length := by
    rw [UInt64.toNat_add, h28, show UInt64.toNat (0x1500000 + 1) = 22020097 by decide]; simp only [EV]; omega
  have p1 : low (0x200000 + UInt64.ofNat a.length + 1) = OUT + (a.length + 1) := by rw [low_of _ (by rw [s1]; simp only [OUT]; omega), s1]
  have p2 : low (0x1500000 + 1 + c 28) = EV + 1 + done.length := by rw [low_of _ (by rw [s2]; simp only [EV]; omega), s2]
  have oa : slice s.mem OUT a.length = a := by have := congrArg (List.take a.length) ho; rw [slice_take _ _ _ _ (by omega)] at this; simpa using this
  have ob : slice s.mem (OUT + (a.length + 1)) b.length = b := by
    have := congrArg (List.drop (a.length + 1)) ho; rw [slice_drop _ _ _ _ (by omega), show a.length + 1 + b.length - (a.length + 1) = b.length by omega] at this; rw [this]
    rw [show a ++ 0 :: b = (a ++ [0]) ++ b by simp]; exact List.drop_left' (by simp)
  have wl := word_len
  generalize hw : write (write (write s.mem TOD a) (EV + 1 + done.length) b) (CELLS + 224) (word (UInt64.ofNat (done ++ b).length)) = w3
  have e3 : ∀ l, effect O (s.mem, c) (.cp 0x200000 0x1A00000 (UInt64.ofNat a.length) :: .cp (0x200000 + UInt64.ofNat a.length + 1) (0x1500000 + 1 + c 28) (UInt64.ofNat b.length) :: .ce 28 (UInt64.ofNat (done ++ b).length) :: l) = effect O (w3, set c 28 (UInt64.ofNat (done ++ b).length)) l := fun l => by
    simp only [effect, Act.on, lO, lD, a1, b1, p1, p2, oa]
    rw [slice_other _ _ _ _ _ (.inl (by simp only [OUT, TOD]; omega)), ob]; exact congrArg (fun w => effect O (w, _) l) hw
  have W3 : ∀ i, i < CELLS ∨ CELLS + 384 ≤ i → i < EV ∨ EV + 1048576 ≤ i → i < TOD ∨ TOD + 1048576 ≤ i → w3 i = s.mem i := fun i i1 i2 i3 => by
    rw [← hw, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega)]
  have T3 : slice w3 TOD a.length = a := by
    rw [← hw, slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), slice_other _ _ _ _ _ (.inr (by simp only [EV, TOD]; omega)), slice_write]
  have E3 : slice w3 (EV + 1) (done ++ b).length = done ++ b := by
    rw [← hw, slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), List.length_append, slice_append, slice_write, slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by simp only [EV, TOD]; omega)), hd]
  have fine : ∀ l, allFine O (w3, set c 28 (UInt64.ofNat (done ++ b).length)) l → allFine O (s.mem, c) (.cp 0x200000 0x1A00000 (UInt64.ofNat a.length) :: .cp (0x200000 + UInt64.ofNat a.length + 1) (0x1500000 + 1 + c 28) (UInt64.ofNat b.length) :: .ce 28 (UInt64.ofNat (done ++ b).length) :: l) := fun l hl =>
    ⟨⟨.inl (by rw [lD]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, lD, a1]; simp only [OUT, TOD, size] at *; omega⟩, ⟨.inl (by rw [p2]; simp only [CELLS, EV]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [p1, p2, b1]; simp only [OUT, EV, size] at *; omega⟩, ⟨by show UInt64.toNat 28 < 48; decide, trivial⟩, by have := e3 []; simp only [effect] at this; rw [this]; exact hl⟩
  by_cases z : a.length = 0
  · rw [if_pos z] at hr; simp only [if_pos z]
    have hr : Comes O n s (bytes [.cp 0x200000 0x1A00000 (UInt64.ofNat a.length), .cp (0x200000 + UInt64.ofNat a.length + 1) (0x1500000 + 1 + c 28) (UInt64.ofNat b.length), .ce 28 (UInt64.ofNat (done ++ b).length)] ++
        (if (c 32).toNat < (done ++ b).length then Drive.tell (seen c v) 1 [] else Drive.came (seen c v) (UInt64.ofNat (done ++ b).length) [])) out := by
      by_cases q : (c 32).toNat < (done ++ b).length
      · rw [if_pos (by rw [lt64, nA, ← List.length_append]; exact q), tell_app, cp_0, cp_b, ce_b] at hr; rw [if_pos q]; exact hr
      · rw [if_neg (by rw [lt64, nA, ← List.length_append]; exact q), came_app, cp_0, cp_b, ce_b] at hr; rw [if_neg q]; exact hr
    obtain ⟨H1, m, hm, g1⟩ := run_more (d := s.drawn) R.short _ _ H (fine [] trivial) hr
    have := e3 []; rw [this] at H1 g1
    exact ⟨m, hm, ⟨w3, s.drawn⟩, set c 28 (UInt64.ofNat (done ++ b).length), seen c v, rfl, H1, fun i _ => W3 i, fun i hi => set_other _ _ _ _ fun z => hi (by rw [z]; decide), E3, T3, by rw [g_seen _ _ 7 (by decide)]; exact (set_other _ _ _ _ (by decide)).symm, g1⟩
  · rw [if_neg z] at hr; simp only [if_neg z]
    unfold Drive.dirs at hr
    rw [nxt_app, tOD_eq, cp_0, cp_b, ce_b, ce_b, ce_b, ce_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    have r1 : (c 27 - Drive.least (seen c v) (UInt64.ofNat b.length) (c 27)).toNat = (c 27).toNat - b.length := by
      unfold Drive.least; split
      · rename_i q; rw [lt64, nb] at q; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), nb]
      · rename_i q; rw [lt64, nb] at q; rw [UInt64.sub_self]; show 0 = _; omega
    generalize hR : c 27 - Drive.least (seen c v) (UInt64.ofNat b.length) (c 27) = r at hr r1
    have F := fine [.ce 27 r, .ce 26 (c 26 - 1), .ce 29 (UInt64.ofNat a.length)] ⟨⟨by show UInt64.toNat 27 < 48; decide, trivial⟩, ⟨⟨by show UInt64.toNat 26 < 48; decide, trivial⟩, ⟨⟨by show UInt64.toNat 29 < 48; decide, trivial⟩, trivial⟩⟩⟩
    have e9 := e3 [.ce 27 r, .ce 26 (c 26 - 1), .ce 29 (UInt64.ofNat a.length)]
    have e8 : effect O (w3, set c 28 (UInt64.ofNat (done ++ b).length)) [.ce 27 r, .ce 26 (c 26 - 1), .ce 29 (UInt64.ofNat a.length)] =
        (write (write (write w3 (CELLS + 216) (word r)) (CELLS + 208) (word (c 26 - 1))) (CELLS + 232) (word (UInt64.ofNat a.length)), set (set (set (set c 28 (UInt64.ofNat (done ++ b).length)) 27 r) 26 (c 26 - 1)) 29 (UInt64.ofNat a.length)) := rfl
    rw [e8] at e9
    obtain ⟨m, hm, s4, g1, g2, g3⟩ := run_part (d := s.drawn) R _ H F (seen c v) 18 0x1A00000 256 (by decide) (by decide) (.inr (by decide)) (.inr (.inr (by decide))) hr
    rw [e9] at g1 g2; dsimp only at g1 g2
    have W4 : ∀ i, 2097152 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s4.mem i = w3 i := fun i i1 i2 => by
      rw [g2.at i i1 i2, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
    have v4 : slice (write (write (write w3 (CELLS + 216) (word r)) (CELLS + 208) (word (c 26 - 1))) (CELLS + 232) (word (UInt64.ofNat a.length))) (UInt64.toNat 0x1A00000) (UInt64.toNat 256) = slice s4.mem TOD 256 :=
      (slice_congr fun i i1 i2 => g2.at i (Nat.le_trans (by decide) i1) (.inr (Nat.le_trans (by decide) i1))).symm
    rw [v4] at g1
    refine ⟨m, hm, s4, _, seen c v, g3, g1.1, fun i i0 i1 i2 i3 => by rw [W4 i (by omega) i1, W3 i i1 i2 i3], fun i hi => ?_, ?_, ?_, g1, set_same .., ?_, ?_, ?_, ?_⟩
    · rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]
    · rw [slice_congr fun i i1 _ => W4 i (by simp only [EV] at i1; omega) (.inr (by simp only [EV, CELLS] at *; omega))]; exact E3
    · rw [slice_congr fun i i1 _ => W4 i (by simp only [TOD] at i1; omega) (.inr (by simp only [TOD, CELLS] at *; omega))]; exact T3
    · simp [set]
    · rw [← r1]; simp [set]
    · rw [← nA.trans (List.length_append ..).symm]; simp [set]
    · rw [← na]; simp [set]
/-- how `find` ends: `tree` gave up, or its text lies there, and is given to `step` if there is room for it -/
def Walked (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (n : Int) (out : Option (State × List UInt8)) (d : List (Nat × Nat × List UInt8)) (most : Nat) (r : Option Text) : Prop :=
  ∃ m < n, ∃ s2 c2 x C2, s2.drawn = d ∧ Holds s2.mem c2 ∧ During L M d st cmd lim C2 s2.mem c2 ∧ Drive.g x 7 = c2 7 ∧ match r with
    | none => Comes O m s2 (Drive.tell x 0 []) out
    | some a => a.length ≤ 500058 ∧ slice s2.mem (EV + 1) a.length = a ∧ Comes O m s2 (if most < a.length then Drive.tell x 1 [] else Drive.came x (UInt64.ofNat a.length) []) out
theorem enc_no {vs : List Volume} {l : List Text} (h : ∀ q ∈ l, Path vs q) : 0 ∉ enc l := fun z => by
  obtain ⟨q, q1, q2⟩ := List.mem_flatMap.1 z; rcases List.mem_append.1 q2 with q2 | q2
  · exact (h q q1).1.no.2 q2
  · simp at q2
/-- **all directories of `find`** -/
theorem walk_ok {O L M st cmd lim out} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (k : Nat) : ∀ {n s c v C room ls done ca}, Goes O n out s c v → During L M s.drawn st cmd lim C s.mem c →
    Walking k room ls done ca s.mem c v → k < 1000 → ls ≠ [] → (∀ q ∈ ls, Path M.vols q) → (enc ls).length + room ≤ 501000 → done.length + room ≤ 500000 → Walked O L M st cmd lim n out s.drawn (c 32).toNat ((finding O M lim (k + 1) room ls ca C).map (done ++ ·)) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n s c v C room ls done ca hr Dr W hk hls hp hs hd
    obtain ⟨p, todo, rfl⟩ : ∃ p todo, ls = p :: todo := by cases ls with | nil => exact absurd rfl hls | cons p t => exact ⟨p, t, rfl⟩
    obtain ⟨m, hm, s2, c2, x, d2, H2, D2, O2, S2, h10, tx, g2⟩ := dirs_look K R T hv hcmd hr Dr W (hp p (by simp))
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := one_ok M.vols k room p todo _ hk hp hs (seen_lines R T lim (hp p (by simp)) ca C)
    have td : slice s2.mem TOD (enc (p :: todo)).length = enc (p :: todo) := by
      have := W.todo; rw [slice_congr (w := s.mem) fun i i1 i2 => O2.1 i (by simp only [TOD] at i1; omega) (.inr (by simp only [TOD, CELLS] at *; omega)) (.inr (by simp only [TOD, HED] at *; omega)) (.inr (by simp only [TOD, SEC] at *; omega)) (.inr (by simp only [TOD, QUE] at *; omega)) (by simp only [TOD, CACHE] at *; omega) (.inr (by simp only [TOD, TXT] at *; omega))]; exact this
    have dn : slice s2.mem (EV + 1) done.length = done := by
      have := W.done; rw [slice_congr (w := s.mem) fun i i1 i2 => O2.1 i (by simp only [EV] at i1; omega) (.inr (by simp only [EV, CELLS] at *; omega)) (.inr (by simp only [EV, HED] at *; omega)) (.inr (by simp only [EV, SEC] at *; omega)) (.inl (by simp only [EV, QUE] at *; omega)) (by simp only [EV, CACHE] at *; omega) (.inl (by simp only [EV, TXT] at *; omega))]; exact this
    have kc : ∀ i ∈ keep, c2 i = c i := O2.2
    rw [finding]
    generalize lookAt O M lim p ca C = r at *
    generalize ht : seenText r.1 = t at *
    obtain ⟨m3, hm3, s3, c3, v3, d3, H3, N3, g3⟩ := tree_ok R H2 td tx (by rw [kc 26 (by decide)]; exact W.left) (by rw [kc 27 (by decide)]; exact W.room) (by rw [kc 29 (by decide)]; exact W.long) (S2 26 (by decide)) (S2 27 (by decide)) (S2 29 (by decide)) hk (by omega) o3 o4 (enc_no o1) g2
    have D3 := D2.off K hv TXT_place (N3.off TXT) fun i i1 _ => N3.1 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega))
    have dd : s3.drawn = s.drawn := d3.trans d2
    by_cases no : O.program 14 (question k room p todo t) = none
    · rw [if_pos no] at g3; rw [if_pos no]
      exact ⟨m3, by omega, s3, c3, _, _, dd, H3, D3, g_seen _ _ 7 (by decide), g3⟩
    rw [if_neg no] at g3; rw [if_neg no]
    obtain ⟨og, g3⟩ := g3
    have rm := W.room; have at' := W.at'
    have k3 : ∀ i ∈ keep, c3 i = c i := fun i hi => (N3.2 i (by revert i; decide)).trans (kc i hi)
    generalize hq : Find.one k room p todo t = q at *
    obtain ⟨m4, hm4, s4, c4, x4, d4, H4, W4, k4, e4, t4, g4⟩ := goOn_ok R (enc q.1) q.2 done H3 og (by rw [k3 28 (by decide)]; exact at') (by rw [N3.piece _ _ (by decide)]; exact dn) (by omega) (by omega) g3
    have dd4 := d4.trans dd
    have D4 : During L M s.drawn st cmd lim r.2.2 s4.mem c4 := D3.quiet K hv ⟨fun i hi => W4 i (by simp only [HED, SEC, FONT, EV] at *; omega) (by simp only [HED, SEC, FONT, EV, CELLS] at *; omega) (by simp only [HED, SEC, FONT, EV] at *; omega) (by simp only [HED, SEC, FONT, EV, TOD] at *; omega), fun i hi => k4 i (by revert i; decide)⟩ (k4 11 (by decide))
      fun i i1 _ => W4 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, EV] at *; omega)) (.inr (by simp only [CACHE, TOD] at *; omega))
    have k5 : ∀ i ∈ [10, 32], c4 i = c3 i := fun i hi => k4 i (by revert i; decide)
    by_cases z : (enc q.1).length = 0
    · have z1 : q.1 = [] := by cases h : q.1 with | nil => rfl | cons a l => rw [h] at z; simp [enc] at z
      rw [if_pos z] at g4
      have fe : ∀ n room c C, finding O M lim n room q.1 c C = some [] := fun n room c C => by rw [z1]; cases n <;> rfl
      rw [fe]
      refine ⟨m4, by omega, s4, c4, x4, _, dd4, H4, D4, g4.1, ?_⟩
      show (done ++ (q.2 ++ [])).length ≤ 500058 ∧ slice s4.mem (EV + 1) (done ++ (q.2 ++ [])).length = done ++ (q.2 ++ []) ∧ Comes O m4 s4 (if (c 32).toNat < (done ++ (q.2 ++ [])).length then Drive.tell x4 1 [] else Drive.came x4 (UInt64.ofNat (done ++ (q.2 ++ [])).length) []) out
      rw [List.append_nil]
      exact ⟨by rw [List.length_append]; omega, e4, by have := g4.2; rw [k3 32 (by decide)] at this; exact this⟩
    · rw [if_neg z] at g4
      obtain ⟨g4, p4, l4, r4, a4, n4⟩ := g4
      have ne : q.1 ≠ [] := fun h => z (by rw [h]; rfl)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : k ≠ 0 := fun h => ne (o5 h); omega⟩
      have o8 := o7 ne
      have c26 : c4 26 = c 26 - 1 := by rw [l4, k3 26 (by decide)]
      have lf : (c4 26).toNat = j := by rw [c26, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [W.left]; show 1 ≤ j + 1; omega)), W.left]; rfl
      have W5 : Walking j (room - q.2.length) q.1 (done ++ q.2) r.2.1 s4.mem c4 (slice s4.mem TOD 256) :=
        ⟨p4, lf, by rw [r4, k3 27 (by decide), rm], a4, n4, by rw [k5 10 (by decide), N3.2 10 (by decide)]; exact h10, t4, e4, rfl⟩
      have IH := ih j (by omega) g4 (by rw [dd4]; exact D4) W5 (by omega) ne o1 (by omega) (by rw [List.length_append]; omega)
      rw [dd4, k5 32 (by decide), k3 32 (by decide)] at IH
      obtain ⟨m5, hm5, s5, c5, x5, C5, u1, u2, u3, u4, u5⟩ := IH
      refine ⟨m5, by omega, s5, c5, x5, C5, u1, u2, u3, u4, ?_⟩
      cases hf : finding O M lim (j + 1) (room - q.2.length) q.1 r.2.1 r.2.2 with
      | none => rw [hf] at u5; exact u5
      | some a => rw [hf] at u5; simp only [Option.map_some, List.append_assoc] at u5 ⊢; exact u5
end Base
