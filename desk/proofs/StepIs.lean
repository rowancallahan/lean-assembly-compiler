-- SPDX-License-Identifier: GPL-2.0-only
import Bytes
/-! # nano/step.lean does what `next` says -/
namespace Desk
/-- the table of files as it stands in the input -/
def filesOf (x : List UInt8) : Files :=
  let kind := fun i => if i < four x 520 then four x (four x 516 + 20 * i) else 0
  ⟨four x 520, kind, fun i => if kind i = 3 then four x (four x (four x 516 + 20 * i + 12)) else 0⟩
/-- the input of the programs: the size of the screen and the state are in their places -/
structure In (x : List UInt8) (w h : Nat) (s : State) : Prop where
  wide : four x 64 = w
  high : four x 68 = h
  state : slice x 128 160 = s.bytes
theorem state_bytes (s : State) : s.bytes = front s.time s.focus ++ s.tree.bytes ++ List.replicate (160 - (front s.time s.focus ++ s.tree.bytes).length) 0 := by unfold State.bytes pad front; rfl
theorem front_len {t : List UInt8} (h : t.length = 16) (f : Nat) : (front t f).length = 32 := by simp [front, h]
theorem nodes_le {t : Tree} (h : t.count ≤ 16) : t.nodes ≤ 31 := by have := nodes_count t; omega
theorem bytes_160 {F : Files} {s : State} (ok : s.Ok F) : s.bytes.length = 160 := by
  have := nodes_le ok.few; rw [state_bytes]; simp only [List.length_append, List.length_replicate, front_len ok.time, bytes_len]; omega
theorem In.parts {x w h s F} (H : In x w h s) (ok : s.Ok F) : slice x 128 16 = s.time ∧ (at' x 144 = s.focus ∧ At x 160 s.tree.bytes) := by
  have a : At x 128 s.bytes := by unfold At; rw [bytes_160 ok, H.state]
  have fc := ok.focus; have fw := ok.few
  rw [state_bytes] at a; have b := a.left.right; rw [front_len ok.time] at b; have c := a.left.left
  have d := c.get 16 (by rw [front_len ok.time]; decide)
  have e : (front s.time s.focus).getD 16 0 = s.focus.toUInt8 := by unfold front; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ok.time]; decide), ok.time]; rfl
  rw [e] at d; refine ⟨?_, ?_, b⟩
  · unfold front at c; have := c.left; unfold At at this; rwa [ok.time] at this
  · rw [d]; simp [Nat.toUInt8]; omega
/-- the 4 bytes of pane `i` in the input -/
theorem pane_at {x : List UInt8} {p : Nat} {t : Tree} (h : At x p t.bytes) (i : Nat) (hi : i < t.count) :
    slice x (p + t.off i) 4 = node 0 (t.panes.getD i list).what (t.panes.getD i list).pos := by
  have e := change_bytes Tree.pane t i hi; rw [change_same] at e; unfold put4 at e; have o := off_lt t i hi
  rw [e] at h; have := h.left.right; rw [List.length_take, bytes_len, Nat.min_eq_left (by omega)] at this; exact this
theorem getD_mem (l : List Pane) (i : Nat) (h : i < l.length) : l.getD i list ∈ l := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem u_eq (k n : Nat) (h : k < BIG) (hn : n < BIG) : (u k == u n) = decide (k = n) := u_beq h hn
/-- **a key for a pane** -/
theorem pane_eq (x : List UInt8) (t k : Nat) (p : Pane) (o : List UInt8) (good : (filesOf x).Good) (ht : t < 1000) (hk : k < 65536) (h : slice x t 4 = node 0 p.what p.pos)
    (small : p.what < (filesOf x).count ∧ (p.pos < 65535 ∧ ((filesOf x).kind p.what = 0 → p.pos + 1 < (filesOf x).count))) :
    Step.pane x (u t) (u k) o = o ++ node 0 (p.key (filesOf x) k).what (p.key (filesOf x) k).pos := by
  obtain ⟨g1, g2, g3, g4⟩ := good; obtain ⟨s1, s2, s3⟩ := small
  have a := node_at (show At x t (node 0 p.what p.pos) from h) (by decide) (by omega) (by omega)
  have b := four_lt x 516; have c := four_lt x (four x 516 + 20 * p.what); have l := g4 p.what; have z : p.what = 0 → (filesOf x).kind p.what = 0 := fun h => by rw [h, g1]
  have ent' : ent x (u p.what) = u (four x 516 + 20 * p.what) := by rw [ent, show (516 : UInt64) = u 516 from rfl, l4_u x (by decide), show (20 : UInt64) = u 20 from rfl, u_mul, u_add]
  have k1 : l4 x (ent x (u p.what)) = u ((filesOf x).kind p.what) := by rw [ent', l4_u x (by unfold BIG; omega)]; show _ = u (if p.what < four x 520 then _ else 0); rw [if_pos (show p.what < four x 520 from s1)]
  have k2 : (filesOf x).kind p.what = 3 → l4 x (l4 x (ent x (u p.what) + 12)) = u ((filesOf x).lines p.what) := by
    intro c; show _ = u (if (filesOf x).kind p.what = 3 then _ else 0); rw [if_pos c, ent', show (12 : UInt64) = u 12 from rfl, u_add, l4_u x (by unfold BIG; omega), l4_u x (by have := four_lt x (four x 516 + 20 * p.what + 12); unfold BIG; omega)]
  have k3 : l4 x 520 = u (filesOf x).count := l4_u x (by decide)
  have kb : (filesOf x).kind p.what < BIG := by show (if p.what < four x 520 then four x (four x 516 + 20 * p.what) else 0) < BIG; unfold BIG; split <;> omega
  generalize filesOf x = F at *
  unfold Step.pane kind; simp only [show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_add]
  rw [rd_u x (by unfold BIG; omega), a.2.1, l2_u x (by unfold BIG; omega), a.2.2, k1]
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  have N : ∀ w s, w < 200000 → s < 200000 → Step.node x (u 0) (u w) (u s) o = o ++ node 0 w s := fun w s h1 h2 => step_node x 0 w s o (by decide) (B _ h1) (B _ h2)
  simp only [show (0 : UInt64) = u 0 from rfl, show (113 : UInt64) = u 113 from rfl, show (3 : UInt64) = u 3 from rfl, u_beq kb (show 0 < BIG by decide), u_beq kb (show 2 < BIG by decide), u_beq kb (show 3 < BIG by decide), u_beq (B k (by omega)) (show 113 < BIG by decide), decide_eq_true_eq]
  unfold Pane.key; by_cases c0 : F.kind p.what = 0
  · have := s3 c0
    simp only [if_pos c0, Step.list, k3, show (13 : UInt64) = u 13 from rfl, show (106 : UInt64) = u 106 from rfl, show (107 : UInt64) = u 107 from rfl, show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, u_beq (B k (by omega)) (show 13 < BIG by decide), u_beq (B k (by omega)) (show 106 < BIG by decide), u_beq (B k (by omega)) (show 107 < BIG by decide),
      u_lt (B (p.pos + 2) (by omega)) (B F.count (by omega)), u_lt (show 0 < BIG by decide) (B p.pos (by omega)), Bool.and_eq_true, decide_eq_true_eq]
    by_cases c1 : k = 13
    · rw [if_pos c1, if_pos c1, N _ _ (by omega) (by omega)]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : k = 106 ∧ p.pos + 2 < F.count
    · rw [if_pos c2, if_pos c2, N _ _ (by omega) (by omega)]
    rw [if_neg c2, if_neg c2]
    by_cases c3 : k = 107
    · by_cases c4 : 0 < p.pos
      · rw [if_pos ⟨c3, c4⟩, if_pos c3, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]
      · rw [if_neg (by omega), if_pos c3, N _ _ (by omega) (by omega), show p.pos - 1 = p.pos by omega]
    · rw [if_neg (by omega), if_neg c3, N _ _ (by omega) (by omega)]
  have wp : 0 < p.what := by by_cases w0 : p.what = 0; exact absurd (z w0) c0; omega
  simp only [if_neg c0]
  by_cases c1 : k = 113
  · rw [if_pos c1, if_pos c1, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]
  simp only [if_neg c1]
  by_cases c2 : F.kind p.what = 2
  · simp only [if_pos c2, show (43 : UInt64) = u 43 from rfl, show (45 : UInt64) = u 45 from rfl, show (7 : UInt64) = u 7 from rfl, show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, u_add, u_beq (B k (by omega)) (show 43 < BIG by decide), u_beq (B k (by omega)) (show 45 < BIG by decide),
      u_lt (B p.pos (by omega)) (show 7 < BIG by decide), u_lt (show 0 < BIG by decide) (B p.pos (by omega)), Bool.and_eq_true, decide_eq_true_eq]
    by_cases d1 : k = 43 ∧ p.pos < 7
    · rw [if_pos d1, if_pos d1, N _ _ (by omega) (by omega)]
    rw [if_neg d1, if_neg d1]
    by_cases d2 : k = 45
    · by_cases d3 : 0 < p.pos
      · rw [if_pos ⟨d2, d3⟩, if_pos d2, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]
      · rw [if_neg (by omega), if_pos d2, N _ _ (by omega) (by omega), show p.pos - 1 = p.pos by omega]
    · rw [if_neg (by omega), if_neg d2, N _ _ (by omega) (by omega)]
  simp only [if_neg c2]
  by_cases c3 : F.kind p.what = 3
  · rw [if_pos c3, if_pos c3]; unfold Step.text; dsimp only; rw [k2 c3, show (4096 : UInt64) = u 4096 from rfl, u_mod (B p.pos (by omega)) (by decide)]
    generalize hT : p.pos % 4096 = T; generalize hS : p.pos / 4096 = Z
    have hp : p.pos = Z * 4096 + T := by omega
    simp only [show (32 : UInt64) = u 32 from rfl, show (98 : UInt64) = u 98 from rfl, show (20 : UInt64) = u 20 from rfl, show (106 : UInt64) = u 106 from rfl, show (107 : UInt64) = u 107 from rfl, show (108 : UInt64) = u 108 from rfl, show (104 : UInt64) = u 104 from rfl, show (57344 : UInt64) = u 57344 from rfl, show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, u_add,
      u_beq (B k (by omega)) (show 32 < BIG by decide), u_beq (B k (by omega)) (show 98 < BIG by decide), u_beq (B k (by omega)) (show 106 < BIG by decide), u_beq (B k (by omega)) (show 107 < BIG by decide), u_beq (B k (by omega)) (show 108 < BIG by decide), u_beq (B k (by omega)) (show 104 < BIG by decide),
      u_lt (B (T + 1) (by omega)) (B (F.lines p.what) (by omega)), u_lt (B (T + 20) (by omega)) (B (F.lines p.what) (by omega)), u_lt (show 0 < BIG by decide) (B T (by omega)), u_lt (B T (by omega)) (show 20 < BIG by decide), u_lt (B p.pos (by omega)) (show 57344 < BIG by decide), u_le (show 4096 < BIG by decide) (B p.pos (by omega)), Bool.and_eq_true, decide_eq_true_eq]
    unfold Pane.move
    by_cases d1 : k = 106 ∧ T + 1 < F.lines p.what
    · rw [if_pos d1, if_pos d1, N _ _ (by omega) (by omega)]; dsimp only; rw [hp, Nat.add_assoc]
    rw [if_neg d1, if_neg d1]
    by_cases d2 : k = 107
    · by_cases d3 : 0 < T
      · rw [if_pos ⟨d2, d3⟩, if_pos d2, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]; dsimp only; rw [show p.pos - 1 = Z * 4096 + (T - 1) by omega]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos d2, N _ _ (by omega) (by omega)]; dsimp only; rw [show Z * 4096 + (T - 1) = p.pos by omega]
    rw [if_neg (by omega), if_neg d2]
    by_cases d4 : k = 32 ∧ T + 20 < F.lines p.what
    · rw [if_pos d4, if_pos d4, N _ _ (by omega) (by omega)]; dsimp only; rw [hp, Nat.add_assoc]
    rw [if_neg d4, if_neg d4]
    by_cases d5 : k = 98
    · rw [if_pos d5, if_pos d5]; by_cases d6 : T < 20
      · rw [if_pos d6, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]; dsimp only; rw [show p.pos - T = Z * 4096 + (T - 20) by omega]
      · rw [if_neg d6, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]; dsimp only; rw [show p.pos - 20 = Z * 4096 + (T - 20) by omega]
    rw [if_neg d5, if_neg d5]
    by_cases d7 : k = 108 ∧ p.pos < 57344
    · rw [if_pos d7, if_pos (by omega), N _ _ (by omega) (by omega)]; dsimp only; rw [show p.pos + 4096 = (Z + 1) * 4096 + T by omega]
    rw [if_neg d7, if_neg (show ¬(k = 108 ∧ Z < 14) by omega)]
    by_cases d8 : k = 104
    · by_cases d9 : 4096 ≤ p.pos
      · rw [if_pos ⟨d8, d9⟩, if_pos d8, u_sub (B _ (by omega)) (by omega), N _ _ (by omega) (by omega)]; dsimp only; rw [show p.pos - 4096 = (Z - 1) * 4096 + T by omega]
      · rw [if_neg (by omega), if_pos d8, N _ _ (by omega) (by omega)]; dsimp only; rw [show (Z - 1) * 4096 + T = p.pos by omega]
    · rw [if_neg (by omega), if_neg d8, N _ _ (by omega) (by omega)]
  · rw [if_neg c3, if_neg c3, N _ _ (by omega) (by omega)]

theorem five (x : List UInt8) (p a m r : Nat) : slice x p (a + 4 + m + 4 + r) = slice x p a ++ slice x (p + a) 4 ++ slice x (p + a + 4) m ++ slice x (p + a + 4 + m) 4 ++ slice x (p + a + 4 + m + 4) r := by
  rw [slice_add, slice_add, slice_add, slice_add]; simp only [Nat.add_assoc]
/-- what `key` gives, before it is filled up with zeros -/
def out (s : State) : List UInt8 := front s.time s.focus ++ s.tree.bytes
theorem put4_at (S A S' m : List UInt8) (h : A.length = 4) : put4 (S ++ A ++ S') S.length m = S ++ m ++ S' := by
  have := put4_right S (A ++ S') m 0; rw [Nat.add_zero, ← List.append_assoc] at this; rw [this]; unfold put4
  rw [List.take_zero, Nat.zero_add, List.drop_left' h]; simp
theorem swap_put (S A T B U : List UInt8) (hA : A.length = 4) (hB : B.length = 4) :
    put4 (put4 (S ++ A ++ T ++ B ++ U) S.length B) (S.length + 4 + T.length) A = S ++ B ++ T ++ A ++ U ∧ put4 (put4 (S ++ A ++ T ++ B ++ U) (S.length + 4 + T.length) A) S.length B = S ++ B ++ T ++ A ++ U := by
  constructor
  · rw [show S ++ A ++ T ++ B ++ U = S ++ A ++ (T ++ B ++ U) by simp, put4_at _ _ _ _ hA, show S ++ B ++ (T ++ B ++ U) = (S ++ B ++ T) ++ B ++ U by simp, show S.length + 4 + T.length = (S ++ B ++ T).length by (simp [hB]; omega), put4_at _ _ _ _ hB]
  · rw [show S.length + 4 + T.length = (S ++ A ++ T).length by (simp [hA]; omega), put4_at _ _ _ _ hB, show S ++ A ++ T ++ A ++ U = S ++ A ++ (T ++ A ++ U) by simp, put4_at _ _ _ _ hA]; simp
set_option maxHeartbeats 800000 in
/-- **a key** -/
theorem key_eq (x : List UInt8) (w h : Nat) (s : State) (k : Nat) (H : In x w h s) (good : (filesOf x).Good) (ok : s.Ok (filesOf x)) (hw : w < 65536) (hh : h < 65536) (hk : k < 65536) :
    Step.key x (u k) (u s.focus) (u (160 + s.tree.off s.focus)) (u (160 + 4 * s.tree.nodes)) = out (next (filesOf x) w h s (.key k)) := by
  obtain ⟨time, _, tree⟩ := H.parts ok; have fc := ok.focus; have few := ok.few; have small := ok.small; have wide := H.wide; have high := H.high
  obtain ⟨tm, f, t⟩ := s; dsimp only at time tree fc few small
  have n1 := nodes_count t; have n2 := off_lt t f fc; have n3 := count_pos t
  have T : slice x 160 (4 * t.nodes) = t.bytes := by have := tree; unfold At at this; rwa [bytes_len] at this
  have E : ∀ o, Step.cpy 124 x (u 160) (u (160 + 4 * t.nodes)) o = o ++ t.bytes := fun o => by rw [cpy_eq x 124 _ _ _ (by omega) (by omega) (by unfold BIG; omega), show 160 + 4 * t.nodes - 160 = 4 * t.nodes by omega, T]
  have hd : ∀ g, g < 100 → Step.head x (u g) = front tm g := fun g hg => by rw [head_eq x g (by unfold BIG; omega), time]
  have pre : ∀ j, j < t.count → slice x 160 (t.off j) = t.bytes.take (t.off j) := fun j hj => tree.take _ (by have := off_lt t j hj; rw [bytes_len]; omega)
  have post : ∀ j, j < t.count → slice x (160 + t.off j + 4) (160 + 4 * t.nodes - (160 + t.off j + 4)) = t.bytes.drop (t.off j + 4) := fun j hj => by have := off_lt t j hj; exact tree.drop (t.off j + 4) _ (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)
  have B : ∀ n, n < 200000 → n < BIG := fun n h => by unfold BIG; omega
  have K : ∀ n, n < 200000 → (u k == u n) = decide (k = n) := fun n h => u_beq (B k (by omega)) (B n h)
  unfold Step.key next
  simp only [show (156 : UInt64) = u 156 from rfl, show (8 : UInt64) = u 8 from rfl, show (9 : UInt64) = u 9 from rfl, show (22 : UInt64) = u 22 from rfl, show (19 : UInt64) = u 19 from rfl, show (23 : UInt64) = u 23 from rfl, show (24 : UInt64) = u 24 from rfl, show (160 : UInt64) = u 160 from rfl, show (64 : UInt64) = u 64 from rfl, show (68 : UInt64) = u 68 from rfl,
    show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, show (4 : UInt64) = u 4 from rfl, show (16 : UInt64) = u 16 from rfl, show (80 : UInt64) = u 80 from rfl, show (65536 : UInt64) = u 65536 from rfl]
  rw [u_sub (B _ (by omega)) (by omega), u_div (B _ (by omega)) (by decide), show (160 + 4 * t.nodes - 156) / 8 = t.count by omega]
  simp only [u_add, K 9 (by decide), K 22 (by decide), K 19 (by decide), K 23 (by decide), K 24 (by decide), u_lt (B (f + 1) (by omega)) (B t.count (by omega)), Bool.or_eq_true, decide_eq_true_eq]
  -- Tab
  by_cases k9 : k = 9
  · simp only [if_pos k9]; rw [E]; by_cases c : f + 1 < t.count
    · simp only [if_pos c]; rw [hd _ (by omega)]; rfl
    · simp only [if_neg c]; rw [hd _ (by omega)]; rfl
  simp only [if_neg k9]
  -- split
  have same : Step.cpy 124 x (u 160) (u (160 + 4 * t.nodes)) (Step.head x (u f)) = out ⟨tm, f, t⟩ := by rw [E, hd _ (by omega)]; rfl
  have split' : ∀ d, d < 256 → ∀ g : Pane → Tree, (∀ p, (g p).bytes = node d 0 0 ++ node 0 p.what p.pos ++ node 0 0 0) → Step.split x (u d) (u f) (u (160 + t.off f)) (u (160 + 4 * t.nodes)) = out ⟨tm, f + 1, t.change g f⟩ := by
    intro d hd' g hg; unfold Step.split out; dsimp only
    rw [show (4 : UInt64) = u 4 from rfl, show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (160 : UInt64) = u 160 from rfl, u_add, u_add, hd _ (by omega), cpy_eq x 124 160 _ _ (by omega) (by omega) (B _ (by omega)), step_node x d 0 0 _ (B _ (by omega)) (by decide) (by decide), cpy_eq x 4 _ _ _ (by omega) (by omega) (B _ (by omega)), step_node x 0 0 0 _ (by decide) (by decide) (by decide), cpy_eq x 124 _ _ _ (by omega) (by omega) (B _ (by omega)),
      post f fc, show 160 + t.off f - 160 = t.off f by omega, pre f fc, show 160 + t.off f + 4 - (160 + t.off f) = 4 by omega, pane_at tree f fc, change_bytes g t f fc, hg]; simp only [put4, List.append_assoc]
  by_cases ks : k = 22 ∨ k = 19
  · rw [if_pos ks]
    obtain ⟨q, q1, q2, q3⟩ := room_eq x t 31 160 ⟨0, 0, w, h⟩ f tree (by omega) (by omega) (by omega) fc hw hh; dsimp only at q2 q3
    rw [l4_u x (by decide), l4_u x (by decide), wide, high, q2, u_div (B' q hw hh q3) (by decide), u_mod (B' q hw hh q3) (by decide), show (q.w * 65536 + q.h) / 65536 = q.w by omega, show (q.w * 65536 + q.h) % 65536 = q.h by omega]
    simp only [List.getD_eq_getElem?_getD, q1, Option.getD_some]
    by_cases k22 : k = 22
    · simp only [if_pos k22, u_lt (B t.count (by omega)) (show 16 < BIG by decide), u_le (show 80 < BIG by decide) (B q.w (by omega)), Bool.and_eq_true, decide_eq_true_eq]
      by_cases c : t.count < 16 ∧ 80 ≤ q.w
      · rw [if_pos c, if_pos c]; exact split' 1 (by decide) _ fun p => rfl
      · rw [if_neg c, if_neg c]; exact same
    · have k19 : k = 19 := by omega
      simp only [if_neg k22, if_pos k19, u_lt (B t.count (by omega)) (show 16 < BIG by decide), u_le (show 80 < BIG by decide) (B q.h (by omega)), Bool.and_eq_true, decide_eq_true_eq]
      by_cases c : t.count < 16 ∧ 80 ≤ q.h
      · rw [if_pos c, if_pos c]; exact split' 2 (by decide) _ fun p => rfl
      · rw [if_neg c, if_neg c]; exact same
  rw [if_neg ks, if_neg (show ¬ k = 22 by omega), if_neg (show ¬ k = 19 by omega)]
  -- close
  by_cases k23 : k = 23
  · simp only [if_pos k23, u_beq (B t.count (by omega)) (show 1 < BIG by decide), decide_eq_true_eq]
    by_cases c : t.count = 1
    · rw [if_pos c, hd _ (by omega), step_node x 0 0 0 _ (by decide) (by decide) (by decide), if_neg (by omega)]
      cases t with
      | pane p => obtain rfl : f = 0 := by have : f < 1 := fc; omega
                  rfl
      | beside l r => have := count_pos l; have := count_pos r; rw [count_beside] at c; omega
      | above l r => have := count_pos l; have := count_pos r; rw [count_above] at c; omega
    · rw [if_neg c, shut_eq x t 31 160 f _ tree (by omega) (by omega) (by omega) fc (by omega)]; unfold out; dsimp only; refine congrArg (· ++ (t.close f).bytes) ?_
      by_cases c2 : f + 1 < t.count
      · simp only [if_pos c2]; exact hd _ (by omega)
      · simp only [if_neg c2]; rw [u_sub (B _ (by omega)) (by omega)]; exact hd _ (by omega)
  simp only [if_neg k23]
  -- swap
  have swap' : ∀ g a b, g < 100 → a < b → b < t.count → ((a = f ∧ b = g) ∨ (a = g ∧ b = f)) → Step.swap x (u g) (u (160 + t.off a)) (u (160 + t.off b)) (u (160 + 4 * t.nodes)) = out ⟨tm, g, t.swap f g⟩ := by
    intro g a b hg hab hb which; have m := off_mono t a b hab hb; have o2 := off_lt t b hb
    have hA := pane_at tree a (by omega); have hB := pane_at tree b hb
    unfold Step.swap out; dsimp only
    rw [show (4 : UInt64) = u 4 from rfl, show (160 : UInt64) = u 160 from rfl, u_add, u_add, hd _ hg, cpy_eq x 124 160 _ _ (by omega) (by omega) (B _ (by omega)), cpy_eq x 4 _ _ _ (by omega) (by omega) (B _ (by omega)), cpy_eq x 124 _ _ _ (by omega) (by omega) (B _ (by omega)), cpy_eq x 4 _ _ _ (by omega) (by omega) (B _ (by omega)), cpy_eq x 124 _ _ _ (by omega) (by omega) (B _ (by omega)),
      show 160 + t.off b + 4 - (160 + t.off b) = 4 by omega, show 160 + t.off a + 4 - (160 + t.off a) = 4 by omega, hA, hB, show 160 + t.off a - 160 = t.off a by omega]
    have whole : t.bytes = slice x 160 (t.off a) ++ node 0 (t.panes.getD a list).what (t.panes.getD a list).pos ++ slice x (160 + t.off a + 4) (160 + t.off b - (160 + t.off a + 4)) ++ node 0 (t.panes.getD b list).what (t.panes.getD b list).pos ++ slice x (160 + t.off b + 4) (160 + 4 * t.nodes - (160 + t.off b + 4)) := by
      have := five x 160 (t.off a) (160 + t.off b - (160 + t.off a + 4)) (160 + 4 * t.nodes - (160 + t.off b + 4))
      rwa [show t.off a + 4 + (160 + t.off b - (160 + t.off a + 4)) + 4 + (160 + 4 * t.nodes - (160 + t.off b + 4)) = 4 * t.nodes by omega, show 160 + t.off a + 4 + (160 + t.off b - (160 + t.off a + 4)) = 160 + t.off b by omega, hA, hB, T] at this
    have P := swap_put (slice x 160 (t.off a)) (node 0 (t.panes.getD a list).what (t.panes.getD a list).pos) (slice x (160 + t.off a + 4) (160 + t.off b - (160 + t.off a + 4))) (node 0 (t.panes.getD b list).what (t.panes.getD b list).pos) (slice x (160 + t.off b + 4) (160 + 4 * t.nodes - (160 + t.off b + 4))) rfl rfl
    rw [← whole, slice_len, slice_len, show t.off a + 4 + (160 + t.off b - (160 + t.off a + 4)) = t.off b by omega] at P
    have S : (t.swap f g).bytes = put4 (put4 t.bytes (t.off f) (node 0 (t.panes.getD g list).what (t.panes.getD g list).pos)) (t.off g) (node 0 (t.panes.getD f list).what (t.panes.getD f list).pos) := by
      unfold Tree.swap; rw [change_bytes _ _ g (by rw [(change_nodes (fun _ => t.panes.getD g list) t f).2]; rcases which with h | h <;> omega), change_bytes _ t f fc, change_off (fun _ => t.panes.getD g list)]; rfl
    rw [S]; rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [P.1]; simp only [List.append_assoc]
    · rw [P.2]; simp only [List.append_assoc]
  by_cases k24 : k = 24
  · simp only [if_pos k24, u_beq (B t.count (by omega)) (show 1 < BIG by decide), decide_eq_true_eq]
    by_cases c : t.count = 1
    · rw [if_pos c, if_pos c]; exact same
    · rw [if_neg c, if_neg c]; by_cases c2 : f + 1 < t.count
      · simp only [if_pos c2]; rw [spot_eq tree (by omega) (by omega) c2]; exact swap' (f + 1) f (f + 1) (by omega) (by omega) c2 (.inl ⟨rfl, rfl⟩)
      · simp only [if_neg c2]; rw [spot_eq tree (by omega) (by omega) (show 0 < t.count by omega)]; exact swap' 0 0 f (by omega) (by omega) fc (.inr ⟨rfl, rfl⟩)
  -- all other keys
  simp only [if_neg k24]; unfold out; dsimp only
  rw [hd _ (by omega), cpy_eq x 124 160 _ _ (by omega) (by omega) (B _ (by omega)), show 160 + t.off f - 160 = t.off f by omega, pre f fc,
    pane_eq x _ k (t.panes.getD f list) _ good (by omega) hk (pane_at tree f fc) (small _ (getD_mem _ _ fc)), cpy_eq x 124 _ _ _ (by omega) (by omega) (B _ (by omega)), post f fc, change_bytes _ t f fc]; simp only [put4, Tree.bytes, List.append_assoc]
where
  B' (q : Rect) {w h : Nat} (hw : w < 65536) (hh : h < 65536) (h : q.w ≤ w ∧ q.h ≤ h) : q.w * 65536 + q.h < BIG := by unfold BIG; omega
end Desk
