-- SPDX-License-Identifier: GPL-2.0-only
import Screen
/-! # The whole machine, from the first record on -/
namespace Desk
/-- how the base leaves the memory at the start (`start` in base.lean): zeros, but for the size of the screen and the files. `x`: 512 bytes, of which only 64 to 79 count, and the files -/
structure Booted (x : List UInt8) (m : Nat → UInt8) : Prop where
  zero : ∀ i, i < 19922944 → m i = 0
  info : ∀ i, i < 16 → m (19922944 + i) = x.getD (64 + i) 0
  files : ∀ i, 512 + i < x.length → m (20185088 + i) = x.getD (512 + i) 0
theorem look_add (m : Nat → UInt8) (a n k : Nat) : look m a (n + k) = look m a n ++ look m (a + n) k := by simp only [look, ← List.map_append]; rw [List.range'_append_1]
theorem look_zero (m : Nat → UInt8) (a n : Nat) (h : ∀ i, a ≤ i → i < a + n → m i = 0) : look m a n = List.replicate n 0 := by
  rw [List.eq_replicate_iff]; refine ⟨look_len .., fun b hb => ?_⟩; unfold look at hb; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb; rw [List.mem_range'_1] at hi; exact h i hi.1 hi.2
def records0 : List UInt8 := record 1 19922944 64 16 ++ (record 1 20185088 512 16 ++ (record 2 56 1 0 ++ (record 3 2 528 0 ++ [])))
theorem loop0 (X : List UInt8) (h : at' X 56 = 0) : Loop.m X = records0 := by
  unfold Loop.m; dsimp only; rw [show (56 : UInt64) = u 56 from rfl, rd_u X (by decide), h, if_pos (by decide)]
  rw [show ∀ o, Loop.rcd X 1 0x1300000 64 16 o = _ from fun o => rcd_eq X 1 19922944 64 16 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X 1 0x1340000 512 16 o = _ from fun o => rcd_eq X 1 20185088 512 16 o (by decide) (by decide) (by decide) (by decide),
    show ∀ o, Loop.rcd X 2 (u 56) 1 0 o = _ from fun o => rcd_eq X 2 56 1 0 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X 3 2 528 0 o = _ from fun o => rcd_eq X 3 2 528 0 o (by decide) (by decide) (by decide) (by decide)]; rfl
def records1 (t : Nat) : List UInt8 := record 2 56 2 0 ++ (record 1 20185088 512 (t - 512) ++ (record 2 160 1 256 ++ (record 2 168 2 512 ++ (record 2 176 768 0 ++ (record 3 2 t 0 ++ [])))))
theorem loop1 (X : List UInt8) (h : at' X 56 = 1) (w : 80 ≤ four X 64 ∧ four X 64 ≤ 5000) (g : 80 ≤ four X 68 ∧ four X 68 ≤ 65535) (o : four X 76 ≤ 1) (t : 528 ≤ four X 524 ∧ four X 524 ≤ 1048576) : Loop.m X = records1 (four X 524) := by
  have B : ∀ n, n < 5000000000 → n < BIG := fun n h => by unfold BIG; omega
  unfold Loop.m; dsimp only; rw [show (56 : UInt64) = u 56 from rfl, rd_u X (by decide), h, if_neg (by decide), if_pos (by decide)]
  rw [show (64 : UInt64) = u 64 from rfl, show (68 : UInt64) = u 68 from rfl, show (76 : UInt64) = u 76 from rfl, show (524 : UInt64) = u 524 from rfl, l4_u X (by decide), l4_u X (by decide), l4_u X (by decide), l4_u X (by decide), show (80 : UInt64) = u 80 from rfl, show (5000 : UInt64) = u 5000 from rfl, show (65535 : UInt64) = u 65535 from rfl, show (1048576 : UInt64) = u 1048576 from rfl, show (512 : UInt64) = u 512 from rfl]
  simp only [show (1 : UInt64) = u 1 from rfl, u_lt (B (four X 64) (by omega)) (show 80 < BIG by decide), u_lt (show 5000 < BIG by decide) (B (four X 64) (by omega)), u_lt (B (four X 68) (by omega)) (show 80 < BIG by decide), u_lt (show 65535 < BIG by decide) (B (four X 68) (by omega)), u_lt (show 1 < BIG by decide) (B (four X 76) (by omega)), u_lt (show 1048576 < BIG by decide) (B (four X 524) (by omega)), Bool.or_eq_true, decide_eq_true_eq]
  rw [if_neg (by omega), u_sub (B _ (by omega)) (by omega)]
  rw [show ∀ o, Loop.rcd X 2 (u 56) 2 0 o = _ from fun o => rcd_eq X 2 56 2 0 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X (u 1) 0x1340000 (u 512) (u (four X 524 - 512)) o = _ from fun o => rcd_eq X 1 20185088 512 _ o (by decide) (by decide) (by decide) (B _ (by omega)),
    show ∀ o, Loop.rcd X 2 160 (u 1) 0x100 o = _ from fun o => rcd_eq X 2 160 1 256 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X 2 168 2 (u 512) o = _ from fun o => rcd_eq X 2 168 2 512 o (by decide) (by decide) (by decide) (by decide),
    show ∀ o, Loop.rcd X 2 176 0x300 0 o = _ from fun o => rcd_eq X 2 176 768 0 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X 3 2 (u (four X 524)) 0 o = _ from fun o => rcd_eq X 3 2 _ 0 o (by decide) (by decide) (B _ (by omega)) (by decide)]
  unfold records1; simp only [List.append_assoc, List.append_nil, List.nil_append]
theorem loop2 (X : List UInt8) (h : at' X 56 = 2) : Loop.m X = (pieces 700 0 (four X 68)).flatMap (drawPiece (four X 64) (four X 524)) ++ (record 2 56 3 0 ++ (record 3 2 (four X 524) 0 ++ [])) := by
  have a := four_lt X 68; have b := four_lt X 524
  unfold Loop.m; dsimp only; rw [show (56 : UInt64) = u 56 from rfl, rd_u X (by decide), h, if_neg (by decide), if_neg (by decide), if_pos (by decide), show (68 : UInt64) = u 68 from rfl, show (524 : UInt64) = u 524 from rfl, l4_u X (by decide), l4_u X (by decide)]
  rw [show Loop.lines 700 X 0 (u (four X 68)) [] = _ from lines_eq X _ _ rfl rfl 700 0 _ [] a (by decide), show ∀ o, Loop.rcd X 2 (u 56) 3 0 o = _ from fun o => rcd_eq X 2 56 3 0 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd X 3 2 (u (four X 524)) 0 o = _ from fun o => rcd_eq X 3 2 _ 0 o (by decide) (by decide) (sb (by omega)) (by decide)]
  simp only [List.append_assoc, List.append_nil, List.nil_append]
theorem loop3 (X : List UInt8) (h : at' X 56 = 3) : Loop.m X = record 2 56 4 0 ++ waiting (four X 524) := by
  unfold Loop.m; dsimp only; rw [show (56 : UInt64) = u 56 from rfl, rd_u X (by decide), h, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), wait_eq X _ rfl, show ∀ o, Loop.rcd X 2 (u 56) 4 0 o = _ from fun o => rcd_eq X 2 56 4 0 o (by decide) (by decide) (by decide) (by decide), List.nil_append]
theorem never_empty {k a b c : Nat} {r : List UInt8} : record k a b c ++ r ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_append, record_len] at this; simp at this
/-- **(e) the machine shows the picture of the state.** It starts as the base leaves it, with the record that lets `desk` run on 384 bytes. Whatever keys and ticks come: it hears them all and waits again, and then every line of the screen is the one of the picture of the state that the specification says for these events -/
theorem screen_is (x : List UInt8) (w h wide : Nat) (S : Setup x w h) (hwide : 4 * w ≤ wide) (M : Mach) (B : Booted x M.mem) (es : List Event) (hes : ∀ e ∈ es, e.Ok) :
    ∃ M', Runs wide h M (record 3 2 384 0) es M' ∧ ∀ l < h, M'.screen l = seen x w h (after (filesOf x) w h first es) l := by
  have L := S.long; have sh := S.short; have w1 := S.w80; have h1 := S.h80; have se : SIZE = 33554432 := rfl
  -- the first two rounds
  generalize hA : write M.mem 64 (look M.mem 19922944 16) = A
  have a0 : ∀ i, ¬(64 ≤ i ∧ i < 80) → A i = M.mem i := fun i hi => by rw [← hA]; exact write_off _ _ _ _ (by rw [look_len]; omega)
  have a1 : ∀ i, 64 ≤ i → i < 80 → A i = x.getD i 0 := fun i h1 h2 => by rw [← hA, write_at _ _ _ _ (by rw [look_len]; omega), look_get _ _ _ _ (by omega), B.info _ (by omega)]; congr 1; omega
  generalize hC : write A 512 (look A 20185088 16) = C
  have c0 : ∀ i, ¬(512 ≤ i ∧ i < 528) → C i = A i := fun i hi => by rw [← hC]; exact write_off _ _ _ _ (by rw [look_len]; omega)
  have c1 : ∀ i, 512 ≤ i → i < 528 → C i = x.getD i 0 := fun i h1 h2 => by rw [← hC, write_at _ _ _ _ (by rw [look_len]; omega), look_get _ _ _ _ (by omega), a0 _ (by omega), B.files _ (by omega)]; congr 1; omega
  generalize hD : write C 56 (le4 1 ++ le4 0) = D
  have d0 : ∀ i, ¬(56 ≤ i ∧ i < 64) → D i = C i := fun i hi => by rw [← hD]; exact write_off _ _ _ _ hi
  have d1 : D 56 = 1 := by rw [← hD]; rfl
  generalize hY : look D 0 528 = Y
  have y : ∀ i, i < 528 → at' Y i = (D i).toNat := fun i hi => by unfold at'; rw [← hY, look_get _ _ _ _ hi, Nat.zero_add]
  have yx : ∀ i, (64 ≤ i ∧ i < 80) ∨ (512 ≤ i ∧ i < 528) → at' Y i = at' x i := fun i hi => by
    rw [y i (by omega), d0 i (by omega)]; unfold at'; rcases hi with hi | hi
    · rw [c0 i (by omega), a1 i hi.1 hi.2]
    · rw [c1 i hi.1 hi.2]
  have yf : ∀ i, (64 ≤ i ∧ i + 3 < 80) ∨ (512 ≤ i ∧ i + 3 < 528) → four Y i = four x i := fun i hi => by unfold four two; rw [yx _ (by omega), yx _ (by omega), yx _ (by omega), yx _ (by omega)]
  have e1 : Loop.m Y = records1 x.length := by
    have := loop1 Y (by rw [y 56 (by decide), d1]; rfl) (by rw [yf 64 (by decide), S.wide]; exact w1) (by rw [yf 68 (by decide), S.high]; exact h1) (by rw [yf 76 (by decide)]; exact S.order) (by rw [yf 524 (by decide), S.ends]; omega)
    rwa [yf 524 (by decide), S.ends] at this
  -- the files are brought to their place, and the first state
  generalize hE : write D 56 (le4 2 ++ le4 0) = E
  have f0 : ∀ i, ¬(56 ≤ i ∧ i < 64) → E i = D i := fun i hi => by rw [← hE]; exact write_off _ _ _ _ hi
  have f1 : E 56 = 2 := by rw [← hE]; rfl
  generalize hG : write E 512 (look E 20185088 (x.length - 512)) = G
  have g0 : ∀ i, ¬(512 ≤ i ∧ i < x.length) → G i = E i := fun i hi => by rw [← hG]; exact write_off _ _ _ _ (by rw [look_len]; omega)
  have g1 : ∀ i, 512 ≤ i → i < x.length → G i = x.getD i 0 := fun i h1 h2 => by rw [← hG, write_at _ _ _ _ (by rw [look_len]; omega), look_get _ _ _ _ (by omega), f0 _ (by omega), d0 _ (by omega), c0 _ (by omega), a0 _ (by omega), B.files _ (by omega)]; congr 1; omega
  generalize hH : write (write (write G 160 (le4 1 ++ le4 256)) 168 (le4 2 ++ le4 512)) 176 (le4 768 ++ le4 0) = H
  have h0 : ∀ i, ¬(160 ≤ i ∧ i < 184) → H i = G i := fun i hi => by rw [← hH, write_off _ _ _ _ (show ¬(176 ≤ i ∧ i < 176 + 8) by omega), write_off _ _ _ _ (show ¬(168 ≤ i ∧ i < 168 + 8) by omega), write_off _ _ _ _ (show ¬(160 ≤ i ∧ i < 160 + 8) by omega)]
  have z : ∀ i, 80 ≤ i → i < 512 → ¬(160 ≤ i ∧ i < 184) → H i = 0 := fun i h1 h2 h3 => by rw [h0 i h3, g0 i (by omega), f0 i (by omega), d0 i (by omega), c0 i (by omega), a0 i (by omega), B.zero i (by omega)]
  have HH : Holds x H first := by
    refine ⟨first_ok _ S.four4, fun i a b => by rw [h0 i (by omega), g1 i a b], fun i a b => by rw [h0 i (by omega), g0 i (by omega), f0 i (by omega), d0 i (by omega), c0 i (by omega), a1 i a b], ?_⟩
    rw [show 160 = 32 + (8 + (8 + (8 + 104))) from rfl, look_add, look_add, look_add, look_add, look_zero H 128 32 fun i a b => z i (by omega) (by omega) (by omega), look_zero H _ 104 fun i a b => z i (by omega) (by omega) (by omega)]
    have k1 : look H (128 + 32) 8 = le4 1 ++ le4 256 := by
      rw [← hH]; refine Eq.trans (look_congr fun i a b => ?_) (look_write G 160 (le4 1 ++ le4 256)); rw [write_off _ _ _ _ (show ¬(176 ≤ i ∧ i < 176 + 8) by omega), write_off _ _ _ _ (show ¬(168 ≤ i ∧ i < 168 + 8) by omega)]
    have k2 : look H (128 + 32 + 8) 8 = le4 2 ++ le4 512 := by
      rw [← hH]; refine Eq.trans (look_congr fun i a b => ?_) (look_write (write G 160 (le4 1 ++ le4 256)) 168 (le4 2 ++ le4 512)); rw [write_off _ _ _ _ (show ¬(176 ≤ i ∧ i < 176 + 8) by omega)]
    have k3 : look H (128 + 32 + 8 + 8) 8 = le4 768 ++ le4 0 := by rw [← hH]; exact look_write _ 176 (le4 768 ++ le4 0)
    rw [k1, k2, k3]; decide
  have h56 : H 56 = 2 := by rw [h0 56 (by decide), g0 56 (by omega), f1]
  obtain ⟨_, inZ, eZ, _, atZ⟩ := HH.input S; generalize hZ : look H 0 x.length = Z at *
  have e2 := loop2 Z (by rw [atZ 56 (by omega), h56]; rfl); rw [inZ.wide, inZ.high, eZ] at e2
  -- the first picture
  obtain ⟨M1, R1, ⟨H1, K1⟩, S1⟩ := pieces_run S hwide first (pieces 700 0 h) ⟨H, M.screen⟩ HH fun p hp => (pieces_in _ _ _ p hp).2
  have all : ∀ l < h, M1.screen l = seen x w h first l := fun l hl => (S1 l).1 (pieces_all _ _ _ _ (by omega) (Nat.zero_le _) hl)
  generalize hN : write M1.mem 56 (le4 3 ++ le4 0) = N
  have n0 : ∀ i, 64 ≤ i → N i = M1.mem i := fun i hi => by rw [← hN]; exact write_off _ _ _ _ (show ¬(56 ≤ i ∧ i < 56 + 8) by omega)
  have HN : Holds x N first := H1.keep S fun i a _ _ => n0 i a
  obtain ⟨_, _, eV, _, atV⟩ := HN.input S; generalize hV : look N 0 x.length = V at *
  have e3 := loop3 V (by rw [atV 56 (by omega), ← hN]; rfl); rw [eV] at e3
  generalize hO : write N 56 (le4 4 ++ le4 0) = O
  have HO : Holds x O first := HN.keep S fun i a _ _ => by rw [← hO]; exact write_off _ _ _ _ (show ¬(56 ≤ i ∧ i < 56 + 8) by omega)
  obtain ⟨M', R', E'⟩ := from_wait S hwide es ⟨O, M1.screen⟩ first hes HO (by rw [← hO]; rfl) all
  refine ⟨M', ?_, E'⟩
  have e0 : Loop.m (look M.mem 0 384) = records0 := loop0 _ (by unfold at'; rw [look_get _ _ _ _ (by decide), B.zero _ (by decide)]; rfl)
  rw [show record 3 2 384 0 = record 3 2 384 0 ++ [] by rw [List.append_nil]]
  refine run_next (by decide) (by rw [e0]; decide) (by rw [e0]; exact never_empty) ?_; rw [e0]; unfold records0
  refine run_copy (by omega) ?_; rw [hA]; refine run_copy (by omega) ?_; dsimp only; rw [hC]
  refine run_poke (by omega) (by decide) (by decide) ?_; dsimp only; rw [hD]
  refine run_next (by decide) (by dsimp only; rw [hY, e1]; unfold records1; simp only [List.length_append, record_len, List.length_nil]; decide) ?_ ?_ <;> dsimp only <;> rw [hY, e1]
  · exact never_empty
  unfold records1; refine run_poke (by omega) (by decide) (by decide) ?_; dsimp only; rw [hE]
  refine run_copy (by omega) ?_; dsimp only; rw [hG]
  refine run_poke (by omega) (by decide) (by decide) ?_; refine run_poke (by omega) (by decide) (by decide) ?_; refine run_poke (by omega) (by decide) (by decide) ?_; dsimp only; rw [hH]
  refine run_next sh (by
    dsimp only; rw [hZ, e2]; have a := flat_len (drawPiece w x.length) 48 (pieces 700 0 h) (fun p _ => Nat.le_refl _); have b := pieces_len 700 0 h
    simp only [List.length_append, record_len, List.length_nil]; omega) ?_ ?_ <;> dsimp only <;> rw [hZ, e2]
  · intro n; have := congrArg List.length n; simp only [List.length_append, record_len] at this; omega
  refine R1 _ _ _ ?_; refine run_poke (by omega) (by decide) (by decide) ?_; rw [hN]
  refine run_next sh (by dsimp only; rw [hV, e3]; unfold waiting; simp only [List.length_append, record_len, List.length_nil]; decide) ?_ ?_ <;> dsimp only <;> rw [hV, e3]
  · exact never_empty
  refine run_poke (by omega) (by decide) (by decide) ?_; dsimp only; rw [hO]; exact R'

/-! ## A machine that does not draw after a tick is wrong -/
theorem dots_inj {x : List UInt8} {a b : Nat} (ha : a < 16777216) (hb : b < 16777216) (h : dots x (u a) = dots x (u b)) : a = b := by
  have s : ∀ n, n < 16777216 → (u n >>> 8 = u (n / 256) ∧ u n >>> 16 = u (n / 65536)) := fun n h => ⟨u_shr (k := 8) (sb (by omega)) (by decide), u_shr (k := 16) (sb (by omega)) (by decide)⟩
  have t : ∀ n m, n < 16777216 → m < 16777216 → (u n).toUInt8 = (u m).toUInt8 → n % 256 = m % 256 := fun n m h1 h2 e => by have := congrArg UInt8.toNat e; rwa [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, u_nat (sb (by omega)), u_nat (sb (by omega))] at this
  unfold dots Paint.dot at h; rw [(s a ha).1, (s a ha).2, (s b hb).1, (s b hb).2] at h
  split at h <;> simp only [put, List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
  · have := t _ _ (by omega) (by omega) h.1; have := t _ _ (by omega) (by omega) h.2.1; have := t _ _ (by omega) (by omega) h.2.2; omega
  · have := t _ _ (by omega) (by omega) h.1; have := t _ _ (by omega) (by omega) h.2.1; have := t _ _ (by omega) (by omega) h.2.2; omega
theorem drawn_inj {x : List UInt8} {f g : Nat → Colour} : ∀ w, drawn x w f = drawn x w g → ∀ a < w, dots x (f a) = dots x (g a) := by
  intro w; induction w with
  | zero => intro _ a h; omega
  | succ w ih =>
    intro h a ha; rw [drawn_add, drawn_add] at h; have := List.append_inj h (by rw [drawn_len, drawn_len])
    by_cases c : a < w
    · exact ih this.1 a c
    · obtain rfl : a = w := by omega
      have := this.2; unfold drawn at this; rw [show List.range' 0 1 = [0] from rfl] at this; simpa using this
theorem clock_small (f : Font) (F : f.Reads) (t : List UInt8) (w h a b : Nat) : ∃ n < 16777216, clock f t w h a b = u n := by
  have k : ∀ z l a b, lineInk f z l a b < 256 := fun z l a b => by unfold lineInk; split; exact F.1 _ _ _; decide
  unfold clock; dsimp only; split
  · split
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨_, by have := k 2 (showTime t) (a - middle (16 * f.wide) w) (b - middle (3 * f.high) h); omega, u_mul _ 65792⟩
  · split
    · split
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨_, by have := k 1 (showDate t) (a - middle (10 * f.wide) w) (b - middle (3 * f.high) h - 2 * f.high); omega, u_mul _ 65793⟩
    · exact ⟨0, by decide, rfl⟩
/-- if a pane shows the clock and has room for it, and a tick brings a time that is written differently, then a line of the picture changes: so a machine that left the screen as it was would not satisfy `screen_is` -/
theorem must_draw (x : List UInt8) (w h : Nat) (S : Setup x w h) (s : State) (ok : s.Ok (filesOf x)) (t : List UInt8) (ht : t.length = 16) (reads : (fontOf x (four x 512)).Reads) (new : showTime t ≠ showTime s.time)
    (i : Nat) (hi : i < (s.tree.rects ⟨0, 0, w, h⟩).length) (is : (filesOf x).kind (s.tree.panes.getD i list).what = 1)
    (room : 16 * at' x (four x 512) + 4 ≤ ((s.tree.rects ⟨0, 0, w, h⟩)[i]).w ∧ 3 * at' x (four x 512 + 1) + at' x 529 + 6 ≤ ((s.tree.rects ⟨0, 0, w, h⟩)[i]).h ∧ 0 < at' x (four x 512) ∧ 0 < at' x (four x 512 + 1)) :
    ∃ l < h, seen x w h { s with time := t } l ≠ seen x w h s l := by
  have h1 := S.h80; have w1 := S.w80; have R := (rects_tiled s.tree ⟨0, 0, w, h⟩).2 _ (List.getElem_mem hi); dsimp only at R
  have ok' : State.Ok (filesOf x) { s with time := t } := ⟨ht, ok.focus, ok.few, ok.small⟩
  obtain ⟨n1, n2⟩ := canon_at S ok; obtain ⟨n3, n4⟩ := canon_at S ok'
  have F := S.fit
  have show' : ∀ z : State, z.Ok (filesOf x) → z.tree = s.tree → ∀ a b, a < ((s.tree.rects ⟨0, 0, w, h⟩)[i]).w - 4 → b < ((s.tree.rects ⟨0, 0, w, h⟩)[i]).h - 4 - at' x 529 - 2 →
      shown (canon x z) w h z (((s.tree.rects ⟨0, 0, w, h⟩)[i]).x + 2 + a) (((s.tree.rects ⟨0, 0, w, h⟩)[i]).y + 2 + at' x 529 + 2 + b) = clock (fontOf x (four x 512)) z.time (((s.tree.rects ⟨0, 0, w, h⟩)[i]).w - 4) (((s.tree.rects ⟨0, 0, w, h⟩)[i]).h - 4 - at' x 529 - 2) a b := by
    intro z oz tz a b ha hb; obtain ⟨m1, m2⟩ := canon_at S oz
    have K := files_alike (fun p hp => (m1 p hp).symm) F
    have := clock_shows (canon x z) w h z [] (by rw [four_alike m1 (by decide)]; exact F.count) (by omega) (by omega) m2 i (by show i < (z.tree.rects _).length; rw [tz]; exact hi) (by rw [← K]; show (filesOf x).kind (z.tree.panes.getD i list).what = 1; rw [tz]; exact is)
    dsimp only at this; rw [m1 529 (by decide), four_alike m1 (p := 512) (by decide), font_alike m1 F.font] at this
    have e : (after (filesOf (canon x z)) w h z []).tree = s.tree := tz
    simp only [e] at this; exact this a b ha hb
  generalize (s.tree.rects ⟨0, 0, w, h⟩)[i] = r at *
  obtain ⟨a, ha, b, hb, ne⟩ := times_differ (fontOf x (four x 512)) reads t s.time (r.w - 4) (r.h - 4 - at' x 529 - 2) (by show 16 * at' x (four x 512) ≤ _; omega) (by show 3 * at' x (four x 512 + 1) ≤ _; omega) new
  refine ⟨r.y + 2 + at' x 529 + 2 + b, by omega, fun same => ne ?_⟩
  have := drawn_inj w same (r.x + 2 + a) (by omega)
  rw [show' _ ok' rfl a b ha hb, show' _ ok rfl a b ha hb] at this
  obtain ⟨p, p1, p2⟩ := clock_small _ reads t (r.w - 4) (r.h - 4 - at' x 529 - 2) a b; obtain ⟨q, q1, q2⟩ := clock_small _ reads s.time (r.w - 4) (r.h - 4 - at' x 529 - 2) a b
  dsimp only at this; rw [p2, q2] at this ⊢; rw [dots_inj p1 q1 this]
end Desk
