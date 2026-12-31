-- SPDX-License-Identifier: GPL-2.0-only
import Machine
/-! # (e) What is on the screen is the picture of the state, at each wait -/
namespace Desk
/-- the first 512 bytes, of which only the size of the screen counts here, and the files. All that is wanted of them: a screen that the programs take, and files as `good` and `Fit` say -/
structure Setup (x : List UInt8) (w h : Nat) : Prop where
  long : 528 ≤ x.length
  short : x.length ≤ 1048576
  ends : four x 524 = x.length
  good : good x = true
  fit : Fit x
  four4 : 4 ≤ (filesOf x).count
  wide : four x 64 = w
  high : four x 68 = h
  order : four x 76 ≤ 1
  w80 : 80 ≤ w ∧ w ≤ 5000
  h80 : 80 ≤ h ∧ h ≤ 65535
/-- the input with a state in it -/
def canon (x : List UInt8) (s : State) : List UInt8 := feed x (List.replicate 32 0) s.bytes
/-- **line `l` of the picture of the state `s`, as bytes for the screen** -/
def seen (x : List UInt8) (w h : Nat) (s : State) (l : Nat) : List UInt8 := drawn x w fun a => shown (canon x s) w h s a l
/-- the memory of the machine holds the files, the size of the screen and the state `s` -/
structure Holds (x : List UInt8) (m : Nat → UInt8) (s : State) : Prop where
  ok : s.Ok (filesOf x)
  files : ∀ i, 512 ≤ i → i < x.length → m i = x.getD i 0
  info : ∀ i, 64 ≤ i → i < 80 → m i = x.getD i 0
  state : look m 128 160 = s.bytes
theorem slice_time {x : List UInt8} {s : State} {F} (ok : s.Ok F) (h : slice x 128 160 = s.bytes) : slice x 128 16 = s.time := by
  rw [show 160 = 16 + 144 from rfl, slice_add, state_bytes] at h; unfold front at h; rw [List.append_assoc, List.append_assoc] at h; exact (List.append_inj h (by rw [slice_len, ok.time])).1
theorem canon_at {x : List UInt8} {w h : Nat} (S : Setup x w h) {s : State} (ok : s.Ok (filesOf x)) : Alike (canon x s) x ∧ slice (canon x s) 128 16 = s.time := by
  have lb := bytes_160 ok; have L := S.long
  refine ⟨fun p hp => at_feed (by simp) lb (by omega) p (.inr (by omega)), ?_⟩
  refine slice_time ok (same_list (by rw [slice_len, lb]) fun i hi => ?_)
  rw [slice_len] at hi; rw [slice_get _ _ _ _ hi]; unfold canon; rw [feed_get x _ _ (by simp) lb (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
/-- what a program finds in the memory -/
theorem Holds.input {x m s w h} (H : Holds x m s) (S : Setup x w h) : let X := look m 0 x.length
    (Alike x X ∧ filesOf X = filesOf x) ∧ (In X w h s ∧ (four X 524 = x.length ∧ (four X 76 = four x 76 ∧ ∀ i, i < x.length → at' X i = (m i).toNat))) := by
  intro X; have L := S.long
  have g : ∀ i, i < x.length → X.getD i 0 = m i := fun i hi => by rw [show X = look m 0 x.length from rfl, look_get _ _ _ _ hi, Nat.zero_add]
  have A : Alike x X := fun p hp => by
    unfold at'; by_cases c : p < x.length
    · rw [g p c, H.files p hp c]
    · rw [show X = look m 0 x.length from rfl, look_out _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have I : ∀ p, 64 ≤ p → p + 3 < 80 → four X p = four x p := fun p h1 h2 => by unfold four two at'; rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), H.info _ (by omega) (by omega), H.info _ (by omega) (by omega), H.info _ (by omega) (by omega), H.info _ (by omega) (by omega)]
  refine ⟨⟨A, (files_alike A S.fit).symm⟩, ⟨by rw [I 64 (by decide) (by decide), S.wide], by rw [I 68 (by decide) (by decide), S.high], ?_⟩, by rw [← four_alike A (by decide), S.ends], I 76 (by decide) (by decide), fun i hi => by unfold at'; rw [g i hi]⟩
  rw [look_look _ _ _ _ _ (by omega), Nat.zero_add, H.state]
theorem Holds.keep {x m m' s w h} (H : Holds x m s) (S : Setup x w h) (e : ∀ i, 64 ≤ i → i < 1048576 → ¬(80 ≤ i ∧ i < 128) → m' i = m i) : Holds x m' s := by
  have sh := S.short
  exact ⟨H.ok, fun i a b => by rw [e i (by omega) (by omega) (by omega), H.files i a b], fun i a b => by rw [e i (by omega) (by omega) (by omega), H.info i a b], by rw [← H.state]; exact look_congr fun i a b => e i (by omega) (by omega) (by omega)⟩
theorem dots_len (x c) : (dots x c).length = 4 := by unfold dots Paint.dot; split <;> rfl
theorem drawn_len (x : List UInt8) (w : Nat) (f : Nat → Colour) : (drawn x w f).length = 4 * w := by
  induction w with | zero => rfl | succ w ih => rw [drawn_add, List.length_append, ih]; unfold drawn; rw [show List.range' 0 1 = [0] from rfl]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dots_len]; omega
/-- line `k` of some lines -/
theorem line_of (x : List UInt8) (w : Nat) (f : Nat → Nat → Colour) : ∀ n y, (linesOf x w y n f).length = n * (4 * w) ∧ ∀ k, k < n → ∀ j, j < 4 * w → (linesOf x w y n f).getD (k * (4 * w) + j) 0 = (drawn x w fun a => f a (y + k)).getD j 0 := by
  intro n; induction n with
  | zero => intro y; exact ⟨by simp [linesOf], fun k h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro y; have e : linesOf x w y (n + 1) f = (drawn x w fun a => f a y) ++ linesOf x w (y + 1) n f := by unfold linesOf; rw [List.range'_succ, List.flatMap_cons]
    have L := drawn_len x w fun a => f a y; obtain ⟨i1, i2⟩ := ih (y + 1)
    refine ⟨by rw [e, List.length_append, L, i1, Nat.add_mul]; omega, fun k hk j hj => ?_⟩
    rw [e, List.getD_eq_getElem?_getD]; cases k with
    | zero => rw [List.getElem?_append_left (by rw [L]; omega), ← List.getD_eq_getElem?_getD]; simp
    | succ k => rw [List.getElem?_append_right (by rw [L, Nat.add_mul]; omega), L, show (k + 1) * (4 * w) + j - 4 * w = k * (4 * w) + j by rw [Nat.add_mul]; omega, ← List.getD_eq_getElem?_getD, i2 k (by omega) j hj, show y + 1 + k = y + (k + 1) by omega]
theorem dots_same {x y : List UInt8} (h : four x 76 = four y 76) (hx : four x 76 ≤ 1) (c : Colour) : dots x c = dots y c := by
  have a := at_lt x 76; have b := at_lt y 76; have q : at' x 76 = at' y 76 := by unfold four two at h hx; have := at_lt x 77; have := at_lt y 77; have := at_lt x 78; have := at_lt y 78; have := at_lt x 79; have := at_lt y 79; omega
  unfold dots Paint.dot; rw [show (76 : UInt64) = u 76 from rfl, rd_u x (by decide), rd_u y (by decide), q]
theorem fit_alike {x y : List UInt8} (A : Alike x y) (F : Fit x) (len : x.length ≤ y.length) : Fit y := by
  have K := files_alike A F; have t := F.table; have e1 := four_alike A (p := 516) (by decide); have e2 := four_alike A (p := 520) (by decide)
  refine ⟨by rw [← four_alike A (by decide)]; exact F.font, by rw [← e1]; exact t, by rw [← e2]; exact F.count, fun i hi => ?_, fun i hi h0 h1 => ?_, fun i hi h0 h1 h2 => ?_⟩
  · rw [← e1, ← four_alike A (p := four x 516 + 20 * i + 4) (by omega)]; exact F.name i (by rw [e2]; exact hi)
  · rw [← K] at h0 h1; rw [← e1, ← four_alike A (p := four x 516 + 20 * i + 12) (by omega)]; exact F.data i (by rw [e2]; exact hi) h0 h1
  · rw [← K] at h0 h1 h2; rw [← e2] at hi; have dd := F.data i hi h0 h1; have l := F.text i hi h0 h1 h2; dsimp only at l ⊢
    rw [← e1, ← four_alike A (p := four x 516 + 20 * i + 12) (by omega), ← four_alike A (p := four x 516 + 20 * i + 12 + 4) (by omega)]
    generalize four x (four x 516 + 20 * i + 12) = d at *; generalize d + four x (four x 516 + 20 * i + 12 + 4) = f at *
    refine ⟨⟨dd, ?_, Nat.le_trans l.1.inside len, ?_⟩, l.2⟩
    · rw [← four_alike A dd]; exact l.1.room
    · rw [← four_alike A dd, ← fileText_alike A d f dd, ← l.1.starts]; exact List.map_congr_left fun j _ => (four_alike A (by omega)).symm
theorem le8_get (n : Nat) (h : n < 65536) : at' (le8 n) 0 = n % 256 ∧ at' (le8 n) 1 = n / 256 := by
  constructor
  · show (n.toUInt8).toNat = _; simp [Nat.toUInt8]
  · show ((n / 256).toUInt8).toNat = _; simp [Nat.toUInt8]; omega
/-- what `desk` answers after an event -/
theorem loop_event (X : List UInt8) (a56 : at' X 56 = 4) (a0 : at' X 0 = 0) (f8 : four X 8 = 160) (o : List UInt8) (ho : (if at' X 32 = 1 then Loop.clocks 31 X (u 160) (u 0) (u (four X 68)) [] else Loop.lines 700 X (u 0) (u (four X 68)) []) = o) : Loop.m X = o ++ waiting (four X 524) := by
  unfold Loop.m; dsimp only; rw [show (56 : UInt64) = u 56 from rfl, rd_u X (by decide), a56, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), show (0 : UInt64) = u 0 from rfl, rd_u X (by decide), a0, show (8 : UInt64) = u 8 from rfl, l4_u X (by decide), f8, if_neg (by decide),
    show (32 : UInt64) = u 32 from rfl, beq_one X 32 (by decide), show (68 : UInt64) = u 68 from rfl, l4_u X (by decide), wait_eq X _ rfl]
  simp only [decide_eq_true_eq]; rw [show (160 : UInt64) = u 160 from rfl, ho]
theorem pieces_len : ∀ n y e, (pieces n y e).length ≤ n := by
  intro n; induction n with | zero => intro y e; exact Nat.le_refl _ | succ n ih => intro y e; rw [pieces]; split; exact Nat.succ_le_succ (ih _ _); exact Nat.zero_le _
theorem flat_len {A : Type} (f : A → List UInt8) (k : Nat) : ∀ l : List A, (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k := by
  intro l; induction l with
  | nil => intro _; simp
  | cons a l ih => intro h; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]; have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); omega
/-- `desk`, in each of its rounds: `loop0` to `loop3`, and after an event -/
theorem desk_short (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (good : (filesOf x).Good) (ok : s.Ok (filesOf x)) (hh : h < 65536) (a56 : at' x 56 = 4) (a0 : at' x 0 = 0) (f8 : four x 8 = 160) : (Loop.m x).length ≤ 2 ^ 21 := by
  have nd := nodes_le ok.few; have parts := H.parts ok
  have wl : (waiting (four x 524)).length = 96 := rfl
  have D : ∀ a b, ∀ p, (drawPiece a b p).length ≤ 48 := fun a b p => Nat.le_refl _
  rw [loop_event x a56 a0 f8 _ rfl, List.length_append, wl]; split
  · rw [H.high, clocks_eq x _ _ rfl rfl s.tree 31 160 ⟨0, 0, w, h⟩ [] parts.2.2 nd nd (by omega) (fun q hq => by have a := ok.small q hq; have b := good.few; exact ⟨a.1, by omega, by omega⟩) (by dsimp only; omega), List.nil_append]
    have a := flat_len (drawPiece (four x 64) (four x 524)) 48 (tickPieces (filesOf x).kind (at' x 529) (at' x (four x 512 + 1)) (s.tree.rects ⟨0, 0, w, h⟩) s.tree.panes) (fun p _ => D _ _ p)
    have b : (tickPieces (filesOf x).kind (at' x 529) (at' x (four x 512 + 1)) (s.tree.rects ⟨0, 0, w, h⟩) s.tree.panes).length ≤ 16 * 9 := by
      unfold tickPieces
      have g : ∀ (l : List (Rect × Pane)) (f : Rect × Pane → List (Nat × Nat)), (∀ q, (f q).length ≤ 9) → (l.flatMap f).length ≤ l.length * 9 := by
        intro l f hf; induction l with | nil => simp | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]; have := hf a; omega
      refine Nat.le_trans (g _ _ fun q => ?_) (Nat.mul_le_mul_right 9 (Nat.le_trans (by rw [List.length_zip]; exact Nat.min_le_right _ _) ok.few))
      split; exact pieces_len ..; exact Nat.zero_le _
    omega
  · rw [H.high, lines_eq x _ _ rfl rfl _ _ _ _ (by omega) (by omega), List.nil_append]
    have a := flat_len (drawPiece (four x 64) (four x 524)) 48 (pieces 700 0 h) (fun p _ => D _ _ p); have b := pieces_len 700 0 h
    omega
section
variable {x : List UInt8} {w h wide : Nat} (S : Setup x w h) (hwide : 4 * w ≤ wide)
include S hwide
/-- one piece is drawn: its lines show the state, the others are as they were -/
theorem piece_run {M : Mach} {s : State} (H : Holds x M.mem s) (p : Nat × Nat) (hp : p.1 + p.2 ≤ h ∧ p.2 ≤ 100) :
    ∃ M1 : Mach, (∀ r es M', Runs wide h M1 r es M' → Runs wide h M (drawPiece w x.length p ++ r) es M') ∧ ((Holds x M1.mem s ∧ ∀ i, i < 96 → M1.mem i = M.mem i) ∧ ∀ l, M1.screen l = if p.1 ≤ l ∧ l < p.1 + p.2 then seen x w h s l else M.screen l) := by
  obtain ⟨y, c⟩ := p; dsimp only at hp
  have L := S.long; have sh := S.short; have w1 := S.w80; have h1 := S.h80
  generalize hA : write M.mem 96 (le4 y ++ le4 c) = A
  have a0 : ∀ i, ¬(96 ≤ i ∧ i < 104) → A i = M.mem i := fun i hi => by rw [← hA]; exact write_off _ _ _ _ hi
  have HA : Holds x A s := H.keep S fun i _ _ h3 => a0 i (by omega)
  obtain ⟨⟨al, fi⟩, inp, _, i76, at0⟩ := HA.input S; generalize hX : look A 0 x.length = X at *
  have q : ∀ i, i < 8 → at' X (96 + i) = at' (le4 y ++ le4 c) i := fun i hi => by rw [at0 _ (by omega), ← hA, write_in _ _ _ _ (by exact hi)]; rfl
  have q96 : four X 96 = y := by have := four_le [] (le4 c) y 0 rfl (by omega); rw [← this]; unfold four two; rw [show 96 = 96 + 0 from rfl, q 0 (by decide), show 96 + 0 + 1 = 96 + 1 from rfl, q 1 (by decide), show 96 + 0 + 2 = 96 + 2 from rfl, q 2 (by decide), show 96 + 2 + 1 = 96 + 3 from rfl, q 3 (by decide)]; rfl
  have q100 : four X 100 = c := by have := four_le (le4 y) [] c 4 rfl (by omega); rw [← this]; unfold four two; rw [show 100 = 96 + 4 from rfl, q 4 (by decide), show 96 + 4 + 1 = 96 + 5 from rfl, q 5 (by decide), show 96 + 4 + 2 = 96 + 6 from rfl, q 6 (by decide), show 96 + 6 + 1 = 96 + 7 from rfl, q 7 (by decide)]; rfl
  have Xl : x.length ≤ X.length := by rw [← hX, look_len]; exact Nat.le_refl _
  have P := paint_is X w h s inp (by rw [fi]; exact H.ok) (by rw [fi]; exact S.fit.count) (fit_alike al S.fit Xl).text (by omega) (by omega) y c q96 q100 hp.2 hp.1
  have PL := line_of X w (shown X w h s) c y; rw [← P] at PL
  have cw : c * (4 * w) ≤ 100 * 20000 := Nat.mul_le_mul hp.2 (by omega)
  generalize hB : write (write A OUT (Paint.m X)) CELLS (le8 0 ++ le8 (Paint.m X).length) = B
  have oe : OUT = 2097152 := rfl; have ce : CELLS = 18874368 := rfl; have se : SIZE = 33554432 := rfl
  have b0 : ∀ i, i < 1048576 → B i = A i := fun i hi => by rw [← hB, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega)]
  refine ⟨⟨B, fun l => if y ≤ l ∧ l < y + c then look B (OUT + (l - y) * (4 * w)) (4 * w) else M.screen l⟩, fun r es M' R => ?_, ⟨HA.keep S fun i _ h2 _ => b0 i h2, fun i hi => by dsimp only; rw [b0 i (by omega), a0 i (by omega)]⟩, fun l => ?_⟩
  · unfold drawPiece; rw [List.append_assoc, List.append_assoc]; dsimp only
    refine run_poke (by omega) (by omega) (by omega) ?_; rw [hA]
    refine run_program sh (by decide) (by dsimp only; rw [hX, show program 1 = Paint.m from rfl, PL.1]; omega) ?_; dsimp only; rw [hX, show program 1 = Paint.m from rfl, hB, show 6 + 1024 * w = 6 + 256 * (4 * w) by omega]
    exact run_draw ⟨by omega, hwide, hp.1⟩ (by omega) (by omega) (by omega) R
  · dsimp only; split
    · next c1 =>
      have kc : (l - y + 1) * (4 * w) ≤ c * (4 * w) := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul] at kc
      have ln := PL.2 (l - y) (by omega)
      have e1 : look B (OUT + (l - y) * (4 * w)) (4 * w) = drawn X w fun a => shown X w h s a l := by
        refine same_list (by rw [look_len, drawn_len]) fun j hj => ?_
        rw [look_len] at hj; rw [look_get _ _ _ _ hj, ← hB, write_off _ _ _ _ (by omega), Nat.add_assoc, write_in _ _ _ _ (by rw [PL.1]; omega), ln j hj, show y + (l - y) = l by omega]
      rw [e1]; unfold seen drawn; refine flat_congr fun a ha => ?_
      have ha : a < w := by simpa using ha
      obtain ⟨c2, c3⟩ := canon_at S H.ok
      have A1 : Alike x (canon x s) := fun p hp => (c2 p hp).symm
      rw [dots_same (y := x) i76 (by rw [i76]; exact S.order)]; congr 1
      have fitX : ∀ Y, Alike x Y → x.length ≤ Y.length → slice Y 128 16 = s.time → shown Y w h s a l = shown (feed x (List.replicate 32 0) s.bytes) w h s a l := by
        intro Y hY lY tY
        have key : ∀ Z, Alike x Z → slice Z 128 16 = s.time → ∀ Z', Alike x Z' → slice Z' 128 16 = s.time → Fit Z → filesOf Z = filesOf x → shown Z w h s a l = shown Z' w h s a l := fun Z z1 z2 Z' z3 z4 z5 z6 =>
          shown_alike Z Z' (fun p hp => by rw [← z1 p hp, z3 p hp]) z5 w h (by omega) (by omega) s (by rw [z6]; exact H.ok) (by rw [z2, z4]) a l ha (by omega)
        exact key Y hY tY _ A1 c3 (fit_alike hY S.fit lY) (files_alike hY S.fit).symm
      exact fitX X al Xl (slice_time H.ok inp.state)
    · rfl
/-- and many pieces -/
theorem pieces_run (s : State) : ∀ (L : List (Nat × Nat)) (M : Mach), Holds x M.mem s → (∀ p ∈ L, p.1 + p.2 ≤ h ∧ p.2 ≤ 100) →
    ∃ M1 : Mach, (∀ r es M', Runs wide h M1 r es M' → Runs wide h M (L.flatMap (drawPiece w x.length) ++ r) es M') ∧ ((Holds x M1.mem s ∧ ∀ i, i < 96 → M1.mem i = M.mem i) ∧ ∀ l, (covered L l → M1.screen l = seen x w h s l) ∧ (M.screen l = seen x w h s l → M1.screen l = seen x w h s l)) := by
  intro L; induction L with
  | nil => intro M H _; exact ⟨M, fun r es M' R => R, ⟨H, fun _ _ => rfl⟩, fun l => ⟨fun c => (by obtain ⟨p, hp, _⟩ := c; cases hp), fun h => h⟩⟩
  | cons p L ih =>
    intro M H hL
    obtain ⟨M1, R1, ⟨H1, K1⟩, S1⟩ := piece_run S hwide H p (hL p (by simp))
    obtain ⟨M2, R2, ⟨H2, K2⟩, S2⟩ := ih M1 H1 fun q hq => hL q (by simp [hq])
    refine ⟨M2, fun r es M' R => by rw [List.flatMap_cons, List.append_assoc]; exact R1 _ _ _ (R2 _ _ _ R), ⟨H2, fun i hi => by rw [K2 i hi, K1 i hi]⟩, fun l => ⟨?_, fun e => (S2 l).2 ?_⟩⟩
    · rintro ⟨q, hq, c⟩; rcases List.mem_cons.1 hq with rfl | hq
      · exact (S2 l).2 (by rw [S1 l, if_pos c])
      · exact (S2 l).1 ⟨q, hq, c⟩
    · rw [S1 l]; split; rfl; exact e
/-! ## From one wait to the next -/
/-- **from a wait on, for any events**: at each further wait every line of the screen is the one of the picture -/
theorem from_wait : ∀ (es : List Event) (M : Mach) (s : State), (∀ e ∈ es, e.Ok) → Holds x M.mem s → M.mem 56 = 4 → (∀ l < h, M.screen l = seen x w h s l) →
    ∃ M', Runs wide h M (waiting x.length) es M' ∧ ∀ l < h, M'.screen l = seen x w h (after (filesOf x) w h s es) l := by
  have L := S.long; have sh := S.short; have w1 := S.w80; have h1 := S.h80
  have oe : OUT = 2097152 := rfl; have ce : CELLS = 18874368 := rfl; have se : SIZE = 33554432 := rfl
  intro es; induction es with
  | nil => intro M s _ _ _ hs; exact ⟨M, run_wait, hs⟩
  | cons e es ih =>
    intro M s hes H p4 hs; have he := hes e (by simp)
    -- the event is heard and brought to where the programs look
    generalize hA : write (hear M e).mem 0 (look (hear M e).mem CELLS 56) = A
    have hr : ∀ i, i < 1048576 → (hear M e).mem i = M.mem i := fun i hi => by cases e <;> exact write_off _ _ _ _ (by omega)
    have a1 : ∀ i, 56 ≤ i → i < 1048576 → A i = M.mem i := fun i h1 h2 => by rw [← hA, write_off _ _ _ _ (by rw [look_len]; omega), hr i h2]
    have a2 : ∀ i, i < 56 → A i = (hear M e).mem (CELLS + i) := fun i hi => by rw [← hA, write_at _ _ _ _ (by rw [look_len]; omega), look_get _ _ _ _ (by omega), Nat.sub_zero]
    have HA : Holds x A s := H.keep S fun i h1 h2 _ => a1 i (by omega) h2
    obtain ⟨⟨_, fi⟩, inp, _, _, at0⟩ := HA.input S; generalize hX : look A 0 x.length = X at *
    have ev : eventOf X = e := by
      have g : ∀ i, i < 56 → at' X i = ((hear M e).mem (CELLS + i)).toNat := fun i hi => by rw [at0 i (by omega), a2 i hi]
      unfold eventOf; cases e with
      | key k =>
        have k1 : k < 65536 := he; obtain ⟨b0, b1⟩ := le8_get k k1
        have c : ∀ i, i < 16 → at' X (24 + i) = at' (le8 k ++ le8 0) i := fun i hi => by rw [g _ (by omega), ← Nat.add_assoc]; show (write M.mem (CELLS + 24) (le8 k ++ le8 0) (CELLS + 24 + i)).toNat = _; rw [write_in _ _ _ _ (by exact hi)]; rfl
        rw [show at' X 32 = _ from c 8 (by decide), show at' (le8 k ++ le8 0) 8 = 0 from rfl, if_neg (by decide)]; unfold two
        rw [show at' X 24 = _ from c 0 (by decide), show at' X (24 + 1) = _ from c 1 (by decide), show at' (le8 k ++ le8 0) 0 = at' (le8 k) 0 from rfl, show at' (le8 k ++ le8 0) 1 = at' (le8 k) 1 from rfl, b0, b1]; congr 1; omega
      | tick t =>
        have t1 : t.length = 16 := he
        have c : ∀ i, i < 24 → at' X (32 + i) = at' (le8 1 ++ t) i := fun i hi => by rw [g _ (by omega), ← Nat.add_assoc]; show (write M.mem (CELLS + 32) (le8 1 ++ t) (CELLS + 32 + i)).toNat = _; rw [write_in _ _ _ _ (by rw [List.length_append, t1]; exact hi)]; rfl
        rw [show at' X 32 = _ from c 0 (by decide), show at' (le8 1 ++ t) 0 = 1 from rfl, if_pos rfl]; congr 1
        refine same_list (by rw [slice_len, t1]) fun i hi => ?_
        rw [slice_len] at hi; rw [slice_get _ _ _ _ hi]; apply UInt8.toNat_inj.1; have := c (8 + i) (by omega); rw [← Nat.add_assoc] at this; refine Eq.trans this ?_
        unfold at'; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 8 ≤ _; omega), show 8 + i - (le8 1).length = i from Nat.add_sub_cancel_left .., ← List.getD_eq_getElem?_getD]
    -- `step`
    have gd := (good_is x S.good).2.1
    have st := step_is X w h s inp (by rw [fi]; exact gd) (by rw [fi]; exact H.ok) (by omega) (by omega); rw [ev, fi] at st
    have ok' := next_ok gd w h s H.ok e fun t ht => by subst ht; exact he
    generalize hn : next (filesOf x) w h s e = s' at *
    have l' := bytes_160 ok'
    generalize hB : write (write A OUT (Step.m X)) CELLS (le8 0 ++ le8 (Step.m X).length) = B
    rw [st, l'] at hB
    have b0 : ∀ i, i < 1048576 → B i = A i := fun i hi => by rw [← hB, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega)]
    have b1 : look B OUT 160 = s'.bytes := by
      have := look_write A OUT s'.bytes; rw [l'] at this; refine Eq.trans (look_congr fun i h1 h2 => ?_) this
      rw [← hB]; exact write_off _ _ _ _ (by omega)
    have b2 : ∀ i, i < 16 → B (CELLS + i) = (le8 0 ++ le8 160).getD i 0 := fun i hi => by rw [← hB]; exact write_in _ _ _ _ hi
    generalize hC : write B 128 (look B OUT 160) = C
    have c0 : ∀ i, ¬(128 ≤ i ∧ i < 288) → C i = B i := fun i hi => by rw [← hC]; exact write_off _ _ _ _ (by rw [look_len]; omega)
    generalize hD : write C 0 (look C CELLS 16) = D
    have d0 : ∀ i, 16 ≤ i → D i = C i := fun i hi => by rw [← hD]; exact write_off _ _ _ _ (by rw [look_len]; omega)
    have d1 : ∀ i, i < 16 → D i = (le8 0 ++ le8 160).getD i 0 := fun i hi => by rw [← hD, write_at _ _ _ _ (by rw [look_len]; omega), look_get _ _ _ _ (by omega), Nat.sub_zero, c0 _ (by omega), b2 i hi]
    have HD : Holds x D s' := by
      refine ⟨ok', fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_⟩
      · rw [d0 i (by omega), c0 i (by omega), b0 i (by omega)]; exact HA.files i h1 h2
      · rw [d0 i (by omega), c0 i (by omega), b0 i (by omega)]; exact HA.info i h1 h2
      · rw [← b1, look_congr (m' := C) fun i h1 h2 => d0 i (by omega), ← hC]; conv => lhs; rw [show 160 = (look B OUT 160).length from (look_len ..).symm]
        exact look_write _ _ _
    have low : ∀ i, 16 ≤ i → i < 64 → D i = A i := fun i h1 h2 => by rw [d0 i h1, c0 i (by omega), b0 i (by omega)]
    obtain ⟨⟨_, fY⟩, inY, eY, _, atY⟩ := HD.input S; generalize hY : look D 0 x.length = Y at *
    have y56 : at' Y 56 = 4 := by rw [atY 56 (by omega), low 56 (by decide) (by decide), a1 56 (by decide) (by decide), p4]; rfl
    have y0 : ∀ i, i < 16 → at' Y i = at' (le8 0 ++ le8 160) i := fun i hi => by rw [atY i (by omega), d1 i hi]; rfl
    have y8 : four Y 8 = 160 := by unfold four two; rw [y0 8 (by decide), y0 (8 + 1) (by decide), y0 (8 + 2) (by decide), y0 (8 + 2 + 1) (by decide)]; rfl
    have y32 : (at' Y 32 = 1) = (at' X 32 = 1) := by rw [atY 32 (by omega), at0 32 (by omega), low 32 (by decide) (by decide)]
    -- what is drawn then
    obtain ⟨P, eP, inP, outP⟩ : ∃ P : List (Nat × Nat), Loop.m Y = P.flatMap (drawPiece w x.length) ++ waiting x.length ∧ ((∀ p ∈ P, p.1 + p.2 ≤ h ∧ p.2 ≤ 100) ∧ ∀ l < h, covered P l ∨ seen x w h s l = seen x w h s' l) := by
      have fw := S.wide; have parts := inY.parts (F := filesOf x) ok'
      by_cases k : at' X 32 = 1
      · -- a tick
        have nd := nodes_le ok'.few
        have sm : ∀ q ∈ s'.tree.panes, q.what < four Y 520 ∧ (q.what < 256 ∧ q.pos < 65536) := by
          intro q hq; have a := ok'.small q hq; have b := gd.few; have c : (filesOf Y).count = (filesOf x).count := by rw [fY]
          exact ⟨by show _ < (filesOf Y).count; omega, by omega, by omega⟩
        refine ⟨tickPieces (filesOf Y).kind (at' Y 529) (at' Y (four Y 512 + 1)) (s'.tree.rects ⟨0, 0, w, h⟩) s'.tree.panes, ?_, fun p hp => ?_, fun l hl => ?_⟩
        · rw [loop_event Y y56 (by rw [y0 0 (by decide)]; rfl) y8 _ rfl, if_pos (by rw [y32]; exact k), inY.high, eY]; refine congrArg (· ++ waiting x.length) ?_
          rw [clocks_eq Y w x.length inY.wide eY s'.tree 31 160 ⟨0, 0, w, h⟩ [] parts.2.2 nd nd (by omega) sm (by dsimp only; omega), List.nil_append]
        · unfold tickPieces at hp; obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp; split at hp
          · have a := pieces_in _ _ _ p hp; have b := (rects_tiled s'.tree ⟨0, 0, w, h⟩).2 q.1 (List.of_mem_zip hq).1; dsimp only at b
            unfold digitLines at a; dsimp only at a; unfold middle at a; split at a <;> dsimp only at a <;> omega
          · cases hp
        · by_cases cv : covered (tickPieces (filesOf Y).kind (at' Y 529) (at' Y (four Y 512 + 1)) (s'.tree.rects ⟨0, 0, w, h⟩) s'.tree.panes) l
          · exact .inl cv
          refine .inr ?_
          obtain ⟨t, rfl⟩ : ∃ t, e = .tick t := by unfold eventOf at ev; rw [if_pos k] at ev; exact ⟨_, ev.symm⟩
          have hs' : s' = { s with time := t } := hn.symm
          obtain ⟨n1, n2⟩ := canon_at S H.ok; obtain ⟨n3, n4⟩ := canon_at S ok'
          have AL : Alike x Y := (HD.input S).1.1 |> fun a => by rw [hY] at a; exact a
          have Fc := fit_alike (fun p hp => (n1 p hp).symm) S.fit (by have := S.long; have := bytes_160 H.ok; unfold canon feed; simp only [List.length_append, List.length_map, List.length_range', List.length_drop, List.length_take, List.length_replicate]; omega)
          have fc := files_alike (fun p hp => (n1 p hp).symm) S.fit
          unfold seen; refine drawn_congr fun a ha => ?_; rw [hs']
          refine quiet (canon x s) (canon x { s with time := t }) (fun p hp => by rw [n1 p hp, ← hs', n3 p hp]) Fc w h (by omega) (by omega) s (by rw [← fc]; exact H.ok) t l ?_ a ha hl
          intro i hi ki r ln hln; apply cv
          rw [← fc] at ki
          have q1 : at' (canon x s) 529 = at' Y 529 := by rw [n1 529 (by decide), AL 529 (by decide)]
          have q2 : at' (canon x s) (four (canon x s) 512 + 1) = at' Y (four Y 512 + 1) := by
            have := S.fit.font; rw [four_alike n1 (p := 512) (by decide), ← four_alike AL (p := 512) (by decide), n1 _ (by omega), AL _ (by omega)]
          rw [show ln = digitLines (at' (canon x s) 529) (at' (canon x s) (four (canon x s) 512 + 1)) r.y r.h from rfl, q1, q2] at hln
          have ht : s'.tree = s.tree := by rw [hs']
          rw [ht]
          have big := at_lt Y (four Y 512 + 1)
          obtain ⟨p, hp, c⟩ := pieces_all 9 _ _ l (by unfold digitLines; dsimp only; split <;> dsimp only <;> omega) hln.1 hln.2
          refine ⟨p, ?_, c⟩; unfold tickPieces; refine List.mem_flatMap.2 ⟨(r, s.tree.panes.getD i list), ?_, ?_⟩
          · have ip : i < s.tree.panes.length := by rw [rects_count] at hi; exact hi
            refine List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip]; omega, ?_⟩; rw [List.getElem_zip]; simp [r, List.getD_eq_getElem?_getD, ip]
          · dsimp only; rw [fY, if_pos ki]; exact hp
      · -- a key
        refine ⟨pieces 700 0 h, ?_, fun p hp => (pieces_in _ _ _ p hp).2, fun l hl => .inl (pieces_all _ _ _ _ (by omega) (Nat.zero_le _) hl)⟩
        rw [loop_event Y y56 (by rw [y0 0 (by decide)]; rfl) y8 _ rfl, if_neg (by rw [y32]; exact k), inY.high, eY, lines_eq Y w x.length inY.wide eY _ _ _ _ (by omega) (by omega), List.nil_append]
    -- and the rest
    obtain ⟨M1, R1, ⟨H1, K1⟩, S1⟩ := pieces_run S hwide s' P ⟨D, M.screen⟩ HD inP
    obtain ⟨M', R', E'⟩ := ih M1 s' (fun e' h' => hes e' (by simp [h'])) H1 (by rw [K1 56 (by decide)]; show D 56 = 4; rw [low 56 (by decide) (by decide), a1 56 (by decide) (by decide), p4]) fun l hl => by
      rcases outP l hl with c | c
      · exact (S1 l).1 c
      · exact (S1 l).2 (by rw [← c]; exact hs l hl)
    refine ⟨M', ?_, fun l hl => by rw [E' l hl]; unfold after; rw [List.foldl_cons, hn]⟩
    unfold waiting; refine run_hear ?_
    refine run_copy (by omega) ?_; rw [show look (hear M e).mem 18874368 56 = look (hear M e).mem CELLS 56 from rfl, hA]
    refine run_program sh (by decide) (by dsimp only; rw [hX, show program 0 = Step.m from rfl, st, l']; decide) ?_; dsimp only; rw [hX, show program 0 = Step.m from rfl, st, l', hB]
    refine run_copy (by omega) ?_; dsimp only; rw [show look B 2097152 160 = look B OUT 160 from rfl, hC]
    refine run_copy (by omega) ?_; dsimp only; rw [show look C 18874368 16 = look C CELLS 16 from rfl, hD]
    have sc : (hear M e).screen = M.screen := by cases e <;> rfl
    refine run_next sh (by dsimp only; rw [hY]; exact desk_short Y w h s' inY (by rw [fY]; exact gd) (by rw [fY]; exact ok') (by omega) y56 (by rw [y0 0 (by decide)]; rfl) y8) ?_ ?_ <;> dsimp only <;> rw [hY, eP]
    · intro n; have := congrArg List.length n; unfold waiting at this; simp only [List.length_append, record_len] at this; omega
    · rw [sc]; exact R1 _ _ _ R'
end
end Desk
