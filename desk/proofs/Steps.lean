-- SPDX-License-Identifier: GPL-2.0-only
import StepIs
/-! # Many events: the program, its input built again each time, stays with `after` -/
namespace Desk
theorem beq_one (x : List UInt8) (p : Nat) (h : p < BIG) : (rd x (u p) == 1) = decide (at' x p = 1) := by
  rw [rd_u x h, show (1 : UInt64) = u 1 from rfl]; exact u_beq (by have := at_lt x p; unfold BIG; omega) (by decide)
theorem out_len {F s} (ok : State.Ok F s) : (out s).length = 32 + 4 * s.tree.nodes := by unfold out; rw [List.length_append, front_len ok.time, bytes_len]
/-! ## A state that is in order stays so -/
theorem key_small {F : Files} (good : F.Good) (p : Pane) (k : Nat) (h : p.what < F.count ∧ (p.pos < 65535 ∧ (F.kind p.what = 0 → p.pos + 1 < F.count))) :
    (p.key F k).what < F.count ∧ ((p.key F k).pos < 65535 ∧ (F.kind (p.key F k).what = 0 → (p.key F k).pos + 1 < F.count)) := by
  obtain ⟨g1, g2, g3, g4⟩ := good; obtain ⟨h1, h2, h3⟩ := h; have l := g4 p.what
  unfold Pane.key Pane.move; by_cases c0 : F.kind p.what = 0
  · have := h3 c0; simp only [if_pos c0]; (repeat' split) <;> (try dsimp only) <;> refine ⟨by omega, by omega, fun _ => by omega⟩
  · have : p.what ≠ 0 := fun h => c0 (by rw [h, g1])
    simp only [if_neg c0]; (repeat' split) <;> (try dsimp only) <;> refine ⟨by omega, by omega, fun h => ?_⟩ <;> first | omega | exact absurd h c0
theorem list_small {F : Files} (good : F.Good) : list.what < F.count ∧ (list.pos < 65535 ∧ (F.kind list.what = 0 → list.pos + 1 < F.count)) := by
  have := good.some; exact ⟨by show 0 < _; omega, by decide, fun _ => by show 0 + 1 < _; omega⟩
theorem next_ok {F : Files} (good : F.Good) (w h : Nat) (s : State) (ok : s.Ok F) (e : Event) (he : ∀ t, e = .tick t → t.length = 16) : (next F w h s e).Ok F := by
  obtain ⟨o1, o2, o3, o4⟩ := ok
  cases e with
  | tick t => exact ⟨he t rfl, o2, o3, o4⟩
  | key k =>
    have more : ∀ (g : Pane → Tree), (∀ p, (g p).panes = [p, list]) → s.tree.count < 16 → State.Ok F { s with focus := s.focus + 1, tree := s.tree.change g s.focus } := by
      intro g hg c; have P := change_panes g s.tree s.focus o2; rw [hg] at P
      have C : (s.tree.change g s.focus).count = s.tree.count + 1 := by unfold Tree.count at *; rw [P]; simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega
      refine ⟨o1, by dsimp only; omega, by dsimp only; omega, fun p hp => ?_⟩
      dsimp only at hp; rw [P] at hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (hp | rfl | rfl) | hp
      · exact o4 p (List.mem_of_mem_take hp)
      · exact o4 _ (getD_mem _ _ o2)
      · exact list_small good
      · exact o4 p (List.mem_of_mem_drop hp)
    have n := count_pos s.tree
    unfold next; dsimp only; split
    · exact ⟨o1, by dsimp only; split <;> omega, o3, o4⟩
    split
    · split
      · next c => exact more _ (fun p => rfl) c.1
      · exact ⟨o1, o2, o3, o4⟩
    split
    · split
      · next c => exact more _ (fun p => rfl) c.1
      · exact ⟨o1, o2, o3, o4⟩
    split
    · by_cases c : s.tree.count = 1
      · have P : s.tree.close s.focus = .pane list := by
          cases e : s.tree with
          | pane p => rfl
          | beside l r => have := count_pos l; have := count_pos r; rw [e, count_beside] at c; omega
          | above l r => have := count_pos l; have := count_pos r; rw [e, count_above] at c; omega
        rw [P]; refine ⟨o1, by dsimp only; rw [if_neg (by omega)]; show _ < 1; omega, by show 1 ≤ 16; decide, fun p hp => ?_⟩
        have hp : p ∈ [list] := hp; obtain rfl := List.mem_singleton.1 hp; exact list_small good
      · have P := close_panes s.tree s.focus o2 (by omega)
        have C : (s.tree.close s.focus).count = s.tree.count - 1 := by unfold Tree.count at *; rw [P, List.length_eraseIdx, if_pos o2]
        exact ⟨o1, by dsimp only; split <;> omega, by dsimp only; omega, fun p hp => o4 p (by dsimp only at hp; rw [P] at hp; exact List.mem_of_mem_eraseIdx hp)⟩
    split
    · split
      · exact ⟨o1, o2, o3, o4⟩
      · have J : (if s.focus + 1 < s.tree.count then s.focus + 1 else 0) < s.tree.count := by split <;> omega
        generalize (if s.focus + 1 < s.tree.count then s.focus + 1 else 0) = j at J
        have P := swap_panes s.tree s.focus j o2 J
        have C : (s.tree.swap s.focus j).count = s.tree.count := by unfold Tree.count at *; rw [P]; simp
        refine ⟨o1, by dsimp only; omega, by dsimp only; omega, fun p hp => ?_⟩
        dsimp only at hp; rw [P] at hp; rcases List.mem_or_eq_of_mem_set hp with hp | rfl
        · rcases List.mem_or_eq_of_mem_set hp with hp | rfl
          · exact o4 p hp
          · exact o4 _ (getD_mem _ _ J)
        · exact o4 _ (getD_mem _ _ o2)
    · have P := change_pane (fun p => p.key F k) s.tree s.focus o2
      refine ⟨o1, by dsimp only; rw [(change_nodes (fun p => p.key F k) s.tree s.focus).2]; exact o2, by dsimp only; rw [(change_nodes (fun p => p.key F k) s.tree s.focus).2]; exact o3, fun p hp => ?_⟩
      dsimp only at hp; rw [P] at hp; rcases List.mem_or_eq_of_mem_set hp with hp | rfl
      · exact o4 p hp
      · exact key_small good _ k (o4 _ (getD_mem _ _ o2))
/-! ## The program -/
/-- **a key**: the program gives the bytes of the next state -/
theorem step_key (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (good : (filesOf x).Good) (ok : s.Ok (filesOf x)) (hw : w < 65536) (hh : h < 65536) (what : at' x 32 ≠ 1) :
    Step.m x = (next (filesOf x) w h s (.key (two x 24))).bytes := by
  obtain ⟨_, fo, tree⟩ := H.parts ok; have few := ok.few; have n := nodes_count s.tree; have fc := ok.focus
  have ok' := next_ok good w h s ok (.key (two x 24)) (fun t e => nomatch e)
  unfold Step.m; dsimp only
  rw [show (32 : UInt64) = u 32 from rfl, beq_one x 32 (by decide), if_neg (by simpa using what), show (144 : UInt64) = u 144 from rfl, rd_u x (by decide), fo, show (24 : UInt64) = u 24 from rfl, l2_u x (by decide), show (160 : UInt64) = u 160 from rfl,
    spot_eq tree (by omega) (by omega) fc, skip_eq x _ 31 160 tree (by omega) (by omega), key_eq x w h s _ H good ok hw hh (two_lt x 24)]
  generalize next (filesOf x) w h s (.key (two x 24)) = s' at *
  have l := out_len ok'; have few' := nodes_le ok'.few
  rw [show len (out s') = u (out s').length from rfl, l, u_sub (by decide) (by omega), zeros_eq x 160 _ _ (by omega) (by unfold BIG; omega), state_bytes, ← l]; rfl
/-- **a tick** -/
theorem step_tick (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (ok : s.Ok (filesOf x)) (what : at' x 32 = 1) :
    Step.m x = (next (filesOf x) w h s (.tick (slice x 40 16))).bytes := by
  obtain ⟨t, _, _⟩ := H.parts ok; have H' := H.state
  unfold Step.m; dsimp only
  rw [show (32 : UInt64) = u 32 from rfl, beq_one x 32 (by decide), if_pos (by simpa using what), show (144 : UInt64) = u 144 from rfl, show (288 : UInt64) = u 288 from rfl, show (40 : UInt64) = u 40 from rfl, show (56 : UInt64) = u 56 from rfl,
    cpy_eq x 16 _ _ _ (by decide) (by decide) (by decide), cpy_eq x 144 _ _ _ (by decide) (by decide) (by decide)]
  rw [show 160 = 16 + 144 from rfl, slice_add, t] at H'
  have e : ∀ q : List UInt8, q.length = 16 → (State.mk q s.focus s.tree).bytes = q ++ (s.focus.toUInt8 :: List.replicate 15 0 ++ s.tree.bytes ++ List.replicate (128 - s.tree.bytes.length) 0) := by
    intro q hq; unfold State.bytes pad; simp only [List.length_append, List.length_cons, List.length_replicate, hq, List.append_assoc, List.cons_append]
    rw [show 160 - (16 + (15 + s.tree.bytes.length + 1)) = 128 - s.tree.bytes.length by omega]
  have a := e s.time ok.time; rw [show (State.mk s.time s.focus s.tree) = s from rfl, ← H'] at a
  show _ = (State.mk (slice x 40 16) s.focus s.tree).bytes
  rw [e _ (slice_len ..), ← List.append_cancel_left a]; rfl
/-- the event that stands in the input -/
def eventOf (x : List UInt8) : Event := if at' x 32 = 1 then .tick (slice x 40 16) else .key (two x 24)
theorem step_is (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (good : (filesOf x).Good) (ok : s.Ok (filesOf x)) (hw : w < 65536) (hh : h < 65536) :
    Step.m x = (next (filesOf x) w h s (eventOf x)).bytes := by
  unfold eventOf; split
  · exact step_tick x w h s H ok (by assumption)
  · exact step_key x w h s H good ok hw hh (by assumption)
theorem event_time (x : List UInt8) (t : List UInt8) (h : eventOf x = .tick t) : t.length = 16 := by
  unfold eventOf at h; split at h
  · cases h; exact slice_len ..
  · cases h
/-- an input for the state `b` and the event `e` (32 bytes: the key, 1 for a tick, the time), with the same screen and files as in `x` -/
def feed (x e b : List UInt8) : List UInt8 := x.take 24 ++ e ++ (x.drop 56).take 72 ++ b ++ x.drop 288
theorem feed_get (x e b : List UInt8) (he : e.length = 32) (hb : b.length = 160) (hx : 512 ≤ x.length) (i : Nat) :
    (feed x e b).getD i 0 = if i < 24 then x.getD i 0 else if i < 56 then e.getD (i - 24) 0 else if i < 128 then x.getD i 0 else if i < 288 then b.getD (i - 128) 0 else x.getD i 0 := by
  have l1 : (x.take 24).length = 24 := by simp; omega
  have l2 : (x.take 24 ++ e).length = 56 := by simp [he]; omega
  have l3 : (x.take 24 ++ e ++ (x.drop 56).take 72).length = 128 := by simp [he]; omega
  have l4 : (x.take 24 ++ e ++ (x.drop 56).take 72 ++ b).length = 288 := by rw [List.length_append, l3, hb]
  unfold feed; simp only [List.getD_eq_getElem?_getD]
  by_cases c4 : i < 288
  · rw [List.getElem?_append_left (by omega)]; by_cases c3 : i < 128
    · rw [List.getElem?_append_left (by omega)]; by_cases c2 : i < 56
      · rw [List.getElem?_append_left (by omega)]; by_cases c1 : i < 24
        · rw [List.getElem?_append_left (by omega), if_pos c1, List.getElem?_take_of_lt c1]
        · rw [List.getElem?_append_right (by omega), l1, if_neg c1, if_pos c2]
      · rw [List.getElem?_append_right (by omega), l2, if_neg (by omega), if_neg c2, if_pos c3, List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 56 + (i - 56) = i by omega]
    · rw [List.getElem?_append_right (by omega), l3, if_neg (by omega), if_neg (by omega), if_neg c3, if_pos c4]
  · rw [List.getElem?_append_right (by omega), l4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg c4, List.getElem?_drop, show 288 + (i - 288) = i by omega]
/-- the 32 bytes of an event -/
def Event.bytes : Event → List UInt8
  | .key k => [k.toUInt8, (k / 256).toUInt8] ++ List.replicate 30 0
  | .tick t => List.replicate 8 0 ++ 1 :: List.replicate 7 0 ++ t
def Event.Ok : Event → Prop
  | .key k => k < 65536
  | .tick t => t.length = 16
/-- the program, again and again: each time with the state that it gave before -/
def runs (x : List UInt8) (b : List UInt8) (es : List Event) : List UInt8 := es.foldl (fun b e => Step.m (feed x e.bytes b)) b
theorem event_len {e : Event} (h : e.Ok) : e.bytes.length = 32 := by cases e with | key k => rfl | tick t => have h : t.length = 16 := h; simp [Event.bytes, h]
theorem at_feed {x e b} (he : e.length = 32) (hb : b.length = 160) (hx : 512 ≤ x.length) (i : Nat) (h : (56 ≤ i ∧ i < 128) ∨ 288 ≤ i) : at' (feed x e b) i = at' x i := by
  unfold at'; rw [feed_get x e b he hb hx]; (repeat' split) <;> first | rfl | omega
theorem four_feed {x e b} (he : e.length = 32) (hb : b.length = 160) (hx : 512 ≤ x.length) (i : Nat) (h : (56 ≤ i ∧ i + 3 < 128) ∨ 288 ≤ i) : four (feed x e b) i = four x i := by
  unfold four two; rw [at_feed he hb hx i (by omega), at_feed he hb hx (i + 1) (by omega), at_feed he hb hx (i + 2) (by omega), at_feed he hb hx (i + 2 + 1) (by omega)]
/-- **the program, run for any keys and ticks one after the other, gives the bytes of the state that `after` says**; so the theorems about `after` and `next` are theorems about it -/
theorem runs_eq (x : List UInt8) (w h : Nat) (hx : 512 ≤ x.length) (wide : four x 64 = w) (high : four x 68 = h) (good : (filesOf x).Good) (away : 288 ≤ four x 516) (apart : ∀ i, (filesOf x).kind i = 3 → 288 ≤ four x (four x 516 + 20 * i + 12)) (hw : w < 65536) (hh : h < 65536) :
    ∀ (es : List Event) (s : State), s.Ok (filesOf x) → (∀ e ∈ es, e.Ok) → runs x s.bytes es = (after (filesOf x) w h s es).bytes ∧ (after (filesOf x) w h s es).Ok (filesOf x) := by
  intro es; induction es with
  | nil => intro s ok _; exact ⟨rfl, ok⟩
  | cons e es ih =>
    intro s ok hes; have he := hes e (by simp); have le := event_len he; have lb := bytes_160 ok
    have G := feed_get x e.bytes s.bytes le lb hx
    have F : filesOf (feed x e.bytes s.bytes) = filesOf x := by
      have K : (filesOf (feed x e.bytes s.bytes)).kind = (filesOf x).kind := by
        funext i; show (if i < four _ 520 then four _ (four _ 516 + 20 * i) else 0) = if i < four x 520 then four x (four x 516 + 20 * i) else 0
        rw [four_feed le lb hx 520 (by omega), four_feed le lb hx 516 (by omega), four_feed le lb hx (four x 516 + 20 * i) (by omega)]
      have L : (filesOf (feed x e.bytes s.bytes)).lines = (filesOf x).lines := by
        funext i; show (if (filesOf (feed x e.bytes s.bytes)).kind i = 3 then four _ (four _ (four _ 516 + 20 * i + 12)) else 0) = if (filesOf x).kind i = 3 then four x (four x (four x 516 + 20 * i + 12)) else 0
        rw [K]; split
        · next c => rw [four_feed le lb hx 516 (by omega), four_feed le lb hx (four x 516 + 20 * i + 12) (by omega), four_feed le lb hx _ (.inr (apart i c))]
        · rfl
      have C : (filesOf (feed x e.bytes s.bytes)).count = (filesOf x).count := four_feed le lb hx 520 (by omega)
      generalize filesOf (feed x e.bytes s.bytes) = f1 at *; generalize filesOf x = f2 at *; obtain ⟨_, _, _⟩ := f1; obtain ⟨_, _, _⟩ := f2; dsimp only at K L C; subst K L C; rfl
    have I : In (feed x e.bytes s.bytes) w h s := by
      refine ⟨by rw [four_feed le lb hx 64 (by omega), wide], by rw [four_feed le lb hx 68 (by omega), high], ?_⟩
      apply List.ext_getElem (by rw [slice_len, lb]); intro i h1 h2; rw [slice_len] at h1
      have := G (128 + i); rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ← slice_get _ 128 160 i h1] at this
      simpa [List.getD_eq_getElem?_getD, h2, h1, slice_len] using this
    have E : eventOf (feed x e.bytes s.bytes) = e := by
      have g : ∀ i, i < 32 → at' (feed x e.bytes s.bytes) (24 + i) = (e.bytes.getD i 0).toNat := fun i hi => by unfold at'; rw [G, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      unfold eventOf; have g8 := g 8 (by decide); cases e with
      | key k =>
        have hk : k < 65536 := he
        rw [show at' (feed x _ s.bytes) 32 = 0 from g8, if_neg (by decide)]; unfold two; rw [show at' (feed x _ s.bytes) 24 = _ from g 0 (by decide), show at' (feed x _ s.bytes) (24 + 1) = _ from g 1 (by decide)]
        simp [Event.bytes]; omega
      | tick t =>
        have ht : t.length = 16 := he
        rw [show at' (feed x _ s.bytes) 32 = 1 from g8, if_pos rfl]; congr 1
        apply List.ext_getElem (by rw [slice_len, ht]); intro i h1 h2; rw [slice_len] at h1
        have := G (40 + i); rw [if_neg (by omega), if_pos (by omega), show 40 + i - 24 = 16 + i by omega, ← slice_get _ 40 16 i h1] at this
        have q : (Event.tick t).bytes.getD (16 + i) 0 = t.getD i 0 := by unfold Event.bytes; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp [List.getD_eq_getElem?_getD]
        rw [q] at this; simpa [List.getD_eq_getElem?_getD, h2, h1, slice_len] using this
    have S := step_is _ w h s I (by rw [F]; exact good) (by rw [F]; exact ok) hw hh; rw [F, E] at S
    have ok' := next_ok good w h s ok e (fun t ht => by subst ht; exact he)
    have := ih (next (filesOf x) w h s e) ok' (fun e' h' => hes e' (by simp [h'])); rw [← S] at this
    exact ⟨this.1, this.2⟩
end Desk
namespace Desk
/-! ## The conditions can be met -/
/-- all that `runs_eq` wants of the input, as something that can be computed. desk/test/Table.lean asks it for the files in the image -/
def good (x : List UInt8) : Bool :=
  let F := filesOf x
  (decide (512 ≤ x.length) && decide (288 ≤ four x 516)) && ((decide (F.kind 0 = 0) && (decide (2 ≤ F.count) && decide (F.count ≤ 256))) &&
    (List.range F.count).all fun i => decide (F.lines i ≤ 4095) && (F.kind i != 3 || decide (288 ≤ four x (four x 516 + 20 * i + 12))))
theorem good_is (x : List UInt8) (h : good x = true) : 512 ≤ x.length ∧ ((filesOf x).Good ∧ (288 ≤ four x 516 ∧ ∀ i, (filesOf x).kind i = 3 → 288 ≤ four x (four x 516 + 20 * i + 12))) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6⟩ := h
  have out : ∀ i, ¬ i < (filesOf x).count → (filesOf x).kind i = 0 := fun i c => if_neg c
  refine ⟨h1, ⟨h3, h4, h5, fun i => ?_⟩, h2, fun i k => ?_⟩
  · by_cases c : i < (filesOf x).count
    · exact (h6 i c).1
    · show (if (filesOf x).kind i = 3 then _ else 0) ≤ _; rw [if_neg (by rw [out i c]; decide)]; exact Nat.zero_le _
  · by_cases c : i < (filesOf x).count
    · exact (h6 i c).2.resolve_left (fun n => n k)
    · rw [out i c] at k; cases k
/-- the state in which it begins -/
def first : State := ⟨List.replicate 16 0, 0, .beside (.pane ⟨1, 0⟩) (.above (.pane ⟨2, 0⟩) (.pane ⟨3, 0⟩))⟩
theorem first_ok (F : Files) (h : 4 ≤ F.count) : first.Ok F := by
  refine ⟨rfl, by decide, by decide, fun p hp => ?_⟩
  have hp : p ∈ [Pane.mk 1 0, ⟨2, 0⟩, ⟨3, 0⟩] := hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by decide, fun _ => by dsimp only; omega⟩
end Desk
