-- SPDX-License-Identifier: GPL-2.0-only
import Behind
import Loop
/-! # `drive` gives `step` its events, and runs the tools: from one answer of `step` to the next -/
namespace Base
open Step (kind payload state big4 call reply program)
/-- after fewer rounds `step` has given its next answer `o`; nothing was drawn, and `P` is still so -/
def Then (O : Outside) (P : Mem → Cells → Prop) (n : Int) (out : Option (State × List UInt8)) (d : List (Nat × Nat × List UInt8)) (o : List UInt8) : Prop :=
  ∃ k < n, ∃ s' c' v', Goes O k out s' c' v' ∧ Answered P s' c' v' o ∧ s'.drawn = d
theorem Then.more {O P n n' out d o} (h : Then O P n out d o) (l : n ≤ n') : Then O P n' out d o := by obtain ⟨k, hk, h⟩ := h; exact ⟨k, by omega, h⟩
theorem payload_len {o : List UInt8} {N : Nat} (h : N = big4 (o.drop 1)) (h' : 5 + N ≤ o.length) : (payload o).length = N := by rw [payload, List.length_take, List.length_drop, ← h]; omega
theorem state_len {o : List UInt8} {N : Nat} (h : N = big4 (o.drop 1)) : (state o).length = o.length - 5 - N := by rw [state, List.length_drop, List.length_drop, ← h]
/-- the state of `step` lies in its place, and `drive` knows how long it is -/
structure Holding (P : Mem → Cells → Prop) (st : List UInt8) (w : Mem) (c : Cells) : Prop where
  long : (c 7).toNat = st.length
  room : st.length ≤ 1048576
  state : slice w ST st.length = st
  rest : P w c
/-- `Holding` stays so, if nothing in these places changes -/
theorem Holding.stay {P st w c w' c'} (hP : Calm P) (H : Holding P st w c) (h7 : c' 7 = c 7) (hc : ∀ i < 48, i ∉ scratch → c' i = c i)
    (hw : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < EV ∨ EV + 1048576 ≤ i → w' i = w i) : Holding P st w' c' := by
  have := H.room
  have e : slice w' ST st.length = slice w ST st.length := slice_congr fun i h1 h2 => hw i (by simp only [ST] at h1; omega) (by simp only [ST, CELLS] at *; omega) (by simp only [ST, EV] at *; omega)
  refine ⟨by rw [h7]; exact H.long, H.room, by rw [e]; exact H.state, hP _ _ _ _ H.rest hc fun b m h1 h2 h3 => slice_congr fun i _ _ => hw i (by omega) (by omega) (by simp only [ST, EV] at *; omega)⟩
/-- `step` gets this event with this state: that is not too long, and neither is its answer -/
structure Fit (ev st : List UInt8) : Prop where
  input : 4 + ev.length + st.length ≤ 1048576
  output : (call ev st).length ≤ 2097152
theorem pk_0 (x : List UInt8) (a w : UInt64) : Drive.pk x a w [] = bytes [.pk a w] := pk_b x a w []
theorem ce_0 (x : List UInt8) (i w : UInt64) : Drive.ce x i w [] = bytes [.ce i w] := ce_b x i w []
theorem cp_0 (x : List UInt8) (a b n : UInt64) : Drive.cp x a b n [] = bytes [.cp a b n] := cp_b x a b n []
theorem run_0 (x : List UInt8) (p n : UInt64) : Drive.run x p n [] = bytes [.prog p n] := run_b x p n []
/-- **an event of one byte** -/
theorem tell_ok {O n s c x out P st} (R : Ours O) (hP : Calm P) (b : UInt64) (h : Holds s.mem c) (H : Holding P st s.mem c) (F : Fit [b.toUInt8] st) (h7 : Drive.g x 7 = c 7)
    (hr : Comes O n s (Drive.tell x b []) out) : Then O P n out s.drawn (call [b.toUInt8] st) := by
  unfold Drive.tell at hr
  rw [step_app, eVE_eq, pk_0, h7] at hr
  have a : low 0x1500000 = EV := rfl
  have e : effect O (s.mem, c) [.pk 0x1500000 b] = (write s.mem EV (word b), c) := by rw [effect, effect, Act.on, a]
  have e1 : slice (write s.mem EV (word b)) EV 1 = [b.toUInt8] := slice_part s.mem EV 0 1 (word b) (by rw [word_len]; decide)
  have e2 : slice (write s.mem EV (word b)) ST (c 7).toNat = st := by rw [slice_other _ _ _ _ _ (.inl (by rw [H.long]; have := H.room; simp only [ST, EV]; omega)), H.long, H.state]
  have q : Step.m (size4 (UInt64.toNat 1) ++ slice (effect O (s.mem, c) [.pk 0x1500000 b]).1 EV (UInt64.toNat 1) ++ slice (effect O (s.mem, c) [.pk 0x1500000 b]).1 ST (c 7).toNat) = call [b.toUInt8] st := by
    rw [e]; dsimp only; rw [show UInt64.toNat 1 = 1 from rfl, e1, e2]; rfl
  obtain ⟨k, hk, s', c', v', g1, g2, g3⟩ := run_call (P := P) (d := s.drawn) R hP [.pk 0x1500000 b] h ⟨⟨.inl (by decide), by show _ ≤ _; decide⟩, trivial⟩ x 1 (c 7) (by have := F.input; rw [H.long]; exact this) (by rw [q]; exact F.output)
    (Holding.stay hP H (w' := write s.mem (low 0x1500000) (word b)) rfl (fun _ _ _ => rfl) (fun i _ _ h3 => write_off _ _ _ _ (by rw [a, word_len]; omega))).rest hr
  exact ⟨k, hk, s', c', v', g1, by rw [q] at g2; exact g2, g3⟩
/-- **an answer of `n` bytes**, which are there already -/
theorem came_ok {O n s c x out P st} (R : Ours O) (hP : Calm P) (m : UInt64) (p : List UInt8) (h : Holds s.mem c) (H : Holding P st s.mem c) (F : Fit (2 :: p) st) (h7 : Drive.g x 7 = c 7) (hm : m.toNat = p.length) (hp : slice s.mem (EV + 1) p.length = p) (hl : p.length < 1048576)
    (hr : Comes O n s (Drive.came x m []) out) : Then O P n out s.drawn (call (2 :: p) st) := by
  unfold Drive.came at hr
  rw [step_app, eVE_eq, cEL_eq, ce_0, cp_b, h7] at hr
  have a : low 0x1500000 = EV := rfl
  have a' : low (0x1200000 + 360) = CELLS + 360 := rfl
  have a1 : low 1 = 1 := rfl
  have m1 : (m + 1).toNat = p.length + 1 := by rw [UInt64.toNat_add, hm]; simp; omega
  have e0 : slice (write s.mem (CELLS + 360) (word 2)) (CELLS + 360) 1 = [2] := slice_part s.mem (CELLS + 360) 0 1 (word 2) (by rw [word_len]; decide)
  have e : effect O (s.mem, c) [.ce 45 2, .cp (0x1200000 + 360) 0x1500000 1] = (write (write s.mem (CELLS + 360) (word 2)) EV [2], set c 45 2) := by
    rw [effect, effect, effect, Act.on, Act.on, a, a', a1, show UInt64.toNat 45 = 45 from rfl, show CELLS + 8 * 45 = CELLS + 360 from rfl]; dsimp only; rw [e0]
  have q : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < EV ∨ EV + 1048576 ≤ i → write (write s.mem (CELLS + 360) (word 2)) EV [2] i = s.mem i := fun i _ h2 h3 => by
    rw [write_off _ _ _ _ (by simp; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  have H' := Holding.stay hP H (w' := write (write s.mem (CELLS + 360) (word 2)) EV [2]) (c' := set c 45 2) (set_other _ 45 7 _ (by decide)) (fun i _ hi => set_other _ _ _ _ (fun z => hi (by rw [z]; decide))) q
  have e1 : slice (write (write s.mem (CELLS + 360) (word 2)) EV [2]) EV (p.length + 1) = 2 :: p := by
    rw [show p.length + 1 = 1 + p.length from Nat.add_comm _ _, slice_append, show slice (write (write s.mem (CELLS + 360) (word 2)) EV [2]) EV 1 = [2] from slice_part _ EV 0 1 [2] (by decide), slice_other _ _ _ _ _ (.inr (by simp)), slice_other _ _ _ _ _ (.inr (by rw [word_len]; simp [EV, CELLS]))]
    rw [hp]; rfl
  have q : Step.m (size4 (m + 1).toNat ++ slice (effect O (s.mem, c) [.ce 45 2, .cp (0x1200000 + 360) 0x1500000 1]).1 EV (m + 1).toNat ++ slice (effect O (s.mem, c) [.ce 45 2, .cp (0x1200000 + 360) 0x1500000 1]).1 ST (c 7).toNat) = call (2 :: p) st := by
    rw [e]; dsimp only; rw [m1, e1, H.long, H'.state, call, List.length_cons]
  obtain ⟨k, hk, s', c', v', g1, g2, g3⟩ := run_call (P := P) (d := s.drawn) R hP [.ce 45 2, .cp (0x1200000 + 360) 0x1500000 1] h ⟨⟨by show UInt64.toNat 45 < 48; decide, trivial⟩, ⟨.inl (by decide), by show _ ∧ _; decide⟩, trivial⟩ x (m + 1) (c 7)
    (by have := F.input; rw [H.long, m1]; simpa using this) (by rw [q]; exact F.output) (by rw [e]; exact H'.rest) hr
  exact ⟨k, hk, s', c', v', g1, by rw [q] at g2; exact g2, g3⟩
theorem m_ended (c : Cells) (v : List UInt8) (h : c 4 = 6) : Drive.m (seen c v) = Drive.ended (seen c v) [] := by phase h
theorem m_lines (c : Cells) (v : List UInt8) (h : c 4 = 5) : Drive.m (seen c v) = Drive.lines (seen c v) [] := by phase h
/-- what `step` gets back from tool `t` -/
def answer (t : UInt8) (blk : List UInt8) : List UInt8 := if (program t blk).length - (if t = 2 then 0 else 1) ≤ 900000 ∧ ¬(t = 5 ∧ 100000 < (blk.drop 1).count 10) then 2 :: program t blk else [1]
theorem act2 {O W a b} : effect O W [a, b] = b.on O (a.on O W) := rfl
/-- **a tool**: its input lies at the place of the event -/
theorem tool_ok {O n s c x out P st} (R : Ours O) (hP : Calm P) (t : UInt8) (ht : 1 ≤ t) (ht' : t ≤ TOOLS) (m : UInt64) (blk : List UInt8) (h : Holds s.mem c) (H : Holding P st s.mem c) (h41 : c 41 = t.toUInt64)
    (hm : m.toNat = blk.length) (hb : slice s.mem EV blk.length = blk) (hl : blk.length ≤ 1048576) (h5 : ¬(t = 5 ∧ 100000 < (blk.drop 1).count 10)) (F : Fit (answer t blk) st)
    (hr : Comes O n s (Drive.tool x t.toUInt64 m []) out) : Then O P n out s.drawn (call (answer t blk) st) := by
  unfold Drive.tool at hr
  rw [nxt_app, eVE_eq, cp_0, run_b] at hr
  have t7 : 1 ≤ t.toNat ∧ t.toNat ≤ TOOLS := ⟨UInt8.le_iff_toNat_le.1 ht, UInt8.le_iff_toNat_le.1 ht'⟩
  have t15 : Step.place t ≠ 15 := by unfold Step.place; split <;> rename_i c <;> simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at c <;> omega
  have t23 : Step.place t < MANY := by unfold Step.place; split <;> rename_i c <;> simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at c <;> omega
  have t0 : low (if t.toUInt64 < 8 then t.toUInt64 else t.toUInt64 + 9) = Step.place t := by
    have e : (t.toUInt64 < 8) ↔ t < 8 := by rw [lt64, UInt8.lt_iff_toNat_lt]; simp
    unfold Step.place low; by_cases c : t < 8
    · rw [if_pos (e.2 c), if_pos c, UInt8.toNat_toUInt64]; omega
    · rw [if_neg (fun z => c (e.1 z)), if_neg c, UInt64.toNat_add, UInt8.toNat_toUInt64, show UInt64.toNat 9 = 9 from rfl]; omega
  generalize (if t.toUInt64 < 8 then t.toUInt64 else t.toUInt64 + 9) = pt at t0 hr
  have m0 : low m = blk.length := by rw [low_of m (by omega), hm]
  have l0 : low 0 = 0 := rfl
  have lE : low 0x1500000 = EV := rfl
  obtain ⟨k, hk, s1, ⟨g1, g2⟩, g3, g4⟩ := run_part (d := s.drawn) R [.cp 0x1500000 0 m, .prog pt m] h
    ⟨⟨.inr (by rw [l0, m0]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lE, l0, m0]; simp only [EV, size]; omega⟩, ⟨by show low _ ≠ 15 ∧ low _ < MANY; rw [t0]; exact ⟨t15, t23⟩, by show low m ≤ _; rw [m0]; exact hl⟩, trivial⟩ x 6 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
  have e : effect O (s.mem, c) [.cp 0x1500000 0 m, .prog pt m] = (after (write s.mem 0 blk) (O.program (Step.place t) blk), ran c (O.program (Step.place t) blk)) := by
    rw [act2, Act.on, Act.on, l0, lE, m0, t0, hb]; dsimp only
    rw [show slice (write s.mem 0 blk) 0 blk.length = blk from slice_write ..]
  rw [e] at g1 g2 g3; dsimp only at g1 g2 g3
  have w0 : Holds (write s.mem 0 blk) c := h.other _ _ (.inr (by simp only [CELLS]; omega))
  obtain ⟨-, a2, a3⟩ := after_holds w0 (O.program (Step.place t) blk) (fun l q => R.short _ _ _ q)
  have K : Kept 4194304 s.mem s1.mem := ((Kept.low _ _ _ (by omega)).trans a2).trans (g3.more (by decide))
  have d1 : s1.drawn = s.drawn := g4
  rw [m_ended _ _ (set_same ..), Drive.ended] at g2
  have c7 : ran c (O.program (Step.place t) blk) 7 = c 7 := by cases O.program (Step.place t) blk <;> (rw [ran, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide)])
  have c41 : ran c (O.program (Step.place t) blk) 41 = t.toUInt64 := by rw [← h41]; cases O.program (Step.place t) blk <;> (rw [ran, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide)])
  simp only [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 41 (by decide), show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 41 = 41 from rfl, set_other _ 4 0 _ (by decide), set_other _ 4 1 _ (by decide), set_other _ 4 41 _ (by decide), c41] at g2
  have H1 : Holding P st s1.mem (set (ran c (O.program (Step.place t) blk)) 4 6) := Holding.stay hP H (by rw [set_other _ _ _ _ (by decide), c7])
    (fun i _ hi => by
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      rw [set_other _ _ _ _ hi.2.2.2.1]; cases O.program (Step.place t) blk <;> (rw [ran, set_other _ _ _ _ hi.2.1, set_other _ _ _ _ hi.1]))
    (fun i i1 i2 _ => by have := congrArg (fun l => l.getD 0 0) (K i 1 i1 (by omega)); simpa [slice] using this)
  have hx : Drive.g (seen (set (ran c (O.program (Step.place t) blk)) 4 6) (slice (after (write s.mem 0 blk) (O.program (Step.place t) blk)) (UInt64.toNat 0) (UInt64.toNat 0))) 7 = set (ran c (O.program (Step.place t) blk)) 4 6 7 := g_seen _ _ 7 (by decide)
  have tool := R.tool t blk ht ht' hl
  have t2 : (t.toUInt64 == 2) = decide (t = 2) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact (u8c t 2).to_iff
  rw [t2] at g2
  cases q : O.program (Step.place t) blk with
  | none =>
    rw [q] at g2 tool; simp only [ran, set_same, set_other _ 1 0 _ (show 0 ≠ 1 by decide)] at g2
    rw [if_pos (by simp)] at g2; rw [q] at g1 H1 hx
    have := tell_ok R hP 1 g1 H1 (by have := F; unfold answer at this; rw [if_neg tool] at this; exact this) hx g2
    unfold answer; rw [if_neg tool, ← d1]; exact this.more (by omega)
  | some l =>
    have hl2 := R.short _ _ _ q
    have a3' := a3 l q
    rw [q] at g2 tool g1 H1 hx a3 g3; simp only [ran, set_same, set_other _ 1 0 _ (show 0 ≠ 1 by decide)] at g2
    dsimp only at tool; subst tool
    have n1 : (UInt64.ofNat (program t blk).length).toNat = (program t blk).length := by simp; omega
    have cond : ((0 : UInt64) != 0 || decide ((900000 : UInt64) + (if decide (t = 2) = true then 0 else 1) < UInt64.ofNat (program t blk).length)) = true ↔ ¬((program t blk).length - (if t = 2 then 0 else 1) ≤ 900000) := by
      rw [show ((0 : UInt64) != 0) = false from rfl, Bool.false_or, decide_eq_true_eq, lt64, n1]
      by_cases z : t = 2
      · rw [if_pos z, if_pos (by simpa using z), show UInt64.toNat (900000 + 0) = 900000 from rfl]; omega
      · rw [if_neg z, if_neg (by simpa using z), show UInt64.toNat (900000 + 1) = 900001 from rfl]; omega
    by_cases z : (program t blk).length - (if t = 2 then 0 else 1) ≤ 900000
    · rw [if_neg (fun y => cond.1 y z), came_app, cp_0, oUT_eq, eVE_eq] at g2
      have lp : (program t blk).length ≤ 900001 := by by_cases y : t = 2 <;> simp [y] at z ⊢ <;> omega
      have lO : low 0x200000 = OUT := rfl
      have lE1 : low (0x1500000 + 1) = EV + 1 := rfl
      have ln : low (UInt64.ofNat (program t blk).length) = (program t blk).length := by rw [low_of _ (by omega), n1]
      obtain ⟨w2, k2, hk2, g2⟩ := run_act (O := O) (n := k) (w := s1.mem) (d := s1.drawn) R.short (.cp 0x200000 (0x1500000 + 1) (UInt64.ofNat (program t blk).length)) g1 (.inl (by rw [lE1]; decide)) (by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, lE1, ln]; simp only [OUT, EV, size]; omega) (by rw [bytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at g2; exact g2)
      have o2 : slice s1.mem OUT (program t blk).length = program t blk := by rw [g3 _ _ (by decide) (.inl (by simp only [OUT, CELLS]; omega))]; exact a3 _ rfl
      rw [Act.on, lO, lE1, ln, o2] at g2 w2
      have H2 := Holding.stay hP H1 (w' := write s1.mem (EV + 1) (program t blk)) rfl (fun _ _ _ => rfl) (fun i _ _ h3 => write_off _ _ _ _ (by omega))
      have := came_ok R hP _ (program t blk) w2 H2 (by have := F; unfold answer at this; rw [if_pos ⟨z, h5⟩] at this; exact this) hx n1 (slice_write ..) (by omega) g2
      unfold answer; rw [if_pos ⟨z, h5⟩, ← d1]; exact this.more (by omega)
    · rw [if_pos (cond.2 z)] at g2
      have := tell_ok R hP 1 g1 H1 (by have := F; unfold answer at this; rw [if_neg (fun y => z y.1)] at this; exact this) hx g2
      unfold answer; rw [if_neg (fun y => z y.1), ← d1]; exact this.more (by omega)
/-! ## `sort`: its lines are counted first, in pieces -/
theorem newl_eq (x : List UInt8) (hx : x.length < 2 ^ 32) (fuel : Nat) : ∀ (i e k : UInt64), i.toNat ≤ e.toNat → e.toNat ≤ x.length → e.toNat - i.toNat ≤ fuel → k.toNat + (e.toNat - i.toNat) < 2 ^ 40 → (Drive.newl fuel x i e k).toNat = k.toNat + ((x.take e.toNat).drop i.toNat).count 10 := by
  induction fuel with
  | zero => intro i e k h1 h2 h3 _; rw [Drive.newl, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; simp
  | succ f ih =>
    intro i e k h1 h2 h3 h4
    rw [Drive.newl]
    by_cases q : i.toNat < e.toNat
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have g : rd x i = (x[i.toNat]'(by omega)).toUInt64 := by show (x.getD i.toNat 0).toUInt64 = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have d : (x.take e.toNat).drop i.toNat = x[i.toNat]'(by omega) :: (x.take e.toNat).drop (i.toNat + 1) := by rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
      rw [if_pos (by rw [lt64]; exact q), g, d, List.count_cons]
      have z : (((x[i.toNat]'(by omega)).toUInt64 == 10) = true) = ((x[i.toNat]'(by omega) == 10) = true) := by simp only [beq_iff_eq]; exact u8c _ 10
      simp only [z]; split
      · have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        rw [ih _ _ _ (by omega) h2 (by omega) (by omega), i1, k1]; omega
      · rw [ih _ _ _ (by omega) h2 (by omega) (by omega), i1]; omega
    · rw [if_neg (by rw [lt64]; exact q), List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; simp
theorem seen_len (c : Cells) (v : List UInt8) : (seen c v).length = 384 + v.length := by rw [seen, List.length_append, bytes_len]
theorem seen_part (c : Cells) (v : List UInt8) (m : Nat) : ((seen c v).take (384 + m)).drop 384 = v.take m := by
  rw [seen, List.take_append, bytes_len, List.drop_append, List.length_take, bytes_len, List.drop_eq_nil_of_le (by rw [List.length_take, bytes_len]; omega)]; simp
theorem ev_place (j : Nat) (h : j ≤ 1048576) : EV + j < 4294967296 ∧ 2097152 ≤ EV + j ∧ CELLS + 384 ≤ EV + j := by simp only [EV, CELLS]; omega
theorem lines_ok {O out P st} (R : Ours O) (hP : Calm P) (blk : List UInt8) (hl : blk.length ≤ 1048576) (F : Fit (answer 5 blk) st) (g : Nat) : ∀ {n s c v} (i : Nat), blk.length - i = g → Goes O n out s c v → c 4 = 5 → Holding P st s.mem c → c 41 = 5 → (c 8).toNat = blk.length → slice s.mem EV blk.length = blk →
    1 ≤ i → (c 30).toNat = i → (i = 1 ∨ i ≤ blk.length) → (c 40).toNat = ((blk.take i).drop 1).count 10 → v = slice s.mem (EV + i) 60000 → Then O P n out s.drawn (call (answer 5 blk) st) := by
  induction g using Nat.strongRecOn with
  | _ g ih =>
    intro n s c v i hg ⟨h, hr⟩ h4 H h41 h8 hb i1 h30 hi h40 hv
    rw [m_lines _ _ h4, Drive.lines] at hr
    simp only [g_seen _ _ 8 (by decide), g_seen _ _ 30 (by decide), g_seen _ _ 40 (by decide), show UInt64.toNat 8 = 8 from rfl, show UInt64.toNat 30 = 30 from rfl, show UInt64.toNat 40 = 40 from rfl] at hr
    have vl : v.length = 60000 := by rw [hv, slice_len]
    -- how many bytes of the view belong to the input
    have hm : ∃ m : UInt64, m = (if c 8 < c 30 then 0 else Drive.least (seen c v) (c 8 - c 30) 60000) ∧ m.toNat = min (blk.length - i) 60000 := by
      refine ⟨_, rfl, ?_⟩; split <;> rename_i q <;> rw [lt64, h8, h30] at q
      · rw [show UInt64.toNat 0 = 0 from rfl]; omega
      · have s1 : (c 8 - c 30).toNat = blk.length - i := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h8, h30]
        rw [Drive.least]; split <;> rename_i q2 <;> rw [lt64, s1, show UInt64.toNat 60000 = 60000 from rfl] at q2
        · rw [s1]; omega
        · rw [show UInt64.toNat 60000 = 60000 from rfl]; omega
    obtain ⟨m, me, mn⟩ := hm; rw [← me] at hr
    have m3 : (384 + m).toNat = 384 + m.toNat := by rw [UInt64.toNat_add, show UInt64.toNat 384 = 384 from rfl]; omega
    have c40 : (c 40).toNat ≤ 1048576 := by rw [h40]; refine Nat.le_trans List.count_le_length ?_; simp; omega
    have K : (Drive.newl (len' (seen c v)) (seen c v) 384 (384 + m) (c 40)).toNat = ((blk.take (i + m.toNat)).drop 1).count 10 := by
      rw [newl_eq _ (by rw [seen_len]; omega) _ _ _ _ (by rw [m3]; simp) (by rw [m3, seen_len]; omega) (by rw [m3, show UInt64.toNat 384 = 384 from rfl]; show _ ≤ (seen c v).length; rw [seen_len]; omega) (by rw [m3, show UInt64.toNat 384 = 384 from rfl]; omega), m3, show UInt64.toNat 384 = 384 from rfl, seen_part, h40]
      have e : v.take m.toNat = (blk.drop i).take m.toNat := by
        by_cases z : i ≤ blk.length
        · rw [hv, slice_take _ _ _ _ (by omega)]
          conv => rhs; rw [← hb, slice_drop _ _ _ _ z, slice_take _ _ _ _ (by omega)]
        · rw [show m.toNat = 0 by omega]; simp
      rw [e, List.take_add, List.drop_append, List.count_append]
      by_cases z : 1 ≤ (blk.take i).length
      · rw [show 1 - (blk.take i).length = 0 by omega, List.drop_zero]
      · rw [List.drop_eq_nil_of_le (as := blk) (i := i) (by rw [List.length_take] at z; omega)]; simp
    generalize Drive.newl (len' (seen c v)) (seen c v) 384 (384 + m) (c 40) = k at hr K
    have p1 : (c 30 + 60000).toNat = i + 60000 := by rw [UInt64.toNat_add, h30]; simp; omega
    have g7 : Drive.g (seen c v) 7 = c 7 := g_seen c v 7 (by decide)
    split at hr
    · -- another piece
      rename_i q; rw [lt64, p1, h8] at q
      rw [nxt_app, ce_0, ce_b, eVE_eq] at hr
      have ea : (0x1500000 + c 30 + 60000).toNat = EV + (i + 60000) := by
        have a1 : (0x1500000 : UInt64).toNat = 22020096 := by decide
        have a2 : (0x1500000 + c 30).toNat = 22020096 + i := by rw [UInt64.toNat_add, a1, h30]; omega
        rw [UInt64.toNat_add, a2]; simp only [EV, UInt64.reduceToNat]; omega
      have hi' : i + 60000 ≤ 1048576 := by omega
      have f1 : allFine O (s.mem, c) [.ce 40 k, .ce 30 (c 30 + 60000)] := ⟨⟨by show UInt64.toNat 40 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 30 < 48; decide, trivial⟩, trivial⟩
      have z6 : UInt64.toNat 60000 = 60000 := by simp only [UInt64.reduceToNat]
      have f2 : (0x1500000 + c 30 + 60000).toNat + UInt64.toNat 60000 ≤ size := by rw [ea, z6]; simp only [EV, size]; omega
      have f3 : UInt64.toNat 60000 ≤ 1048576 - 384 := by rw [z6]; omega
      have f4 : 2097152 ≤ (0x1500000 + c 30 + 60000).toNat := by rw [ea]; exact (ev_place _ hi').2.1
      have f5 : CELLS + 384 ≤ (0x1500000 + c 30 + 60000).toNat := by rw [ea]; exact (ev_place _ hi').2.2
      obtain ⟨k2, hk, s1, g1, g3, g4⟩ := run_part (d := s.drawn) R [.ce 40 k, .ce 30 (c 30 + 60000)] h f1 (seen c v) 5 (0x1500000 + c 30 + 60000) 60000 f2 f3 (.inr f4) (.inr (.inr f5)) hr
      have e : effect O (s.mem, c) [.ce 40 k, .ce 30 (c 30 + 60000)] = (write (write s.mem (CELLS + 320) (word k)) (CELLS + 240) (word (c 30 + 60000)), set (set c 40 k) 30 (c 30 + 60000)) := rfl
      rw [e] at g1 g3; dsimp only at g1 g3
      have K1 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by
        have := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); simp only [slice, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.add_zero] at this
        rw [this, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      have K2 : ∀ a n, EV ≤ a → slice s1.mem a n = slice s.mem a n := fun a n ha => slice_congr fun i _ _ => K1 i (by simp only [EV] at ha; omega) (.inr (by simp only [EV, CELLS] at *; omega))
      have K3 : slice (write (write s.mem (CELLS + 320) (word k)) (CELLS + 240) (word (c 30 + 60000))) (EV + (i + 60000)) 60000 = slice s1.mem (EV + (i + 60000)) 60000 := (g3 _ _ (by simp only [EV]; omega) (.inr (by simp only [EV, CELLS]; omega))).symm
      have := ih (blk.length - (i + 60000)) (by omega) (s := s1) (i + 60000) rfl g1 (set_same ..) (Holding.stay hP H rfl (fun i _ hi => by
          simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          rw [set_other _ _ _ _ hi.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.2.1]) fun i i1 i2 _ => K1 i i1 i2)
        h41 h8 (by rw [K2 _ _ (Nat.le_refl _)]; exact hb) (by omega) p1 (.inr (by omega)) (by show k.toNat = _; rw [K, mn, show min (blk.length - i) 60000 = 60000 by omega]) (by rw [ea, show UInt64.toNat 60000 = 60000 from rfl, K3])
      rw [show s1.drawn = s.drawn from g4] at this; exact this.more (by omega)
    · rename_i q; rw [lt64, p1, h8] at q
      have K' : k.toNat = (blk.drop 1).count 10 := by rw [K, List.take_of_length_le (by omega)]
      split at hr
      · rename_i z; rw [lt64, K', show UInt64.toNat 100000 = 100000 from rfl] at z
        unfold answer; rw [if_neg (fun y => y.2 ⟨rfl, z⟩)]; exact tell_ok R hP 1 h H (by have := F; unfold answer at this; rw [if_neg (fun y => y.2 ⟨rfl, z⟩)] at this; exact this) g7 hr
      · rename_i z; rw [lt64, K', show UInt64.toNat 100000 = 100000 from rfl] at z
        exact tool_ok R hP 5 (by decide) (by decide) (c 8) blk h H h41 h8 hb hl (fun y => z y.2) F hr
/-! ## An answer of `step`, taken apart -/
theorem run_more {O out r} (hS : Short O) (a : Act) (l : List Act) {n w c d} (h : Holds w c) (hf : allFine O (w, c) (a :: l)) (hr : Comes O n ⟨w, d⟩ (bytes (a :: l) ++ r) out) :
    Holds (effect O (w, c) (a :: l)).1 (effect O (w, c) (a :: l)).2 ∧ ∃ k < n, Comes O k ⟨(effect O (w, c) (a :: l)).1, drew O (w, c) (a :: l) ++ d⟩ r out := by
  obtain ⟨h1, k, hk, hr⟩ := run_act hS a h hf.1.1 hf.1.2 (by rw [bytes, List.flatMap_cons, List.append_assoc] at hr; exact hr)
  obtain ⟨h2, k2, hk2, hr⟩ := run_acts hS l h1 hf.2 hr
  exact ⟨h2, k2, by omega, by rw [effect, drew, List.append_assoc]; exact hr⟩
theorem two_more (l : List Act) (a b : Act) : l ++ [a] ++ [b] = l ++ [a, b] := by simp
theorem bytes_append (l l' : List Act) : bytes (l ++ l') = bytes l ++ bytes l' := by simp [bytes]
/-- the state is put to its place, and `drive` knows how long it is; `W`: what is wanted, `N` bytes belong to it -/
structure Taken (P : Mem → Cells → Prop) (c : Cells) (o : List UInt8) (s1 : State) (c1 : Cells) (N : Nat) : Prop where
  holds : Holds s1.mem c1
  holding : Holding P (state o) s1.mem c1
  same : ∀ i, i ≠ 7 → c1 i = c i
  long : N = (payload o).length
  out : slice s1.mem OUT o.length = o
  room : 5 + N ≤ o.length
  room' : o.length ≤ 2097152
theorem Taken.payload {P c o s1 c1 N} (T : Taken P c o s1 c1 N) (i m : Nat) (h : i + m ≤ N) : slice s1.mem (OUT + 5 + i) m = ((payload o).drop i).take m := by
  have hN := T.long; have r := T.room; have b := T.room'
  have e : slice s1.mem (OUT + 5 + i) m = (o.drop (5 + i)).take m := by
    conv => rhs; rw [← T.out, slice_drop _ _ _ _ (by omega), slice_take _ _ _ _ (by omega)]
    rw [Nat.add_assoc]
  have l : big4 (o.drop 1) = N ∨ N = o.length - 5 := by rw [hN, Step.payload, List.length_take, List.length_drop]; omega
  rw [e, Step.payload, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left]
  rw [hN, Step.payload, List.length_take] at h; omega
theorem taken {O n s c v o out P D} (R : Ours O) (hP : Calm P) (W : Step.Takes D o) (h0 : kind o = 0 → (payload o).length = (c 6 * (c 5 + 2) * 2).toNat) (A : Answered P s c v o) (hr : Goes O n out s c v) :
    ∃ k < n, ∃ s1 c1, ∃ N S : UInt64, Taken P c o s1 c1 N.toNat ∧ c1 7 = S ∧ s1.drawn = s.drawn ∧ (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < ST ∨ ST + 1048576 ≤ i → s1.mem i = s.mem i) ∧
      ((kind o = 0 ∧ N = c 6 * (c 5 + 2) * 2 ∧ Comes O k s1 (Drive.draw (seen c v) 0 N (Drive.cp (seen c v) (0x200000 + 5) 0x1360000 N [])) out) ∨
       (kind o = 1 ∧ 3 < N.toNat ∧ Comes O k s1 (Drive.open' (seen c v) (N - 4) []) out) ∨ (kind o = 2 ∧ 0 < N.toNat ∧ Comes O k s1 (Drive.start (seen c v) (N - 1) []) out) ∨
       (kind o = 4 ∧ Comes O k s1 (Drive.step (seen c v) 0 S []) out)) := by
  obtain ⟨N, S, n1, n2, n3, n4, n5, q, hq, hx⟩ := wants_go A ⟨W.whole, by have := W.next; omega⟩ hr
  have H := hr.1
  have lN := payload_len n1 n2; have lS := state_len n1
  have lo := A.room
  have aN : low (0x200000 + 5 + N) = OUT + 5 + N.toNat := by
    have a1 : (0x200000 + 5 : UInt64).toNat = 2097157 := by decide
    have a2 : (0x200000 + 5 + N).toNat = 2097157 + N.toNat := by rw [UInt64.toNat_add, a1]; omega
    rw [low_of _ (by omega), a2]; simp only [OUT]
  have aT : low 0x1400000 = ST := rfl
  have aS : low S = S.toNat := low_of _ (by omega)
  have so : slice s.mem (OUT + 5 + N.toNat) S.toNat = state o := by
    rw [state, List.drop_drop, ← n1]; conv => rhs; rw [← A.out, slice_drop _ _ _ _ (by omega)]
    rw [Nat.add_assoc, n3, Nat.sub_sub]
  have so' : S.toNat = (state o).length := by rw [lS, n3]
  have fine : allFine O (s.mem, c) [.cp (0x200000 + 5 + N) 0x1400000 S, .ce 7 S] := ⟨⟨.inl (by rw [aT]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [aN, aT, aS]; simp only [OUT, ST, size]; omega⟩, ⟨by show UInt64.toNat 7 < 48; decide, trivial⟩, trivial⟩
  have e : effect O (s.mem, c) [.cp (0x200000 + 5 + N) 0x1400000 S, .ce 7 S] = (write (write s.mem ST (state o)) (CELLS + 56) (word S), set c 7 S) := by
    rw [act2, Act.on, Act.on, aN, aT, aS, so]; rfl
  have go : ∀ f : List UInt8 → List UInt8, f q = q ++ f [] → Comes O n s (f q) out → ∃ k < n, Comes O k ⟨write (write s.mem ST (state o)) (CELLS + 56) (word S), s.drawn⟩ (f []) out ∧ Holds (write (write s.mem ST (state o)) (CELLS + 56) (word S)) (set c 7 S) := by
    intro f hf hr
    rw [hf, hq] at hr; obtain ⟨h1, k, hk, hr⟩ := run_more (d := s.drawn) R.short _ _ H fine hr
    rw [e] at h1 hr; exact ⟨k, hk, hr, h1⟩
  have K : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < ST ∨ ST + 1048576 ≤ i → write (write s.mem ST (state o)) (CELLS + 56) (word S) i = s.mem i := fun i _ i2 i3 => by
    rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by omega)]
  have o' : slice (write (write s.mem ST (state o)) (CELLS + 56) (word S)) OUT o.length = o := by
    rw [slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, ST]; omega)), A.out]
  have T : ∀ h, Taken P c o ⟨write (write s.mem ST (state o)) (CELLS + 56) (word S), s.drawn⟩ (set c 7 S) N.toNat := fun h => by
    refine ⟨h, ⟨so', by omega, ?_, ?_⟩, fun i hi => set_other _ _ _ _ hi, lN.symm, o', n2, lo⟩
    · rw [slice_other _ _ _ _ _ (.inr (by rw [word_len]; decide)), slice_write]
    · refine hP _ _ _ _ A.rest (fun i _ hi => set_other _ _ _ _ fun z => hi (by rw [z]; decide)) fun b m b1 b2 b3 => slice_congr fun i _ _ => K i (by omega) (by omega) (by simp only [ST, EV] at *; omega)
  have kd : ∀ w : UInt8, (((o.getD 0 0).toUInt64 == w.toUInt64) = true) = (kind o = w) := fun w => by rw [beq_iff_eq, u8c]; rfl
  have k0 := kd 0; have k1 := kd 1; have k2 := kd 2; have k4 := kd 4
  simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 1 = 1 from rfl, show UInt8.toUInt64 2 = 2 from rfl, show UInt8.toUInt64 4 = 4 from rfl] at k0 k1 k2 k4
  simp only [Bool.and_eq_true, k0, k1, k2, k4, decide_eq_true_eq] at hx
  split at hx
  · rename_i z
    obtain ⟨k, hk, hr, h1⟩ := go (fun q => Drive.draw (seen c v) 0 N (Drive.cp (seen c v) (0x200000 + 5) 0x1360000 N q)) (by rw [draw_app, draw_app (o := Drive.cp (seen c v) (0x200000 + 5) 0x1360000 N []), cp_eq, cp_eq (o := []), nil_app, List.append_assoc]) hx
    exact ⟨k, hk, _, _, N, S, T h1, set_same .., rfl, K, .inl ⟨z.1, by simpa using z.2, hr⟩⟩
  split at hx
  · rename_i z
    obtain ⟨k, hk, hr, h1⟩ := go (Drive.open' (seen c v) (N - 4)) (open_app ..) hx
    exact ⟨k, hk, _, _, N, S, T h1, set_same .., rfl, K, .inr (.inl ⟨z.1, z.2, hr⟩)⟩
  split at hx
  · rename_i z
    obtain ⟨k, hk, hr, h1⟩ := go (Drive.start (seen c v) (N - 1)) (start_app ..) hx
    exact ⟨k, hk, _, _, N, S, T h1, set_same .., rfl, K, .inr (.inr (.inl ⟨z.1, z.2, hr⟩))⟩
  split at hx
  · rename_i z
    obtain ⟨k, hk, hr, h1⟩ := go (Drive.step (seen c v) 0 S) (step_app ..) hx
    exact ⟨k, hk, _, _, N, S, T h1, set_same .., rfl, K, .inr (.inr (.inr ⟨z, hr⟩))⟩
  · rename_i z0 z1 z2 z4; exfalso
    have lp : N.toNat = (Step.payload o).length := lN.symm
    rcases W.kinds with y | ⟨y, y1⟩ | ⟨y, y1⟩ | y
    · exact z0 ⟨y, by simpa using UInt64.toNat_inj.1 (lp.trans (h0 y))⟩
    · exact z1 ⟨y, by rw [lt64, lp]; exact y1⟩
    · exact z2 ⟨y, by rw [lt64, lp]; exact y1⟩
    · exact z4 y
/-- **`step` wants to go on, or wants a tool**: then comes its next answer, as the model of the loop says -/
theorem goes_on {O n s c v o out P} (R : Ours O) (hP : Calm P) (D : Disk) (A : Answered P s c v o) (W : Step.Takes D o) (W' : (Step.around D o).length ≤ 2097152) (hr : Goes O n out s c v) (hk : kind o ≠ 0) (hk1 : kind o ≠ 1) : Then O P n out s.drawn (Step.around D o) := by
  obtain ⟨k, hn, s1, c1, N, S, T, h7, d1, K, hx⟩ := taken R hP W (fun z => absurd z hk) A hr
  have F : Fit (reply D o) (state o) := ⟨W.next, by have := W'; rw [Step.around, if_neg hk] at this; exact this⟩
  rw [Step.around, if_neg hk, ← d1]
  rcases hx with ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, z1, hr⟩ | ⟨z, hr⟩
  · exact absurd z hk
  · exact absurd z hk1
  · have rp : reply D o = answer ((payload o).getD 0 0) ((payload o).drop 1) := by
      unfold reply answer; dsimp only; rw [if_neg hk1, if_pos z, List.drop_drop]
    rw [rp] at F; rw [rp]; refine Then.more ?_ (Int.le_of_lt hn)
    have hN := T.long; have r1 := T.room; have r2 := T.room'
    have t5 : rd (seen c v) 389 = ((payload o).getD 0 0).toUInt64 := by
      rw [rd_view c v 389 5 rfl, A.byte 5 (by decide) (by omega)]; congr 1
      rw [payload, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by rw [payload, List.length_take] at hN; omega), List.getElem?_drop]
    generalize ht : (payload o).getD 0 0 = t at *
    generalize hb : (payload o).drop 1 = blk at *
    have N1 : (N - 1).toNat = blk.length := by rw [← hb, List.length_drop, ← hN, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [show UInt64.toNat 1 = 1 from rfl]; exact z1))]; rfl
    unfold Drive.start at hr; dsimp only at hr
    rw [t5, oUT_eq, eVE_eq, cp_0, ce_b, ce_b] at hr
    have aE : low 0x1500000 = EV := rfl
    have aO : low (0x200000 + 6) = OUT + 5 + 1 := rfl
    have bl : blk.length + 1 = N.toNat := by rw [← hb, List.length_drop, ← hN]; omega
    have aN : low (N - 1) = blk.length := by rw [low_of _ (by omega), N1]
    have bs : slice s1.mem (OUT + 5 + 1) blk.length = blk := by rw [T.payload 1 _ (by omega), hb, List.take_length]
    have fine : allFine O (s1.mem, c1) [.cp (0x200000 + 6) 0x1500000 (N - 1), .ce 41 t.toUInt64, .ce 8 (N - 1)] := ⟨⟨.inl (by rw [aE]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [aO, aE, aN]; simp only [OUT, EV, size]; omega⟩, ⟨by show UInt64.toNat 41 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 8 < 48; decide, trivial⟩, trivial⟩
    have e : effect O (s1.mem, c1) [.cp (0x200000 + 6) 0x1500000 (N - 1), .ce 41 t.toUInt64, .ce 8 (N - 1)] = (write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1)), set (set c1 41 t.toUInt64) 8 (N - 1)) := by
      rw [effect, act2, Act.on, aE, aO, aN, bs]; rfl
    have go : ∀ r, Comes O k s1 (bytes [.cp (0x200000 + 6) 0x1500000 (N - 1), .ce 41 t.toUInt64, .ce 8 (N - 1)] ++ r) out → ∃ k' < k, Comes O k' ⟨write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1)), s1.drawn⟩ r out ∧
        Holds (write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1))) (set (set c1 41 t.toUInt64) 8 (N - 1)) := by
      intro r hr; obtain ⟨h1, k', hk', hr⟩ := run_more (d := s1.drawn) R.short _ _ T.holds fine hr
      rw [e] at h1 hr; exact ⟨k', hk', hr, h1⟩
    obtain ⟨w1, t1, t7⟩ := W.tool z; rw [ht] at t1 t7
    have nh2 : blk.length ≤ 1048576 := by omega
    rw [if_neg (by
      have a := UInt8.le_iff_toNat_le.1 t1; have b := UInt8.le_iff_toNat_le.1 t7; simp only [UInt8.reduceToNat] at a b
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, beq_iff_eq, lt64, N1, ← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega)] at hr
    have E1 : EV + 1048576 = 0x1600000 := rfl
    have K2 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < EV ∨ EV + 1048576 ≤ i → write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1)) i = s1.mem i := fun i _ i2 i3 => by
      rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by omega)]
    have b2 : slice (write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1))) EV blk.length = blk := by
      rw [slice_other _ _ _ _ _ (.inr (by rw [word_len]; decide)), slice_other _ _ _ _ _ (.inr (by rw [word_len]; decide)), slice_write]
    have H2 := Holding.stay hP T.holding (c' := set (set c1 41 t.toUInt64) 8 (N - 1)) rfl (fun i _ hi => by
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [set_other _ _ _ _ hi.2.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.2.2.1]) K2
    have t5' : (t.toUInt64 == 5) = decide (t = 5) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact (u8c t 5).to_iff
    rw [t5'] at hr; split at hr
    · rename_i t5; have t5 : t = 5 := by simpa using t5
      rw [nxt_app, ce_b, ce_b, two_more, bytes_append, List.append_assoc] at hr
      obtain ⟨k', hk', hr, h1⟩ := go _ hr
      generalize write (write (write s1.mem EV blk) (CELLS + 328) (word t.toUInt64)) (CELLS + 64) (word (N - 1)) = w2 at *
      have hw3 : effect O (w2, set (set c1 41 t.toUInt64) 8 (N - 1)) [.ce 40 0, .ce 30 1] = (write (write w2 (CELLS + 320) (word 0)) (CELLS + 240) (word 1), set (set (set (set c1 41 t.toUInt64) 8 (N - 1)) 40 0) 30 1) := rfl
      have e1 : (0x1500000 + 1 : UInt64).toNat = EV + 1 := rfl
      have z6 : UInt64.toNat 60000 = 60000 := by simp only [UInt64.reduceToNat]
      obtain ⟨k2, hk2, s2, g1, g3, g4⟩ := run_part (d := s1.drawn) R [.ce 40 0, .ce 30 1] h1 ⟨⟨by show UInt64.toNat 40 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 30 < 48; decide, trivial⟩, trivial⟩ (seen c v) 5 (0x1500000 + 1) 60000
        (by decide) (by rw [z6]; omega) (.inr (by decide)) (.inr (.inr (by decide))) hr
      rw [hw3] at g1 g3; dsimp only at g1 g3
      have K1 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s2.mem i = w2 i := fun i i1 i2 => by
        have := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); simp only [slice, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.add_zero] at this
        rw [this, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      have K4 : ∀ a n, EV ≤ a → slice s2.mem a n = slice w2 a n := fun a n ha => slice_congr fun i _ _ => K1 i (by simp only [EV] at ha; omega) (.inr (by simp only [EV, CELLS] at *; omega))
      have := lines_ok R hP blk nh2 (t5 ▸ F) _ 1 rfl g1 (set_same ..) (Holding.stay hP H2 (by simp [set]) (fun i _ hi => by
          simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          rw [set_other _ _ _ _ hi.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.1, set_other _ _ _ _ hi.2.2.2.2.2.2.2.1]) fun i i1 i2 _ => K1 i i1 i2)
        (by show t.toUInt64 = 5; rw [t5]; rfl) (by rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_same]; exact N1) (by rw [K4 _ _ (Nat.le_refl _)]; exact b2) (Nat.le_refl _) (by rw [set_other _ _ _ _ (by decide), set_same]; rfl) (.inl rfl) (by show UInt64.toNat 0 = _; cases blk <;> simp) (by rw [e1, z6]; exact (g3 _ _ (by simp only [EV]; omega) (.inr (by simp only [EV, CELLS]; omega))).symm)
      rw [t5]; rw [show s2.drawn = s1.drawn from g4] at this; exact this.more (by omega)
    · rename_i t5; have t5 : t ≠ 5 := by simpa using t5
      rw [tool_app] at hr; obtain ⟨k', hk', hr, h1⟩ := go _ hr
      exact (tool_ok R hP t t1 t7 (N - 1) blk h1 H2 (set_other _ _ _ _ (by decide)) N1 b2 nh2 (fun y => t5 y.1) F hr).more (Int.le_of_lt hk')
  · have rp : reply D o = [] := by unfold reply; dsimp only; rw [if_neg hk1, if_neg (by rw [z]; decide)]
    rw [rp] at F; rw [rp]
    have s7 : S.toNat = (state o).length := by rw [← h7]; exact T.holding.long
    have q : Step.m (size4 (UInt64.toNat 0) ++ slice (effect O (s1.mem, c1) []).1 EV (UInt64.toNat 0) ++ slice (effect O (s1.mem, c1) []).1 ST S.toNat) = call [] (state o) := by
      show Step.m (size4 0 ++ slice s1.mem EV 0 ++ slice s1.mem ST S.toNat) = _; rw [s7, T.holding.state]; rfl
    obtain ⟨k', hk', s', c', v', g1, g2, g3⟩ := run_call (P := P) (d := s1.drawn) R hP [] T.holds trivial (seen c v) 0 S (by have := F.input; rw [s7]; simpa using this) (by rw [q]; exact F.output) T.holding.rest hr
    exact ⟨k', by omega, s', c', v', g1, by rw [q] at g2; exact g2, g3⟩
end Base
