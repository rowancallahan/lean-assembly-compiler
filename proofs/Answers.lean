-- SPDX-License-Identifier: GPL-2.0-only
import Phases
/-! # nano/step.lean, when a file or a tool's output has come -/
namespace Step
variable {x ev : List UInt8} {t : St} {s a d b g : UInt64}
/-- a file, or why there is none: 0 not there, 1 too long, 2 and its bytes -/
def fileEvent : Option (Option Text) → List UInt8 | none => [0] | some none => [1] | some (some f) => 2 :: f
theorem event_rd (h : Here x ev t s a d b g) (k : UInt8) (r : List UInt8) (he : ev = k :: r) : rd x 4 = k.toUInt64 ∧ Seg x 5 s r := by
  subst he; have := h.ev.cons; exact ⟨this.2.1, this.2.2.1⟩
/-- the two errors about a file -/
theorem came_bad (f : Fit t) (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (p : Text) (k : Bool)
    (hq : Seg x (seek (len' x) x (if rd x (s + 3) == 3 then 2 else 1) (after x a) + 1) (after x (seek (len' x) x (if rd x (s + 3) == 3 then 2 else 1) (after x a))) p) (he : ev = [if k then 1 else 0]) :
    came x s a d b g = output 4 [] (t.finish (rowsBytes t.cols.toNat [.message (p ++ if k then sayBig else sayFile)])) := by
  have r4 := (event_rd h _ _ he).1
  unfold came; simp only [r4]
  cases k with
  | false => rw [if_pos (by decide), error_eq sayF_eq plain_says.2.2.1 f h _ hq, fresh_eq h, finish_more]; rfl
  | true => rw [if_neg (by decide), if_pos (by decide), error_eq sayB_eq plain_says.2.2.2.2 f h _ hq, fresh_eq h, finish_more]; rfl
/-- the file behind `<` came -/
theorem came_input (h : Here x ev t s a d b g) (h3 : t.phase = 3) (f : Text) (he : ev = 2 :: f) : came x s a d b g = output 4 [] { t with phase := 2, text := f } := by
  obtain ⟨r4, hf⟩ := event_rd h _ _ he
  have r3 : rd x (s + 3) = 3 := by rw [h.phase, h3]; rfl
  unfold came; simp only [r4, r3]
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), write_eq h 2 _ f 5 s hf, ask_eq _ _ _ _ (by decide)]; rfl
/-- the state while a `cat` collects its files: the command without the words that have come -/
def drop1 (u r : List (Bool × Text)) (c : ICmd) : ICmd := { c with items := u ++ r }
/-- a file for `cat` came -/
theorem came_cat (h : Here x ev t s a d b g) (h4 : t.phase = 4) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (u r : List (Bool × Text)) (w : Text) (hc : c.items = u ++ (false, w) :: r) (hu : ∀ i ∈ u, i.1 = true)
    (f : Text) (he : ev = 2 :: f) (hb : t.text.length + 4 + f.length < 2 ^ 24) :
    came x s a d b g = match argsOf r with
      | w2 :: _ => output 1 (size4 (900001 - (t.text ++ (size4 f.length ++ f)).length) ++ w2) { t with phase := 4, line := tapeOf (drop1 u r c :: is), text := t.text ++ (size4 f.length ++ f) }
      | [] => output 2 (1 :: (t.text ++ (size4 f.length ++ f))) { t with phase := 6, text := [] } := by
  obtain ⟨r4, hf⟩ := event_rd h _ _ he
  have r3 : rd x (s + 3) = 4 := by rw [h.phase, h4]; rfl
  have F := first_eq h c is hl ok.tool
  have hz := h.line0
  have fuel := fuel_items F.items
  -- the word that has come
  have s1 := seek_eq false c.items (len' x) x _ _ is F.items hz ok.items fuel
  rw [show (tag false).toUInt64 = 1 from rfl] at s1
  obtain ⟨q1, q2⟩ : Seg x (after x a) (seek (len' x) x 1 (after x a)) (encItems u) ∧ Seg x (seek (len' x) x 1 (after x a)) (argEnd (len' x) x a) (1 :: w ++ back r is) := by
    rcases s1 with ⟨u', w', r', k1, k2, k3, k4, _⟩ | ⟨k2, _, _, _⟩
    · have : u = u' ∧ (false, w) :: r = (false, w') :: r' := by
        rw [hc] at k1
        have : ∀ (u u' : List (Bool × Text)) (m m' : List (Bool × Text)) (y y' : Text), (∀ i ∈ u, i.1 = true) → (∀ i ∈ u', i.1 = true) → u ++ (false, y) :: m = u' ++ (false, y') :: m' → u = u' ∧ (false, y) :: m = (false, y') :: m' := by
          intro u; induction u with
          | nil => intro u' m m' y y' _ h2 q; cases u' with
            | nil => exact ⟨rfl, q⟩
            | cons i u' => simp at q; have := h2 i (by simp); rw [← q.1] at this; simp at this
          | cons j u ih => intro u' m m' y y' h1 h2 q; cases u' with
            | nil => simp at q; have := h1 j (by simp); rw [q.1] at this; simp at this
            | cons i u' =>
              simp at q; obtain ⟨g1, g2⟩ := ih u' m m' y y' (fun i hi => h1 i (by simp [hi])) (fun i hi => h2 i (by simp [hi])) (by simpa using q.2)
              exact ⟨by rw [q.1, g1], g2⟩
        exact this _ _ _ _ _ _ hu (by simpa using k2) k1
      obtain ⟨rfl, k⟩ := this; simp at k; obtain ⟨rfl, rfl⟩ := k; exact ⟨k3, k4⟩
    · have := k2 (false, w) (by rw [hc]; simp); simp at this
  have okr : Its r := fun i hi => ok.items i (by rw [hc]; simp [hi])
  obtain ⟨g1, g2, _, _⟩ := item_step q2 hz (ok.items (false, w) (by rw [hc]; simp))
  -- the next word, if there is one
  have s2 := seek_eq false r (len' x) x _ _ is g2 hz okr (fuel_items g2)
  rw [show (tag false).toUInt64 = 1 from rfl] at s2
  have hts := h.tsize; have hev := h.ev.le; rw [he] at hev; simp only [List.length_cons] at hev; have h44 : (4 : UInt64).toNat = 4 := rfl; rw [h44] at hev
  have hsz : (size x b + s - 1).toNat = (t.text ++ (size4 f.length ++ f)).length := by
    have e1 := add_nat (size x b) s (by rw [hts]; omega)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e1]; simp; omega)), e1, hts]; simp [size4]; omega
  have hf5 : (s - 5).toNat = f.length := hf.size
  have hbig : (t.text ++ (size4 f.length ++ f)).length = t.text.length + 4 + f.length := by simp [size4]; omega
  unfold came; simp only [r4, r3]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), show (if (4 : UInt64) == 3 then 2 else 1 : UInt64) = 1 from rfl]
  rcases s2 with ⟨u', w2, r', k1, k2, _, k4, k5⟩ | ⟨k2, _, _, k5⟩
  · have hr : argsOf r = w2 :: argsOf r' := by rw [k1, argsOf_skip _ _ (by simpa using k2)]; rfl
    obtain ⟨m1, _, _, _⟩ := item_step k4 hz (okr (false, w2) (by rw [k1]; simp))
    have hw2 : w2.length < 2 ^ 20 := ok.part.2.2 (false, w2) (by rw [hc, k1]; simp)
    have c1 : Seg x a (seek (len' x) x 1 (after x a)) (3 :: c.tool ++ encItems u) := by
      obtain ⟨_, _, j3, j4⟩ := (h.line.of_eq hl).cons
      have : Seg x a (a + 1) [3] := by
        have l1 := h.line.of_eq hl
        refine ⟨h.small, ?_, by simp [j4], by have := j3.le; omega⟩
        rw [l1.2.1, j3.2.1]; rfl
      exact (Seg.join this (Seg.join F.tool q1)).of_eq (by simp)
    have c2 : Seg x (after x (seek (len' x) x 1 (after x a))) b (back r is ++ 0 :: (t.said ++ [0])) := Seg.join g2 (behind_tape h)
    have room : (if size x b + s - 1 < 900001 then 900001 - (size x b + s - 1) else 0 : UInt64).toNat = 900001 - (t.text ++ (size4 f.length ++ f)).length := by
      split
      · rename_i q; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [lt64] at q; omega)), hsz]; rfl
      · rename_i q; rw [lt64, hsz] at q; simp at q ⊢; omega
    have e : (4 + (after x (seek (len' x) x 1 (after x (seek (len' x) x 1 (after x a)))) - (seek (len' x) x 1 (after x (seek (len' x) x 1 (after x a))) + 1))).toNat = 4 + w2.length := by rw [add_nat _ _ (by rw [m1.size]; simp; omega), m1.size]; rfl
    rw [if_pos (by rw [k5]; rfl), hr]; dsimp only
    rw [ask_eq _ _ _ _ (by rw [e]; omega), e, p4_eq x (if size x b + s - 1 < 900001 then 900001 - (size x b + s - 1) else 0) _ (by rw [room]; omega), room, copy_all m1, top_eq h, copy_all c1, copy_all c2, p4_eq x (size x b + s - 1) _ (by rw [hsz]; omega), hsz, copy_all h.text, p4_eq x (s - 5) _ (by rw [hf5]; omega), hf5, copy_all hf, cells_eq h, h.used]
    have e2 : (size4 (900001 - (t.text ++ (size4 f.length ++ f)).length) ++ w2).length = 4 + w2.length := by simp [size4]; omega
    rw [output, e2]; simp [St.bytes, tapeOf, ICmd.enc, drop1, back, encItems]
  · have hr : argsOf r = [] := by have := argsOf_skip r [] (by simpa using k2); simpa [argsOf] using this
    have e : (1 + (size x b + s - 1)).toNat = 1 + (t.text ++ (size4 f.length ++ f)).length := by rw [add_nat _ _ (by rw [hsz]; simp only [UInt64.reduceToNat]; omega), hsz]; rfl
    rw [if_neg (by simpa using k5), hr]; dsimp only
    rw [write_none h, ask_eq _ _ _ _ (by rw [e]; omega), e, copy_all h.text, p4_eq _ _ _ (by rw [hf5]; omega), hf5, copy_all hf]
    have e2 : (1 :: (t.text ++ (size4 f.length ++ f))).length = 1 + (t.text ++ (size4 f.length ++ f)).length := by rw [List.length_cons]; omega
    rw [output, e2]; simp [put]

/-- the word about a status -/
def word1 (tool : Text) (st : UInt8) : Text := if st = 0 then [] else [32] ++ tool ++ [32] ++ digits st.toNat
theorem number_echo (n : Text) : number n = 2 ↔ n = txt "echo" := by
  unfold number; constructor
  · intro h; by_cases c1 : n = txt "cat"
    · rw [if_pos c1] at h; simp at h
    · rw [if_neg c1] at h; by_cases c2 : n = txt "echo"
      · exact c2
      · rw [if_neg c2] at h; split at h <;> try simp at h
        split at h <;> try simp at h
        split at h <;> try simp at h
        split at h <;> simp at h
  · intro h; subst h; decide
/-- the tool's output is too long -/
theorem ran_big (f : Fit t) (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (he : ev = [1]) :
    ran x s a d b g = output 4 [] (t.finish (rowsBytes t.cols.toNat [.message (c.tool ++ sayBig)])) := by
  have r4 := (event_rd h _ _ he).1
  have F := first_eq h c is hl ok.tool
  unfold ran; simp only [r4]
  rw [if_pos (by decide), error_eq sayB_eq plain_says.2.2.2.2 f h _ F.tool, fresh_eq h, finish_more]; rfl
/-- the tool's output `out` came, behind its status `st`; `echo` gives no status -/
theorem ran_eq (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (st : UInt8) (out : Text) (he : ev = 2 :: if number c.tool = 2 then out else st :: out) (h0 : number c.tool = 2 → st = 0) (hls : c.tool ≠ txt "ls") :
    ran x s a d b g = output 4 [] { t with phase := 2, line := tapeOf is, said := t.said ++ word1 c.tool st, text := out } := by
  obtain ⟨r4, hf⟩ := event_rd h _ _ he
  have F := first_eq h c is hl ok.tool
  have hno : tool x (a + 1) = number c.tool := tool_eq F.tool ok.tool F.small hls
  have hs := seek_end c.items (len' x) x _ _ is F.items h.line0 ok.items (fuel_items F.items)
  obtain ⟨d1, d2⟩ := dd_sub h
  -- where the output is, and the status
  obtain ⟨i1, i2⟩ : Seg x (if number c.tool = 2 then 5 else 6) s out ∧ (if number c.tool = 2 then (0 : UInt64) else rd x 5) = st.toUInt64 := by
    by_cases q : number c.tool = 2
    · rw [if_pos q] at hf ⊢; rw [if_pos q, h0 q]; exact ⟨hf, rfl⟩
    · rw [if_neg q] at hf ⊢; rw [if_neg q]; exact ⟨hf.cons.2.2.1, hf.cons.2.1⟩
  unfold ran; simp only [r4, hno]
  rw [if_neg (by decide), d1, d2, copy_all hs, copy_all h.said, copy_all F.tool]
  have e1 : (if number c.tool == 2 then 5 else 6 : UInt64) = if number c.tool = 2 then 5 else 6 := by simp
  rw [e1]
  have e2 : (if (if number c.tool = 2 then (5 : UInt64) else 6) == 5 then 0 else rd x 5) = st.toUInt64 := by rw [← i2]; by_cases q : number c.tool = 2 <;> simp [q]
  rw [e2, copy_all i1, copy_all i1, dec20]
  have sz := i1.size; have si := i1.le
  rw [p4_eq _ _ _ (by rw [sz]; omega), p4_eq _ _ _ (by rw [sz]; omega), sz, cells_eq h, cells_eq h, top_eq h, ask_eq _ _ _ _ (by decide), h.used]
  by_cases q : st = 0
  · subst q; rw [if_pos (by decide)]; simp [output, St.bytes, put, word1]
  · rw [if_neg (by simp [zero8, q])]; simp [output, St.bytes, put, word1, q]
end Step
