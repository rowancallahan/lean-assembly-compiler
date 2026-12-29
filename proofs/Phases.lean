-- SPDX-License-Identifier: GPL-2.0-only
import State
/-! # nano/step.lean, the phases of a command: what is asked for next, for a command `c` and those behind it `is` -/
namespace Step
variable {x ev : List UInt8} {t : St} {s a d b g : UInt64}
/-- the first command on the tape: the tool's name, its items, the commands behind it -/
structure First (x : List UInt8) (t : St) (a : UInt64) (c : ICmd) (is : List ICmd) : Prop where
  tool : Seg x (a + 1) (after x a) c.tool
  items : Seg x (after x a) (argEnd (len' x) x a) (back c.items is)
  three : rd x a = 3
  small : rd x (after x a) < 4
theorem first_eq (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (hc : Letters c.tool) : First x t a c is := by
  have hs : Seg x a (argEnd (len' x) x a) (3 :: c.tool ++ back c.items is) := h.line.of_eq (by rw [hl]; simp [tapeOf, ICmd.enc, back])
  obtain ⟨g1, g2, g3, _⟩ := item_step hs h.line0 hc
  exact ⟨g1, g2, g3, by rw [rd_head g2 h.line0]; exact back_small _ _⟩
/-- behind the tape: a 0, the statuses, a 0 -/
theorem behind_tape (h : Here x ev t s a d b g) : Seg x (argEnd (len' x) x a) b (0 :: (t.said ++ [0])) := by
  obtain ⟨k, h1, h2⟩ := h.both.append; rw [← Seg.end_unique h1 h.line]; exact h2
theorem dd_sub (h : Here x ev t s a d b g) : d - 1 = argEnd (len' x) x a ∧ b - 1 = argEnd (len' x) x d := by rw [h.bb]; rw [h.dd]; simp
/-- the state with another phase and text, written behind `o` -/
theorem write_eq (h : Here x ev t s a d b g) (f : UInt64) (o tx : List UInt8) (i e : UInt64) (hi : Seg x i e tx) :
    cells x g (copy (len' x) x i e (p4 x (e - i) (copy (len' x) x a b (top x s (rd x (s + 2)) f o)))) = o ++ St.bytes { t with phase := f.toUInt8, text := tx } := by
  have := hi.le
  rw [top_eq h, copy_all h.both, p4_eq _ _ _ (by rw [hi.size]; omega), copy_all hi, cells_eq h, hi.size, h.used]; simp [St.bytes]
theorem write_none (h : Here x ev t s a d b g) (f : UInt64) (o : List UInt8) :
    cells x g (p4 x 0 (copy (len' x) x a b (top x s (rd x (s + 2)) f o))) = o ++ St.bytes { t with phase := f.toUInt8, text := [] } := by
  rw [top_eq h, copy_all h.both, p4_eq _ _ _ (by decide), cells_eq h, h.used]; simp [St.bytes]
theorem file_ask (h : Here x ev t s a d b g) {q n i j f : UInt64} {w tx : List UInt8} (hq : Seg x (q + 1) (after x q) w) (hi : Seg x i j tx) (hn : n.toNat < 2 ^ 32) (hw : w.length < 2 ^ 20) :
    file x s a b g q n i j f = output 1 (size4 n.toNat ++ w) { t with phase := f.toUInt8, text := tx } := by
  have e : (4 + (after x q - (q + 1))).toNat = 4 + w.length := by rw [add_nat _ _ (by rw [hq.size]; simp; omega), hq.size]; rfl
  rw [file, write_eq h f _ tx i j hi, copy_all hq, ask_eq _ _ _ _ (by rw [e]; omega), p4_eq _ _ _ hn, e]
  have e2 : (size4 n.toNat ++ w).length = 4 + w.length := by simp [size4]; omega
  rw [output, e2]; simp

/-! ## The end: the output of the last tool -/
def status (said : Text) : List Line := if said = [] then [] else [.message (txt "status:" ++ said)]
theorem done_eq (f : Fit t) (h : Here x ev t s a d b g) (sc : Screen) (hc : sc.cols = t.cols.toNat) (hr : sc.rows = t.rows.toNat) {i e tx} (hi : Seg x i e tx) (ht : tx.length < 1000000) (hs : Plain t.said) (hsl : t.said.length < 2 ^ 30) :
    done x s d i e g = output 4 [] (t.finish (rowsBytes t.cols.toNat (fit sc (sc.rows - (t.used.toNat + ((status t.said).flatMap (Line.rows sc)).length + 2)) (outputLines [] tx) ++ status t.said))) := by
  obtain ⟨f1, f2, f3⟩ := f.c0' h
  have hz : (0 : UInt64).toNat = 0 := rfl
  have h7 : (7 : UInt64).toNat = 7 := rfl
  have w := (wide_eq t.said (len' x) x d _ 7 h.said h.said.fuel (by simp; omega)).1
  rw [h7, draw_plain _ hs] at w
  have k0 : txt "status:" = [115, 116, 97, 116, 117, 115, 58] := by decide
  have kp : Plain (txt "status:" ++ t.said) := by
    have r1 : ∀ c ∈ txt "status:", 32 ≤ c ∧ c < 127 := by decide
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact r1 c hc
      · exact hs.1 c hc
    · rw [List.getLast?_append]; intro q
      cases hz : t.said.getLast? with
      | none => rw [hz, k0] at q; simp at q
      | some y => rw [hz] at q; simp at q; exact hs.2 (by rw [hz, q])
  have cl : (Line.message (txt "status:" ++ t.said)).cells = plains (txt "status:" ++ t.said) := draw_plain _ kp 0
  have ln : (wide (len' x) x d (argEnd (len' x) x d) 7).toNat = (Line.message (txt "status:" ++ t.said)).cells.length := by rw [w, cl, k0]; simp [plains]; omega
  have hh := hgt_eq (rd x s) _ (by omega) .message _ ln (by rw [← ln, w]; simp [plains]; omega)
  have hrow : ((Line.message (txt "status:" ++ t.said)).rows sc).length = (fold (rd x s).toNat .message (Line.message (txt "status:" ++ t.said)).cells).length := by rw [Line.rows, hc, f3]; rfl
  have hsize := h.said.le
  have big : (hgt (rd x s) (wide (len' x) x d (argEnd (len' x) x d) 7)).toNat ≤ 2 ^ 31 := by
    rw [hh, fold_rows _ (by omega), ← ln, w]; split
    · omega
    · exact Nat.le_trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1) (by simp [plains]; omega)
  have hu : (rd x (s + 2)).toNat = t.used.toNat := by rw [h.used]; simp
  have hrd : (rd x (s + 1)).toNat = t.rows.toNat := by rw [h.rows]; simp
  have ub := t.used.toNat_lt; have rb := t.rows.toNat_lt
  have u1 := add_nat (rd x (s + 2)) 2 (by rw [hu]; simp; omega)
  have hst : (d < argEnd (len' x) x d) = (t.said ≠ []) := by
    have := h.said.empty_iff; rw [lt64]; have := h.said.le
    apply propext; constructor
    · intro z y; rw [y] at this; simp at this; omega
    · intro z; have := List.length_pos_iff.2 z; omega
  -- how many rows the output may have
  have room : (if rd x (s + 2) + 2 + (if t.said ≠ [] then hgt (rd x s) (wide (len' x) x d (argEnd (len' x) x d) 7) else 0) < rd x (s + 1) then rd x (s + 1) - (rd x (s + 2) + 2 + (if t.said ≠ [] then hgt (rd x s) (wide (len' x) x d (argEnd (len' x) x d) 7) else 0)) else 0 : UInt64).toNat
      = sc.rows - (t.used.toNat + ((status t.said).flatMap (Line.rows sc)).length + 2) := by
    have key : (rd x (s + 2) + 2 + (if t.said ≠ [] then hgt (rd x s) (wide (len' x) x d (argEnd (len' x) x d) 7) else 0)).toNat = t.used.toNat + 2 + ((status t.said).flatMap (Line.rows sc)).length := by
      by_cases q : t.said = []
      · simp only [q, ne_eq, not_true_eq_false, if_false, status, if_true, List.flatMap_nil, List.length_nil]; rw [add_nat _ _ (by rw [u1, hu]; simp; omega), u1, hu]; rfl
      · simp only [q, ne_eq, not_false_eq_true, if_true, status, if_false, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [add_nat _ _ (by rw [u1, hu]; simp; omega), u1, hu, hh, hrow]; rfl
    rw [hr]; generalize rd x (s + 2) + 2 + (if t.said ≠ [] then hgt (rd x s) (wide (len' x) x d (argEnd (len' x) x d) 7) else 0) = V at key ⊢; split
    · rename_i q; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [lt64] at q; omega)), key, hrd]; omega
    · rename_i q; rw [lt64, key, hrd] at q; rw [hz]; omega
  have q := out_eq sc (rd x s) (by rw [hc, f3]) (by omega) f2 tx (len' x) x i e _ (fresh x s g []) hi hi.fuel ht (Nat.lt_of_le_of_lt (by rw [room, hr]; exact Nat.sub_le _ _) (by omega : t.rows.toNat < 1000))
  unfold done; simp only [hst]
  rw [q, room, fresh_eq h, finish_more, f3]
  by_cases h0 : t.said = []
  · simp [h0, status, rowsBytes]
  · rw [if_pos h0]; simp only [status, if_neg h0]
    rw [pad_eq _ _ _ _ (by omega) f2, drw_inner t.said _ _ _ _ _ _ _ _ h.said h.said.fuel (by simp; omega), lit_eq _ _ _ _ _ _ _ (by simp), h7, inner_draw _ hs.2, draw_plain _ hs, show letters 8 _ = [115, 116, 97, 116, 117, 115, 58] by decide +kernel, w]
    simp only [put, List.append_assoc]; rw [finish_more, rowsBytes_append]
    congr 2; simp only [List.nil_append]; congr 1
    simp only [rowsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, rowBytes, Line.bar]
    rw [cl, rows_strip _ (by omega), k0, show ((plains ([115, 116, 97, 116, 117, 115, 58] ++ t.said)).map Cell.duo) = (plains [115, 116, 97, 116, 117, 115, 58]).map Cell.duo ++ (plains t.said).map Cell.duo by simp [plains], strip_append]
    simp [plains, Bar.look, f3]
    congr 1; omega

/-! ## A command -/
/-- its input: nothing yet, or the text i .. e -/
structure Inp (x : List UInt8) (o : Option Text) (i e k : UInt64) : Prop where
  seg : Seg x i e (o.getD [])
  flag : k = if o.isSome then 1 else 0
theorem word_count (c : ICmd) (h : c.items.length < 256) : (argsOf c.items).length < 256 := by
  refine Nat.lt_of_le_of_lt ?_ h; simp only [argsOf, List.length_map]; exact List.length_filter_le _ _
/-- a command that the programs can hold -/
structure Ok (c : ICmd) : Prop where
  tool : Letters c.tool
  items : Its c.items
  one : fileCount c.items ≤ 1
  few : c.items.length < 256
  short : c.enc.length < 2 ^ 20
theorem Ok.part {c : ICmd} (o : Ok c) : c.tool.length < 2 ^ 20 ∧ (encItems c.items).length < 2 ^ 20 ∧ ∀ i ∈ c.items, i.2.length < 2 ^ 20 := by
  have := o.short; simp only [ICmd.enc, List.cons_append, List.length_cons, List.length_append] at this
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  have : i.2.length ≤ (encItems c.items).length := by
    obtain ⟨u, r, q⟩ := List.append_of_mem hi; rw [q]; simp [encItems]; omega
  omega
/-- **What is asked for first**, in the order in which the specification looks at things. -/
theorem cmd_eq (f : Fit t) (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (o : Option Text) {i e k : UInt64} (hi : Inp x o i e k) (hx : rd x 0 = 0) (hx0 : 1 ≤ x.length) (ho : (o.getD []).length < 2 ^ 24) (hls : c.tool ≠ txt "ls") :
    cmd x s a d b i e g k =
      if number c.tool = 0 then output 4 [] (t.finish (rowsBytes t.cols.toNat [.message (c.tool ++ sayTools)]))
      else match o, c.cmd.file with
      | none, some p => output 1 (size4 900000 ++ p) { t with phase := 3, text := [] }
      | _, _ =>
        match number c.tool == 1, c.cmd.args with
        | true, w :: _ => output 1 (size4 900000 ++ w) { t with phase := 4, text := [0] }
        | _, _ =>
          if number c.tool = 2 then output 2 (2 :: words c.cmd.args) { t with phase := 6, text := [] }
          else match o with
          | none => output 4 [] (t.finish (rowsBytes t.cols.toNat [.message (c.tool ++ sayInput)]))
          | some inp => output 2 ((number c.tool).toUInt8 :: if number c.tool = 1 then block [] [inp] [] else block c.cmd.args [] inp) { t with phase := 6, text := [] } := by
  have F := first_eq h c is hl ok.tool
  obtain ⟨p1, p2, p3⟩ := ok.part
  have hno : tool x (a + 1) = number c.tool := tool_eq F.tool ok.tool F.small hls
  have hz := h.line0
  have fuel := fuel_items F.items
  have ha := (cmd_args c).1
  obtain ⟨w1, w2, w3⟩ := words_eq c.items.length c.items (len' x) x _ _ is (Nat.le_refl _) F.items hz ok.items fuel
  have w1 := w1 0 (by simp; have := ok.few; omega)
  obtain ⟨w2, w4⟩ := w2 0 (by simp; omega)
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  rw [hz0, Nat.zero_add] at w1 w2
  have s1 := seek_eq false c.items (len' x) x _ _ is F.items hz ok.items fuel
  have s2 := seek_eq true c.items (len' x) x _ _ is F.items hz ok.items fuel
  rw [show (tag false).toUInt64 = 1 from rfl] at s1; rw [show (tag true).toUInt64 = 2 from rfl] at s2
  have em : ∀ i, i.toNat ≤ x.length → Seg x i i [] := fun i hi => Seg.none h.small hi
  have cl := hi.seg.le
  have zero : Seg x 0 1 [0] := by
    refine ⟨h.small, ?_, rfl, hx0⟩
    rw [drop_at x 0 (show 0 < x.length from hx0) (by omega)]
    have : x[(0 : UInt64).toNat]'(show 0 < x.length from hx0) = 0 := by have := rd_at x 0 (show 0 < x.length from hx0); rw [hx] at this; exact (u64_eq _ 0).1 this.symm
    rw [this]; rfl
  unfold cmd; simp only [hno]
  rw [if_neg (by rw [F.three]; decide)]
  by_cases n0 : number c.tool = 0
  · rw [if_pos (by simpa using n0), if_pos n0, error_eq sayT_eq plain_says.2.1 f h _ F.tool, fresh_eq h, finish_more]; rfl
  have n7 := not_seven c.tool
  rw [if_neg (by simpa using n0), if_neg n0, if_neg (by simpa using n7)]
  -- a file behind `<`
  have file2 : ∀ p, c.cmd.file = some p → rd x (seek (len' x) x 2 (after x a)) = 2 ∧ Seg x (seek (len' x) x 2 (after x a) + 1) (after x (seek (len' x) x 2 (after x a))) p ∧ p.length < 2 ^ 20 := by
    intro p hp
    rcases s2 with ⟨u, w, r, k1, k2, _, k4, k5⟩ | ⟨k2, _, _, _⟩
    · have := (cmd_file c ok.one).1 u w r k1 (by simpa using k2); rw [hp] at this; have := Option.some.inj this; subst this
      exact ⟨k5, (item_step k4 hz (ok.items (true, p) (by rw [k1]; simp))).1, p3 (true, p) (by rw [k1]; simp)⟩
    · have := (cmd_file c ok.one).2 (by simpa using k2); rw [hp] at this; simp at this
  have file0 : c.cmd.file = none → rd x (seek (len' x) x 2 (after x a)) ≠ 2 := by
    intro hp
    rcases s2 with ⟨u, w, r, k1, k2, _, _, _⟩ | ⟨_, _, _, k5⟩
    · have := (cmd_file c ok.one).1 u w r k1 (by simpa using k2); rw [hp] at this; simp at this
    · exact k5
  have cond : (k == 0 && rd x (seek (len' x) x 2 (after x a)) == 2) = (o.isNone && c.cmd.file.isSome) := by
    rw [hi.flag]; cases o <;> cases hp : c.cmd.file <;> simp
    · exact file0 hp
    · exact (file2 _ hp).1
  rw [cond]
  by_cases c1 : (o.isNone && c.cmd.file.isSome) = true
  · rw [if_pos c1]
    cases o with
    | some _ => simp at c1
    | none => cases hp : c.cmd.file with
      | none => rw [hp] at c1; simp at c1
      | some p =>
        obtain ⟨_, q2, q3⟩ := file2 p hp
        rw [file_ask h q2 (em i (by omega)) (by decide) q3]; rfl
  · rw [if_neg c1]
    have skip : ∀ (o' p' : Option Text), ¬ (o'.isNone && p'.isSome) = true → ∀ (y : Text → List UInt8) (z : List UInt8), (match o', p' with | none, some p => y p | _, _ => z) = z := by
      intro o' p' h'; cases o' <;> cases p' <;> simp at h' ⊢
    rw [skip _ _ c1]; clear skip
    -- the words of `cat`
    have arg1 : ∀ w ws, c.cmd.args = w :: ws → rd x (seek (len' x) x 1 (after x a)) = 1 ∧ Seg x (seek (len' x) x 1 (after x a) + 1) (after x (seek (len' x) x 1 (after x a))) w ∧ w.length < 2 ^ 20 := by
      intro w ws hw; rw [ha] at hw
      rcases s1 with ⟨u, y, r, k1, k2, _, k4, k5⟩ | ⟨k2, _, _, _⟩
      · rw [k1, argsOf_skip _ _ (by simpa using k2)] at hw
        have : y = w := by simp [argsOf] at hw; exact hw.1
        subst this; exact ⟨k5, (item_step k4 hz (ok.items (false, y) (by rw [k1]; simp))).1, p3 (false, y) (by rw [k1]; simp)⟩
      · have := argsOf_skip c.items [] (by simpa using k2); rw [List.append_nil] at this; rw [this] at hw; simp [argsOf] at hw
    have arg0 : c.cmd.args = [] → rd x (seek (len' x) x 1 (after x a)) ≠ 1 := by
      intro hw; rw [ha] at hw
      rcases s1 with ⟨u, y, r, k1, k2, _, _, _⟩ | ⟨_, _, _, k5⟩
      · rw [k1, argsOf_skip _ _ (by simpa using k2)] at hw; simp [argsOf] at hw
      · exact k5
    by_cases c2 : number c.tool = 1 ∧ c.cmd.args ≠ []
    · obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil c2.2
      obtain ⟨q1, q2, q3⟩ := arg1 w ws hw
      rw [if_pos (by simp [c2.1, q1]), file_ask h q2 zero (by decide) q3, hw, c2.1]; rfl
    · have c2' : ¬ (number c.tool == 1 && rd x (seek (len' x) x 1 (after x a)) == 1) = true := by
        intro z; simp at z; exact c2 ⟨z.1, fun y => arg0 y z.2⟩
      rw [if_neg c2']
      have skip : ∀ (n' : Bool) (l' : List Text), ¬ (n' = true ∧ l' ≠ []) → ∀ (y : Text → List UInt8) (z : List UInt8), (match n', l' with | true, w :: _ => y w | _, _ => z) = z := by
        intro n' l' h'; cases n' <;> cases l' <;> simp at h' ⊢
      rw [skip _ _ (by simpa using c2)]; clear skip
      by_cases c3 : number c.tool = 2
      · rw [if_pos (by simpa using c3), if_pos c3, write_none h, w3]
        have e1 : (1 + size1 (len' x) x (after x a) 0).toNat = 1 + (words c.cmd.args).length := by rw [add_nat _ _ (by rw [w2]; simp; omega), w2, ha]; rfl
        rw [ask_eq _ _ _ _ (by rw [e1, ha]; omega), e1, ha]; simp [output, put, Nat.add_comm]
      · rw [if_neg (by simpa using c3), if_neg c3]
        cases o with
        | none => rw [if_pos (by rw [hi.flag]; rfl), error_eq sayI_eq plain_says.2.2.2.1 f h _ F.tool, fresh_eq h, finish_more]; rfl
        | some inp =>
          have hs := hi.seg.size; simp only [Option.getD_some] at hs ho
          have ci := copy_all hi.seg; simp only [Option.getD_some] at ci
          rw [if_neg (by rw [hi.flag]; simp)]
          by_cases c4 : number c.tool = 1
          · have e1 : (6 + (e - i)).toNat = 6 + inp.length := by rw [add_nat _ _ (by rw [hs]; simp; omega), hs]; rfl
            rw [if_pos (by simpa using c4), write_none h, ci, ask_eq _ _ _ _ (by rw [e1]; omega), p4_eq _ _ _ (by rw [hs]; omega), hs, e1]
            have e2 : ((number c.tool).toUInt8 :: block [] [inp] []).length = 6 + inp.length := by simp [block, words, size4]; omega
            dsimp only; rw [if_pos c4, output, e2]; simp [put, c4, block, words]
          · have e0 : (2 + size1 (len' x) x (after x a) 0).toNat = 2 + (words c.cmd.args).length := by rw [add_nat _ _ (by rw [w2]; simp; omega), w2, ha]; rfl
            have e1 : (2 + size1 (len' x) x (after x a) 0 + (e - i)).toNat = 2 + (words c.cmd.args).length + inp.length := by rw [add_nat _ _ (by rw [e0, hs, ha]; omega), e0, hs]
            rw [if_neg (by simpa using c4), write_none h, w3, ci, ask_eq _ _ _ _ (by rw [e1, ha]; omega), e1, ha]
            have e2 : (args (len' x) x (after x a) 0).toUInt8 = (argsOf c.items).length.toUInt8 := by apply UInt8.toNat_inj.1; simp [w1, Nat.toUInt8]
            have e3 : ((number c.tool).toUInt8 :: block (argsOf c.items) [] inp).length = 2 + (words (argsOf c.items)).length + inp.length := by simp [block]; omega
            dsimp only; rw [if_neg c4, output, e3]; simp [put, block, e2]
/-! ## `ls` -/
def slashed (a : Text) : Text := if a.getLast? = some 47 then a else a ++ [47]
def slash1 (i : Bool × Text) : Bool × Text := if i.1 then i else (false, slashed i.2)
/-- the command that is carried out: `ls` as one of `cat` -/
def ICmd.meant (c : ICmd) : ICmd := if c.tool ≠ txt "ls" then c else ⟨txt "cat", (if argsOf c.items = [] then [(false, [47])] else []) ++ c.items.map slash1⟩
theorem args_slash (its : List (Bool × Text)) : argsOf (its.map slash1) = (argsOf its).map slashed := by
  induction its with
  | nil => rfl
  | cons i its ih => obtain ⟨f, w⟩ := i; cases f <;> simp [argsOf, slash1] at ih ⊢ <;> exact ih
theorem file_slash (its : List (Bool × Text)) : ∀ c c' : Command, c.file = c'.file → ((its.map slash1).foldl add c).file = (its.foldl add c').file := by
  induction its with
  | nil => intro c c' h; exact h
  | cons i its ih => intro c c' h; obtain ⟨f, w⟩ := i; rw [List.map_cons, List.foldl_cons, List.foldl_cons]; exact ih _ _ (by cases f <;> simp [slash1, add, h])
theorem meant_cmd (c : ICmd) : c.meant.cmd = _root_.meant c.cmd := by
  have h1 := cmd_args c; have h2 := cmd_args c.meant
  by_cases q : c.tool = txt "ls"
  · have e : c.meant = ⟨txt "cat", (if argsOf c.items = [] then [(false, [47])] else []) ++ c.items.map slash1⟩ := by unfold ICmd.meant; rw [if_neg (by simpa using q)]
    have ff : c.meant.cmd.file = c.cmd.file := by
      rw [e]; unfold ICmd.cmd; dsimp only; rw [List.foldl_append]; refine file_slash _ _ _ ?_; split <;> rfl
    have aa : c.meant.cmd.args = (if c.cmd.args = [] then [[]] else c.cmd.args).map slashed := by
      rw [h2.1, h1.1, e]; dsimp only
      by_cases z : argsOf c.items = []
      · rw [if_pos z, if_pos z]; have := args_slash c.items; rw [z] at this
        rw [show [(false, [47])] ++ c.items.map slash1 = (false, [47]) :: c.items.map slash1 from rfl]; simp only [argsOf, List.filter_cons, Bool.not_false, if_true, List.map_cons] at this ⊢; rw [this]; rfl
      · rw [if_neg z, if_neg z, List.nil_append, args_slash]
    unfold _root_.meant; rw [if_neg (by rw [h1.2]; simpa using q)]
    have tt : c.meant.cmd.tool = txt "cat" := by rw [h2.2, e]
    generalize c.meant.cmd = A at *; obtain ⟨A1, A2, A3⟩ := A; simp only at ff aa tt; subst ff aa tt; rfl
  · unfold ICmd.meant _root_.meant; rw [if_pos q, if_pos (by rw [h1.2]; exact q)]
theorem meant_not (c : ICmd) : c.meant.tool ≠ txt "ls" := by
  unfold ICmd.meant; split
  · assumption
  · dsimp only; decide
theorem slashed_len (w : Text) : (slashed w).length ≤ w.length + 1 := by unfold slashed; split <;> simp
theorem enc_slash (its : List (Bool × Text)) : (encItems (its.map slash1)).length ≤ 2 * (encItems its).length := by
  induction its with
  | nil => simp [encItems]
  | cons i its ih =>
    obtain ⟨f, w⟩ := i; have := slashed_len w
    cases f <;> simp [encItems, slash1] at ih ⊢ <;> omega
theorem meant_ok (c : ICmd) (ok : Ok c) (h1 : c.items.length < 255) (h2 : c.enc.length < 2 ^ 19) : Ok c.meant ∧ c.meant.enc.length ≤ 2 * c.enc.length := by
  unfold ICmd.meant; split
  · exact ⟨ok, by omega⟩
  · rename_i q; have q : c.tool = txt "ls" := by simpa using q
    have k : (txt "ls").length = 2 ∧ (txt "cat").length = 3 ∧ Letters (txt "cat") := by unfold Letters; decide
    have el := enc_slash c.items
    have fc : fileCount (c.items.map slash1) = fileCount c.items := by
      unfold fileCount; rw [List.filter_map, List.length_map]; congr 1; refine List.filter_congr fun i _ => ?_; obtain ⟨f, w⟩ := i; cases f <;> rfl
    have li : Its (c.items.map slash1) := by
      intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; have := ok.items j hj; obtain ⟨f, w⟩ := j
      cases f
      · intro b hb; simp only [slash1, Bool.false_eq_true, if_false, slashed] at hb; split at hb
        · exact this b hb
        · rcases List.mem_append.1 hb with hb | hb
          · exact this b hb
          · simp at hb; subst hb; decide
      · exact this
    have len : (ICmd.enc ⟨txt "cat", (if argsOf c.items = [] then [(false, [47])] else []) ++ c.items.map slash1⟩).length ≤ 2 * c.enc.length := by
      have en : ∀ a b : List (Bool × Text), encItems (a ++ b) = encItems a ++ encItems b := by simp [encItems]
      have e1 : (encItems [(false, [47])]).length = 2 := rfl
      have e0 : (encItems []).length = 0 := rfl
      simp only [ICmd.enc, q, List.cons_append, List.length_cons, List.length_append, k.1, k.2.1, en]; split
      · rw [e1]; omega
      · rw [e0]; omega
    refine ⟨⟨k.2.2, ?_, ?_, ?_, by omega⟩, len⟩
    · intro i hi; rcases List.mem_append.1 hi with hi | hi
      · split at hi
        · simp at hi; subst hi; unfold Letters; decide
        · simp at hi
      · exact li i hi
    · have := ok.one; rw [← fc] at this; unfold fileCount at this ⊢; dsimp only; split <;> simpa using this
    · dsimp only; split <;> simp <;> omega
theorem seg_last {x p e k t} (h : Seg x p e (k :: t)) : rd x (e - 1) = (t.getLast?.getD k).toUInt64 := by
  have ne : k :: t ≠ [] := by simp
  have := h.of_eq (List.dropLast_concat_getLast ne).symm
  rw [this.snoc.2.1]; congr 1
  cases t with
  | nil => rfl
  | cons b t => rw [List.getLast_cons (by simp), List.getLast?_eq_some_getLast (by simp)]; rfl
theorem item_whole {x p z k t its cs} (h : Seg x p z (k :: t ++ back its cs)) (hz : rd x z = 0) (ht : Letters t) : Seg x p (after x p) (k :: t) := by
  obtain ⟨h1, _, _, _⟩ := item_step h hz ht
  obtain ⟨q, g1, g2⟩ := Seg.append (a := k :: t) h
  have := g1.cons.2.2.1; rw [Seg.end_unique h1 this]; exact g1
theorem dirs_eq (its : List (Bool × Text)) : ∀ (n : Nat) (x : List UInt8) (p z : UInt64) (cs : List ICmd) (o : List UInt8), Seg x p z (back its cs) → rd x z = 0 → Its its → its.length ≤ n → dirs n x p o = o ++ encItems (its.map slash1) := by
  induction its with
  | nil =>
    intro n x p z cs o h hz _ _
    have hr := rd_head h hz; rw [back_head] at hr
    cases n with
    | zero => simp [dirs, encItems]
    | succ n => rw [dirs, hr]; cases cs <;> simp [encItems]
  | cons i its ih =>
    intro n x p z cs o h hz hi hn; obtain ⟨g, t⟩ := i
    rw [back_cons] at h
    have ht := hi (g, t) (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := item_step h hz ht
    have w := item_whole h hz ht
    cases n with
    | zero => simp at hn
    | succ n =>
      have next := fun o => ih n x _ z cs o h2 hz (fun i hi' => hi i (by simp [hi'])) (by simpa using hn)
      rw [dirs, h3, seg_last w]; simp only [copy_all w, next]
      cases g with
      | true => simp [tag, slash1, encItems]
      | false =>
        have e : (((t.getLast?.getD (tag false)).toUInt64 == 47) = true) = (t.getLast? = some 47) := by
          rw [show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, u8c]
          cases t.getLast? with
          | none => simp [tag]
          | some y => simp
        rw [if_pos (by decide)]
        by_cases c : t.getLast? = some 47
        · rw [if_pos (by rw [e]; exact c)]; simp [slash1, slashed, c, encItems, tag]
        · rw [if_neg (by rw [e]; exact c)]; simp [slash1, slashed, c, encItems, tag, put]
/-- **`ls`** is made a `cat`, and then it goes on -/
theorem ls_eq (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) (hls : c.tool = txt "ls") {i e k : UInt64} :
    cmd x s a d b i e g k = output 4 [] { t with line := tapeOf (c.meant :: is) } := by
  have F := first_eq h c is hl ok.tool
  have hz := h.line0
  have fuel := fuel_items F.items
  have s1 := seek_eq false c.items (len' x) x _ _ is F.items hz ok.items fuel
  rw [show (tag false).toUInt64 = 1 from rfl] at s1
  have s3 := seek_end c.items (len' x) x _ _ is F.items hz ok.items fuel
  obtain ⟨d1, b1⟩ := dd_sub h
  have rest : Seg x (d - 1) (len x) (0 :: (t.said ++ 0 :: (size4 t.text.length ++ t.text ++ t.grid))) := by
    exact h.tail
  have flag : (rd x (seek (len' x) x 1 (after x a)) == 1) = decide (argsOf c.items ≠ []) := by
    rcases s1 with ⟨u, y, r, k1, k2, _, _, k5⟩ | ⟨k2, _, _, k5⟩
    · rw [k5, k1, argsOf_skip _ _ (by simpa using k2)]; simp [argsOf]
    · have := argsOf_skip c.items [] (by simpa using k2); rw [List.append_nil] at this; rw [this]; simpa [argsOf] using k5
  have m : c.meant = ⟨txt "cat", (if argsOf c.items = [] then [(false, [47])] else []) ++ c.items.map slash1⟩ := by unfold ICmd.meant; rw [if_neg (by simpa using hls)]
  unfold cmd; simp only [tool_ls F.tool ok.tool F.small hls]
  rw [if_neg (by rw [F.three]; decide), if_neg (by decide), if_pos (by decide)]
  unfold ls; dsimp only
  rw [← d1] at s3
  rw [flag, ask_eq _ _ _ _ (by decide), top_eq h, dirs_eq c.items _ x _ _ is _ F.items hz ok.items fuel, copy_all s3]
  show copy (len' x) x (d - 1) (len x) _ = _
  rw [copy_all rest, h.used, h.phase, m]
  by_cases z : argsOf c.items = []
  · simp [z, put, output, St.bytes, tapeOf, ICmd.enc, encItems, show txt "cat" = [99, 97, 116] by decide]
  · simp [z, put, output, St.bytes, tapeOf, ICmd.enc, encItems, show txt "cat" = [99, 97, 116] by decide]
end Step
