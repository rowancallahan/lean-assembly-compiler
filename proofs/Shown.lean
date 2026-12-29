-- SPDX-License-Identifier: GPL-2.0-only
import Pages
/-! # Theorem 1, up to the cells: after any keys the loop shows the rows of `shown` -/
namespace Step
/-- the state in the beginning -/
def start (c r : UInt8) : List UInt8 := [c, r, 0, 5, 0, 0, 0, 0, 0, 0] ++ List.replicate (r.toNat * (2 * c.toNat + 4)) 0
/-- the output block when the first key is wanted; `n`: rounds enough -/
def begun (D : Disk) (n : Nat) (c r : UInt8) : List UInt8 := arounds D n (call [] (start c r))
/-- a key, and around until the next one is wanted -/
def pressed (D : Disk) (n : Nat) (o : List UInt8) (k : UInt8) : List UInt8 := arounds D n (call [k] (state o))
def play (D : Disk) (n : Nat) (c r : UInt8) (ks : List Event) : List UInt8 := ks.foldl (pressed D n) (begun D n c r)
/-- the last `z` bytes -/
def last (z : Nat) (l : List UInt8) : List UInt8 := l.drop (l.length - z)
def blank (s : Screen) : List UInt8 := List.replicate (s.rows * (2 * s.cols + 4)) 0
/-- the rows of cells that must be on the screen: the last ones of all lines; at first the screen is empty -/
def gridOf (s : Screen) (ls : List Line) : List UInt8 := last (s.rows * (2 * s.cols + 4)) (blank s ++ rowsBytes s.cols ls)

theorem last_len (z : Nat) (l : List UInt8) (h : z ≤ l.length) : (last z l).length = z := by simp [last]; omega
theorem last_last (z : Nat) (a b : List UInt8) (h : z ≤ a.length) : last z (last z a ++ b) = last z (a ++ b) := by
  unfold last; simp only [List.length_append, List.length_drop, List.drop_append, List.drop_drop]
  congr 1
  · congr 1; omega
  · congr 1; omega
theorem blank_len (s : Screen) (ls : List Line) : s.rows * (2 * s.cols + 4) ≤ (blank s ++ rowsBytes s.cols ls).length := by simp [blank]
theorem gridOf_len (s : Screen) (ls : List Line) : (gridOf s ls).length = s.rows * (2 * s.cols + 4) := last_len _ _ (blank_len s ls)

/-! ## Sizes -/
theorem fold_short (n : Nat) (bar : Bar) (cs : List Cell) : (fold n bar cs).length ≤ cs.length + 1 := by
  fun_induction fold n bar cs with
  | case1 c h ih => simp at ih ⊢; omega
  | case2 c h => simp
theorem draw_short (t : Text) : ∀ p, (draw p t).length ≤ 8 * t.length := by
  induction t with
  | nil => intro p; simp [draw]
  | cons b t ih =>
    intro p; rw [draw_cons, List.length_append]; have := ih (p + (group p b (t.any (· ≠ 32))).length)
    have hg : (group p b (t.any (· ≠ 32))).length ≤ 8 := by
      unfold group; split
      · simp
      · simp only [dims, List.length_map, marks]; split
        · rw [show txt ">" = [62] by decide]; simp
        · split
          · decide
          · split
            · decide
            · rw [show txt "\\x" = [92, 120] by decide]; simp
    simp only [List.length_cons]; omega
theorem rowsBytes_len (n : Nat) (hn : 0 < n) (hn' : n ≤ 253) (ls : List Line) : (rowsBytes n ls).length ≤ 510 * (ls.map fun l => l.cells.length + 1).sum := by
  induction ls with
  | nil => simp [rowsBytes]
  | cons l ls ih =>
    have h1 := rows_len n hn l.bar l.cells; have h2 := fold_short n l.bar l.cells
    have h3 : (2 * n + 4) * (fold n l.bar l.cells).length ≤ 510 * (l.cells.length + 1) := Nat.mul_le_mul (by omega) h2
    simp only [rowsBytes, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢; omega
/-- the cells of an answer are few -/
def weight (ls : List Line) : Nat := (ls.map fun l => l.cells.length + 1).sum
theorem weight_append (a b : List Line) : weight (a ++ b) = weight a + weight b := by simp [weight]
theorem fit_weight (s : Screen) (hs : 0 < s.cols) (hc : s.cols ≤ 253) (N : Nat) (ls : List Line) : ∀ n, ls.length ≤ N → (ls.map Line.size).sum ≤ N → N < 1000000 → weight (fit s n ls) ≤ 254 * n + 50 := by
  induction ls with
  | nil => intro n _ _ _; simp [fit, weight]
  | cons l ls ih =>
    intro n h1 h2 h3; rw [fit]; split
    · rename_i h
      simp only [List.length_cons, List.map_cons, List.sum_cons] at h1 h2
      have := ih (n - (l.rows s).length) (by omega) (by omega) h3
      have k : l.cells.length + 1 ≤ 254 * (l.rows s).length := by
        rw [Line.rows, fold_rows _ hs]; split
        · omega
        · have a1 := Nat.div_add_mod (l.cells.length - 1) s.cols; have a2 := Nat.mod_lt (l.cells.length - 1) hs
          have a3 : s.cols * ((l.cells.length - 1) / s.cols) ≤ 253 * ((l.cells.length - 1) / s.cols) := Nat.mul_le_mul_right _ hc
          omega
      simp only [weight, List.map_cons, List.sum_cons] at this ⊢; omega
    · have d1 := digits_len 6 (ls.length + 1) (by simp at h1; omega); have d2 := digits_len 6 ((l :: ls).map Line.size).sum (by omega)
      have d3 : ∀ n, Typed (digits n) := fun n b hb => by have := digits_plain n b hb; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
      have r1 : Typed (txt " more lines, ") := by unfold Typed; decide
      have r2 : Typed (txt " bytes: Ctrl-F") := by unfold Typed; decide
      have : Typed (digits (ls.length + 1) ++ txt " more lines, " ++ digits ((l :: ls).map Line.size).sum ++ txt " bytes: Ctrl-F") := by
        intro b hb; simp only [List.mem_append] at hb; rcases hb with ((hb | hb) | hb) | hb
        · exact d3 _ b hb
        · exact r1 b hb
        · exact d3 _ b hb
        · exact r2 b hb
      show (draw 0 (digits (ls.length + 1) ++ txt " more lines, " ++ digits ((l :: ls).map Line.size).sum ++ txt " bytes: Ctrl-F")).length + 1 + 0 ≤ _
      rw [typed_len _ this]; simp only [List.length_append, show (txt " more lines, ").length = 13 by decide, show (txt " bytes: Ctrl-F").length = 14 by decide]; omega
/-- what `run` can give: a short error, or an output within the limit and short words about statuses -/
theorem run_sizes (D : Disk) (W : Nat) (cs : List Command) (hW : ∀ c ∈ cs, ∀ f, (meant f c).tool.length ≤ W ∧ (∀ w ∈ (meant f c).args, w.length ≤ W) ∧ ∀ p, (meant f c).file = some p → p.length ≤ W) : ∀ before : Option Text, (before.getD []).length ≤ limit →
    match run D before cs with | .error e => e.length ≤ W + 65 | .ok (out, said) => out.length ≤ limit ∧ said.length ≤ 15 * cs.length := by
  have k : sayTools.length = 31 ∧ sayFile.length = 65 ∧ sayInput.length = 32 ∧ sayBig.length = 50 := by decide
  have rd1 : ∀ room p e, _root_.read D room p = .error e → e.length ≤ p.length + 65 := by
    intro room p e h; unfold _root_.read at h; split at h
    · simp at h; subst h; simp; omega
    · split at h <;> simp at h; subst h; simp; omega
  have fl : ∀ (l : List Text) room e, files D room l = .error e → (∀ w ∈ l, w.length ≤ W) → e.length ≤ W + 65 := by
    intro l; induction l with
    | nil => intro room e h; simp [files] at h
    | cons w l ih =>
      intro room e h hl; rw [files_cons] at h; split at h
      · rename_i e' h'; simp at h; subst h; have := rd1 _ _ _ h'; have := hl w (by simp); omega
      · split at h
        · rename_i e' h'; simp at h; subst h; exact ih _ _ h' fun w hw => hl w (by simp [hw])
        · simp at h
  induction cs with
  | nil => intro before h; rw [run]; exact ⟨h, by simp⟩
  | cons c0 cs ih =>
    intro before h; rw [run_cons]; have hc := hW c0 (by simp) before.isNone; generalize meant before.isNone c0 = c at hc ⊢; obtain ⟨w1, w2, w3⟩ := hc
    have err : ∀ e, run1 D before c = .error e → e.length ≤ W + 65 := by
      intro e h; rw [run1_eq] at h
      have r1 : ∀ inp, rest1 D inp c = .error e → e.length ≤ W + 65 := by
        intro inp h; unfold rest1 at h; split at h
        · rename_i e' h'; simp at h; subst h
          split at h'
          · split at h'
            · cases inp <;> simp [Except.map] at h'; subst h'; simp; omega
            · cases hf : files D limit c.args with
              | error e2 => rw [hf] at h'; simp [Except.map] at h'; subst h'; exact fl _ _ _ hf w2
              | ok fs => rw [hf] at h'; simp [Except.map] at h'
          · split at h'
            · simp at h'
            · cases inp <;> simp at h'; subst h'; simp; omega
        · split at h <;> simp at h; subst h; simp; omega
      split at h
      · simp at h; subst h; simp; omega
      · split at h
        · exact r1 _ h
        · rename_i p hp; split at h
          · rename_i e' h'; simp at h; subst h; have := rd1 _ _ _ h'; have := w3 p hp; omega
          · exact r1 _ h
    cases hR : run1 D before c with
    | error e => exact err e hR
    | ok R =>
      obtain ⟨st, out⟩ := R; obtain ⟨o1, o2⟩ := run1_ok D before c st out hR
      have w := (word1_ok c.tool o2 st [] ⟨by simp, by simp⟩).2
      have := ih (fun c hc => hW c (by simp [hc])) (some out) o1
      dsimp only
      cases hL : run D (some out) cs with
      | error e => rw [hL] at this; exact this
      | ok R => obtain ⟨l, sd⟩ := R; rw [hL] at this; exact ⟨this.1, by simp only [List.length_append, List.length_cons]; have := this.2; omega⟩
/-- the tape of a line is short, and has few items -/
theorem tape_small (l : Text) : ∀ (n : Nat) (x : List UInt8) (i e s : UInt64) (o : List UInt8), Seg x i e l → rd x e = 0 → Letters l →
    (tape n x i s o).length ≤ o.length + 2 * l.length ∧ (tape n x i s o).countP (· < 4) ≤ o.countP (· < 4) + l.length := by
  induction l with
  | nil => intro n x i e s o h h0 _; have : tape n x i s o = o := by cases n <;> simp [tape, h.nil_eq, h0]
           rw [this]; simp
  | cons b l ih =>
    intro n x i e s o h h0 hl; obtain ⟨_, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp [tape]
    | succ n =>
      have hb := hl b (by simp)
      have hb0 : ¬ (b.toUInt64 == 0) = true := by simp [zero8]; intro z; subst z; exact absurd hb (by decide)
      have hb4 : ¬ b < 4 := by rw [UInt8.lt_iff_toNat_lt]; have := UInt8.le_iff_toNat_le.1 hb; simp at this ⊢; omega
      have go := fun s o => ih n x (i + 1) e s o h3 h0 fun c hc => hl c (by simp [hc])
      have one : ∀ k : UInt64, ([k.toUInt8].countP (· < 4)) ≤ 1 := fun k => List.countP_le_length
      rw [tape]; simp only [h2]; rw [if_neg hb0]
      simp only [List.length_cons]
      split <;> split
      · have := go (next s b.toUInt64) (put (put o (s >>> 3)) b.toUInt64); have := one (s >>> 3)
        simp [put, List.countP_append, List.countP_cons, hb4] at *; omega
      · have := go (next s b.toUInt64) (put o (s >>> 3)); have := one (s >>> 3)
        simp [put, List.countP_append] at *; omega
      · have := go (next s b.toUInt64) (put o b.toUInt64)
        simp [put, List.countP_append, List.countP_cons, hb4] at *; omega
      · have := go (next s b.toUInt64) o; omega
theorem tape_count (cs : List ICmd) : cs.length + (cs.map fun c => c.items.length).sum ≤ (tapeOf cs).countP (· < 4) := by
  have items : ∀ its : List (Bool × Text), its.length ≤ (encItems its).countP (· < 4) := by
    intro its; induction its with
    | nil => simp
    | cons i its ih => obtain ⟨f, w⟩ := i; simp only [encItems, List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons] at ih ⊢; cases f <;> simp <;> omega
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [tapeOf, List.flatMap_cons, List.countP_append, ICmd.enc, List.cons_append, List.countP_cons, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢; have := items c.items; simp; omega
theorem cmds_ok {cs : List ICmd} (h : Cmds cs) (h1 : (tapeOf cs).length ≤ 400) (h2 : (tapeOf cs).countP (· < 4) ≤ 200) : ∀ c ∈ cs, (Ok c ∧ c.items.length < 255 ∧ c.enc.length < 2 ^ 18) ∧ c.tool.length ≤ 400 ∧ ∀ i ∈ c.items, i.2.length ≤ 400 := by
  intro c hc
  have hn := tape_count cs
  have h3 : c.items.length ≤ (cs.map fun c => c.items.length).sum := by obtain ⟨u, r, q⟩ := List.append_of_mem hc; rw [q]; simp; omega
  have h4 : c.enc.length ≤ (tapeOf cs).length := by obtain ⟨u, r, q⟩ := List.append_of_mem hc; rw [q]; simp [tapeOf]; omega
  have h5 : c.enc.length = 1 + c.tool.length + (encItems c.items).length := by simp [ICmd.enc]; omega
  refine ⟨⟨⟨fun b hb => h.letters c hc c.tool (by simp) b hb, fun i hi b hb => h.letters c hc i.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) hi)) b hb, ?_, by omega, by omega⟩, by omega, by omega⟩, by omega, fun i hi => ?_⟩
  · cases cs with
    | nil => simp at hc
    | cons c' cs => rcases List.mem_cons.1 hc with q | q
                    · rw [q]; exact h.first c' (by simp)
                    · have := h.others c (by simpa using q); omega
  · have : i.2.length ≤ (encItems c.items).length := by obtain ⟨u, r, q⟩ := List.append_of_mem hi; rw [q]; simp [encItems]; omega
    omega

/-! ## Keys -/
theorem edit_ok (l : Text) (k : UInt8) (h : Typed l ∧ l.length ≤ 200) : Typed (edit l k) ∧ (edit l k).length ≤ 200 := by
  unfold edit; split
  · exact ⟨fun c hc => h.1 c ((List.dropLast_sublist l).subset hc), by simp; omega⟩
  · split
    · rename_i q; exact ⟨fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact h.1 c hc; simp at hc; subst hc; exact ⟨q.1, q.2.1⟩, by simp; omega⟩
    · exact h
theorem session_snoc (s : Screen) (D : Disk) (ks : List Event) (k : Event) : session s D (ks ++ [k]) = press s D (session s D ks) k := by simp [session]
/-- what the loop holds when a key is wanted, after the keys `ks` -/
structure Waits (s : Screen) (a : List Line × Text × Paper) (t : St) : Prop where
  cols : s.cols = t.cols.toNat
  rows : s.rows = t.rows.toNat
  fit : Fit t
  six : 6 ≤ t.rows.toNat
  phase : t.phase = 0
  line : t.line = a.2.1
  said : t.said = []
  held : Held s a.2.2 t
  grid : t.grid = gridOf s a.1
  typed : Typed a.2.1 ∧ a.2.1.length ≤ 200
theorem grid_bound (t : St) (f : Fit t) : t.rows.toNat * (2 * t.cols.toNat + 4) ≤ 255 * 510 := Nat.mul_le_mul (by have := t.rows.toNat_lt; omega) (by have := f.c1; omega)
theorem typing_len (s : Screen) (l : Text) (hc : 45 ≤ s.cols) (hr : 6 ≤ s.rows) (hl : Typed l ∧ l.length ≤ 200) : (rowsBytes s.cols [.typing l]).length ≤ s.rows * (2 * s.cols + 4) := by
  have cl := typing_cells _ hl.1
  have e : (rowsBytes s.cols [.typing l]).length = (2 * s.cols + 4) * (fold s.cols .typed (Line.typing l).cells).length := by
    simp only [rowsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact rows_len _ (by omega) _ _
  have : (fold s.cols .typed (Line.typing l).cells).length ≤ 5 := by
    rw [fold_rows _ (by omega), cl, if_neg (by omega)]
    have : (l.length + 1 - 1) / s.cols ≤ 200 / 45 := Nat.le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left hc (by decide))
    omega
  rw [e, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
theorem Held.small {s p t} (h : Held s p t) : t.text.length < 2 ^ 21 := by
  have := h.few; rcases h.text with ⟨q, _⟩ | ⟨⟨a, b, q, _⟩, _⟩ <;> rw [q]
  · decide
  · simp [size4]; omega
theorem Held.none' (s : Screen) (t : St) (h : t.text = []) : Held s ⟨[], 0, 0⟩ t := ⟨by simp, .inl ⟨h, rfl⟩⟩
/-- the picture is shown, and a key is wanted -/
theorem show_step (s : Screen) (D : Disk) (t : St) (ls new : List Line) (hc : s.cols = t.cols.toNat) (hr : s.rows = t.rows.toNat) (f : Fit t) (h6 : 6 ≤ t.rows.toNat) (hp : t.phase = 5) (hl : Typed t.line ∧ t.line.length ≤ 200) (hs : t.said = []) {p : Paper} (ht : Held s p t)
    (hg : t.grid = gridOf s ls ++ rowsBytes s.cols new) (hw : weight new ≤ 100000) :
    ∃ t', m (input [] t) = output 0 (gridOf s (ls ++ new ++ [.typing t.line])) t' ∧ Waits s (ls ++ new, t.line, p) t' := by
  have gb := grid_bound t f
  have c0 := f.c0; have c1 := f.c1
  have nb := rowsBytes_len s.cols (by omega) (by omega) new
  have gl : t.grid.length = s.rows * (2 * s.cols + 4) + (rowsBytes s.cols new).length := by rw [hg, List.length_append, gridOf_len]
  have nb' : (rowsBytes s.cols new).length ≤ 51000000 := Nat.le_trans nb (by unfold weight at hw; omega)
  have gl2 : t.grid.length < 2 ^ 28 := by rw [gl, hr, hc]; rw [hc] at nb'; omega
  have S : Small t := ⟨f, by omega, by rw [hs]; decide, ht.small, gl2⟩
  obtain ⟨p', a, d, b, g, H, e⟩ := here5 S (fun q => absurd (hl.1 0 q).1 (by decide)) (by rw [hs]; simp) hp [] (by simp)
  have q := show_eq f H hl.1 hl.2 h6 (by rw [gl, hr, hc]; omega) hs
  have tl := typing_len s t.line (by omega) (by omega) hl
  have join : ∀ more : List Line, last (s.rows * (2 * s.cols + 4)) (t.grid ++ rowsBytes s.cols more) = gridOf s (ls ++ new ++ more) := by
    intro more
    rw [hg, gridOf, List.append_assoc, last_last _ _ _ (blank_len s ls), gridOf]; simp only [rowsBytes_append, List.append_assoc]
  refine ⟨{ t with phase := 0, grid := t.grid.drop (t.grid.length - t.rows.toNat * (2 * t.cols.toNat + 4)) }, ?_, ?_⟩
  · have vw : t.view = last (s.rows * (2 * s.cols + 4)) (t.grid ++ rowsBytes s.cols [.typing t.line]) := by
      rw [last, List.length_append, List.drop_append_of_le_length (by omega), St.view, ← hc, ← hr]
      rw [show t.grid.length - s.rows * (2 * s.cols + 4) + (rowsBytes s.cols [.typing t.line]).length = t.grid.length + (rowsBytes s.cols [.typing t.line]).length - s.rows * (2 * s.cols + 4) by omega]
    rw [e, q, vw, join]
  · refine ⟨hc, hr, ⟨c0, c1⟩, h6, rfl, rfl, hs, ⟨ht.few, ht.text⟩, ?_, hl⟩
    have := join []; simp only [rowsBytes, List.flatMap_nil, List.append_nil] at this
    rw [← this, last, hr, hc]
theorem answered_eq (s : Screen) (D : Disk) (l : Text) (cs : List Command) (h : parse l = some cs) : answered s ((Line.typed l).rows s).length [] (run D none (_root_.begin cs)) = answer s D l := by
  unfold answer; rw [h]; dsimp only
  cases run D none (_root_.begin cs) with
  | error e => rfl
  | ok R => obtain ⟨out, said⟩ := R; simp only [answered, room, List.nil_append]; congr 2; simp only [List.flatMap_cons, List.length_append]
/-- a page has few cells -/
theorem sheet_weight (s : Screen) (hc : 45 ≤ s.cols ∧ s.cols ≤ 253) (p : Paper) (hr : p.rows ≤ 255) (hp : p.output.length ≤ 900000) (j : Nat) : weight (p.sheet s j) ≤ 70000 := by
  have z := sizes_eq p.output
  have sub : ∀ (n j : Nat) (ls : List Line), ∃ m, (pages s n ls).getD j [] = ls.drop m := by
    intro n j; induction j with
    | zero => intro ls; rw [pages]; split
              · rename_i q; exact ⟨0, by simp [q]⟩
              · exact ⟨0, rfl⟩
    | succ j ih => intro ls; rw [pages]; split
                   · rename_i q; exact ⟨0, by simp [q]⟩
                   · obtain ⟨m, e⟩ := ih (ls.drop (max 1 (fitting s n ls))); rw [List.getD_cons_succ, e, List.drop_drop]; exact ⟨_, rfl⟩
  obtain ⟨m, e⟩ := sub p.rows j (outputLines [] p.output)
  have cut := congrArg (fun l => (l.map Line.size).sum) (List.take_append_drop m (outputLines [] p.output))
  simp only [List.map_append, List.sum_append] at cut
  unfold Paper.sheet Paper.pages; dsimp only; rw [e, weight_append]
  have a1 := fit_weight s (by omega) hc.2 900000 ((outputLines [] p.output).drop m) p.rows (by rw [List.length_drop]; omega) (by omega) (by decide)
  have a2 : ∀ l b : Nat, l ≤ 900000 → b ≤ 900000 → weight [.before l b] ≤ 400 := fun l b h1 h2 => by
    have d1 := digits_len 6 l (by omega); have d2 := digits_len 6 b (by omega)
    have := draw_short (digits l ++ txt " lines before, " ++ digits b ++ txt " bytes: Ctrl-B") 0
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Line.cells]; simp only [List.length_append, show (txt " lines before, ").length = 15 by decide, show (txt " bytes: Ctrl-B").length = 14 by decide] at this; omega
  split
  · simp only [weight, List.map_nil, List.sum_nil]; simp only [weight] at a1; omega
  · have g := congrArg (fun l => (l.map Line.size).sum) (List.take_append_drop ((outputLines [] p.output).length - ((outputLines [] p.output).drop m).length) (outputLines [] p.output))
    simp only [List.map_append, List.sum_append] at g
    have := a2 _ _ (Nat.le_trans (List.length_take_le ((outputLines [] p.output).length - ((outputLines [] p.output).drop m).length) (outputLines [] p.output)) (by simp; omega)) (show (((outputLines [] p.output).take ((outputLines [] p.output).length - ((outputLines [] p.output).drop m).length)).map Line.size).sum ≤ 900000 by omega)
    omega
theorem meant_small (c : Command) (W : Nat) (h3 : 3 ≤ W) (h : c.tool.length ≤ W ∧ (∀ w ∈ c.args, w.length ≤ W) ∧ ∀ p, c.file = some p → p.length ≤ W) (f : Bool) :
    (meant f c).tool.length ≤ W + 2 ∧ (∀ w ∈ (meant f c).args, w.length ≤ W + 2) ∧ ∀ p, (meant f c).file = some p → p.length ≤ W + 2 := by
  unfold meant; split
  · refine ⟨by show (txt "cat").length ≤ _; rw [show (txt "cat").length = 3 by decide]; omega, fun w hw => ?_, fun p hp => by have := h.2.2 p hp; omega⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    have : a.length ≤ W := by split at ha; (simp at ha; subst ha; simp); exact h.2.1 a ha
    exact Nat.le_trans (slashed_len c.tool a) (by omega)
  · split
    · exact ⟨by dsimp only; omega, fun w hw => by have := h.2.1 w (List.dropLast_subset _ hw); omega, fun p hp => by have := h.2.1 p (List.mem_of_getLast? hp); omega⟩
    · exact ⟨by omega, fun w hw => by have := h.2.1 w hw; omega, fun p hp => by have := h.2.2 p hp; omega⟩
theorem begin_small (cs : List Command) (h : ∀ c ∈ cs, c.tool.length ≤ 400 ∧ (∀ w ∈ c.args, w.length ≤ 400) ∧ ∀ p, c.file = some p → p.length ≤ 400) :
    (∀ c ∈ _root_.begin cs, c.tool.length ≤ 400 ∧ (∀ w ∈ c.args, w.length ≤ 400) ∧ ∀ p, c.file = some p → p.length ≤ 400) ∧ (_root_.begin cs).length ≤ cs.length + 1 := by
  cases cs with
  | nil => simp [_root_.begin]
  | cons c l =>
    have hc := h c (by simp); have hl : ∀ e ∈ l, _ := fun e he => h e (by simp [he])
    have k : (txt "find").length ≤ 400 ∧ (txt "echo").length ≤ 400 := by decide
    rw [_root_.begin]; split
    · refine ⟨fun e he => ?_, by simp⟩; simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
      · exact ⟨k.1, hc.2.1, hc.2.2⟩
      · exact ⟨hc.1, by simp, hc.2.2⟩
      · exact hl e he
    · split
      · refine ⟨fun e he => ?_, by simp⟩; simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
        · exact ⟨k.2, by simp, by simp⟩
        · exact hc
        · exact hl e he
      · exact ⟨h, by simp⟩
theorem answer_weight (s : Screen) (hc : 45 ≤ s.cols ∧ s.cols ≤ 253) (hr : s.rows ≤ 255) (D : Disk) (l : Text) (cs : List Command) (h : parse l = some cs) (hW : ∀ c ∈ cs, c.tool.length ≤ 400 ∧ (∀ w ∈ c.args, w.length ≤ 400) ∧ ∀ p, c.file = some p → p.length ≤ 400) (hn : cs.length ≤ 200) :
    weight (answer s D l) ≤ 90000 := by
  have bl := (begin_small cs hW).2
  have := run_sizes D 402 (_root_.begin cs) (fun c hc => meant_small c 400 (by decide) ((begin_small cs hW).1 c hc)) none (by simp)
  rw [← answered_eq s D l cs h]
  have msg : ∀ e : Text, e.length ≤ 3030 → weight [.message e] ≤ 24242 := fun e he => by
    have := draw_short e 0; simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Line.cells]; omega
  cases hR : run D none (_root_.begin cs) with
  | error e => rw [hR] at this; exact Nat.le_trans (msg e (by omega)) (by decide)
  | ok R =>
    obtain ⟨out, said⟩ := R; rw [hR] at this; obtain ⟨o1, o2⟩ := this
    have o1 : out.length ≤ 900000 := o1
    simp only [answered, weight_append, List.nil_append]
    have a1 := fit_weight s (by omega) hc.2 900000 (outputLines [] out) (s.rows - (((Line.typed l).rows s).length + ((status said).flatMap (Line.rows s)).length + 2)) (by have := (sizes_eq out).2; omega) (by rw [(sizes_eq out).1]; exact o1) (by decide)
    have a2 : weight (status said) ≤ 24242 := by
      unfold status; split
      · simp [weight]
      · exact msg _ (by rw [List.length_append, show (txt "status:").length = 7 by decide]; omega)
    omega
theorem run_small (D : Disk) (cs : List Command) (hW : ∀ c ∈ cs, c.tool.length ≤ 400 ∧ (∀ w ∈ c.args, w.length ≤ 400) ∧ ∀ p, c.file = some p → p.length ≤ 400) (out said : Text) (h : run D none (_root_.begin cs) = .ok (out, said)) : out.length ≤ 900000 := by
  have := run_sizes D 402 (_root_.begin cs) (fun c hc => meant_small c 400 (by decide) ((begin_small cs hW).1 c hc)) none (by simp)
  rw [h] at this; exact this.1
/-- **One key** -/
theorem key_step (s : Screen) (D : Disk) (a : List Line × Text × Paper) (t : St) (W : Waits s a t) (k : UInt8) :
    ∃ t', Reach D 1210 (m (input [k] t)) (output 0 (gridOf s ((press s D a k).1 ++ [.typing (press s D a k).2.1])) t') ∧ Waits s (press s D a k) t' := by
  obtain ⟨ls, cur, p⟩ := a
  obtain ⟨hc, hr, f, h6, hp, hl, hs, ht, hg, hty⟩ := W
  dsimp only at hl hg hty ht
  have c0 := f.c0; have c1 := f.c1; have gb := grid_bound t f; have rb := t.rows.toNat_lt
  have gl : t.grid.length = s.rows * (2 * s.cols + 4) := by rw [hg, gridOf_len]
  have gl' : t.grid.length ≤ 255 * 510 := by rw [gl, hr, hc]; exact gb
  have S : Small t := ⟨f, by rw [hl]; omega, by rw [hs]; decide, ht.small, by omega⟩
  have hty' : Typed t.line ∧ t.line.length ≤ 200 := by rw [hl]; exact hty
  have nz : 0 ∉ t.line := fun q => absurd (hty'.1 0 q).1 (by decide)
  obtain ⟨p', a, d, b, g, H, e⟩ := here0 S nz (by rw [hs]; simp) hp [k] (by simp)
  -- from a state that shows the picture next
  have fin : ∀ {b : Nat} (t1 : St) (new : List Line) (cur' : Text) (p1 : Paper), t1.cols = t.cols → t1.rows = t.rows → t1.phase = 5 → t1.line = cur' → t1.said = [] → Held s p1 t1 → t1.grid = t.grid ++ rowsBytes t.cols.toNat new → Typed cur' ∧ cur'.length ≤ 200 → weight new ≤ 100000 →
      ∃ t', Reach D (b + 1) (output 4 [] t1) (output 0 (gridOf s (ls ++ new ++ [.typing cur'])) t') ∧ Waits s (ls ++ new, cur', p1) t' := by
    intro b t1 new cur' p1 g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨t', j1, j2⟩ := show_step s D t1 ls new (by rw [g1, hc]) (by rw [g2, hr]) ⟨by rw [g1]; exact c0, by rw [g1]; exact c1⟩ (by rw [g2]; exact h6) g3 (by rw [g4]; exact g8) g5 g6 (by rw [g7, hg, hc]) g9
    rw [g4] at j1 j2
    exact ⟨t', Reach.next (by decide) (by simp) (by rw [reply_go, j1]; exact Reach.refl _ _), j2⟩
  rw [e]
  by_cases hk : k = 13
  · subst hk
    obtain ⟨k1, k2, k3⟩ := key_enter f H rfl hty'.1 hty'.2 s hc
    rw [show press s D (ls, cur, p) 13 = (ls ++ .typed cur :: answer s D cur, [], paper s D cur) from rfl]
    have tw : weight [Line.typed cur] ≤ 201 := by simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Line.cells, typed_len _ hty.1]; omega
    have nil : Typed [] ∧ ([] : Text).length ≤ 200 := ⟨by unfold Typed; simp, by simp⟩
    cases hpar : parse cur with
    | none =>
      have ans : answer s D cur = [.message sayUsage] := by simp [answer, hpar]
      rw [k2 (by rw [hl]; exact hpar), ans, hl, show paper s D cur = ⟨[], 0, 0⟩ by simp [paper, hpar]]
      exact fin _ [.typed cur, .message sayUsage] [] _ rfl rfl rfl rfl rfl (Held.none' _ _ rfl) rfl nil (by
        have : weight [Line.message sayUsage] ≤ 400 := by decide +kernel
        have := weight_append [Line.typed cur] [Line.message sayUsage]; simp only [List.singleton_append] at this; omega)
    | some cs =>
      by_cases h0 : cs = []
      · subst h0
        have ans : answer s D cur = [] := by simp [answer, hpar, _root_.begin, run, outputLines, fit, status]
        rw [k1 (by rw [hl]; exact hpar), ans, hl]
        exact fin _ [.typed cur] [] _ rfl rfl rfl rfl rfl ⟨by simp [paper, hpar, _root_.begin, run], .inl ⟨rfl, by simp [paper, hpar, _root_.begin, run]⟩⟩ rfl nil (by omega)
      · obtain ⟨is, i1, i2, i3, i4, i5⟩ := k3 cs (by rw [hl]; exact hpar) h0
        obtain ⟨b1, b2⟩ := tape_small t.line (len' (input [13] t)) (input [13] t) a _ 28 [] H.line H.line0 fun c hc => (hty'.1 c hc).1
        rw [← i4] at b1 b2
        have T1 : (tapeOf is).length ≤ 400 := by simp at b1; omega
        have T2 : (tapeOf is).countP (· < 4) ≤ 200 := by simp at b2; omega
        have oks := cmds_ok i1 T1 T2
        have n1 := tape_count is
        have tr := (typed_hgt f H hty'.1 hty'.2 s hc).2
        have u1 : ((Line.typed t.line).rows s).length.toUInt8.toNat = ((Line.typed t.line).rows s).length := by simp [Nat.toUInt8]; omega
        have rl := rowsBytes_len t.cols.toNat (by omega) c1 [.typed t.line]
        have nof : ∀ c ∈ is.tail, c.cmd.file = none := fun c hc => (cmd_file c (by have := i1.others c hc; omega)).2 (count_zero _ (i1.others c hc))
        obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := beginI_ok is (fun c hc => by obtain ⟨⟨x1, x2, _⟩, _⟩ := oks c hc; have : c.enc.length ≤ (tapeOf is).length := (by obtain ⟨u, r, q⟩ := List.append_of_mem hc; rw [q]; simp [tapeOf]; omega); exact ⟨x1, x2, by omega⟩) nof i2
        generalize hT0 : ({ t with used := ((Line.typed t.line).rows s).length.toUInt8, phase := 1, line := tapeOf is, said := [], text := [], grid := t.grid ++ rowsBytes t.cols.toNat [.typed t.line] } : St) = T0
        have small0 : ∀ L : List UInt8, L.length < 2 ^ 12 → Small { T0 with line := L } := fun L hL => by
          subst hT0; exact ⟨⟨c0, c1⟩, hL, by simp, by simp, by rw [hl] at rl ⊢; simp only [List.length_append]; unfold weight at tw; omega⟩
        have go : Reach D 1 (m (input [] T0)) (m (input [] { T0 with line := tapeOf (beginI is) })) := by
          obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil i2
          have N : Now T0 c l := ⟨by have := small0 (tapeOf is) (by omega); subst hT0; exact this, by subst hT0; rw [← e], fun x hx => (oks x (by rw [e]; exact hx)).1.1, by subst hT0; simp⟩
          rw [e]; exact begin_step D N (by subst hT0; rfl)
        have all := run_all D s (beginI is) { T0 with line := tapeOf (beginI is) } none
          (small0 _ (by omega)) rfl w1 (by show 3 * (tapeOf (beginI is)).length < _; omega) (by subst hT0; exact ⟨by simp, by simp⟩) (by subst hT0; simp; omega) (by subst hT0; exact hc) (by subst hT0; exact hr) (by subst hT0; simp) (.inl ⟨by subst hT0; rfl, rfl, w3⟩) w2 w4
        replace all := Reach.trans go all
        subst hT0
        dsimp only at all
        rw [u1, hl, beginI_cmd, ← i3] at all
        rw [i5, hl]
        have words : ∀ c ∈ cs, c.tool.length ≤ 400 ∧ (∀ w ∈ c.args, w.length ≤ 400) ∧ ∀ p, c.file = some p → p.length ≤ 400 := by
          rw [i3]; intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc; obtain ⟨_, o2, o3⟩ := oks i hi
          refine ⟨by rw [(cmd_args i).2]; exact o2, fun w hw => ?_, fun p hp => ?_⟩
          · rw [(cmd_args i).1] at hw; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw; exact o3 j (List.mem_filter.1 hj).1
          · rcases file_mem _ _ _ hp with q | q
            · simp at q
            · exact o3 _ q
        have w := answer_weight s (by rw [hc]; exact ⟨c0, c1⟩) (by rw [hr]; omega) D cur cs hpar words (by rw [i3, List.length_map]; omega)
        have small := run_small D cs words
        have ans := answered_eq s D cur cs hpar
        generalize hT : St.ended { t with used := ((Line.typed cur).rows s).length.toUInt8, phase := 1, line := tapeOf (beginI is), said := [], text := [], grid := t.grid ++ rowsBytes t.cols.toNat [.typed cur] } s ((Line.typed cur).rows s).length [] (run D none (_root_.begin cs)) = T at all
        have facts : T.cols = t.cols ∧ T.rows = t.rows ∧ T.phase = 5 ∧ T.line = [] ∧ T.said = [] ∧ Held s (paper s D cur) T ∧ T.grid = t.grid ++ rowsBytes t.cols.toNat (.typed cur :: answer s D cur) := by
          have gr : ∀ l : List Line, t.grid ++ rowsBytes t.cols.toNat [.typed cur] ++ rowsBytes t.cols.toNat l = t.grid ++ rowsBytes t.cols.toNat (.typed cur :: l) := fun l => by simp [rowsBytes]
          rw [← ans, ← hT]
          cases hR : run D none (_root_.begin cs) with
          | error e => exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [show paper s D cur = ⟨[], 0, 0⟩ by simp [paper, hpar, hR]]; exact Held.none' _ _ rfl, gr _⟩
          | ok R =>
            obtain ⟨out, said⟩ := R
            have pe : paper s D cur = ⟨out, room s cur said, 0⟩ := by simp [paper, hpar, hR]
            have rm : s.rows - (((Line.typed cur).rows s).length + ((status ([] ++ said)).flatMap (Line.rows s)).length + 2) = room s cur said := by simp only [room, List.nil_append, List.flatMap_cons, List.length_append]
            refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨by rw [pe]; exact small out said hR, .inr ⟨⟨[], out, by rw [pe]; rfl, fun z => by rw [pe] at z ⊢; exact top_zero s _ out z⟩, ?_⟩⟩, gr _⟩
            show (s.rows - (((Line.typed cur).rows s).length + ((status ([] ++ said)).flatMap (Line.rows s)).length + 2)).toUInt8.toNat = _
            rw [rm, pe]; have : room s cur said ≤ s.rows := Nat.sub_le _ _
            simp [Nat.toUInt8]; omega
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := facts
        obtain ⟨t', j1, j2⟩ := fin (b := 0) T (.typed cur :: answer s D cur) [] _ g1 g2 g3 g4 g5 g6 g7
          nil (by have := weight_append [Line.typed cur] (answer s D cur); simp only [List.singleton_append] at this; omega)
        have few : (is.map fun c => c.items.length + 6).sum ≤ 1200 := by
          have : ∀ l : List ICmd, (l.map fun c => c.items.length + 6).sum ≤ 6 * (l.length + (l.map fun c => c.items.length).sum) := by
            intro l; induction l with
            | nil => simp
            | cons c l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
          have := this is; omega
        exact ⟨t', (Reach.next (by decide) (by simp) (by rw [reply_go]; exact Reach.trans all j1)).more (by omega), j2⟩
  · by_cases h62 : k = 6 ∨ k = 2
    · have tn := turn_eq f H rfl h62 hs s hc ht
      have hpr : press s D (ls, cur, p) k = if (if k = 6 then p.page + 1 else p.page - 1) ≠ p.page ∧ (if k = 6 then p.page + 1 else p.page - 1) < (p.pages s).length then
          (ls ++ p.sheet s (if k = 6 then p.page + 1 else p.page - 1), cur, { p with page := if k = 6 then p.page + 1 else p.page - 1 }) else (ls, cur, p) := by simp only [press, if_neg hk, if_pos h62]
      rw [hpr]
      generalize (if k = 6 then p.page + 1 else p.page - 1) = J at tn ⊢
      by_cases q : J ≠ p.page ∧ J < (p.pages s).length
      · rw [if_pos q] at tn ⊢; obtain ⟨T, q1, q2, q3⟩ := tn
        have wt : weight (p.sheet s J) ≤ 70000 ∨ p.output = [] := by
          rcases ht.text with ⟨_, z⟩ | ⟨_, z⟩
          · exact .inr z
          · exact .inl (sheet_weight s (by rw [hc]; exact ⟨c0, c1⟩) p (by rw [← z]; have := t.used.toNat_lt; omega) ht.few J)
        have wt : weight (p.sheet s J) ≤ 70000 := wt.resolve_right fun z => by
          have := q.2; unfold Paper.pages at this; rw [z, show outputLines [] [] = [] by simp [outputLines], pages] at this; simp at this
        obtain ⟨t', j1, j2⟩ := fin (b := 0) T (p.sheet s J) cur _ (by rw [q2]) (by rw [q2]) (by rw [q2]) (by rw [q2]; exact hl) (by rw [q2]; exact hs) q3 (by rw [q2]) hty (by omega)
        rw [q1]; exact ⟨t', j1.more (by decide), j2⟩
      · rw [if_neg q] at tn ⊢
        obtain ⟨t', j1, j2⟩ := fin (b := 0) { t with phase := 5 } [] cur p rfl rfl rfl hl hs ⟨ht.few, ht.text⟩ (by simp [rowsBytes]) hty (by simp [weight])
        rw [List.append_nil] at j1 j2; rw [tn]; exact ⟨t', j1.more (by decide), j2⟩
    · have hpr : press s D (ls, cur, p) k = (ls, edit cur k, p) := by simp [press, hk, h62]
      rw [key_edit H rfl ⟨hk, fun z => h62 (.inl z), fun z => h62 (.inr z)⟩ hty'.2 hs, hpr, hl]
      obtain ⟨t', j1, j2⟩ := fin (b := 0) { t with phase := 5, line := edit cur k } [] (edit cur k) p rfl rfl rfl rfl hs ⟨ht.few, ht.text⟩ (by simp [rowsBytes]) (edit_ok cur k hty) (by simp [weight])
      rw [List.append_nil] at j1 j2; exact ⟨t', j1.more (by decide), j2⟩

/-! ## All keys -/
theorem kind_output (k : UInt8) (p : List UInt8) (t : St) : kind (output k p t) = k := rfl
theorem from_back {A : Type} {P : List A → Prop} (nil : P []) (more : ∀ l a, P l → P (l ++ [a])) (l : List A) : P l := by
  have : ∀ l : List A, P l.reverse := by intro l; induction l with | nil => exact nil | cons a l ih => rw [List.reverse_cons]; exact more _ _ ih
  have h := this l.reverse; rwa [List.reverse_reverse] at h
theorem arounds_zero (D : Disk) (n : Nat) (o : List UInt8) (h : kind o = 0) : arounds D n o = o := by
  induction n with
  | zero => rfl
  | succ n ih => rw [arounds, around, if_pos h, ih]
theorem Reach.all {D b o o'} (h : Reach D b o o') (h0 : kind o' = 0) : ∀ n ≥ b, arounds D n o = o' := by
  obtain ⟨N, hN, h⟩ := h; exact fun n hn => by rw [show n = N + (n - N) by omega, arounds_add, h, arounds_zero D _ _ h0]
/-- **Theorem 1, up to the cells.** For every disk `D`, every screen of 45 to 253 columns and at least 6 rows, and all keys `ks`: if at least 1210 rounds are made for each key, the loop wants a key and shows the last rows of `shown s D ks`. -/
theorem loop_shows (D : Disk) (s : Screen) (c r : UInt8) (hc : s.cols = c.toNat) (hr : s.rows = r.toNat) (h1 : 45 ≤ c.toNat) (h2 : c.toNat ≤ 253) (h3 : 6 ≤ r.toNat) (ks : List Event) :
    ∀ n ≥ 1210, kind (play D n c r ks) = 0 ∧ payload (play D n c r ks) = gridOf s (shown s D ks) := by
  have main : ∃ t, (∀ n ≥ 1210, play D n c r ks = output 0 (gridOf s (shown s D ks)) t) ∧ Waits s (session s D ks) t := by
    induction ks using from_back with
    | nil =>
      have e : call [] (start c r) = m (input [] ⟨c, r, 0, 5, [], [], [], gridOf s []⟩) := by
        have : gridOf s [] = List.replicate (r.toNat * (2 * c.toNat + 4)) 0 := by simp [gridOf, blank, rowsBytes, last, hc, hr]
        have b : start c r = St.bytes ⟨c, r, 0, 5, [], [], [], gridOf s []⟩ := by rw [this]; simp [start, St.bytes, size4]
        rw [call, input, b]
      obtain ⟨t', j1, j2⟩ := show_step s D ⟨c, r, 0, 5, [], [], [], gridOf s []⟩ [] [] hc hr ⟨h1, h2⟩ h3 rfl ⟨by unfold Typed; simp, by simp⟩ rfl (Held.none' s _ rfl) (by simp [rowsBytes]) (by simp [weight])
      refine ⟨t', fun n _ => ?_, j2⟩
      show arounds D n (call [] (start c r)) = _
      rw [e, j1, arounds_zero D _ _ (kind_output _ _ _)]; simp only [shown, session, List.foldl_nil, List.nil_append]
    | more ks k ih =>
      obtain ⟨t, h, W⟩ := ih
      obtain ⟨t', j1, j2⟩ := key_step s D _ t W k
      have h' := Reach.all j1 (kind_output _ _ _)
      refine ⟨t', fun n hn => ?_, by rw [session_snoc]; exact j2⟩
      have a1 := h n hn
      have small : (gridOf s (shown s D ks)).length < 2 ^ 32 := by rw [gridOf_len, W.rows, W.cols]; have := grid_bound t W.fit; omega
      unfold play at a1 ⊢; rw [List.foldl_append, a1]
      show arounds D n (call [k] (state _)) = _
      rw [(output_parts 0 _ t small).2.2]
      show arounds D n (m (input [k] t)) = _
      rw [h' n hn]; simp only [shown, session_snoc]
  obtain ⟨t, h, W⟩ := main
  intro n hn
  have small : (gridOf s (shown s D ks)).length < 2 ^ 32 := by rw [gridOf_len, W.rows, W.cols]; have := grid_bound t W.fit; omega
  rw [h n hn]; obtain ⟨p1, p2, _⟩ := output_parts 0 (gridOf s (shown s D ks)) t small; exact ⟨p1, p2⟩
end Step
