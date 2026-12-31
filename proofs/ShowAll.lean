-- SPDX-License-Identifier: GPL-2.0-only
import ShowPage
/-! # nano/next/step.lean: **after each key, and after each answer, the rows are those of the specification** -/
namespace Show
open Script (le4 eventB)
open Brain (l4)
open Step (Typed)
/-! ## The program, event by event -/
variable {t : St} {b : UInt8} {n : Nat} {see : Text}
theorem run_key (f : Fit t) (c : UInt8) : m (eventB 3 b c.toNat ++ t.bytes) = (onKey t c).bytes := by
  obtain ⟨d, g, v, h⟩ := here (k := 3) (b := b) (see := []) (n := c.toNat) (by have := c.toNat_lt; omega) f (by decide)
  rw [List.append_nil] at h; generalize eventB 3 b c.toNat ++ t.bytes = x at *
  have hc : l4 x 4 = c.toUInt64 := UInt64.toNat_inj.1 (by rw [h.n]; simp)
  unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_pos (by decide), hc]; exact key_eq h f c
theorem run_more (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hn : n < 2 ^ 32) : m (eventB 7 b n ++ t.bytes) = (Ask.key (t.more s) (cursor t.cols.toNat [])).bytes := by
  obtain ⟨d, g, v, h⟩ := here (k := 7) (b := b) (see := []) hn f (by decide)
  rw [List.append_nil] at h; generalize eventB 7 b n ++ t.bytes = x at *
  unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_neg (by decide), if_pos (by decide)]; exact goes_is h f s hc
theorem run_ends {why : Text} (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hn : n < 2 ^ 32) (hw : why.length ≤ 60000) : m (eventB 6 b n ++ (t.bytes ++ why)) = (Ask.key (t.over s why) (cursor t.cols.toNat [])).bytes := by
  obtain ⟨d, g, v, h⟩ := here (k := 6) (b := b) (see := why) hn f (by omega)
  generalize eventB 6 b n ++ (t.bytes ++ why) = x at *
  unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact ends_is h f s hc hw
theorem run_ran (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hr : s.rows = t.rows.toNat) {r : Shell.Ran} (fr : FitsR r) {left : Nat} (hl : left < 2 ^ 32) :
    m (eventB 8 r.status left ++ (t.bytes ++ ranSee r)) = (Ask.seen (t.ran s r left)).bytes ∧ Fit (t.ran s r left) := by
  obtain ⟨d, g, v, h⟩ := here (k := 8) (b := r.status) (see := ranSee r) hl f (by have := fr.said; have := fr.words; unfold ranSee; simp [le4]; omega)
  generalize eventB 8 r.status left ++ (t.bytes ++ ranSee r) = x at *
  unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact shown_eq h f fr hc hr hl
theorem run_seen (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) (hn : n < 2 ^ 32) (hs : see.length ≤ 900000) : m (eventB 9 b n ++ (t.bytes ++ see)) = (Ask.goOn (t.seen s see) t.stat t.left).bytes := by
  obtain ⟨d, g, v, h⟩ := here (k := 9) (b := b) (see := see) hn f (by omega)
  generalize eventB 9 b n ++ (t.bytes ++ see) = x at *
  unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact output_is h f s hc hs
theorem run_turn (f : Fit t) (s : Screen) (hc : s.cols = t.cols.toNat) {p : Paper} {k : UInt8} (hk : k = 6 ∨ k = 2) (H : Paged s p t) (o0 : p.output ≠ []) (hn : n < 2 ^ 32) :
    if goal p k ≠ p.page ∧ goal p k < (p.pages s).length then
      ∃ top, m (eventB 10 k n ++ (t.bytes ++ p.output)) = (Ask.key (t.turned s { p with page := goal p k } top) (cursor t.cols.toNat t.line)).bytes ∧ Fit (t.turned s { p with page := goal p k } top) ∧ Paged s { p with page := goal p k } (t.turned s { p with page := goal p k } top)
    else m (eventB 10 k n ++ (t.bytes ++ p.output)) = (Ask.key (t.next t.sign t.line []) (cursor t.cols.toNat t.line)).bytes := by
  obtain ⟨d, g, v, h⟩ := here (k := 10) (b := k) (see := p.output) hn f (by have := H.few; omega)
  generalize eventB 10 k n ++ (t.bytes ++ p.output) = x at *
  have e : m x = turn x (rd x 1) 28 d g (rd x 9 * (2 * rd x 8 + 4)) v := by
    unfold m; dsimp only; rw [h.dd, h.gg, h.vv, h.kind, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  rw [e]; exact turn_is h f s hc hk H o0
/-! ## The session -/
/-- **the state of the program is that of the specification** -/
structure Holds (s : Screen) (a : Prompt.Session) (t : St) : Prop where
  fit : Fit t
  cols : s.cols = t.cols.toNat
  rows : s.rows = t.rows.toNat
  line : t.line = a.line
  begun : t.sign = if a.begun = [] then 0 else 2
  msgs : t.msgs = []
  grid : t.grid = gridB s a.above
  paper : Paged s a.paper t
/-- **the picture**: the last rows of all lines, and below them what is typed -/
def view (s : Screen) (a : Prompt.Session) : Text := gridB s (a.above ++ [.old (.typing a.line)])
/-- the program waits for a key, its state is that of `a`, and the picture is drawn -/
def Waits (s : Screen) (a : Prompt.Session) (t : St) (out : Text) : Prop := ∃ q, out = (Ask.key t q).bytes ∧ q.length ≤ 3000 ∧ Holds s a t ∧ drawn t q = view s a
/-- **what comes after a line was handed to `shell`**, and what the program does with it: for each pipeline that ran, in this order, first what ran and its messages, then its output; at the end the reason why the script stopped, or that it did not; or, `none`, that it goes on in the next line. The rows in between are not drawn. It asks for nothing but this output, for `shell` to go on, and at the end for a key -/
inductive Shows (s : Screen) (a : Prompt.Session) : St → List Shell.Ran → Option Text → Prop
  | more {t t'} : (∀ b n, n < 2 ^ 32 → Waits s a t' (m (eventB 7 b n ++ t.bytes))) → Shows s a t [] none
  | over {t t' why} : (∀ b n, n < 2 ^ 32 → Waits s a t' (m (eventB 6 b n ++ (t.bytes ++ why)))) → Shows s a t [] (some why)
  | ran {t r l e t2} (t1 : Nat → St) : (∀ left < 2 ^ 32, Fit (t1 left)) → Fit t2 → (∀ left < 2 ^ 32, m (eventB 8 r.status left ++ (t.bytes ++ ranSee r)) = (Ask.seen (t1 left)).bytes) →
      (∀ left < 2 ^ 32, ∀ b n, n < 2 ^ 32 → m (eventB 9 b n ++ ((t1 left).bytes ++ r.output)) = (Ask.goOn t2 r.status.toNat left).bytes) → Shows s a t2 l e → Shows s a t (r :: l) e
theorem cursor_short (n : Nat) (h0 : 45 ≤ n) (h1 : n ≤ 253) (l : Text) (tl : Typed l) (hl : l.length ≤ 200) : (cursor n l).length ≤ 3000 := by
  have := Step.line_bytes n h0 h1 (.typing l); have := Step.typing_cells l tl; unfold cursor; rw [show linesB n [.old (.typing l)] = Step.rowsBytes n [.typing l] from linesB_old _ [.typing l]]; omega
theorem size_wide {s : Screen} (hc : s.cols = t.cols.toNat) (hr : s.rows = t.rows.toNat) : t.size = wide' s := by unfold St.size wide'; rw [hc, hr]
theorem waits {s : Screen} {a : Prompt.Session} {t : St} (H : Holds s a t) : Waits s a t (Ask.key t (cursor t.cols.toNat t.line)).bytes := by
  refine ⟨_, rfl, cursor_short _ H.fit.c0 H.fit.c1 _ H.fit.line.1 H.fit.line.2, H, ?_⟩
  have z := size_wide H.cols H.rows
  unfold drawn view; rw [z, St.bytes, St.tail, H.grid]
  rw [show t.head ++ (t.line ++ 0 :: (le4 t.msgs.length ++ (t.msgs ++ gridB s a.above))) ++ cursor t.cols.toNat t.line = (t.head ++ (t.line ++ 0 :: (le4 t.msgs.length ++ t.msgs))) ++ (gridB s a.above ++ cursor t.cols.toNat t.line) by simp]
  rw [← gridB_more, H.line, cursor, H.cols]
  unfold Step.last; rw [List.length_append, List.drop_append]
  have : wide' s ≤ (gridB s a.above ++ linesB t.cols.toNat [.old (.typing a.line)]).length := by rw [List.length_append, gridB_len]; omega
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append]; congr 1; omega
theorem last_tail (z : Nat) (a m : Text) (h : z ≤ a.length) : Step.last z (a ++ Step.last z m) = Step.last z (a ++ m) := by
  by_cases q : m.length ≤ z
  · have : Step.last z m = m := by unfold Step.last; rw [Nat.sub_eq_zero_of_le q]; rfl
    rw [this]
  · unfold Step.last; simp only [List.length_append, List.length_drop]
    rw [List.drop_append, List.drop_append, List.drop_eq_nil_of_le (as := a) (by omega), List.drop_eq_nil_of_le (as := a) (by omega), List.nil_append, List.nil_append, List.drop_drop]; congr 1; omega
theorem grid_next {s : Screen} {A : List Prompt.Line} (f : Fit t) (hc : s.cols = t.cols.toNat) (hr : s.rows = t.rows.toNat) (g : t.grid = gridB s A) (B : List Prompt.Line) (sg : UInt8) (l : Text) : (t.next sg l (linesB s.cols B)).grid = gridB s (A ++ B) := by
  show Step.last t.size (t.grid ++ linesB s.cols B) = _; rw [size_wide hc hr, g, gridB_more]
/-- the lines of the reason why a script stopped -/
def whyL (why : Option Text) : List Prompt.Line := (why.map fun why => Prompt.Line.old (.message why)).toList
/-- **the pipelines of a script**, one after the other, and its end -/
theorem list_shows {s : Screen} {why : Option Text} (hw : ∀ w, why = some w → w ≠ [] ∧ w.length ≤ 60000) (l : List Shell.Ran) : ∀ {t : St} {A : List Prompt.Line} {p : Paper} {b : Prompt.Session}, (∀ r ∈ l, FitsR r) →
    Fit t → s.cols = t.cols.toNat → s.rows = t.rows.toNat → t.grid = gridB s A → Paged s p t →
    b.above = A ++ firstL t ++ l.flatMap (Prompt.answer s) ++ whyL why → b.line = [] → b.begun = [] → b.paper = (match l.getLast? with | none => p | some r => ⟨r.output, Prompt.room s r, 0⟩) →
    Shows s b t l (some (why.getD [])) := by
  induction l with
  | nil =>
    intro t A p b _ f hc hr g P e1 e2 e3 e4
    have wl : (why.getD []).length ≤ 60000 := by cases why with | none => exact Nat.zero_le _ | some w => exact (hw w rfl).2
    refine .over (t' := t.over s (why.getD [])) fun k n hn => ?_
    rw [run_ends f s hc hn wl]
    refine waits (a := b) (t := t.over s (why.getD [])) ⟨next_fit f ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 0 _, hc, hr, e2.symm, by rw [e3]; rfl, rfl, ?_, ?_⟩
    · have : (if why.getD [] = [] then [] else [Prompt.Line.old (.message (why.getD []))]) = whyL why := by
        cases why with | none => rfl | some w => rw [if_neg (by exact (hw w rfl).1)]; rfl
      unfold St.over; rw [grid_next f hc hr g, this, e1]; simp
    · rw [e4]; exact ⟨P.few, P.last, P.rows, P.top⟩
  | cons r l ih =>
    intro t A p b fr f hc hr g P e1 e2 e3 e4
    have R := fr r List.mem_cons_self
    have G : ∀ left < 2 ^ 32, Fit (t.ran s r left) := fun left hl => (run_ran f s hc hr R hl).2
    have rl := t.rows.toNat_lt
    have rm : (Prompt.room s r).toUInt8.toNat = Prompt.room s r := by
      have : Prompt.room s r ≤ s.rows := Nat.sub_le _ _
      simp; omega
    refine .ran (t2 := (t.ran s r 0).seen s r.output) (fun left => t.ran s r left) G (seen_fit (G 0 (by decide)) s _) (fun left hl => (run_ran f s hc hr R hl).1) (fun left hl k n hn => run_seen (G left hl) s hc hn R.out) ?_
    have G0 := G 0 (by decide)
    generalize hu : (t.ran s r 0).seen s r.output = u
    have u1 : Fit u := hu ▸ seen_fit G0 s _
    have u2 : s.cols = u.cols.toNat := by rw [← hu]; exact hc
    have u3 : s.rows = u.rows.toNat := by rw [← hu]; exact hr
    have u4 : Paged s ⟨r.output, Prompt.room s r, 0⟩ u := by
      rw [← hu]; refine ⟨R.out, ?_, rm, fun o0 => ⟨[], r.output, Step.top_zero s _ _ o0, ?_⟩⟩
      · simp only [St.seen, St.next, St.ran]
      · simp only [St.seen, St.next, St.ran]; rfl
    have u5 : firstL u = [] := by rw [← hu]; unfold firstL; rw [if_neg]; simp only [St.seen, St.next]; decide
    have u6 : u.grid = gridB s (A ++ firstL t ++ Prompt.answer s r) := by
      have z := size_wide hc hr
      have pg : (t.ran s r 0).page.toNat = Prompt.room s r := rm
      have e : u.grid = Step.last t.size (Step.last t.size (t.grid ++ linesB s.cols (firstL t ++ [.ran (Prompt.ranText r)])) ++ (linesB s.cols ((fit s (t.ran s r 0).page.toNat (outputLines [] r.output)).map .old) ++ Step.last t.size (linesB s.cols (Prompt.messages r.said)))) := by
        rw [← hu]; simp only [St.seen, St.next, St.ran, St.size]
      rw [e, pg, z, g, gridB_more, ← List.append_assoc, last_tail _ _ _ (by rw [List.length_append, gridB_len]; omega), List.append_assoc, ← linesB_append, gridB_more]
      unfold Prompt.answer; simp
    refine ih (A := A ++ firstL t ++ Prompt.answer s r) (p := ⟨r.output, Prompt.room s r, 0⟩) (fun q hq => fr q (by simp [hq])) u1 u2 u3 u6 u4 ?_ e2 e3 ?_
    · rw [e1, u5]; simp
    · rw [e4]; cases l with | nil => rfl | cons q l => rw [List.getLast?_cons_cons]; cases h : (q :: l).getLast? with | none => simp at h | some w => rfl
/-! ## The theorem -/
/-- what is asked of the shell, for a line: each pipeline is one that can be shown, and a reason says something -/
def Told (sh : Shell.State) : Prop := (∀ r ∈ sh.ran, FitsR r) ∧ ∀ w, sh.stopped = some w → w ≠ [] ∧ w.length ≤ 60000
/-- what `shell` does with the typed line, by the specification -/
def meant (D : Disk) (help : Text) (a : Prompt.Session) : Option Shell.State := Shell.step (Prompt.world D help) (Prompt.toolNames help) { a.shell with ran := [] } (a.begun ++ a.line ++ [10])
/-- **What the program does with a key.** `out`: its answer; `a`: the session before, `b`: the session behind the key -/
inductive Turn (s : Screen) (D : Disk) (help : Text) (a b : Prompt.Session) (k : UInt8) (out : Text) : Prop
  | key : k ≠ 13 → (∃ t, Waits s b t out) → Turn s D help a b k out      -- it waits for the next key
  | look (u : St) : k = 6 ∨ k = 2 → out = (Ask.look u k).bytes → u.last = a.paper.output.length → (∀ n < 2 ^ 32, ∃ t, Waits s b t (m (eventB 10 k n ++ (u.bytes ++ a.paper.output)))) → Turn s D help a b k out
  | forget (u : St) : k = 3 → out = (Ask.forget u).bytes → (∀ c n, n < 2 ^ 32 → ∃ t, Waits s b t (m (eventB 6 c n ++ u.bytes))) → Turn s D help a b k out
  | enter (u : St) : k = 13 → out = (Ask.script u).bytes → u.line = a.line →
      (match meant D help a with | none => Shows s b u [] none | some sh => Shows s b u sh.ran (some (sh.stopped.getD []))) → Turn s D help a b k out
/-- **After each key and each answer the rows are the picture of the specification.** `shell` is started for a typed line, with Enter, and for nothing else -/
theorem step_all {s : Screen} {D : Disk} {help : Text} {a : Prompt.Session} {t : St} (H : Holds s a t) (k b : UInt8) (told : k = 13 → ∀ sh, meant D help a = some sh → Told sh) :
    Turn s D help a (Prompt.press s D help a k) k (m (eventB 3 b k.toNat ++ t.bytes)) := by
  obtain ⟨f, hc, hr, hl, hb, hm, hg, hp⟩ := H
  rw [run_key f]
  have s0 : t.sign ≠ 0 ↔ a.begun ≠ [] := by rw [hb]; split <;> simp_all
  by_cases k13 : k = 13
  · subst k13
    have f1 : Fit { t with sign := t.sign ||| 1 } := { f with }
    refine .enter { t with sign := t.sign ||| 1 } rfl (by unfold onKey; rw [if_pos rfl]) hl ?_
    unfold Prompt.press; rw [if_pos rfl]; dsimp only
    have F : firstL { t with sign := t.sign ||| 1 } = [.old (.typed a.line)] := by
      unfold firstL; rw [if_pos (by show (t.sign ||| 1) &&& 1 = 1; rw [hb]; split <;> decide), ← hl]
    have told := told rfl; unfold meant at told ⊢
    cases e : Shell.step (Prompt.world D help) (Prompt.toolNames help) { a.shell with ran := [] } (a.begun ++ a.line ++ [10]) with
    | none =>
      dsimp only
      refine .more (t' := St.more { t with sign := t.sign ||| 1 } s) fun c n hn => ?_
      rw [run_more f1 s hc hn]
      refine waits ⟨next_fit f1 ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 2 _, hc, hr, rfl, by rw [if_neg (by simp)]; rfl, rfl, ?_, ⟨hp.few, hp.last, hp.rows, hp.top⟩⟩
      unfold St.more; rw [grid_next f1 hc hr hg]; show gridB s (a.above ++ [.open' t.line]) = _; rw [hl]
    | some sh =>
      dsimp only; obtain ⟨T1, T2⟩ := told sh e
      refine list_shows (why := sh.stopped) T2 sh.ran (A := a.above) (p := a.paper) T1 f1 hc hr hg ⟨hp.few, hp.last, hp.rows, hp.top⟩ ?_ rfl rfl rfl
      rw [F]; simp [whyL]
  have e13 : ∀ x y : Ask, (if k = 13 then x else y) = y := fun x y => if_neg k13
  unfold onKey; rw [e13]; unfold Prompt.press; rw [if_neg k13]
  by_cases k3 : k = 3
  · subst k3
    have nl : t.line = [] ↔ a.line = [] := by rw [hl]
    by_cases q : a.line = [] ∧ a.begun = []
    · have q0 : ¬ (t.sign ≠ 0 ∨ t.line ≠ []) := by rw [s0, hl]; simp [q.1, q.2]
      rw [if_pos (show (3 : UInt8) = 3 from rfl), if_pos q, if_neg (show ¬ ((3 : UInt8) = 3 ∧ _) from fun z => q0 z.2), if_neg (show ¬ (((3 : UInt8) = 6 ∨ (3 : UInt8) = 2) ∧ _) from fun z => absurd z.1 (by decide))]
      have e : edit t.line 3 = t.line := by unfold edit; rw [if_neg (by decide), if_neg (fun z => absurd z.1 (by decide))]
      rw [e]
      refine .key (by decide) ⟨_, waits (t := t.next t.sign t.line []) ⟨next_fit f f.line _ _, hc, hr, by show t.line = []; rw [hl, q.1], by show t.sign = _; rw [hb, q.2], rfl, ?_, ⟨hp.few, hp.last, hp.rows, hp.top⟩⟩⟩
      have := grid_next f hc hr hg [] t.sign t.line; rw [List.append_nil] at this; exact this
    · have q0 : t.sign ≠ 0 ∨ t.line ≠ [] := by
        rw [s0, hl]; by_cases z : a.begun = []
        · exact .inr fun y => q ⟨y, z⟩
        · exact .inl z
      rw [if_pos (show (3 : UInt8) = 3 from rfl), if_neg q, if_pos (show (3 : UInt8) = 3 ∧ _ from ⟨rfl, q0⟩)]
      let u := t.next 0 [] (linesB t.cols.toNat [.old (.typed t.line), .old (.message (txt "forgotten"))])
      have fu : Fit u := next_fit f ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 0 _
      refine .forget u rfl rfl fun c n hn => ?_
      have z := run_ends (b := c) (why := []) fu s hc hn (Nat.zero_le _); rw [List.append_nil] at z; rw [z]
      refine ⟨_, waits (t := u.over s []) ⟨next_fit fu ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 0 _, hc, hr, rfl, rfl, rfl, ?_, ⟨hp.few, hp.last, hp.rows, hp.top⟩⟩⟩
      have gu : u.grid = gridB s (a.above ++ [.old (.typed t.line), .old (.message (txt "forgotten"))]) := by
        have := grid_next f hc hr hg [.old (.typed t.line), .old (.message (txt "forgotten"))] 0 []; rw [hc] at this; exact this
      unfold St.over; rw [grid_next fu hc hr gu, hl]; have fl : firstL u = [] := if_neg (show ¬ (0 : UInt8) &&& 1 = 1 by decide)
      rw [fl]; simp
  rw [if_neg k3, if_neg (show ¬ (k = 3 ∧ _) from fun z => k3 z.1)]
  have same : ∀ {l : Text}, Typed l ∧ l.length ≤ 200 → Holds s { a with line := l } (t.next t.sign l []) := fun {l} tl =>
    ⟨next_fit f tl _ _, hc, hr, rfl, hb, rfl, by have := grid_next f hc hr hg [] t.sign l; rw [List.append_nil] at this; exact this, ⟨hp.few, hp.last, hp.rows, hp.top⟩⟩
  by_cases k6 : k = 6 ∨ k = 2
  · have ed : edit t.line k = t.line := by rcases k6 with rfl | rfl <;> · unfold edit; rw [if_neg (by decide), if_neg (fun z => absurd z.1 (by decide))]
    have sa : ({ a with line := t.line } : Prompt.Session) = a := by rw [hl]
    have stay := same f.line; rw [sa] at stay
    rw [if_pos k6]
    show Turn s D help a (if goal a.paper k ≠ a.paper.page ∧ goal a.paper k < (a.paper.pages s).length then _ else a) k _
    by_cases o0 : a.paper.output = []
    · have l0 : t.last = 0 := by rw [hp.last, o0]; rfl
      have np : (a.paper.pages s).length = 0 := by unfold Paper.pages; rw [o0, show outputLines [] [] = [] by simp [outputLines], pages]; rfl
      rw [if_neg (by omega), if_neg (show ¬ (_ ∧ t.last ≠ 0) from fun z => z.2 l0), ed]
      exact .key k13 ⟨_, waits stay⟩
    · have l0 : t.last ≠ 0 := by rw [hp.last]; exact fun z => o0 (List.length_eq_zero_iff.1 z)
      rw [if_pos (show (k = 6 ∨ k = 2) ∧ t.last ≠ 0 from ⟨k6, l0⟩)]
      by_cases q : goal a.paper k ≠ a.paper.page ∧ goal a.paper k < (a.paper.pages s).length
      · rw [if_pos q]
        refine .look t k6 rfl hp.last fun n hn => ?_
        have := run_turn (n := n) f s hc k6 hp o0 hn; rw [if_pos q] at this
        obtain ⟨top, w1, w2, w3⟩ := this
        refine ⟨t.turned s { a.paper with page := goal a.paper k } top, ?_⟩; rw [w1]
        refine waits (t := t.turned s { a.paper with page := goal a.paper k } top) ⟨w2, hc, hr, hl, hb, rfl, ?_, w3⟩
        exact grid_next f hc hr hg _ t.sign t.line
      · rw [if_neg q]
        refine .look t k6 rfl hp.last fun n hn => ⟨t.next t.sign t.line [], ?_⟩
        have := run_turn (n := n) f s hc k6 hp o0 hn; rw [if_neg q] at this
        rw [this]; exact waits stay
  · rw [if_neg k6, if_neg (show ¬ (_ ∧ t.last ≠ 0) from fun z => k6 z.1)]
    rw [← hl]; exact .key k13 ⟨_, waits (same (edit_ok f.line k))⟩
end Show
