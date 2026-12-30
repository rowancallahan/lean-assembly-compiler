-- SPDX-License-Identifier: GPL-2.0-only
import Answers
import HexView
import Hashing
import CmpView
import DuView
import HelpView
/-! # The loop around nano/step.lean, and one command through it -/
namespace Step
/-! ## The loop, as Lean definitions. That `drive` does this is proved in Runs.lean and Driven.lean. -/
def big4 (l : List UInt8) : Nat := (l.getD 0 0).toNat * 16777216 + (l.getD 1 0).toNat * 65536 + (l.getD 2 0).toNat * 256 + (l.getD 3 0).toNat
/-- the three parts of an output block: what is wanted, what belongs to it, the state -/
def kind (o : List UInt8) : UInt8 := o.getD 0 0
def payload (o : List UInt8) : List UInt8 := (o.drop 5).take (big4 (o.drop 1))
def state (o : List UInt8) : List UInt8 := (o.drop 5).drop (big4 (o.drop 1))
/-- how a tool is given its things: files, its words with a file or what comes through `|`, or its words alone as `echo` has them -/
inductive Way where | files | input | plain deriving DecidableEq
/-- **one tool: its program, what the specification says of it, and the theorem that the first gives the second** -/
structure Item where
  way : Way
  m : List UInt8 → List UInt8
  spec : Tool
  right : match way with
    | .files => ∀ files, Fine [] files [] → m (block [] files []) = (spec [] files []).1 :: (spec [] files []).2
    | .input => ∀ args inp, Fine args [] inp → m (block args [] inp) = (spec args [] inp).1 :: (spec args [] inp).2
    | .plain => ∀ args : List Text, (∀ w ∈ args, 0 ∉ w) → (words args).length < 2 ^ 32 → (0, m (words args)) = spec args [] []
/-- **the tools, one line for each, in the order of `names`** -/
def table : List Item := [
  ⟨.files, Tool.cat.m, Tool.cat.spec, Tool.cat.cat_correct⟩,
  ⟨.plain, Tool.echo.m, fun args _ _ => (0, Tool.echo.join args ++ [10]), fun args h l => congrArg (Prod.mk 0) (Tool.echo.echo_join args h (by unfold words at l; omega))⟩,
  ⟨.input, Tool.grep.m, Tool.grep.spec, fun a i h => Tool.grep.grep_correct a [] i rfl h⟩,
  ⟨.input, Tool.head.m, Tool.head.spec, fun a i h => Tool.head.head_correct a [] i rfl h⟩,
  ⟨.input, Tool.sort.m, Tool.sort.spec, fun a i h => Tool.sort.sort_correct a [] i rfl h⟩,
  ⟨.input, Tool.wc.m, Tool.wc.spec, fun a i h => Tool.wc.wc_correct a [] i rfl h⟩,
  ⟨.input, Tool.tail.m, Tool.tail.spec, fun a i h => Tool.tail.tail_correct a [] i rfl h⟩,
  ⟨.input, Tool.hex.m, Hex.spec, fun a i h => Tool.hex.hex_correct a [] i rfl h⟩,
  ⟨.input, Tool.sha256sum.m, Fips.spec, fun a i h => Tool.sha256sum.sha256sum_correct a [] i rfl h⟩,
  ⟨.input, Tool.strings.m, Tool.strings.spec, fun a i h => Tool.strings.strings_correct a [] i rfl h⟩,
  ⟨.files, Tool.cmp.m, Cmp.spec, Tool.cmp.cmp_correct⟩,
  ⟨.input, Tool.du.m, Du.spec, fun a i h => Tool.du.du_correct a [] i rfl h⟩,
  ⟨.input, Tool.help.m, fun args _ _ => if args = [] then (0, helpText) else (1, []), fun a i h => Tool.help.help_correct a [] i rfl h⟩,
  ⟨.input, Tool.basename.m, Tool.basename.spec, fun a i h => Tool.basename.basename_correct a [] i rfl h⟩,
  ⟨.input, Tool.cal.m, Tool.cal.spec, fun a i h => Tool.cal.cal_correct a [] i rfl h⟩,
  ⟨.input, Tool.dirname.m, Tool.dirname.spec, fun a i h => Tool.dirname.dirname_correct a [] i rfl h⟩,
  ⟨.input, Tool.expr.m, Tool.expr.spec, fun a i h => Tool.expr.expr_correct a [] i rfl h⟩,
  ⟨.input, Tool.false.m, Tool.false.spec, fun a i h => Tool.false.false_correct _ a [] i⟩,
  ⟨.input, Tool.test.m, Tool.test.spec, fun a i h => Tool.test.test_correct a [] i rfl h⟩,
  ⟨.input, Tool.true.m, Tool.true.spec, fun a i h => Tool.true.true_correct _ a [] i⟩,
  ⟨.input, Tool.asa.m, Tool.asa.spec, fun a i h => Tool.asa.asa_correct a [] i rfl h⟩,
  ⟨.input, Tool.cksum.m, Tool.cksum.spec, fun a i h => Tool.cksum.cksum_correct a [] i rfl h⟩,
  ⟨.input, Tool.cut.m, Tool.cut.spec, fun a i h => Tool.cut.cut_correct a [] i rfl h⟩,
  ⟨.input, Tool.dd.m, Tool.dd.spec, fun a i h => Tool.dd.dd_correct a [] i rfl h⟩,
  ⟨.input, Tool.expand.m, Tool.expand.spec, fun a i h => Tool.expand.expand_correct a [] i rfl h⟩,
  ⟨.input, Tool.fold.m, Tool.fold.spec, fun a i h => Tool.fold.fold_correct a [] i rfl h⟩,
  ⟨.input, Tool.iconv.m, Tool.iconv.spec, fun a i h => Tool.iconv.iconv_correct a [] i rfl h⟩,
  ⟨.input, Tool.nl.m, Tool.nl.spec, fun a i h => Tool.nl.nl_correct a [] i rfl h⟩,
  ⟨.input, Tool.od.m, Tool.od.spec, fun a i h => Tool.od.od_correct a [] i rfl h⟩,
  ⟨.input, Tool.unexpand.m, Tool.unexpand.spec, fun a i h => Tool.unexpand.unexpand_correct a [] i rfl h⟩,
  ⟨.input, Tool.uniq.m, Tool.uniq.spec, fun a i h => Tool.uniq.uniq_correct a [] i rfl h⟩,
  ⟨.input, Tool.uuencode.m, Tool.uuencode.spec, fun a i h => Tool.uuencode.uuencode_correct a [] i rfl h⟩]
theorem table_long : table.length = names.length := rfl
def nobody : Item := ⟨.plain, fun _ => [], fun _ _ _ => (0, []), fun _ _ _ => rfl⟩
/-- the tools by their numbers: the programs themselves, as Lean functions -/
def program (k : UInt8) : List UInt8 → List UInt8 := (table.getD (k.toNat - 1) nobody).m
/-- where the program of a tool stands in the list of the base -/
def place (k : UInt8) : Nat := if k < 8 then k.toNat else k.toNat + 9
/-- the event that answers an output block: a file of the disk, a tool's output, or nothing -/
def reply (D : Disk) (o : List UInt8) : List UInt8 :=
  let p := payload o
  if kind o = 1 then fileEvent ((D (p.drop 4)).map fun f => if f.length ≤ big4 p then some f else none)
  else if kind o = 2 then
    let out := program (p.getD 0 0) (p.drop 1)
    if out.length - (if p.getD 0 0 = 2 then 0 else 1) ≤ 900000 ∧ ¬(p.getD 0 0 = 5 ∧ 100000 < (p.drop 2).count 10) then 2 :: out else [1]
  else []
def call (ev st : List UInt8) : List UInt8 := m (size4 ev.length ++ ev ++ st)
/-- once around, until a key is wanted -/
def around (D : Disk) (o : List UInt8) : List UInt8 := if kind o = 0 then o else call (reply D o) (state o)
def arounds (D : Disk) : Nat → List UInt8 → List UInt8 | 0, o => o | n + 1, o => arounds D n (around D o)

/-! ## Lemmas about it -/
theorem size4_big (n : Nat) (h : n < 2 ^ 32) (l : List UInt8) : big4 (size4 n ++ l) = n := by simp [big4, size4, Nat.toUInt8]; omega
theorem output_parts (k : UInt8) (p : List UInt8) (t : St) (h : p.length < 2 ^ 32) : kind (output k p t) = k ∧ payload (output k p t) = p ∧ state (output k p t) = t.bytes := by
  have e : (output k p t).drop 1 = size4 p.length ++ (p ++ t.bytes) := by simp [output]
  have e5 : (output k p t).drop 5 = p ++ t.bytes := by simp [output, size4]
  refine ⟨rfl, ?_, ?_⟩
  · rw [payload, e, size4_big _ h, e5, List.take_left]
  · rw [state, e, size4_big _ h, e5, List.drop_left]
theorem output_whole (k : UInt8) (p : List UInt8) (t : St) (h : p.length < 2 ^ 32) : 5 + big4 ((output k p t).drop 1) ≤ (output k p t).length := by
  have e : (output k p t).drop 1 = size4 p.length ++ (p ++ t.bytes) := by simp [output]
  rw [e, size4_big _ h]; simp [output, size4]; omega
/-- **nothing in this round is too long**: not the output of `step` for nano's limit, not the event that answers it together with the state for the 1 MiB that a program may get, and not what a tool gets; a tool has a number that `drive` knows; and a file is never wanted with more than 900000 bytes, or with a path of more than 254 -/
structure Takes (D : Disk) (o : List UInt8) : Prop where
  output : o.length ≤ 2097152
  next : 4 + (reply D o).length + (state o).length ≤ 1048576
  tool : kind o = 2 → (payload o).length ≤ 1048577 ∧ 1 ≤ (payload o).getD 0 0 ∧ (payload o).getD 0 0 ≤ TOOLS
  file : kind o = 1 → big4 (payload o) ≤ 900000 ∧ (payload o).length ≤ 258
  whole : 5 + big4 (o.drop 1) ≤ o.length
  kinds : kind o = 0 ∨ (kind o = 1 ∧ 4 ≤ (payload o).length) ∨ (kind o = 2 ∧ 1 ≤ (payload o).length) ∨ kind o = 4
/-- after at most `b` rounds, and nothing on the way is too long -/
def Reach (D : Disk) (b : Nat) (o o' : List UInt8) : Prop := ∃ n ≤ b, arounds D n o = o' ∧ ∀ i < n, Takes D (arounds D i o)
theorem arounds_add (D : Disk) (n k : Nat) : ∀ o, arounds D (n + k) o = arounds D k (arounds D n o) := by
  induction n with
  | zero => intro o; simp [arounds]
  | succ n ih => intro o; rw [show n + 1 + k = (n + k) + 1 by omega, arounds, ih]; rfl
theorem Reach.refl (D : Disk) {b : Nat} (o : List UInt8) : Reach D b o o := ⟨0, Nat.zero_le _, rfl, fun _ h => by omega⟩
theorem Reach.more {D b b' o o'} (h : Reach D b o o') (hb : b ≤ b') : Reach D b' o o' := by obtain ⟨n, h1, h2⟩ := h; exact ⟨n, by omega, h2⟩
theorem Reach.trans {D b b' o o' o''} (h : Reach D b o o') (h' : Reach D b' o' o'') : Reach D (b' + b) o o'' := by
  obtain ⟨n, hn, h, f⟩ := h; obtain ⟨k, hk, h', f'⟩ := h'; refine ⟨n + k, by omega, by rw [arounds_add, h, h'], fun i hi => ?_⟩
  by_cases q : i < n
  · exact f i q
  · rw [show i = n + (i - n) by omega, arounds_add, h]; exact f' _ (by omega)
theorem Reach.next {D : Disk} {b k p t o'} (hk : k ≠ 0) (hp : p.length < 2 ^ 32) (hf : Takes D (output k p t)) (h : Reach D b (m (input (reply D (output k p t)) t)) o') : Reach D (b + 1) (output k p t) o' := by
  refine Reach.trans (b := 1) ⟨1, Nat.le_refl _, ?_, fun i hi => by rw [show i = 0 by omega]; exact hf⟩ h
  obtain ⟨h1, _, h3⟩ := output_parts k p t hp
  rw [arounds, arounds, around, h1, if_neg hk, h3]; rfl
theorem reply_go (D : Disk) (t : St) : reply D (output 4 [] t) = [] := by obtain ⟨h1, _, _⟩ := output_parts 4 [] t (by decide); rw [reply, h1]; rfl
theorem reply_file (D : Disk) (r : Nat) (w : Text) (t : St) (hr : r < 2 ^ 32) (hw : w.length < 2 ^ 20) : reply D (output 1 (size4 r ++ w) t) = fileEvent ((D w).map fun f => if f.length ≤ r then some f else none) := by
  obtain ⟨h1, h2, _⟩ := output_parts 1 (size4 r ++ w) t (by simp [size4]; omega)
  simp only [reply, h1, h2]; rw [if_pos trivial, size4_big _ hr]; rfl
theorem reply_tool (D : Disk) (k : UInt8) (b : List UInt8) (t : St) (hb : b.length < 2 ^ 31) : reply D (output 2 (k :: b) t) = if (program k b).length - (if k = 2 then 0 else 1) ≤ 900000 ∧ ¬(k = 5 ∧ 100000 < (b.drop 1).count 10) then 2 :: program k b else [1] := by
  obtain ⟨h1, h2, _⟩ := output_parts 2 (k :: b) t (by simp; omega)
  simp only [reply, h1, h2]; rfl

/-! ## The phases, with the state in range -/
/-- everything that a run needs to know about the size of a state. The text: 900000 bytes, and 4 for each file of `cat`; the rows: 60000 bytes that are on the screen, and new ones -/
structure Small (t : St) : Prop where
  fit : Fit t
  line : t.line.length < 2 ^ 12
  said : t.said.length < 2 ^ 12
  text : t.text.length ≤ 902000
  grid : t.grid.length ≤ 138000
theorem input_len (ev : List UInt8) (t : St) : (input ev t).length = 14 + ev.length + t.line.length + t.said.length + t.text.length + t.grid.length := by simp [input, St.bytes, size4]; omega
theorem St.bytes_len (t : St) : t.bytes.length = 10 + t.line.length + t.said.length + t.text.length + t.grid.length := by simp [St.bytes, size4]; omega
/-- a round is so, if its state is `Small`, and the event and the text are not too long together -/
theorem takes {D : Disk} {k : UInt8} {p : List UInt8} {t : St} (S : Small t) (hk : k = 0 ∨ (k = 1 ∧ 4 ≤ p.length) ∨ k = 2 ∨ k = 4) (hp : p.length ≤ 1000001) (hr : (reply D (output k p t)).length + t.text.length ≤ 902100) (h1 : k = 1 → big4 p ≤ 900000 ∧ p.length ≤ 258) (h2 : k = 2 → 1 ≤ p.getD 0 0 ∧ p.getD 0 0 ≤ TOOLS) : Takes D (output k p t) := by
  obtain ⟨a, b, c⟩ := output_parts k p t (by omega)
  have := S.line; have := S.said; have := S.text; have := S.grid; have := t.bytes_len
  exact ⟨by simp only [output, List.length_append, List.length_cons, size4, List.length_nil]; omega, by rw [c]; omega, fun q => by rw [b]; exact ⟨by omega, h2 (a.symm.trans q)⟩, fun q => by rw [b]; exact h1 (a.symm.trans q),
    output_whole k p t (by omega),
    by rw [a, b]; rcases hk with q | q | q | q; exact .inl q; exact .inr (.inl q); exact .inr (.inr (.inl ⟨q, by have := (h2 q).1; cases p with | nil => exact absurd this (by decide) | cons x l => simp⟩)); exact .inr (.inr (.inr q))⟩
theorem takes_go {D : Disk} {t : St} (S : Small t) : Takes D (output 4 [] t) := takes S (.inr (.inr (.inr rfl))) (by simp) (by rw [reply_go]; have := S.text; simp; omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
theorem takes_file {D : Disk} {r : Nat} {w : Text} {t : St} (S : Small t) (hr : r ≤ 900000) (hw : w.length ≤ 254) (h : 1 + r + t.text.length ≤ 902100) : Takes D (output 1 (size4 r ++ w) t) := by
  refine takes S (.inr (.inl ⟨rfl, by simp [size4]⟩)) (by simp [size4]; omega) ?_ (fun _ => ⟨by rw [size4_big _ (by omega)]; exact hr, by simp [size4]; omega⟩) (fun h => absurd h (by decide))
  rw [reply_file D r w t (by omega) (by omega)]
  have : (fileEvent ((D w).map fun f => if f.length ≤ r then some f else none)).length ≤ 1 + r := by
    cases D w with
    | none => simp [fileEvent]
    | some f => simp only [Option.map_some]; split <;> simp [fileEvent] <;> omega
  omega
theorem small_here {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) =
      (if t.phase = 0 then key (input ev t) s a d b g else if t.phase = 5 then show1 (input ev t) s a g else if t.phase = 1 then cmd (input ev t) s a d b 0 0 g 0 else
       if t.phase = 2 then cmd (input ev t) s a d b (b + 4) g g 1 else if t.phase = 6 then ran (input ev t) s a d b g else came (input ev t) s a d b g) := by
  have h := here (x := input ev t) rfl (by rw [input_len]; have := S.line; have := S.said; have := S.text; have := S.grid; omega) hl hs
  refine ⟨_, _, _, _, _, h, ?_⟩
  have e : ∀ k : UInt8, (t.phase.toUInt64 == k.toUInt64) = decide (t.phase = k) := fun k => by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
  unfold m; simp only [h.phase]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e5 := e 5; have e6 := e 6
  simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 1 = 1 from rfl, show UInt8.toUInt64 2 = 2 from rfl, show UInt8.toUInt64 5 = 5 from rfl, show UInt8.toUInt64 6 = 6 from rfl] at e0 e1 e2 e5 e6
  simp only [e0, e1, e2, e5, e6, decide_eq_true_eq]
theorem here0 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 0) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = key (input ev t) s a d b g := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_pos rfl]
theorem here5 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 5) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = show1 (input ev t) s a g := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_pos rfl]
theorem here1 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 1) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = cmd (input ev t) s a d b 0 0 g 0 := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem here2 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 2) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = cmd (input ev t) s a d b (b + 4) g g 1 := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem here6 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 6) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = ran (input ev t) s a d b g := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem here3 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 3) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = came (input ev t) s a d b g := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
theorem here4 {t : St} (S : Small t) (hl : 0 ∉ t.line) (hs : 0 ∉ t.said) (hf : t.phase = 4) (ev : List UInt8) (he : ev.length < 2 ^ 21) : ∃ s a d b g, Here (input ev t) ev t s a d b g ∧ m (input ev t) = came (input ev t) s a d b g := by
  obtain ⟨s, a, d, b, g, H, e⟩ := small_here S hl hs ev he
  refine ⟨s, a, d, b, g, H, ?_⟩; rw [e, hf, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
theorem first_byte (ev : List UInt8) (t : St) (he : ev.length < 2 ^ 21) : rd (input ev t) 0 = 0 ∧ 1 ≤ (input ev t).length := by
  refine ⟨?_, by rw [input_len]; omega⟩
  have : (ev.length / 16777216).toUInt8 = 0 := by rw [Nat.div_eq_of_lt (by omega)]; rfl
  rw [rd, input, size4, this]; rfl
theorem tape_letters {cs : List ICmd} (h : ∀ c ∈ cs, Letters c.tool ∧ Its c.items) : 0 ∉ tapeOf cs := by
  intro q; obtain ⟨c, hc, q⟩ := List.mem_flatMap.1 q
  obtain ⟨h1, h2⟩ := h c hc
  simp only [ICmd.enc, List.cons_append, List.mem_cons, List.mem_append] at q
  have z : ¬ (32 : UInt8) ≤ 0 := by decide
  rcases q with q | q | q
  · simp at q
  · exact z (h1 0 q)
  · obtain ⟨i, hi, q⟩ := List.mem_flatMap.1 q
    rcases List.mem_cons.1 q with q | q
    · split at q <;> simp at q
    · exact z (h2 i hi 0 q)

/-! ## The tools -/
/-- what the specification calls a tool, by its number -/
def toolOf (k : UInt64) : Tool := (table.getD (k.toNat - 1) nobody).spec
/-- each name of the specification is in `names`, with the same tool; how it is given its things fits too -/
theorem lookup_eq (n : Text) : (number n = 0 → tools.lookup n = none) ∧ (number n ≠ 0 → n ∈ names ∧ tools.lookup n = some (toolOf (number n))) := by
  rcases number_cases n with z | h
  · refine ⟨fun _ => ?_, fun h => absurd z h⟩
    have a : n ∉ names := fun h => absurd z ((by decide +kernel : ∀ t ∈ names, number t ≠ 0) n h)
    refine List.lookup_eq_none_iff.2 fun p hp => ?_
    have := (by decide +kernel : ∀ t ∈ tools.map (·.1), t ∈ names) p.1 (List.mem_map_of_mem hp)
    simp only [ne_eq, bne_iff_ne, beq_eq_false_iff_ne] at *; rintro rfl; exact a this
  · refine ⟨fun z => absurd z ((by decide +kernel : ∀ t ∈ names, number t ≠ 0) n h), fun _ => ⟨h, ?_⟩⟩
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat (first | (rcases h with rfl | h; · rfl) | (subst h; rfl))
theorem ways : ∀ t ∈ names, (table.getD ((number t).toNat - 1) nobody).way = if OfFiles t then .files else if t = txt "echo" then .plain else .input := by decide +kernel
theorem number_small : ∀ t ∈ names, (number t).toUInt8.toNat = (number t).toNat := by decide +kernel
/-- **The programs of the tools give what the specification says**: nano's theorems and ours, one for each -/
theorem program_eq (n : Text) (hn : n ∈ names) (args files : List Text) (inp : Text) (h1 : OfFiles n → args = [] ∧ inp = []) (h2 : ¬ OfFiles n → files = []) (h : Fine args files inp) (h3 : n ≠ txt "echo") :
    program (number n).toUInt8 (block args files inp) = (toolOf (number n) args files inp).1 :: (toolOf (number n) args files inp).2 := by
  have w := ways n hn; unfold program toolOf; rw [number_small n hn]
  generalize table.getD ((number n).toNat - 1) nobody = p at *; obtain ⟨way, m, spec, right⟩ := p
  dsimp only at w ⊢; subst w; by_cases c : OfFiles n
  · obtain ⟨rfl, rfl⟩ := h1 c; simp only [c, if_true] at right; exact right files h
  · obtain rfl := h2 c; simp only [c, h3, if_false] at right; exact right args inp h
theorem echo_eq (args : List Text) (h : ∀ w ∈ args, 0 ∉ w) (hl : (words args).length < 2 ^ 32) : program 2 (words args) = Tool.echo.join args ++ [10] :=
  Tool.echo.echo_join args h (by unfold words at hl; omega)

/-! ## One command -/
/-- a command with its place in the state -/
structure Now (t : St) (c : ICmd) (is : List ICmd) : Prop where
  small : Small t
  tape : t.line = tapeOf (c :: is)
  ok : ∀ e ∈ c :: is, Ok e
  said : 0 ∉ t.said
theorem Now.zero {t c is} (N : Now t c is) : 0 ∉ t.line := by rw [N.tape]; exact tape_letters fun e he => ⟨(N.ok e he).tool, (N.ok e he).items⟩
/-- no word of it is longer -/
def Upto (n : Nat) (c : ICmd) : Prop := ∀ i ∈ c.items, i.2.length ≤ n
theorem Now.with {t c is} (N : Now t c is) (f : UInt8) (tx : Text) (h : tx.length ≤ 902000) : Now { t with phase := f, text := tx } c is :=
  ⟨⟨⟨N.small.fit.c0, N.small.fit.c1⟩, N.small.line, N.small.said, h, N.small.grid⟩, N.tape, N.ok, N.said⟩
theorem words_le (its : List (Bool × Text)) : (words (argsOf its)).length ≤ (encItems its).length := by
  induction its with
  | nil => simp [argsOf, words]
  | cons i its ih => obtain ⟨f, w⟩ := i; cases f <;> simp [argsOf, words, encItems] at ih ⊢ <;> omega
theorem Now.args {t c is} (N : Now t c is) : (words c.cmd.args).length < 2 ^ 12 := by
  have h := N.small.line; have := words_le c.items; rw [N.tape] at h; rw [(cmd_args c).1]
  simp only [tapeOf, List.flatMap_cons, ICmd.enc, List.length_append, List.length_cons] at h; omega
theorem Ok.args {c : ICmd} (ok : Ok c) : (∀ w ∈ c.cmd.args, 0 ∉ w) ∧ c.cmd.args.length < 256 ∧ (words c.cmd.args).length < 2 ^ 20 := by
  rw [(cmd_args c).1]
  refine ⟨fun w hw q => ?_, word_count c ok.few, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact absurd (ok.items i (List.mem_filter.1 hi).1 0 q) (by decide)
  · exact Nat.lt_of_le_of_lt (words_le _) ok.part.2.1
/-- where the state goes after a tool -/
def St.after (t : St) (c : ICmd) (is : List ICmd) (st : UInt8) (out : Text) : St := { t with phase := 2, line := tapeOf is, said := t.said ++ word1 c.tool st, text := out }
/-- the next output block, after an error `e` or after a status and an output -/
def outcome (t : St) (c : ICmd) (is : List ICmd) : Except Text (UInt8 × Text) → List UInt8
  | .error e => output 4 [] (t.finish (rowsBytes t.cols.toNat [.message e]))
  | .ok (st, out) => output 4 [] (t.after c is st out)
/-- a tool is asked for -/
theorem reach_tool (D : Disk) {t c is} (N : Now t c is) (hn : number c.tool ≠ 0) (args files : List Text) (inp : Text) (blk : List UInt8)
    (hb : blk = if number c.tool = 2 then words args else block args files inp) (h1 : OfFiles c.tool → args = [] ∧ inp = []) (h2 : ¬ OfFiles c.tool → files = []) (h : Fine args files inp) (hl : (block args files inp).length ≤ 1000000) (he : number c.tool = 2 → files = [] ∧ inp = []) (ht : ∀ w ∈ args, 10 ∉ w) :
    Reach D 1 (output 2 ((number c.tool).toUInt8 :: blk) { t with phase := 6, text := [] })
      (outcome t c is (if (toolOf (number c.tool) args files inp).2.length ≤ limit ∧ ¬(number c.tool = 5 ∧ 100000 < inp.count 10) then .ok (toolOf (number c.tool) args files inp) else .error (c.tool ++ sayBig))) := by
  have ok := N.ok c (by simp)
  have hmem := ((lookup_eq c.tool).2 hn).1
  have hwl : (words args).length ≤ (block args files inp).length := by simp [block]; omega
  have hp : program (number c.tool).toUInt8 blk = if number c.tool = 2 then (toolOf (number c.tool) args files inp).2 else (toolOf (number c.tool) args files inp).1 :: (toolOf (number c.tool) args files inp).2 := by
    by_cases q : number c.tool = 2
    · rw [hb, if_pos q, if_pos q, q]; exact echo_eq args h.zero (by omega)
    · rw [hb, if_neg q, if_neg q]
      exact program_eq _ hmem args files inp h1 h2 h (fun z => q ((number_echo _).2 z))
  have h0 : number c.tool = 2 → (toolOf (number c.tool) args files inp).1 = 0 := fun q => by rw [q]; rfl
  have hk : ((number c.tool).toUInt8 = 2) = (number c.tool = 2) := (by decide +kernel : ∀ t ∈ names, ((number t).toUInt8 = 2) = (number t = 2)) _ hmem
  have hk13 : 1 ≤ (number c.tool).toUInt8 ∧ (number c.tool).toUInt8 ≤ TOOLS := (by decide +kernel : ∀ t ∈ names, 1 ≤ (number t).toUInt8 ∧ (number t).toUInt8 ≤ TOOLS) _ hmem
  have hk5 : ((number c.tool).toUInt8 = 5) = (number c.tool = 5) := (by decide +kernel : ∀ t ∈ names, ((number t).toUInt8 = 5) = (number t = 5)) _ hmem
  have hc : (number c.tool = 5 ∧ 100000 < (blk.drop 1).count 10) = (number c.tool = 5 ∧ 100000 < inp.count 10) := by
    by_cases q : number c.tool = 5
    · have w0 : ∀ l : List Text, (∀ w ∈ l, 10 ∉ w) → (words l).count 10 = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a l ih => intro h; have := ih fun w hw => h w (by simp [hw]); have := List.count_eq_zero.2 (h a (by simp)); simp_all [words]
      rw [hb, if_neg (by rw [q]; decide), h2 (fun z => (files_number z).2.2.1 q)]; simp [block, w0 args ht]
    · simp [q]
  generalize hT : toolOf (number c.tool) args files inp = R at *
  obtain ⟨st, out⟩ := R
  have hbl : blk.length ≤ 1000000 := by rw [hb]; split <;> omega
  have N6 := N.with 6 [] (by simp)
  refine Reach.next (by decide) (by simp; omega) (takes N6.small (.inr (.inr (.inl rfl))) (by simp; omega) ?_ (fun h => absurd h (by decide)) (fun _ => hk13)) ?_
  · rw [reply_tool _ _ _ _ (by omega)]; generalize program _ blk = P
    by_cases q : P.length - (if (number c.tool).toUInt8 = 2 then 0 else 1) ≤ 900000 ∧ ¬((number c.tool).toUInt8 = 5 ∧ 100000 < (blk.drop 1).count 10)
    · rw [if_pos q]; have := q.1; simp only [List.length_cons, List.length_nil]; split at this <;> omega
    · rw [if_neg q]; simp
  rw [reply_tool _ _ _ _ (by omega), hp]; simp only [hk, hk5, hc]
  have hlen : (if number c.tool = 2 then out else st :: out).length - (if number c.tool = 2 then 0 else 1) = out.length := by split <;> simp
  rw [hlen]
  by_cases q : out.length ≤ limit ∧ ¬(number c.tool = 5 ∧ 100000 < inp.count 10)
  · have q' : out.length ≤ 900000 ∧ ¬(number c.tool = 5 ∧ 100000 < inp.count 10) := q
    have o' := q'.1
    rw [if_pos q', if_pos q]
    obtain ⟨s, a, d, b, g, H, e⟩ := here6 N6.small N6.zero N6.said rfl (2 :: if number c.tool = 2 then out else st :: out) (by simp only [List.length_cons]; split <;> simp <;> omega)
    rw [e, ran_eq H c is N6.tape ok st out rfl h0 (not_ls hn)]; exact Reach.refl _ _
  · have q' : ¬(out.length ≤ 900000 ∧ ¬(number c.tool = 5 ∧ 100000 < inp.count 10)) := q
    rw [if_neg q', if_neg q]
    obtain ⟨s, a, d, b, g, H, e⟩ := here6 N6.small N6.zero N6.said rfl [1] (by simp)
    rw [e, ran_big N6.small.fit H c is N6.tape ok rfl]; exact Reach.refl _ _
end Step
