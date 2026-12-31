-- SPDX-License-Identifier: GPL-2.0-only
import Speaks
import Drawn
import Lines
import Never
import ShellLine
import Prompt
/-! # The theorems can fail
A theorem says nothing if its conclusion is true of every outcome. So here, for each main theorem of the screen and for `shell_eq`: a case in which all that it assumes is so, and an outcome of which its conclusion is FALSE. (`trusted_screen`, `never_written` and `goes_on`: the same in `code/Meets.lean`, as they need Kraken.) -/
namespace Bites
open Shelf Speaks Base
/-! ## The picture -/
theorem nothing_yet (s : Screen) (D : Disk) : shown s D [] = shown s (fun _ => none) [] := rfl
/-- one point of the green bar in front of the line that is being typed -/
theorem bar_green (D : Disk) : small.byte (shown small.screen D []) 15 1 = 220 := by rw [nothing_yet]; decide +kernel
/-- the same for a screen of 640 x 480 points and letters of 8 x 16, with any font (for `code/Meets.lean`) -/
def seen16 (font : List UInt8) : Display := ⟨640, 480, 640, 1, 1228800, 8, 16, font⟩
theorem cols16 (font : List UInt8) : (seen16 font).screen.cols = 78 := (by decide +kernel : (seen16 []).screen.cols = 78)
theorem rows16 (font : List UInt8) : (seen16 font).screen.rows = 30 := (by decide +kernel : (seen16 []).screen.rows = 30)
theorem bar16 (font : List UInt8) (D : Disk) : (seen16 font).byte (shown (seen16 font).screen D []) 479 1 = 220 := by
  have r : (shown (seen16 font).screen D []).flatMap (Line.rows (seen16 font).screen) = [⟨.typed, [⟨95, true⟩], false⟩] := by
    show fold (seen16 font).screen.cols .typed (Line.cells (.typing [])) ++ [] = _; rw [cols16]
    rw [show Line.cells (.typing []) = [⟨95, true⟩] by decide +kernel, fold, dif_neg (by decide)]; rfl
  have n : (seen16 font).screen.rows = 30 ∧ (seen16 font).screen.cols = 78 ∧ (seen16 font).screen.w = 8 ∧ (seen16 font).screen.h = 16 := ⟨rows16 font, cols16 font, rfl, rfl⟩
  have p : picture (seen16 font).screen (shown (seen16 font).screen D []) 0 479 = (0, 220, 0) := by unfold picture; dsimp only; rw [r, n.1, n.2.2.1, n.2.2.2]; simp [Bar.pixel]
  unfold Display.byte; rw [n.1, n.2.1, n.2.2.1, n.2.2.2, if_pos (by decide), show 1 / 4 = 0 from rfl]; dsimp only; rw [p]; rfl
/-- **`whole`**: the machine of Speaks.lean meets all that is assumed, and gets to its first wait; a screen that is black there is not what the theorem says -/
theorem whole_bites : ∃ out, Ours world ∧ Booted world small [blank] w0 ∧ total 65 [] < 2 ^ 55 ∧ runs world 65 (⟨w0, []⟩, begin1) [] = some out ∧
    ¬ ∀ Y X, Y < small.high → X < 4 * small.step → (some 0 : Option UInt8) = some (small.byte (shown small.screen (theDisk world (machine world [blank])) (events [])) Y X) := by
  obtain ⟨out, h⟩ := Option.isSome_iff_exists.1 first_wait
  refine ⟨out, world_ours, world_booted, by decide, h, fun z => ?_⟩
  have := z 15 1 (by decide) (by decide)
  rw [show events ([] : List UInt64) = [] from rfl, bar_green] at this; exact absurd this (by decide)
/-- **`screen_shows`**: its assumptions, for that screen; and a row of black points is not what it says of the last row -/
theorem shows_bites (D : Disk) : Step.FontIs small.font small.screen ∧ small.screen.rows * (2 * small.screen.cols + 4) ≤ 60000 ∧
    List.replicate 141 0 ≠ (List.range' 15 1).flatMap fun y => (List.range' 0 ((small.screen.cols + 2) * small.screen.w)).flatMap fun x => Pixels.bgr (picture small.screen (shown small.screen D []) x y) := by
  refine ⟨⟨by decide, fun l h1 h2 x hx y hy => ?_⟩, by decide, ?_⟩
  · rfl
  · rw [nothing_yet]; decide +kernel
/-! ## The session -/
/-- what `typed_from_keys` says of the lines `a` and the line that is being typed, `t` -/
def FromKeys (a : List Line) (t : Text) (ks : List Event) : Prop := ∃ (bs : List (List Event)) (l : List Event), ks = bs.flatMap (· ++ [13]) ++ l ∧ (∀ b ∈ bs, 13 ∉ b) ∧ 13 ∉ l ∧ a.filter Line.isTyped = (bs.map fun b => .typed (lineOf b)) ∧ t = lineOf l
theorem keys_say (s : Screen) (D : Disk) (ks : List Event) : FromKeys (session s D ks).1 (session s D ks).2.1 ks := typed_from_keys s D ks
/-- **`typed_from_keys`**: no session has a typed line without an Enter, whatever the keys were -/
theorem typed_bites (a : List Line) (l t : Text) (ks : List Event) (h : 13 ∉ ks) : ¬ FromKeys (a ++ [.typed l]) t ks := by
  rintro ⟨bs, r, rfl, -, -, e, -⟩
  cases bs with
  | nil => simp [Line.isTyped] at e
  | cons b bs => simp at h
theorem open_last (t l a : Text) (g r : List Line) (h : outputLines l t = g ++ .output a false :: r) : r = [] := by
  induction t generalizing l g with
  | nil =>
    unfold outputLines at h; split at h
    · simp at h
    · rcases g with _ | ⟨c, g⟩ <;> simp at h; exact h.2
  | cons b t ih =>
    unfold outputLines at h; split at h
    · rcases g with _ | ⟨c, g⟩
      · simp at h
      · exact ih _ _ (List.cons.inj h).2
    · exact ih _ _ h
/-- **`neighbours`**: a line of output without its newline, and another one directly below it, as if both came from one command: never -/
theorem neighbours_bites (D : Disk) (a b : Text) (u v : List Line) (e : Bool) : ¬ Beside D (u ++ .output a false :: .output b e :: v) := fun h => by
  obtain ⟨out, -, g, r, z⟩ := h u _ _ v rfl rfl rfl
  have := open_last _ _ _ _ _ z; cases this
/-- **`page_output`**: of the output `a`, `b` a page that shows only `a` and does not say that a line is missing is not what it says -/
theorem page_bites : ¬ ∃ gone a b : List Line, (gone ++ a ++ b).flatMap Line.bytes = txt "a\nb\n" ∧
    [.before 0 0, .output (txt "a") true] = [.before gone.length (gone.flatMap Line.bytes).length] ++ a ++ (if b = [] then [] else [.more b.length (b.flatMap Line.bytes).length]) := by
  rintro ⟨gone, a, b, h1, h2⟩
  have g : gone = [] := by simp at h2; exact List.eq_nil_of_length_eq_zero h2.1.1.symm
  subst g; by_cases q : b = []
  · subst q; simp at h2; subst h2; revert h1; decide
  · rw [if_neg q] at h2; have := congrArg List.getLast? h2; rw [List.getLast?_concat] at this; cases this
/-! ## The 34 commands -/
/-- three files, and what the disk says of its directories -/
def D0 : Disk := fun p => [(txt "/a", txt "b 2\na 1\na 1\n"), (txt "/t", txt "\tx\n        y\n"), (txt "/s", txt "hello\x01no\xe9\n"), (txt "/", txt "12 A\n12 T\n10 S\n"), (txt "//", txt "12 /A\n12 /T\n10 /S\n")].lookup p
def runs1 (l : String) : Option (Text × Text) := (parse (txt l)).bind fun cs => match run D0 none (begin cs) with | .ok r => some r | .error _ => none
/-- each command once: what is typed, its output, and which status is told below it -/
def typed1 : List (String × String × String) := [
  ("asa /a", " 2\n 1\n 1\n", ""),
  ("basename /x/y", "y\n", ""),
  ("cal 2 2026", "   February 2026      \nSu Mo Tu We Th Fr Sa  \n 1  2  3  4  5  6  7  \n 8  9 10 11 12 13 14  \n15 16 17 18 19 20 21  \n22 23 24 25 26 27 28  \n                      \n                      \n", ""),
  ("cat /a", "b 2\na 1\na 1\n", ""),
  ("cksum /a", "2242168521 12\n", ""),
  ("cmp /a /t", "they differ at byte 1, in line 1\n", " cmp 1"),
  ("cut -b 1 /a", "b\na\na\n", ""),
  ("dd bs=4 skip=1 count=1 /a", "a 1\n", ""),
  ("dirname /x/y", "/x\n", ""),
  ("du /", "34 bytes in 3 files, 0 directories\n", ""),
  ("echo hi", "hi\n", ""),
  ("expand /t", "        x\n        y\n", ""),
  ("expr 2 + 3", "5\n", ""),
  ("false", "", " false 1"),
  ("find /", "12 /A\n12 /T\n10 /S\n", ""),
  ("fold -w 2 /a", "b \n2\na \n1\na \n1\n", ""),
  ("grep b /a", "b 2\n", ""),
  ("head -n 1 /a", "b 2\n", ""),
  ("help | head -n 1", "asa FILE: as a printer would, which reads the first character of each line as a command\n", ""),
  ("hex /a", "00000  62 20 32 0a 61 20 31 0a 61 20 31 0a              b.2.a.1.a.1.\n", ""),
  ("iconv -f LATIN1 -t UTF-8 /s", "hello\x01noÃ©\n", ""),
  ("ls /", "12 A\n12 T\n10 S\n", ""),
  ("nl /a", "     1\tb 2\n     2\ta 1\n     3\ta 1\n", ""),
  ("od /a", "0000000 020142 005062 020141 005061 020141 005061\n0000014\n", ""),
  ("sha256sum /a", "724d749f0bb5b36b465281e31d873f549d270c0de67bd2c39181b870a1ab9f58\n", ""),
  ("sort -u /a", "a 1\nb 2\n", ""),
  ("strings /s", "hello\n", ""),
  ("tail -n 1 /a", "a 1\n", ""),
  ("test 1 = 2", "", " test 1"),
  ("true", "", ""),
  ("unexpand /t", "\tx\n\ty\n", ""),
  ("uniq /a", "b 2\na 1\n", ""),
  ("uuencode n /a", "begin 644 n\n,8B`R\"F$@,0IA(#$*\n`\nend\n", ""),
  ("wc -l /a", "3\n", "")]
theorem all_commands : typed1.map (fun c => (txt c.1).takeWhile (· ≠ 32)) = (table helpText).map (·.1) := by decide +kernel
/-- Lean's `mergeSort` is nothing that the kernel computes; our program is, and `sort_correct` says that it gives the same -/
theorem sort_u : Tool.sort.spec [txt "-u"] [] (txt "b 2\na 1\na 1\n") = (0, txt "a 1\nb 2\n") := by
  have h := Tool.sort.sort_correct [txt "-u"] [] (txt "b 2\na 1\na 1\n") rfl ⟨by decide, by decide, by decide +kernel⟩
  rw [show Tool.sort.m (block [txt "-u"] [] (txt "b 2\na 1\na 1\n")) = 0 :: txt "a 1\nb 2\n" by decide +kernel] at h
  injection h with h1 h2; exact Prod.ext h1.symm h2.symm
theorem sort_says : runs1 "sort -u /a" = some (txt "a 1\nb 2\n", []) := by
  have e : run1 D0 none (_root_.meant true ⟨txt "sort", [txt "-u", txt "/a"], none⟩) = if fits (txt "sort") (some (txt "b 2\na 1\na 1\n")) (Tool.sort.spec [txt "-u"] [] (txt "b 2\na 1\na 1\n")).2 then .ok (Tool.sort.spec [txt "-u"] [] (txt "b 2\na 1\na 1\n")) else .error (txt "sort" ++ sayBig) := rfl
  rw [sort_u] at e
  unfold runs1; rw [show parse (txt "sort -u /a") = some [⟨txt "sort", [txt "-u", txt "/a"], none⟩] from rfl, Option.bind_some, show begin [⟨txt "sort", [txt "-u", txt "/a"], none⟩] = [⟨txt "sort", [txt "-u", txt "/a"], none⟩] from rfl]
  unfold run; dsimp only [Option.isNone]; rw [e]; rfl
/-- **the 34 commands**: by the specification, which is what is on the screen (`screen_shows`), each of them says this, for this disk .. -/
theorem commands_say (c) (h : c ∈ typed1) : runs1 c.1 = some (txt c.2.1, txt c.2.2) := by
  by_cases q : c = ("sort -u /a", "a 1\nb 2\n", "")
  · subst q; exact sort_says
  · exact (by decide +kernel : ∀ c ∈ typed1, c ≠ ("sort -u /a", "a 1\nb 2\n", "") → runs1 c.1 = some (txt c.2.1, txt c.2.2)) c h q
/-- .. so whatever else it said, if only one byte were another one, would be wrong -/
theorem commands_bite (c) (h : c ∈ typed1) (o s : Text) (ne : (o, s) ≠ (txt c.2.1, txt c.2.2)) : runs1 c.1 ≠ some (o, s) := fun e => ne (Option.some.inj (e.symm.trans (commands_say c h)))
/-! ## The shell, not yet on the screen -/
section
open Script Shell
/-- a disk with two files, and the specification's world of it -/
def D1 : Disk := fun p => [(txt "/", txt "8 A\n4 B.TXT\n"), (txt "/A", txt "one\ntwo\n"), (txt "/B.TXT", txt "six\n")].lookup p
def W1 : World := Prompt.world D1 helpText
abbrev s1 : Shell.State := { vars := [], status := 0, ran := [] }
def line1 : Text := txt "for f in A B.TXT; do head -n 1 \"/$f\"; done; echo \"$f\" | wc -c"
theorem D1_some {p t : Text} (h : D1 p = some t) : (p, t) ∈ [(txt "/", txt "8 A\n4 B.TXT\n"), (txt "/A", txt "one\ntwo\n"), (txt "/B.TXT", txt "six\n")] := by
  unfold D1 at h; simp only [List.lookup] at h
  repeat' split at h
  all_goals first | (rename_i q; cases h; rw [eq_of_beq q]; simp) | cases h
/-- what `shell_eq` assumes of the disk is so for this one -/
theorem fair1 : Fair D1 W1 := by
  refine ⟨rfl, fun _ => rfl, fun p t h _ => ?_, fun p t h => ?_⟩
  · exact (by decide +kernel : ∀ c ∈ [(txt "/", txt "8 A\n4 B.TXT\n"), (txt "/A", txt "one\ntwo\n"), (txt "/B.TXT", txt "six\n")], ∀ b ∈ c.2, 32 ≤ b ∨ b = 10) _ (D1_some h)
  · exact (by decide +kernel : ∀ c ∈ [(txt "/", txt "8 A\n4 B.TXT\n"), (txt "/A", txt "one\ntwo\n"), (txt "/B.TXT", txt "six\n")], 10 ∉ c.1) _ (D1_some h)
abbrev Seen := List (List (List Text) × UInt8 × Text) × Option Text
instance : DecidableEq (List (List Text)) := inferInstance
instance : DecidableEq (List (List Text) × UInt8 × Text) := instDecidableEqProd
instance : DecidableEq Seen := instDecidableEqProd
instance : DecidableEq (Option Seen) := inferInstance
def seen1 (s : Shell.State) : Seen := (s.ran.map fun r => (r.tools.map (·.1), r.status, r.output), s.stopped)
def good1 : Seen := ([([[txt "head", txt "-n", txt "1", txt "/A"]], 0, txt "one\n"), ([[txt "head", txt "-n", txt "1", txt "/B.TXT"]], 0, txt "six\n"), ([[txt "echo", txt "B.TXT"], [txt "wc", txt "-c"]], 0, txt "6\n")], none)
/-- the specification of the line: three pipelines run. (No `*`: Lean's `mergeSort` is nothing that the kernel computes) -/
theorem step1 : (step W1 ourTools s1 (line1 ++ [10])).map seen1 = some good1 := by decide +kernel
/-- **`file_never_runs`**: its assumptions are so for this line and disk, and something runs; if `cat` ran, which nobody typed, or `rm`, which is not one of ours, its conclusion would be false -/
theorem never_bites : (∀ a ∈ ourTools, Parse.ToolOk a) ∧ Parse.Typed (line1 ++ [10]) ∧ (step W1 ourTools s1 (line1 ++ [10])).isSome ∧
    ∀ n ∈ [txt "cat", txt "rm"], ∀ ws f st o m, ¬ Only (Typed ourTools (line1 ++ [10])) s1 { s1 with ran := [⟨[(n :: ws, f)], st, o, m⟩] } := by
  refine ⟨by unfold Parse.ToolOk; decide +kernel, by unfold Parse.Typed; decide +kernel, ?_, ?_⟩
  · have := step1; cases h : step W1 ourTools s1 (line1 ++ [10]) with
    | none => rw [h] at this; cases this
    | some _ => rfl
  · rintro n hn ws f st o m ⟨ran, e, h⟩
    have e : ran = [⟨[(n :: ws, f)], st, o, m⟩] := by simpa [s1] using e.symm
    obtain ⟨n', h1, h2, h3⟩ := h _ (by rw [e]; exact List.mem_singleton.2 rfl) _ (List.mem_singleton.2 rfl)
    cases Option.some.inj h1
    revert h3; exact (by decide +kernel : ∀ n ∈ [txt "cat", txt "rm"], ¬ n <:+: Shell.noQuotes (line1 ++ [10])) n hn
/-! ### `Leads` is no empty word: each time something is asked an answer may come, and a run of the program comes to its end -/
/-- one run of `shell`: it asks `a`, is started again with an answer, and so on, until it says that it is over: with the state `st`, the reason `why`, and the pipelines `R`, all that ran -/
inductive Talk (D : Disk) (W : World) : Ask → Text × Text → List Ran → Text → Text → List Ran → Prop
  | over {st why μ ran} : Talk D W (.over st why) μ ran st why ran
  | step {a a' μ μ' ran r x st why R} : Hears D W ran.length a μ x μ' r → Script.m x = a'.bytes → Talk D W a' μ' (ran ++ r) st why R → Talk D W a μ ran st why R
theorem talks {D W a μ ran E} (h : Leads D W a μ ran E) : ∃ st why R, Talk D W a μ ran st why R ∧ Ended st why R E := by
  induction h with
  | over _ h => exact ⟨_, _, _, .over, h⟩
  | step f _ ex b _ ih => obtain ⟨x, μ', r, h⟩ := ex; obtain ⟨st, why, R, h1, h2⟩ := ih x μ' r h; exact ⟨st, why, R, .step h (b x μ' r h) h1, h2⟩
/-- the state of `shell` at the start -/
def st0 : Text := stateB 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, [], [], []⟩ []
theorem idle0 : Idle [] 0 [] st0 := ⟨_, rfl, rfl, rfl, rfl, rfl, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, rfl⟩
/-- what `shell_eq` says, of any program `f` in the place of `shell`, for this disk and the line `new` -/
def Does (new : Text) (f : Text → Text) : Prop :=
  let x := eventB 5 0 0 ++ (st0 ++ new); let l := [] ++ new ++ [10]
  (∃ st' σ, f x = (Ask.over st' (σ.stopped.getD [])).bytes ∧ step W1 ourTools s1 l = some σ ∧ σ.ran = [] ∧ Idle σ.vars σ.status [] st') ∨
  ∃ st', f x = (Ask.parse st' (question [] l)).bytes ∧ ∀ μ x2 μ' r, Hears D1 W1 0 (.parse st' (question [] l)) μ x2 μ' r → r = [] ∧
    match step W1 ourTools s1 l with
    | none => ∃ st2, f x2 = (Ask.more st2).bytes ∧ Idle [] 0 l st2
    | some σ => ∃ a E, f x2 = Ask.bytes a ∧ Leads D1 W1 a μ' [] E ∧ fin E = σ
theorem okv0 : OkV [] := by constructor <;> simp
theorem small0 : (codeV []).length ≤ 60000 := by decide +kernel
theorem typed0 : Parse.Typed ([] ++ line1 ++ [10]) := by unfold Parse.Typed; decide +kernel
theorem short0 : ([] ++ line1).length < 2 ^ 20 := by decide +kernel
theorem does_of (l : Text) (t : Parse.Typed ([] ++ l ++ [10])) (n : ([] ++ l).length < 2 ^ 20) : Does l Script.m := shell_eq fair1 idle0 okv0 small0 0 0 (by decide) t n
theorem shell_does : Does line1 Script.m := does_of line1 typed0 short0
theorem step1' : ∃ σ, step W1 ourTools s1 ([] ++ line1 ++ [10]) = some σ ∧ seen1 σ = good1 := by
  have h := step1; rw [show ([] : Text) ++ line1 ++ [10] = line1 ++ [10] from rfl]
  cases e : step W1 ourTools s1 (line1 ++ [10]) with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩
theorem ran_fin {E : Shell.End} {st why R} (h : Ended st why R E) : R = (fin E).ran ∧ (fin E).status = (match E with | .ok σ => σ.status | .error _ => 2) := by
  cases E with
  | ok σ => exact ⟨h.2.1, rfl⟩
  | error e => exact ⟨h.2.1, rfl⟩
/-- **so there is a run**, for this disk and this line: `shell` asks for the tape, gets it, and goes on until it says that it is over; and then the three pipelines ran that the specification names, with their outputs -/
theorem shell_runs : ∃ st' x2 a st why R μ, Script.m (eventB 5 0 0 ++ (st0 ++ line1)) = (Ask.parse st' (question [] ([] ++ line1 ++ [10]))).bytes ∧
    Hears D1 W1 0 (.parse st' (question [] ([] ++ line1 ++ [10]))) ([], []) x2 μ [] ∧ Script.m x2 = a.bytes ∧ Talk D1 W1 a μ [] st why R ∧ R.map (fun r => (r.tools.map (·.1), r.status, r.output)) = good1.1 := by
  obtain ⟨σ, e, g⟩ := step1'
  rcases shell_does with ⟨_, σ', _, e', n, _⟩ | ⟨st', h1, h2⟩
  · rw [e] at e'; cases e'; have := congrArg Prod.fst g; rw [seen1, n] at this; cases this
  · obtain ⟨-, h3⟩ := h2 ([], []) _ _ _ (.parse 0)
    rw [e] at h3; obtain ⟨a, E, h4, h5, h6⟩ := h3
    obtain ⟨st, why, R, t, d⟩ := talks h5
    exact ⟨st', _, a, st, why, R, _, h1, .parse 0, h4, t, by rw [(ran_fin d).1, h6]; exact congrArg Prod.fst g⟩
/-! ### And a program that says it is over, and ran nothing, is not what `shell_eq` says -/
theorem rcd_eq (k a b c : UInt64) (o : List UInt8) : Brain.rcd k a b c o = o ++ [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8, b.toUInt8, (b >>> 8).toUInt8, (b >>> 16).toUInt8, (b >>> 24).toUInt8, c.toUInt8, (c >>> 8).toUInt8, (c >>> 16).toUInt8, (c >>> 24).toUInt8, k.toUInt8, (k >>> 8).toUInt8, (k >>> 16).toUInt8, (k >>> 24).toUInt8] := by
  simp [Brain.rcd, Brain.w4, put_eq]
theorem app_more (b : List UInt8) (e : UInt64) : ∀ (n : Nat) (i : UInt64) (o : List UInt8), ∃ t, Brain.app n b i e o = o ++ t := by
  intro n; induction n with
  | zero => exact fun _ o => ⟨[], by simp [Brain.app]⟩
  | succ n ih => intro i o; unfold Brain.app; split; · obtain ⟨t, h⟩ := ih (i + 1) (put o (rd b i)); exact ⟨_, by rw [h, put_eq, List.append_assoc]⟩
                 · exact ⟨[], by simp⟩
theorem nulls_more : ∀ (n : Nat) (k : UInt64) (o : List UInt8), ∃ t, Brain.nulls n k o = o ++ t := by
  intro n; induction n with
  | zero => exact fun _ o => ⟨[], by simp [Brain.nulls]⟩
  | succ n ih => intro k o; unfold Brain.nulls; split; · exact ⟨[], by simp⟩
                 · obtain ⟨t, h⟩ := ih (k - 1) (put o 0); exact ⟨_, by rw [h, put_eq, List.append_assoc]⟩
/-- an answer begins with the number of its records, and then come the records -/
theorem answer_starts (r b : List UInt8) (h : r.length < 1000) : ∃ t, Brain.answer r b = (len r / 16).toUInt8 :: 0 :: (r ++ t) := by
  unfold Brain.answer
  rw [app_eq r (len' r) _ (Seg.all r (by omega)) (by unfold len'; omega)]
  obtain ⟨t, e⟩ := nulls_more 1024 (1022 - len r) (put (put [] (len r / 16)) 0 ++ r); obtain ⟨t', e'⟩ := app_more b (len b) (len' b) 0 (put (put [] (len r / 16)) 0 ++ r ++ t)
  exact ⟨t ++ t', by rw [e, e']; simp [put_eq]⟩
open Brain (tell who exec want cp ce pk bODY rAW cOL pTH)
theorem len_of {l : List UInt8} {n : Nat} (h : l.length = n) : len l = n.toUInt64 := by subst h; rfl
/-- what tells `over` from all else that `shell` can say: 13 records, and 6 as the number of the event in the ninth one -/
def mark (l : List UInt8) : Bool := l.getD 0 0 == 13 && l.getD 134 0 == 6
/-- the number of records, and their bytes -/
theorem mark_at {r b : List UInt8} (n : Nat) (h : r.length = 16 * n) (n1 : n < 60) : (Brain.answer r b).getD 0 0 = n.toUInt8 ∧ ∀ i < r.length, (Brain.answer r b).getD (i + 2) 0 = r.getD i 0 := by
  obtain ⟨t, e⟩ := answer_starts r b (by omega)
  refine ⟨?_, fun i hi => ?_⟩
  · rw [e, len_of h]; show (((16 * n).toUInt64 / 16).toUInt8 : UInt8) = _
    exact (by decide : ∀ n < 60, ((16 * n).toUInt64 / 16).toUInt8 = n.toUInt8) n n1
  · rw [e]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
theorem mark_over (st why : Text) : mark (Ask.over st why).bytes = true := by
  unfold mark Ask.bytes
  obtain ⟨h1, h2⟩ := mark_at (r := tell 0 6 0 0 (bODY + Script.num st) (Script.num why) (who 53 (Script.num st) rAW 0 (save (Script.num st)))) (b := st ++ why) 13 (by simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)
  rw [h1, h2 132 (by simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq])]
  simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]
theorem mark_only (a : Ask) (h : mark a.bytes = true) : ∃ st why, a = .over st why := by
  cases a <;> simp only [Ask.bytes, mark, Bool.and_eq_true, beq_iff_eq] at h
  case over st why => exact ⟨st, why, rfl⟩
  all_goals exfalso
  case parse => rw [(mark_at 11 (by simp [exec, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).1] at h; exact absurd h.1 (by decide)
  case dir => rw [(mark_at 12 (by simp [Brain.want, Brain.path, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).1] at h; exact absurd h.1 (by decide)
  case glob => rw [(mark_at 12 (by simp [exec, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).1] at h; exact absurd h.1 (by decide)
  case sort => rw [(mark_at 12 (by simp [exec, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).1] at h; exact absurd h.1 (by decide)
  case pipe => rw [(mark_at 14 (by simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).1] at h; exact absurd h.1 (by decide)
  case more => 
    have := h.2; rw [(mark_at 13 (by simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq]) (by decide)).2 132 (by simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq])] at this
    simp [tell, who, save, Brain.nxt, Brain.run, ce, pk, cp, rcd_eq] at this
/-- asks for the tape as `shell` does; then, whatever comes, it says that it is over -/
def lazy (x : Text) : Text := if x.getD 0 0 = 5 then Script.m x else (Ask.over st0 []).bytes
/-- **`shell_eq`**: said of that program it is false -/
theorem shell_bites : ¬ Does line1 lazy := by
  obtain ⟨σ, e, g⟩ := step1'
  have ne : σ.ran ≠ [] := fun n => by have := congrArg Prod.fst g; rw [seen1, n] at this; cases this
  rintro (⟨_, σ', _, e', n, _⟩ | ⟨st', -, h2⟩)
  · rw [e] at e'; cases e'; exact ne n
  · obtain ⟨-, h3⟩ := h2 ([], []) _ _ _ (.parse 0)
    rw [e] at h3; obtain ⟨a, E, h4, h5, h6⟩ := h3
    have : lazy (eventB 1 0 (Parse.m (question [] ([] ++ line1 ++ [10]))).length ++ (st' ++ (Parse.m (question [] ([] ++ line1 ++ [10]))).take 360003)) = (Ask.over st0 []).bytes := if_neg (by unfold eventB; simp)
    rw [this] at h4
    obtain ⟨st, why, rfl⟩ := mark_only a (by rw [← h4]; exact mark_over _ _)
    cases h5 with
    | over _ d => exact ne (by rw [← h6]; exact (ran_fin d).1.symm)
    | step _ _ ex => obtain ⟨_, _, _, z⟩ := ex; cases z
end
end Bites
