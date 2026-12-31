-- SPDX-License-Identifier: GPL-2.0-only
import CallRuns
import CallSpots
import Loop
/-! # The programs of the tools, and what `call` reads out of their outputs -/
namespace Call
/-- the programs that `call` runs, with their numbers in the next base -/
def progs : List (Nat × String × (Text → Text)) := [
  (1, "cat", Tool.cat.m), (2, "echo", Tool.echo.m), (3, "grep", More.grep.m), (4, "head", Tool.head.m), (5, "sort", Tool.sort.m), (6, "wc", Tool.wc.m), (7, "tail", Tool.tail.m), (17, "hex", Tool.hex.m), (18, "sha256sum", Tool.sha256sum.m), (19, "strings", Tool.strings.m), (20, "cmp", Tool.cmp.m),
  (21, "du", Tool.du.m), (22, "help", Tool.help.m), (23, "basename", Tool.basename.m), (24, "cal", Tool.cal.m), (25, "dirname", Tool.dirname.m), (26, "expr", Tool.expr.m), (27, "false", Tool.false.m), (28, "test", Tool.test.m), (29, "true", Tool.true.m), (30, "asa", Tool.asa.m), (31, "cksum", Tool.cksum.m),
  (32, "cut", Tool.cut.m), (33, "dd", Tool.dd.m), (34, "expand", Tool.expand.m), (35, "fold", Tool.fold.m), (36, "iconv", Tool.iconv.m), (37, "nl", Tool.nl.m), (38, "od", Tool.od.m), (39, "unexpand", Tool.unexpand.m), (40, "uniq", Tool.uniq.m), (41, "uuencode", Tool.uuencode.m), (42, "comm", More.comm.m), (43, "diff", More.diff.m),
  (44, "join", More.join.m), (45, "paste", More.paste.m), (46, "patch", More.patch.m), (47, "printf", More.printf.m), (48, "sed", More.sed.m), (49, "tr", More.tr.m), (50, "tsort", More.tsort.m)]
/-- they stand where the base has them -/
theorem progs_are : ∀ p ∈ progs.map fun p => (p.1, p.2.1), NextBase.names[p.1]? = some p.2 := by decide +kernel
def prog (p : Nat) : Text → Text := ((progs.lookup p).map (·.2)).getD fun _ => []
/-- the status and the output, by the place of the status -/
def decode (p : UInt8) (o : Text) : UInt8 × Text := if p = 102 then Operands.fromHead o else if p = 108 then Operands.fromEnd o else (0, o)
theorem decode_head (s : UInt8) (o : Text) : decode 102 (s :: o) = (s, o) := rfl
theorem decode_end (s : UInt8) (o : Text) : decode 108 (o ++ [s]) = (s, o) := by unfold decode Operands.fromEnd; simp
/-- the words of a tool are no more than 250, and all together are short -/
theorem fine_of {args files : List (List UInt8)} {inp : List UInt8} (h1 : args.length ≤ 252) (h2 : ∀ a ∈ args, Big a) (h3 : Shell.size args + (files.flatMap fun f => size4 f.length ++ f).length + inp.length < 2 ^ 31) : Fine args files inp :=
  ⟨by omega, fun a h => no_zero (h2 a h), by unfold block; simp only [List.length_cons, List.length_append, words_len]; omega⟩
theorem front_block {w : UInt64} (h : w ≠ 110) (h' : w ≠ 4) (args : List Text) (inp : Text) (n : Nat) : front w args n ++ inp = block args [] inp := by unfold front block; rw [if_neg h, if_neg h']; simp
/-- what the tools of the shell are called there -/
def toolFor (n : Text) : Option Tool := (Prompt.all helpText).lookup n
theorem lookup_at {A : Type} (n : Text) (t : A) : ∀ (l : List (Text × A)) (k : Nat), l[k]? = some (n, t) → (∀ m ∈ (l.map (·.1)).take k, m ≠ n) → l.lookup n = some t
  | [], k, h, _ => by simp at h
  | (m, u) :: l, 0, h, _ => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp [List.lookup]
  | (m, u) :: l, k + 1, h, hk => by
    simp only [List.getElem?_cons_succ] at h; simp only [List.map_cons, List.take_succ_cons, List.mem_cons] at hk
    rw [List.lookup, show (n == m) = false by rw [beq_eq_false_iff_ne]; exact fun q => hk m (.inl rfl) q.symm]; exact lookup_at n t l k h fun a ha => hk a (.inr ha)
/-- the names, one after the other -/
theorem keys_are (k : Nat) (n : Text) (h : ∀ m ∈ ((Prompt.all []).map (·.1)).take k, m ≠ n) {t : Tool} (g : (Prompt.all helpText)[k]? = some (n, t)) : toolFor n = some t := lookup_at n t _ k g h
/-- what the program of the tool `n` gives on this input: its status and its output, as `t` says -/
def Gives (n : Text) (t : Tool) (x : Text) (args files : List Text) (inp : Text) : Prop := prog (progOf n) x ≠ [] ∧ decode (placeOf n) (prog (progOf n) x) = t args files inp
theorem gives_head {n : Text} {t : Tool} {x : Text} {args files : List Text} {inp : Text} (hp : placeOf n = 102) (h : prog (progOf n) x = (t args files inp).1 :: (t args files inp).2) : Gives n t x args files inp := ⟨by rw [h]; simp, by rw [h, hp]; rfl⟩
/-- the tools that take only words -/
def onlyWords : List Text := [txt "basename", txt "cal", txt "dirname", txt "echo", txt "expr", txt "false", txt "help", txt "printf", txt "test", txt "true"]
/-- **the tool `n` is what the specification calls `t`, and its program gives what `t` says**: for up to 250 words, and an input -/
structure Only (n : Text) (t : Tool) : Prop where
  tool : toolFor n = some t
  place : placeOf n = 102 ∨ placeOf n = 110
  gives : ∀ (args : List Text) (inp : Text), args.length ≤ 250 → (∀ a ∈ args, Big a) → Shell.size args ≤ 60000 → inp.length ≤ 900000 → (placeOf n = 110 → inp = []) → Gives n t (front (placeOf n).toUInt64 args 0 ++ inp) args [] inp
theorem only_of {n : Text} {t : Tool} {p : Nat} {m : Text → Text} (h1 : toolFor n = some t) (h2 : placeOf n = 102 ∧ progOf n = p) (h3 : prog p = m) (h4 : ∀ args inp, Fine args [] inp → m (block args [] inp) = (t args [] inp).1 :: (t args [] inp).2) : Only n t :=
  ⟨h1, .inl h2.1, fun args inp a b c d _ => gives_head h2.1 (by rw [h2.2, h3, h2.1, front_block (by decide) (by decide)]; exact h4 args inp (fine_of (by omega) b (by simp; omega)))⟩
theorem only_basename : Only (txt "basename") Tool.basename.spec := only_of (keys_are 12 _ ((spot 12 "basename" 102 23 12 rfl).2) rfl) (p := 23) (spot 12 "basename" 102 23 12 rfl).1 rfl fun a i h => Tool.basename.basename_correct a [] i rfl h
theorem only_cal : Only (txt "cal") Tool.cal.spec := only_of (keys_are 13 _ ((spot 13 "cal" 102 24 13 rfl).2) rfl) (p := 24) (spot 13 "cal" 102 24 13 rfl).1 rfl fun a i h => Tool.cal.cal_correct a [] i rfl h
theorem only_dirname : Only (txt "dirname") Tool.dirname.spec := only_of (keys_are 19 _ ((spot 18 "dirname" 102 25 19 rfl).2) rfl) (p := 25) (spot 18 "dirname" 102 25 19 rfl).1 rfl fun a i h => Tool.dirname.dirname_correct a [] i rfl h
theorem only_expr : Only (txt "expr") Tool.expr.spec := only_of (keys_are 23 _ ((spot 22 "expr" 102 26 23 rfl).2) rfl) (p := 26) (spot 22 "expr" 102 26 23 rfl).1 rfl fun a i h => Tool.expr.expr_correct a [] i rfl h
theorem only_test : Only (txt "test") Tool.test.spec := only_of (keys_are 37 _ ((spot 35 "test" 102 28 37 rfl).2) rfl) (p := 28) (spot 35 "test" 102 28 37 rfl).1 rfl fun a i h => Tool.test.test_correct a [] i rfl h
theorem only_dd : Only (txt "dd") Tool.dd.spec := only_of (keys_are 18 _ ((spot 17 "dd" 102 33 18 rfl).2) rfl) (p := 33) (spot 17 "dd" 102 33 18 rfl).1 rfl fun a i h => Tool.dd.dd_correct a [] i rfl h
theorem only_printf : Only (txt "printf") More.printf.spec := only_of (keys_are 7 _ ((spot 7 "printf" 102 47 7 rfl).2) rfl) (p := 47) (spot 7 "printf" 102 47 7 rfl).1 rfl fun a i h => More.printf.printf_correct a [] i rfl ⟨h.count, h.zero, h.size⟩
theorem only_tr : Only (txt "tr") More.tr.spec := only_of (keys_are 9 _ ((spot 9 "tr" 102 49 9 rfl).2) rfl) (p := 49) (spot 9 "tr" 102 49 9 rfl).1 rfl fun a i h => More.tr.tr_correct a [] i rfl ⟨h.count, h.zero, h.size⟩
theorem only_false : Only (txt "false") Tool.false.spec := only_of (keys_are 24 _ ((spot 23 "false" 102 27 24 rfl).2) rfl) (p := 27) (spot 23 "false" 102 27 24 rfl).1 rfl fun a i _ => Tool.false.false_correct (block a [] i) a [] i
theorem only_true : Only (txt "true") Tool.true.spec := only_of (keys_are 38 _ ((spot 36 "true" 102 29 38 rfl).2) rfl) (p := 29) (spot 36 "true" 102 29 38 rfl).1 rfl fun a i _ => Tool.true.true_correct (block a [] i) a [] i
theorem only_help : Only (txt "help") (fun args _ _ => if args = [] then (0, helpText) else (1, [])) := only_of (keys_are 28 _ ((spot 26 "help" 102 22 28 rfl).2) rfl) (p := 22) (spot 26 "help" 102 22 28 rfl).1 rfl fun a i h => Tool.help.help_correct a [] i rfl h
/- these take files, too; their program gets one input -/
theorem only_asa : Only (txt "asa") Tool.asa.spec := only_of (keys_are 11 _ (spot 11 "asa" 102 30 11 rfl).2 rfl) (p := 30) (spot 11 "asa" 102 30 11 rfl).1 rfl fun a i h => Tool.asa.asa_correct a [] i rfl h
theorem only_cksum : Only (txt "cksum") Tool.cksum.spec := only_of (keys_are 15 _ (spot 14 "cksum" 102 31 15 rfl).2 rfl) (p := 31) (spot 14 "cksum" 102 31 15 rfl).1 rfl fun a i h => Tool.cksum.cksum_correct a [] i rfl h
theorem only_cut : Only (txt "cut") Tool.cut.spec := only_of (keys_are 17 _ (spot 16 "cut" 102 32 17 rfl).2 rfl) (p := 32) (spot 16 "cut" 102 32 17 rfl).1 rfl fun a i h => Tool.cut.cut_correct a [] i rfl h
theorem only_expand : Only (txt "expand") Tool.expand.spec := only_of (keys_are 22 _ (spot 21 "expand" 102 34 22 rfl).2 rfl) (p := 34) (spot 21 "expand" 102 34 22 rfl).1 rfl fun a i h => Tool.expand.expand_correct a [] i rfl h
theorem only_fold : Only (txt "fold") Tool.fold.spec := only_of (keys_are 25 _ (spot 24 "fold" 102 35 25 rfl).2 rfl) (p := 35) (spot 24 "fold" 102 35 25 rfl).1 rfl fun a i h => Tool.fold.fold_correct a [] i rfl h
theorem only_head : Only (txt "head") Tool.head.spec := only_of (keys_are 27 _ (spot 25 "head" 102 4 27 rfl).2 rfl) (p := 4) (spot 25 "head" 102 4 27 rfl).1 rfl fun a i h => Tool.head.head_correct a [] i rfl h
theorem only_hex : Only (txt "hex") Hex.spec := only_of (keys_are 29 _ (spot 27 "hex" 102 17 29 rfl).2 rfl) (p := 17) (spot 27 "hex" 102 17 29 rfl).1 rfl fun a i h => Tool.hex.hex_correct a [] i rfl h
theorem only_iconv : Only (txt "iconv") Tool.iconv.spec := only_of (keys_are 30 _ (spot 28 "iconv" 102 36 30 rfl).2 rfl) (p := 36) (spot 28 "iconv" 102 36 30 rfl).1 rfl fun a i h => Tool.iconv.iconv_correct a [] i rfl h
theorem only_nl : Only (txt "nl") Tool.nl.spec := only_of (keys_are 31 _ (spot 29 "nl" 102 37 31 rfl).2 rfl) (p := 37) (spot 29 "nl" 102 37 31 rfl).1 rfl fun a i h => Tool.nl.nl_correct a [] i rfl h
theorem only_od : Only (txt "od") Tool.od.spec := only_of (keys_are 32 _ (spot 30 "od" 102 38 32 rfl).2 rfl) (p := 38) (spot 30 "od" 102 38 32 rfl).1 rfl fun a i h => Tool.od.od_correct a [] i rfl h
theorem only_sha256sum : Only (txt "sha256sum") Fips.spec := only_of (keys_are 33 _ (spot 31 "sha256sum" 102 18 33 rfl).2 rfl) (p := 18) (spot 31 "sha256sum" 102 18 33 rfl).1 rfl fun a i h => Tool.sha256sum.sha256sum_correct a [] i rfl h
theorem only_sort : Only (txt "sort") Tool.sort.spec := only_of (keys_are 34 _ (spot 32 "sort" 102 5 34 rfl).2 rfl) (p := 5) (spot 32 "sort" 102 5 34 rfl).1 rfl fun a i h => Tool.sort.sort_correct a [] i rfl h
theorem only_strings : Only (txt "strings") Tool.strings.spec := only_of (keys_are 35 _ (spot 33 "strings" 102 19 35 rfl).2 rfl) (p := 19) (spot 33 "strings" 102 19 35 rfl).1 rfl fun a i h => Tool.strings.strings_correct a [] i rfl h
theorem only_tail : Only (txt "tail") Tool.tail.spec := only_of (keys_are 36 _ (spot 34 "tail" 102 7 36 rfl).2 rfl) (p := 7) (spot 34 "tail" 102 7 36 rfl).1 rfl fun a i h => Tool.tail.tail_correct a [] i rfl h
theorem only_unexpand : Only (txt "unexpand") Tool.unexpand.spec := only_of (keys_are 39 _ (spot 37 "unexpand" 102 39 39 rfl).2 rfl) (p := 39) (spot 37 "unexpand" 102 39 39 rfl).1 rfl fun a i h => Tool.unexpand.unexpand_correct a [] i rfl h
theorem only_uniq : Only (txt "uniq") Tool.uniq.spec := only_of (keys_are 40 _ (spot 38 "uniq" 102 40 40 rfl).2 rfl) (p := 40) (spot 38 "uniq" 102 40 40 rfl).1 rfl fun a i h => Tool.uniq.uniq_correct a [] i rfl h
theorem only_uuencode : Only (txt "uuencode") Tool.uuencode.spec := only_of (keys_are 41 _ (spot 39 "uuencode" 102 41 41 rfl).2 rfl) (p := 41) (spot 39 "uuencode" 102 41 41 rfl).1 rfl fun a i h => Tool.uuencode.uuencode_correct a [] i rfl h
theorem only_wc : Only (txt "wc") Tool.wc.spec := only_of (keys_are 42 _ (spot 40 "wc" 102 6 42 rfl).2 rfl) (p := 6) (spot 40 "wc" 102 6 42 rfl).1 rfl fun a i h => Tool.wc.wc_correct a [] i rfl h
/-- `echo` gets only its words, and gives only its text -/
theorem at_echo : placeOf (txt "echo") = 110 ∧ progOf (txt "echo") = 2 := (spot 20 "echo" 110 2 21 rfl).1
theorem only_echo : Only (txt "echo") (fun args _ _ => (0, Tool.echo.join args ++ [10])) := by
  refine ⟨keys_are 21 _ (spot 20 "echo" 110 2 21 rfl).2 rfl, .inr at_echo.1, fun args inp a b c d e => ?_⟩
  have h := Tool.echo.echo_join args (fun w hw => no_zero (b w hw)) (by have := words_len args; unfold _root_.words at this; rw [this]; omega)
  unfold Gives; rw [at_echo.1, at_echo.2, e at_echo.1, show front (110 : UInt8).toUInt64 args 0 ++ [] = args.flatMap (· ++ [0]) by simp [front, _root_.words], show prog 2 = Tool.echo.m from rfl, h]
  exact ⟨by simp, rfl⟩
theorem only_tsort : Only (txt "tsort") (fun args files inp => Operands.fromHead (More.tsort.m (More.tsort.block args files inp))) := by
  refine ⟨keys_are 10 _ ((spot 10 "tsort" 102 50 10 rfl).2) rfl, .inl (spot 10 "tsort" 102 50 10 rfl).1.1, fun args inp a b c d _ => ?_⟩
  have q : placeOf (txt "tsort") = 102 ∧ progOf (txt "tsort") = 50 := (spot 10 "tsort" 102 50 10 rfl).1
  have f : Fine args [] inp := fine_of (by omega) b (by simp; omega)
  have h := More.tsort.tsort_correct args inp ⟨f.count, f.zero, f.size⟩
  unfold Gives; rw [q.1, q.2, front_block (by decide) (by decide)]
  refine ⟨?_, rfl⟩
  show More.tsort.m (More.tsort.block args [] inp) ≠ []
  split at h
  · rcases h with ⟨o, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp
  · rw [h]; simp
end Call
