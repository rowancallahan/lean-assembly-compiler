-- SPDX-License-Identifier: GPL-2.0-only
import CallSetup
/-! # nano/next/call.lean: how a tool with files begins, and what is the same for all of them -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- a tool that takes files, as the specification has it: `t` is nano's tool, `k` its line -/
structure Filed (n : Text) (t : Tool) (k : Takes) : Prop where
  tool : toolFor n = some t
  takes : takes.lookup n = some k
  known : n ∈ Prompt.toolNames []
/-- the letter of its line, without `cat` -/
theorem takes_are : ∀ n ∈ Prompt.toolNames [], ∀ k, takes.lookup n = some k → letter n = (if n = txt "cat" then 99 else UInt64.ofNat (letterOf k).toNat) ∧ (kindOf n).2.1 = k.bad ∧ flagsOf n = k.flags ∧ valuesOf n = k.values ∧ n ≠ txt "ls" ∧ n ≠ txt "find" ∧ n ≠ txt "du" ∧ n ≠ txt "printf" := by
  intro n hn k hk
  have a : ∀ n ∈ Prompt.toolNames [], (takes.lookup n).isSome → n ≠ txt "ls" ∧ n ≠ txt "find" ∧ n ≠ txt "du" ∧ n ≠ txt "printf" := by decide +kernel
  have b : takes.lookup (txt "cat") = some { how := .behind } := by rfl
  have a := a n hn (by rw [hk]; rfl)
  refine ⟨?_, ?_, ?_, ?_, a⟩
  all_goals
    simp only [letter, flagsOf, valuesOf, kindOf]
    by_cases c : n = txt "cat"
    · subst c; rw [b] at hk; cases hk; simp only [if_true]; try rfl
    · rw [if_neg c, if_neg a.1, if_neg a.2.1, if_neg a.2.2.1, hk]; try rw [if_neg c]
/-- what the specification says of it -/
theorem filed_eq {D : Disk} {n : Text} {t : Tool} {k : Takes} (F : Filed n t k) (args : List Text) (inp : Option Text) : Prompt.tool D helpText (n :: args) inp = lim n (Operands.gave n t k (Prompt.file D) args inp) := by
  obtain ⟨-, -, -, -, a, b, c, d⟩ := takes_are n F.known k F.takes
  have h := F.tool; unfold toolFor at h; unfold Prompt.tool; dsimp only [List.headD_cons, List.tail_cons]; rw [if_neg a, if_neg b, if_neg c, h]; simp only [d, false_and, if_false, F.takes]; rfl
theorem letter_vals : ∀ n ∈ Prompt.toolNames [], (takes.lookup n).isSome → letter n ≠ 76 ∧ letter n ≠ 70 ∧ letter n ≠ 68 ∧ letter n ≠ 87 ∧ letter n ≠ 73 ∧ (letter n = 99 ↔ n = txt "cat") ∧ placeOf n ≠ 110 := by decide +kernel
/-- **wrong options**: the tool itself says no; `cat` has none, so `call` does it -/
theorem wrong_ok {D P R} (hP : Right P prog) {J : Job} (k : J.Ok) {t : Tool} {tk : Takes} (F : Filed J.n t tk) {x : List UInt8} {e : UInt64} {M : Mem} {s : C} (hx : Seg x wORDS e J.T) (S : Start J M s) (ho : options tk.flags tk.values [] J.args = none)
    (gv : J.n ≠ txt "cat" → J.args.length ≤ 250 → Gives J.n t (front (placeOf J.n).toUInt64 J.args 0 ++ []) J.args [] []) (cat : J.n = txt "cat" → t J.args [] [] = (1, [])) (pl : Place3 (placeOf J.n))
    (hm : m x = start x e s.ni (about x (wORDS + s.a) e) s) (K : Ends D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat) : Goes D P J.T R false x M := by
  have A := k.knows hx S.same.at_
  have hT := S.same.fits.words
  obtain ⟨-, -, t3, t4, -, -, -, t8⟩ := takes_are _ F.known tk F.takes
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := letter_vals _ F.known (by rw [F.takes]; rfl)
  have op : oPS (about x (wORDS + s.a) e) = 0 := by have O := A.opts; rw [t3, t4, ho] at O; exact O
  rw [filed_eq F] at K; unfold Operands.gave at K; rw [ho] at K
  rw [start_plain k hT (v := s.ni) (s := s) A (.inr (.inr ⟨l1, l2, l3, l5, op⟩)), if_neg (show ¬ (J.n = txt "printf" ∧ 1000 < Shell.size J.args) from fun q => t8 q.1)] at hm
  by_cases c1 : 250 < J.args.length
  · rw [if_pos c1] at hm
    exact no_ok hx S 2 hm (by dsimp only; unfold Operands.gets; rw [if_pos (by exact c1)]; exact congrArg _ (no_is 2 _ (by decide +kernel))) K
  · rw [if_neg c1] at hm
    have K : Ends D P R J (lim J.n (Operands.ofPair (t J.args [] []) 0)) s.lf.toNat := by dsimp only at K; unfold Operands.gets at K; rwa [if_neg (by exact c1)] at K
    by_cases c : letter J.n = 99
    · rw [if_pos c] at hm; rw [cat (l6.1 c)] at K
      exact K x e M _ _ M hx (hm.trans rfl) rfl (exit_none (ms := []) S.same S.o S.b (by rw [List.append_nil]; exact S.said) (by rw [List.append_nil]; exact pot_of S.same) 1 0)
    · rw [if_neg c, if_neg l5] at hm
      exact plain_ok hP k hx S ⟨l1, l2⟩ pl (i := []) (v := 0) rfl (by decide) rfl (gv (fun q => c (l6.2 q)) (by omega)) hm K
/-- **right options**: then its words are counted, and none of its files may be `-` -/
theorem start_right {J : Job} (k : J.Ok) (hT : J.T.length ≤ 60000) {t : Tool} {tk : Takes} (F : Filed J.n t tk) {l : List (UInt8 × Text)} {ops fr names bk : List Text} (S : Set' J l ops fr names bk) {x : List UInt8} {e v a : UInt64} {s : C} (hx : Seg x wORDS e J.T) (ha : a.toNat = J.pre.length) :
    start x e v (about x (wORDS + a) e) s = if 250 < (if tk.how.gets then J.args else optsOf J.n J.args ops).length then no x e 2 s else if Operands.dashed names then no x e 3 s else reads x e v (about x (wORDS + a) e) s := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := S.know x e a hx ha
  obtain ⟨t1, -⟩ := takes_are _ F.known tk F.takes
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := letter_vals _ F.known (by rw [F.takes]; rfl)
  generalize about x (wORDS + a) e = g at *
  have bo : ∀ w ∈ optsOf J.n J.args ops, Big w := fun w hw => k.big w (by unfold optsOf at hw; split at hw; simp at hw; exact List.mem_of_mem_take hw)
  have bn : ∀ w ∈ names, Big w := fun w hw => k.big w (by rw [S.args]; simp [hw])
  have c1 : (250 < count (len' x) x (fROM g) (if letter J.n == 103 || letter J.n == 104 || letter J.n == 112 || letter J.n == 102 then tO g else oWN g) 0) = (250 < (if tk.how.gets then J.args else optsOf J.n J.args ops).length) := by
    have : (letter J.n == 103 || letter J.n == 104 || letter J.n == 112 || letter J.n == 102) = tk.how.gets := by
      rw [t1]; by_cases c : J.n = txt "cat"
      · rw [if_pos c]; have := F.takes; rw [c, show takes.lookup (txt "cat") = some { how := .behind } from rfl] at this; cases this; rfl
      · rw [if_neg c]; obtain ⟨_, _, how, _, all⟩ := tk; cases how with
        | lines => cases all <;> rfl
        | given b => cases b <;> rfl
        | two b => cases b <;> rfl
        | named _ b => cases b <;> rfl
        | _ => rfl
    rw [this]; cases tk.how.gets
    · rw [UInt64.lt_iff_toNat_lt]; simp only [Bool.false_eq_true, if_false]; rw [count_nat g9 bo]; rfl
    · rw [UInt64.lt_iff_toNat_lt]; simp only [if_true]; rw [count_nat g8 k.big]; rfl
  have c2 := minus_eq names (len' x) g11 bn (by have := g11.fuel; rw [codeW_len] at this; have := size_ge names; omega)
  unfold start; dsimp only
  rw [g1, if_neg (by simp [l1, l2, l3]), if_neg (by simp [l3]), if_neg (by simp [l5]), if_neg (by simp [l4, l5, g5])]
  simp only [c1, c2, decide_eq_true_eq]
end Call
