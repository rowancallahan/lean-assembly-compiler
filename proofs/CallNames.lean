-- SPDX-License-Identifier: GPL-2.0-only
import CallBites
/-! # nano/next/call.lean: the files of a tool, one after the other -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-! ## What the specification says of a list of names; `fl`: what is there -/
def thereOf (fl : Text → Except Text Text) (ps : List Text) : List (Text × Text) := ps.filterMap fun n => match fl n with | .ok i => some (n, i) | .error _ => none
def missingOf (fl : Text → Except Text Text) (ps : List Text) : List Text := ps.filterMap fun n => match fl n with | .ok _ => none | .error why => some (n ++ why ++ [10])
/-- the work of the files: `c` for each byte, 9 or 8 -/
def workOf (fl : Text → Except Text Text) (c : Nat) (ps : List Text) : Nat := ((thereOf fl ps).map fun p => Shell.look + c * p.2.length).sum + (missingOf fl ps).length * Shell.look
theorem there_ok {fl n i} (h : fl n = .ok i) (ps) : thereOf fl (ps ++ [n]) = thereOf fl ps ++ [(n, i)] ∧ missingOf fl (ps ++ [n]) = missingOf fl ps := by simp [thereOf, missingOf, h]
theorem there_no {fl n why} (h : fl n = .error why) (ps) : thereOf fl (ps ++ [n]) = thereOf fl ps ∧ missingOf fl (ps ++ [n]) = missingOf fl ps ++ [n ++ why ++ [10]] := by simp [thereOf, missingOf, h]
theorem work_ok {fl n i c} (h : fl n = .ok i) (ps) : workOf fl c (ps ++ [n]) = workOf fl c ps + (Shell.look + c * i.length) := by unfold workOf; rw [(there_ok h ps).1, (there_ok h ps).2]; simp; omega
theorem work_no {fl n why c} (h : fl n = .error why) (ps) : workOf fl c (ps ++ [n]) = workOf fl c ps + Shell.look := by unfold workOf; rw [(there_no h ps).1, (there_no h ps).2]; simp [Nat.add_mul]; omega
theorem work_app {fl c} (ps qs) : workOf fl c (ps ++ qs) = workOf fl c ps + workOf fl c qs := by unfold workOf thereOf missingOf; simp [Nat.add_mul]; omega
theorem count_all (fl ps) : (thereOf fl ps).length + (missingOf fl ps).length = ps.length := by
  induction ps with | nil => rfl | cons n ps ih => unfold thereOf missingOf at *; cases h : fl n <;> simp only [List.filterMap_cons, h, List.length_cons] <;> omega
/-- for each name there was at least `look` -/
theorem work_ge (fl c ps) : ps.length * Shell.look ≤ workOf fl c ps := by
  induction ps with
  | nil => simp
  | cons n ps ih =>
    rw [show n :: ps = [n] ++ ps from rfl, work_app]
    have : Shell.look ≤ workOf fl c [n] := by cases h : fl n <;> simp [workOf, thereOf, missingOf, h]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul]; omega
/-! ## The loop -/
/-- the words of a tool: `fr`, then the names, then `bk` -/
structure Among (J : Job) (fr names bk : List Text) : Prop where
  args : J.args = fr ++ (names ++ bk)
/-- where a word stands in the words of the pipeline, if `ws` are before it, the name of the tool among them -/
def posOf (J : Job) (ws : List Text) : Nat := J.pre.length + 1 + Shell.size (J.n :: ws)
theorem size_app (a b : List Text) : Shell.size (a ++ b) = Shell.size a + Shell.size b := by simp [Shell.size]
/-- `call` has asked for the names `ps`; `M`: the memory before this answer, `N`: when its records are done -/
structure Mid (J : Job) (fl : Text → Except Text Text) (c : Nat) (fr ps : List Text) (lf0 : Nat) (M : Mem) (s : C) (j : Nat) (N : Mem) : Prop where
  same : Same J.T J.n J.pre.length J.y J.said s
  made : Made j M s N
  few : j ≤ 6
  room : s.b.length ≤ 0x40000
  inp : Inp J.inp N s.ni
  lf : s.lf.toNat + workOf fl c ps = lf0
  mi : s.mi.toNat = (missingOf fl ps).length
  said : Said N s (J.said ++ (missingOf fl ps).flatten)
  pot : Pot ((J.said ++ (missingOf fl ps).flatten).length + 80) s.lf.toNat (posOf J (fr ++ ps))
end Call
