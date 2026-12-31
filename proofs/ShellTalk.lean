-- SPDX-License-Identifier: GPL-2.0-only
import ShellSave
/-! # What nano/next/shell.lean asks for, and what it hears
The program runs, says what it wants, and ends; with the answer it is started again. `Ask` is what it can want, `Hears` what may come: that `drive`, `glob`, `sort` and `call` answer so is their part. `Leads`: whatever comes, in the end the script has done this. -/
namespace Script
open Shell (Word Piece State World Cmd Ran Gave)
open Brain (answer tell who exec want cp ce pk bODY rAW cOL pTH)
def num (t : Text) : UInt64 := UInt64.ofNat t.length
/-- `st`: its state -/
inductive Ask where
  | parse (st q : Text)
  | dir (st path : Text)
  | glob (st q : Text) (n : UInt64)       -- behind `q` the `n` bytes of the directory
  | sort (st : Text) (n : UInt64)         -- what `glob` said, `n` bytes, but its first one
  | pipe (st : Text) (at_ : UInt64) (row : Text) (left : UInt64)      -- the row of words stands in its state
  | more (st : Text)
  | over (st why : Text)
/-- the records, and the bytes that they copy from -/
def Ask.bytes : Ask → Text
  | .parse st q => answer (exec 51 (num q) (cp (bODY + num st) 0 (num q) (who 53 (num st) rAW 360003 (save (num st))))) (st ++ q)
  | .dir st p => answer (want (num p) cOL (Brain.path (bODY + num st) (num p) (who 53 (num st) rAW 0 (save (num st))))) (st ++ p)
  | .glob st q n => answer (exec 52 (num q + n) (cp cOL (num q) n (cp (bODY + num st) 0 (num q) (who 53 (num st) rAW 1 (save (num st)))))) (st ++ q)
  | .sort st n => answer (exec 5 n (cp (rAW + 1) 1 (n - 1) (pk 0 0 (who 53 (num st) rAW 60001 (save (num st)))))) st
  | .pipe st a row left => answer (tell 54 5 0 left (bODY + a) (num row) (ce 32 0 (who 53 (num st) rAW 0 (save (num st))))) st
  | .more st => answer (tell 0 7 0 0 rAW 0 (who 53 (num st) rAW 0 (save (num st)))) st
  | .over st why => answer (tell 0 6 0 0 (bODY + num st) (num why) (who 53 (num st) rAW 0 (save (num st)))) (st ++ why)
/-- its state is short, and the row stands where it says -/
def Ask.Good : Ask → Prop
  | .pipe st a row _ => st.length ≤ 2 ^ 20 ∧ ∃ p q, st = p ++ (row ++ q) ∧ a.toNat = p.length
  | .parse st _ | .dir st _ | .glob st _ _ | .sort st _ | .more st | .over st _ => st.length ≤ 2 ^ 20
/-- `D`: the disk, `W`: the world of the specification that is made of it. `col`, `raw`: the directory and the answer that were kept. The pipeline that ran is in the list; `i`: how many ran before. A disk that was taken out: `Shell.result` -/
inductive Hears (D : Disk) (W : World) (i : Nat) : Ask → Text × Text → Text → Text × Text → List Ran → Prop
  | parse {st q μ} (b) : Hears D W i (.parse st q) μ (eventB 1 b (Parse.m q).length ++ (st ++ (Parse.m q).take 360003)) (μ.1, Parse.m q) []
  | nodir {st p μ} (b n) : D p = none → n < 2 ^ 32 → Hears D W i (.dir st p) μ (eventB 2 b n ++ st) μ []
  | bigdir {st p μ t} (b n) : D p = some t → 900000 < t.length → n < 2 ^ 32 → Hears D W i (.dir st p) μ (eventB 3 b n ++ st) μ []
  | dir {st p μ t} (b raw) : D p = some t → t.length ≤ 900000 → Hears D W i (.dir st p) μ (eventB 1 b t.length ++ st) (t, raw) []
  | glob {st q n μ} (b) : n.toNat = μ.1.length → (Glob.m (q ++ μ.1)).length ≤ 900001 → Hears D W i (.glob st q n) μ (eventB 1 b (Glob.m (q ++ μ.1)).length ++ (st ++ (Glob.m (q ++ μ.1)).take 1)) (μ.1, Glob.m (q ++ μ.1)) []
  | bigglob {st q n μ} (b k) : n.toNat = μ.1.length → 900001 < (Glob.m (q ++ μ.1)).length → k < 2 ^ 32 → Hears D W i (.glob st q n) μ (eventB 0 b k ++ st) μ []
  | sort {st n μ} (b) : n.toNat = μ.2.length → Hears D W i (.sort st n) μ (eventB 1 b (Tool.sort.m (0 :: μ.2.drop 1)).length ++ (st ++ (Tool.sort.m (0 :: μ.2.drop 1)).take 60001)) (μ.1, Tool.sort.m (0 :: μ.2.drop 1)) []
  | pipe {st a row left μ} (o : List Out) (m') : row = codeOs o → (∀ i ∈ o, OkO true i) → (Shell.result W i (back o)).work ≤ left.toNat →
      Hears D W i (.pipe st a row left) μ (eventB 1 (Shell.result W i (back o)).status (left.toNat - (Shell.result W i (back o)).work) ++ st) m' [⟨back o, (Shell.result W i (back o)).status, (Shell.result W i (back o)).output, (Shell.result W i (back o)).said⟩]
  | stopped {st a row left μ} (o : List Out) (b n m') : row = codeOs o → (∀ i ∈ o, OkO true i) → left.toNat < (Shell.result W i (back o)).work → n < 2 ^ 32 → Hears D W i (.pipe st a row left) μ (eventB 0 b n ++ st) m' []
/-- its state between two scripts: the variables, the status, the lines that wait for more -/
def Idle (vars : Vars) (status : UInt8) (lines st : Text) : Prop := ∃ s : S, s.v = codeV vars ∧ s.st = status.toUInt64 ∧ s.hd = 0 ∧ s.s = [] ∧ s.r = [] ∧ Small 0 0 0 s lines ∧ st = stateB 0 0 0 s lines
/-- what `Shell.run` says of the end, and what the program leaves: the status is 2 if the script stopped -/
def Ended (st why : Text) (ran : List Ran) : Shell.End → Prop
  | .ok σ => why = [] ∧ ran = σ.ran ∧ Idle σ.vars σ.status [] st ∧ OkV σ.vars ∧ (codeV σ.vars).length ≤ 60000
  | .error (w, σ) => why = w ∧ ran = σ.ran ∧ Idle σ.vars 2 [] st ∧ OkV σ.vars ∧ (codeV σ.vars).length ≤ 60000
/-- `ran`: the pipelines that ran before. It ends, and there is always an answer that may come -/
inductive Leads (D : Disk) (W : World) : Ask → Text × Text → List Ran → Shell.End → Prop
  | over {st why μ ran E} : st.length ≤ 2 ^ 20 → Ended st why ran E → Leads D W (.over st why) μ ran E
  | step {a μ ran E} (f : Text → Text × Text → List Ran → Ask) : a.Good → (∃ x μ' r, Hears D W ran.length a μ x μ' r) → (∀ x μ' r, Hears D W ran.length a μ x μ' r → m x = (f x μ' r).bytes) → (∀ x μ' r, Hears D W ran.length a μ x μ' r → Leads D W (f x μ' r) μ' (ran ++ r) E) → Leads D W a μ ran E
theorem Leads.next {D W a μ ran E} (g : a.Good) (h : ∃ x μ' r, Hears D W ran.length a μ x μ' r) (h' : ∀ x μ' r, Hears D W ran.length a μ x μ' r → ∃ a' : Ask, m x = a'.bytes ∧ Leads D W a' μ' (ran ++ r) E) : Leads D W a μ ran E := by
  classical
  refine .step (fun x μ' r => if q : ∃ a' : Ask, m x = a'.bytes ∧ Leads D W a' μ' (ran ++ r) E then q.choose else .more []) g h (fun x μ' r z => ?_) (fun x μ' r z => ?_)
  all_goals rw [dif_pos (h' x μ' r z)]
  · exact (h' x μ' r z).choose_spec.1
  · exact (h' x μ' r z).choose_spec.2
end Script
