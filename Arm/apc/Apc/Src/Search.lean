import Apc.Wide
import Apc.Stack
import Nano.Base.Compiler.Opt.Color
namespace Proven.Mach.ApcS
open Proven.Apc
/-! ## The (untrusted) choice of registers -/

def cntE : Mach.BExp → Nat → Nat
  | .var i, x => if i = x then 1 else 0
  | .const _, _ => 0
  | .bin _ a b, x => cntE a x + cntE b x
  | .ite c a b, x => cntE c x + cntE a x + cntE b x

/-- weighted number of uses of variable `x` (a loop body counts 8 times) -/
def score : Mach.BStmt → Nat → Nat
  | .assign v e, x => (if v = x then 1 else 0) + cntE e x
  | .load v _ i, x => (if v = x then 1 else 0) + cntE i x
  | .store _ i e, x => cntE i x + cntE e x
  | .seq p q, x => score p x + score q x
  | .loop c b, x => 8 * (cntE c x + score b x)
  | .load64 v _ i, x => (if v = x then 1 else 0) + cntE i x
  | .store64 _ i e, x => cntE i x + cntE e x
  | .mop _ v a b, x => (if v = x then 1 else 0) + cntE a x + cntE b x

/-- the `k` most used locals (slot indices) -/
def pickRegs (p : Mach.BStmt) (N k : Nat) : List Nat :=
  ((List.range N).mergeSort fun a b => score p (8 + b) ≤ score p (8 + a)).take k

/-- scratch register -/
def scB : Reg := ⟨6, by decide⟩

/-- `T` temporaries in `r0 .. r(T-1)`, the locals `regs` in `rT ..`, scratch `r6` -/
def gB (T : Nat) (regs : List Nat) (x : Nat) : Reg :=
  if 32 ≤ x then (if x - 32 < T then rk (x - 32) else scB)
  else if regs.idxOf (x - 8) < regs.length ∧ T + regs.idxOf (x - 8) < 6 then rk (T + regs.idxOf (x - 8)) else scB

/-- all sublists of `l` with `k` elements -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: l => (choose k l).map (x :: ·) ++ choose (k + 1) l

/-- candidate assignments `(T, locals in registers)`: the locals are among the 8 most used; cheapest
(least weighted uses left in slots) first -/
def candidates (p : Mach.BStmt) (N : Nat) : List (Nat × List Nat) :=
  let top := pickRegs p N 8
  let cost := fun (c : Nat × List Nat) => ((List.range N).filter fun j => !c.2.contains j).foldl (fun a j => a + score p (8 + j)) 0
  ([1, 2, 3, 4, 5, 6].flatMap fun T => (choose (min (6 - T) top.length) top).map fun r => (T, r)).mergeSort
    fun a b => cost a ≤ cost b

def tryB (N : Nat) (bv : List Nat) (p : Mach.BStmt) (c : Nat × List Nat) (wv : List Nat := []) :
    Option (List (BitVec 32)) :=
  (apcwF L0).optB scB (gB c.1 c.2) (fun j => !c.2.contains j) N bv wv p

/-! ### Liveness-based choice (untrusted colouring, checked by `allocOK` inside `WideF.optB`) -/

def firstB {α : Type} (f : α → Option (List (BitVec 32))) : List α → Option (List (BitVec 32))
  | [] => none
  | T :: l => match f T with | some ws => some ws | none => firstB f l

theorem firstB_ok {α : Type} {f : α → Option (List (BitVec 32))} {ws : List (BitVec 32)} :
    ∀ {l : List α}, firstB f l = some ws → ∃ T, f T = some ws
  | [], h => nomatch h
  | T :: l, h => by
    unfold firstB at h
    cases hf : f T with
    | some w => rw [hf] at h; exact ⟨T, hf.trans h⟩
    | none => rw [hf] at h; exact firstB_ok h

/-- the registers free for colouring: all but the scratch `r6`; the convention registers of the variables first (a short-lived register takes one where that variable is dead) -/
def colsB : List Reg := ((List.range 8).map (7 + ·) ++ List.range 6).map rk

/-- a colouring of the body `optB` builds, the locals `spl` in slots -/
def colorB (N : Nat) (bv wv : List Nat) (p : Mach.BStmt) (spl : List Nat) (mode : Nat := 6) : Option (Nat → Reg) :=
  let sp := fun j => spl.contains j
  let c := IR.Code.seq (initL sp (List.range N)) (irB sp bv wv p)
  IR.color ((IR.cands [0, 1, 2, 3, 4, 5, 6, 7] c).getD mode c) [0, 1, 2, 3, 4, 5, 6, 7]
    (fun x => if h : x < 8 then some (avar ⟨x, h⟩) else none) colsB (fun _ => 0)

/-- a colouring of each candidate body (`IR.cands`), in the order `WideF.optB` tries them -/
def tryL (N : Nat) (bv : List Nat) (p : Mach.BStmt) (spl : List Nat) (wv : List Nat := []) :
    Option (List (BitVec 32)) :=
  firstB (fun mode => match colorB N bv wv p spl mode with
    | some g => (apcwF L0).optB scB g (fun j => spl.contains j) N bv wv p
    | none => none) [0, 1, 2, 3, 4, 5, 6]

/-- spill sets to try: none, then one local, then two (cheapest by `score` first) -/
def spillSets (p : Mach.BStmt) (N : Nat) : List (List Nat) :=
  let cost := fun (l : List Nat) => l.foldl (fun a j => a + score p (8 + j)) 0
  [] :: (((List.range N).map fun j => [j]) ++ choose 2 (List.range N)).mergeSort fun a b => cost a ≤ cost b

/-- the locals the colouring of mode 0 leaves without a register, with `spl` spilled -/
def uncolB (N : Nat) (bv wv : List Nat) (p : Mach.BStmt) (spl : List Nat) : List Nat :=
  let sp := fun j => spl.contains j
  let c := IR.Code.seq (initL sp (List.range N)) (irB sp bv wv p)
  ((IR.uncol ((IR.cands [0, 1, 2, 3, 4, 5, 6, 7] c).getD 0 c) [0, 1, 2, 3, 4, 5, 6, 7]
    (fun x => if h : x < 8 then some (avar ⟨x, h⟩) else none) colsB (fun _ => 0)).filterMap
    fun x => if 8 ≤ x ∧ x < 8 + N then some (x - 8) else none)

/-- spill sets grown one local at a time: the least used local the colouring leaves without a register (or the
least used one left) -/
def spillGrow (p : Mach.BStmt) (N : Nat) (bv wv : List Nat) (spl : List Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 =>
    let by_ := fun (l : List Nat) => l.mergeSort fun a b => score p (8 + a) ≤ score p (8 + b)
    let u := by_ ((uncolB N bv wv p spl).filter fun j => !spl.contains j)
    let rest := by_ ((List.range N).filter fun j => !spl.contains j)
    match u ++ rest with
    | [] => [spl]
    | j :: _ => spl :: spillGrow p N bv wv (spl ++ [j]) k

/-- more than 16 locals: the locals `j ≥ 24` always spilled (`loB`); of the first set `spillGrow` finds and the
first of none, one, or the `k` least used others (cheapest first) that colour, the one with fewer words first -/
def spillSetsX (p : Mach.BStmt) (N : Nat) (bv wv : List Nat) : List (List Nat) :=
  if N ≤ 16 then spillSets p N else
  let cost := fun (l : List Nat) => l.foldl (fun a j => a + score p (8 + j)) 0
  let forced := (List.range N).filter (24 ≤ ·)
  let low := (List.range (min N 24)).mergeSort fun a b => score p (8 + a) ≤ score p (8 + b)
  let grow := spillGrow p N bv wv forced (low.length + 1)
  let greedy := (([] :: ((low.map fun j => [j]) ++ (List.range (low.length - 1)).map fun k => low.take (k + 2))).map
      (· ++ forced)).mergeSort fun a b => cost a ≤ cost b
  let first := fun (l : List (List Nat)) => l.findSome? fun spl => (tryL N bv p spl wv).map fun ws => (ws.length, spl)
  let best := match first grow, first greedy with
    | some (a, s), some (b, t) => if a ≤ b then [s] else [t]
    | some (_, s), none => [s]
    | none, some (_, t) => [t]
    | none, none => []
  best ++ grow ++ greedy

/-- the choice used by the compilers: liveness-checked colourings first (fewest weighted slot uses), then
the injective assignments -/
def pickB (N : Nat) (bv wv : List Nat) (p : Mach.BStmt) : Option (List (BitVec 32)) :=
  match firstB (fun spl => tryL N bv p spl wv) (spillSetsX p N bv wv) with
  | some ws => some ws
  | none => firstB (fun c => tryB N bv p c wv) (candidates p N)

theorem pickB_ok {N : Nat} {bv wv : List Nat} {p : Mach.BStmt} {ws : List (BitVec 32)}
    (h : pickB N bv wv p = some ws) : ∃ g sp, (apcwF L0).optB scB g sp N bv wv p = some ws := by
  unfold pickB at h
  cases hfl : firstB (fun spl => tryL N bv p spl wv) (spillSetsX p N bv wv) with
  | some w =>
    rw [hfl] at h; cases h
    obtain ⟨spl, h⟩ := firstB_ok hfl
    unfold tryL at h
    obtain ⟨u, h⟩ := firstB_ok h
    cases hg : colorB N bv wv p spl u with
    | none => rw [hg] at h; exact nomatch h
    | some g => rw [hg] at h; exact ⟨g, _, h⟩
  | none =>
    rw [hfl] at h; dsimp only at h
    obtain ⟨c, h⟩ := firstB_ok h
    exact ⟨_, _, h⟩

end Proven.Mach.ApcS
