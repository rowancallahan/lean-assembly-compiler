/- Machine bridge (Opus box E): the program level on the J machine, definitions.  `semAt P ds k` = the semantics of
def k of the resolved program `ds` (ParSpec.DefA list, callee before caller): `defS` of its body's `sv` in the context
`scAt` whose callees are the defs below k.  `DefOK`: the per-def side conditions.  The run theorem is `progRunO`
(CapProg.lean). -/
import Nano.Run.NdDef
namespace Templates
open CallProbe ParSpec

abbrev SemD := List UInt64 → Nat → Hp → Option (List UInt64 × Hp)

def dflt : SemD := fun _ _ _ => none

inductive Fail | cap | room | stuck | big
  deriving DecidableEq

def ofO {α : Type} (f : Fail) : Option α → Except Fail α
  | some a => .ok a
  | none => .error f

def toO {α : Type} : Except Fail α → Option α
  | .ok a => some a
  | .error _ => none

@[simp] theorem toO_ofO {α : Type} (f : Fail) (o : Option α) : toO (ofO f o) = o := by cases o <;> rfl
@[simp] theorem toO_ok {α : Type} (a : α) : toO (.ok a : Except Fail α) = some a := rfl
@[simp] theorem toO_err {α : Type} (f : Fail) : toO (.error f : Except Fail α) = none := rfl

abbrev SemDX := List UInt64 → Nat → Hp → Except Fail (List UInt64 × Hp)
def oD (S : SemDX) : SemD := fun args sp H => toO (S args sp H)

/-- monotone in the stack pointer: when it does not run out of room, more room gives the same outcome -/
def MoX {α : Type} (S : Nat → Hp → Except Fail α) : Prop :=
  ∀ sp sp' H, sp ≤ sp' → sp' < 2 ^ 62 → S sp H ≠ .error .room → S sp' H = S sp H

/-- **what a def leaves**: the lists did not grow, or 2,000 bytes below the stack are free.  So the next 249 words can be pushed without a question
(Nano/Run/Open.lean) -/
def Kept (sp : Nat) (H H' : Hp) : Prop := H'.top ≤ H.top ∨ H'.top + 2000 ≤ sp

/-- **what a routine written by hand does to memory** (`hb` = the heap's base): it runs out of room when the stack already lies in the heap, more
room never hurts, and new memory leaves 2,000 bytes free -/
structure HandRun where
  run : Nat → SemDX
  low : ∀ hb xs sp (H : Hp), sp < H.top → run hb xs sp H = .error .room
  mo : ∀ hb xs, MoX (run hb xs)
  keep : ∀ hb xs sp H r, run hb xs sp H = .ok r → Kept sp H r.2

/-- program-wide constants: κ, heap base, input, def start words, and the defs whose code is written by hand (none, but for `compileWith`) -/
structure PC where
  κ : Nat
  hb : Nat
  c29 : UInt64
  inp : Nat → UInt64
  T : Nat → Nat
  ov : Nat → Option HandRun := fun _ => none

def dA (ds : List DefA) (n : Nat) : DefA := ds.getD n ⟨0, 0, 0, 0, 0, .const 0⟩

/-- the depth a call needs (G5): its first argument word (a fuel loop's fuel) + 1 -/
def depthU : List UInt64 → Nat
  | n :: _ => n.toNat + 1
  | [] => 0

/-- the depth a call of `d` needs: a fuel loop's (only a loop's step arm self-calls), 0 for any other body -/
def depthUD (d : DefA) (xs : List UInt64) : Nat :=
  match d.body with
  | .loop _ _ => depthU xs
  | _ => 0

/-- the template context of def k: callees below k by `low`, def k itself (G5 self-calls, `call k`) by `self` -/
def scW (P : PC) (ds : List DefA) (k : Nat) (low : Nat → SemD) (self : SemD) : SC :=
  ⟨(dA ds k).npw, (dA ds k).nslots, P.κ, P.hb, P.c29, P.inp,
    fun n => if n < k then low n else if n = k then self else dflt, fun n => (dA ds n).npw, fun n => (dA ds n).nres,
    P.T, k + 1, (dA ds k).nres⟩

mutual
/-- def k's semantics: `semAtD` at the call's own depth, or the routine's -/
def semAt (P : PC) (ds : List DefA) (k : Nat) : SemD :=
  match P.ov k with
  | some g => oD (g.run P.hb)
  | none => fun xs => semAtD P ds k (depthUD (dA ds k) xs) xs
termination_by (k, 1, 0)
/-- def k's semantics with its self-calls answered at depth `j` (depth 0: `dflt`) -/
def semAtD (P : PC) (ds : List DefA) (k : Nat) : Nat → SemD
  | 0 => defS (dA ds k).npw (dA ds k).nslots
      (sv (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) dflt) (dA ds k).body)
  | j + 1 => defS (dA ds k).npw (dA ds k).nslots
      (sv (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) (dA ds k).body)
termination_by j => (k, 0, j)
end

/-- the template context of def k (the self entry at depth 0; the side conditions `OkV`, `wd`, `rd`, `tm` do not read
the callee semantics) -/
def scAt (P : PC) (ds : List DefA) (k : Nat) : SC :=
  scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) dflt

theorem semAt_eq (P : PC) (ds : List DefA) {k : Nat} (h : P.ov k = none) (xs : List UInt64) :
    semAt P ds k xs = semAtD P ds k (depthUD (dA ds k) xs) xs := by
  rw [semAt]; simp only [h]

theorem semAt_ov (P : PC) (ds : List DefA) {k : Nat} {g : HandRun} (h : P.ov k = some g) : semAt P ds k = oD (g.run P.hb) := by
  rw [semAt]; simp only [h]

theorem semAtD_zero (P : PC) (ds : List DefA) (k : Nat) :
    semAtD P ds k 0 = defS (dA ds k).npw (dA ds k).nslots (sv (scAt P ds k) (dA ds k).body) := by
  rw [semAtD]; rfl

theorem semAtD_succ (P : PC) (ds : List DefA) (k j : Nat) :
    semAtD P ds k (j + 1) = defS (dA ds k).npw (dA ds k).nslots
      (sv (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) (dA ds k).body) := by
  rw [semAtD]

/-- the per-def facts the node theorem needs -/
structure DefOK (P : PC) (ds : List DefA) (C : List J) (k : Nat) : Prop where
  p20 : (dA ds k).npw < 2 ^ 20
  pn : (dA ds k).npw ≤ (dA ds k).nslots
  ok : OkV (scAt P ds k) (dA ds k).body
  wd : wd (scAt P ds k) (dA ds k).body = (dA ds k).nres
  rd : ∀ j, rd (dA ds k).body j → j < (dA ds k).npw
  at_ : At C (P.T k) (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres)

end Templates
