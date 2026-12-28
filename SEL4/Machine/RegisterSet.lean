/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Machine/RegisterSet.lhs, Machine/RegisterSet/RISCV64.hs
-/

namespace SEL4

abbrev Word := UInt64

/-- Haskell's `shiftL`, `shiftR`: 0 from 64 on (Lean's `<<<` takes the count mod 64). -/
def shiftL (w : Word) (n : Nat) : Word := if n < 64 then w <<< n.toUInt64 else 0
def shiftR (w : Word) (n : Nat) : Word := if n < 64 then w >>> n.toUInt64 else 0
def bit (n : Nat) : Word := shiftL 1 n
def mask (n : Nat) : Word := bit n - 1
def testBit (w : Word) (n : Nat) : Bool := w &&& bit n != 0

/-- What a kernel pointer points to. Haskell writes the type itself, `PPtr TCB`; in Lean `TCB`, `Capability` and
`PPtr` would then be one mutual inductive type, only for a phantom. -/
inductive Obj where
  | TCB | Endpoint | Notification | CTE
deriving DecidableEq, Repr

structure PPtr (o : Obj) where
  fromPPtr : Word
deriving DecidableEq, Repr

structure CPtr where
  fromCPtr : Word
deriving DecidableEq, Repr

def nullPointer {o : Obj} : PPtr o := ⟨0⟩

inductive Register where
  | LR | SP | GP
  | S0 | S1 | S2 | S3 | S4 | S5 | S6 | S7 | S8 | S9 | S10 | S11
  | A0 | A1 | A2 | A3 | A4 | A5 | A6 | A7
  | T0 | T1 | T2 | T3 | T4 | T5 | T6 | TP
  | SCAUSE | SSTATUS | FaultIP | NextIP
deriving DecidableEq, Repr

open Register

def numRegisters : Nat := 35

def Register.index (r : Register) : Fin numRegisters := ⟨r.ctorIdx, by cases r <;> decide⟩

def capRegister : Register := A0
def msgInfoRegister : Register := A1
def msgRegisters : List Register := [A2, A3, A4, A5]
def badgeRegister : Register := A0
def exceptionMessage : List Register := [FaultIP, SP]
def syscallMessage : List Register := [FaultIP, SP, LR, A0, A1, A2, A3, A4, A5, A6]
def faultRegister : Register := FaultIP
def nextInstructionRegister : Register := NextIP
def sstatusSPIE : Word := 0x20

/-- User-level context: one word for each register. -/
structure UserContext where
  fromUC : Vector Word numRegisters
deriving Repr

abbrev UserMonad := StateM UserContext

def getRegister (r : Register) : UserMonad Word := do return (← get).fromUC[r.index]
def setRegister (r : Register) (w : Word) : UserMonad Unit := modify fun uc => ⟨uc.fromUC.set r.index w⟩
def getRestartPC : UserMonad Word := getRegister FaultIP
def setNextPC (w : Word) : UserMonad Unit := setRegister NextIP w

def newContext : UserContext := ⟨(Vector.replicate numRegisters 0).set SSTATUS.index sstatusSPIE⟩

end SEL4
