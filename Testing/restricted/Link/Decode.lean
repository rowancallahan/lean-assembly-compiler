/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The instruction that a word is, by its fields. `Link/Dec.lean` checks against the model that
every word of `decide` decodes to this. -/
import Restricted.KernelOps

set_option maxRecDepth 100000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted

def rdF (w : BitVec 32) : regidx := .Regidx (w.extractLsb' 7 5)
def rs1F (w : BitVec 32) : regidx := .Regidx (w.extractLsb' 15 5)
def rs2F (w : BitVec 32) : regidx := .Regidx (w.extractLsb' 20 5)
def immI (w : BitVec 32) : BitVec 12 := w.extractLsb' 20 12
def immS (w : BitVec 32) : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
def immB (w : BitVec 32) : BitVec 13 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ 0#1
def immJ (w : BitVec 32) : BitVec 21 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ 0#1

def branchOp (f3 : BitVec 3) : bop :=
  if f3 = 0#3 then .BEQ else if f3 = 1#3 then .BNE else if f3 = 4#3 then .BLT
  else if f3 = 5#3 then .BGE else if f3 = 6#3 then .BLTU else .BGEU

def decodeW (w : BitVec 32) : instruction :=
  let op := w.extractLsb' 0 7
  let f3 := w.extractLsb' 12 3
  let f7 := w.extractLsb' 25 7
  if op = 0x13#7 then
    if f3 = 0#3 then .Make_instruction_I (.ITYPE (immI w, rs1F w, rdF w, .ADDI))
    else if f3 = 1#3 then .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SLLI))
    else .Make_instruction_S (.SHIFTIOP (w.extractLsb' 20 6, rs1F w, rdF w, .SRLI))
  else if op = 0x23#7 then
    .Make_instruction_S (.STORE (immS w, rs2F w, rs1F w, if f3 = 0#3 then 1 else 8))
  else if op = 0x03#7 then
    if f3 = 3#3 then .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, false, 8))
    else .Make_instruction_L (.LOAD (immI w, rs1F w, rdF w, true, 1))
  else if op = 0x33#7 then
    if f7 = 1#7 then .Make_instruction_M (.MUL (rs2F w, rs1F w, rdF w, ⟨.Low, .Signed, .Signed⟩))
    else .Make_instruction_R (.RTYPE (rs2F w, rs1F w, rdF w,
      if f7 = 32#7 then .SUB else if f3 = 0#3 then .ADD else if f3 = 1#3 then .SLL else .SRL))
  else if op = 0x63#7 then .Make_instruction_B (.BTYPE (immB w, rs2F w, rs1F w, branchOp f3))
  else if op = 0x6f#7 then .Make_instruction_J (.JAL (immJ w, rdF w))
  else .Make_instruction_J (.JALR (immI w, rs1F w, rdF w))

/-- the model decodes `w` to `decodeW w` -/
def Decodes (w : BitVec 32) : Prop :=
  ∀ u, Mach u 0x0000000A00000000#64 → ext_decode w u = .ok (decodeW w) u

end Link
