/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/API/Types.lhs, Config.lhs
-/
import SEL4.Machine.RegisterSet

namespace SEL4

abbrev Domain := UInt8
abbrev Priority := UInt8

def numPriorities : Nat := 256
def numDomains : Nat := 1
def timeSlice : Nat := 5
def wordRadix : Nat := 6
def wordBits : Nat := 64

structure CapRights where
  capAllowWrite : Bool
  capAllowRead : Bool
  capAllowGrant : Bool
  capAllowGrantReply : Bool
deriving DecidableEq, Repr

structure MessageInfo where
  msgLength : Word
  msgExtraCaps : Word
  msgCapsUnwrapped : Word
  msgLabel : Word
deriving DecidableEq, Repr

def msgLengthBits : Nat := 7
def msgMaxLength : Word := 120
def msgExtraCapBits : Nat := 2
def msgMaxExtraCaps : Nat := 3
def msgLabelBits : Nat := 52
def msgOtherBits : Nat := msgLengthBits + msgExtraCapBits + msgMaxExtraCaps

def messageInfoFromWord (w : Word) : MessageInfo :=
  let msgLen := w &&& mask msgLengthBits
  { msgLength := if msgLen > msgMaxLength then msgMaxLength else msgLen
    msgExtraCaps := shiftR w msgLengthBits &&& mask msgExtraCapBits
    msgCapsUnwrapped := shiftR w (msgLengthBits + msgExtraCapBits) &&& mask msgMaxExtraCaps
    msgLabel := shiftR w msgOtherBits &&& mask msgLabelBits }

def wordFromMessageInfo (mi : MessageInfo) : Word :=
  shiftL mi.msgLabel msgOtherBits ||| shiftL mi.msgExtraCaps msgLengthBits
    ||| shiftL mi.msgCapsUnwrapped (msgLengthBits + msgExtraCapBits) ||| mi.msgLength

end SEL4
