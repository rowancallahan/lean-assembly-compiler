/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The encoding of each word of `decide` as nano's step lemmas write it. -/
import Link.Dec
import Nano.Run.RvTarget

set_option maxRecDepth 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted
open Proven.G
open Proven (wB wJ)

def fin (b : BitVec 5) : Fin 32 := b.toFin
def rdN (w : BitVec 32) : Fin 32 := fin (w.extractLsb' 7 5)
def rs1N (w : BitVec 32) : Fin 32 := fin (w.extractLsb' 15 5)
def rs2N (w : BitVec 32) : Fin 32 := fin (w.extractLsb' 20 5)
def op (w : BitVec 32) : BitVec 7 := w.extractLsb' 0 7
def f3 (w : BitVec 32) : BitVec 3 := w.extractLsb' 12 3
def f7 (w : BitVec 32) : BitVec 7 := w.extractLsb' 25 7
def brO (w : BitVec 32) : BitVec 12 := (immB w).extractLsb' 1 12
def jalO (w : BitVec 32) : BitVec 20 := (immJ w).extractLsb' 1 20

/-- the word is the encoding that nano's step lemma speaks of -/
def shape (w : BitVec 32) : Bool :=
  isRVC (w.setWidth 16) == false &&
  if op w = 0x13#7 then
    (f3 w == 0#3 && w == Proven.encI 0 (immI w).toNat (rdN w) (rs1N w)) ||
    (f3 w == 1#3 && w == Proven.encI 1 (0 <<< 6 ||| (w.extractLsb' 20 6).toNat) (rdN w) (rs1N w)) ||
    (f3 w == 5#3 && w == Proven.encI 5 (0 <<< 6 ||| (w.extractLsb' 20 6).toNat) (rdN w) (rs1N w))
  else if op w = 0x33#7 then
    (f7 w == 1#7 && w == Proven.encR 1 0 (rdN w) (rs1N w) (rs2N w)) ||
    (f7 w == 0#7 && f3 w == 0#3 && rdN w != 0 && w == Proven.encR 0 0 (rdN w) (rs1N w) (rs2N w)) ||
    (f7 w == 32#7 && w == Proven.encR 0x20 0 (rdN w) (rs1N w) (rs2N w)) ||
    (f7 w == 0#7 && f3 w == 1#3 && w == Proven.encR 0 1 (rdN w) (rs1N w) (rs2N w)) ||
    (f7 w == 0#7 && f3 w == 5#3 && w == Proven.encR 0 5 (rdN w) (rs1N w) (rs2N w))
  else if op w = 0x23#7 then
    (f3 w == 0#3 && w == encS 0 (immS w) (rs2N w) (rs1N w)) ||
    (f3 w == 3#3 && w == encS 3 (immS w) (rs2N w) (rs1N w))
  else if op w = 0x03#7 then
    (f3 w == 3#3 && w == encL 3 (immI w) (rdN w) (rs1N w)) ||
    (f3 w == 4#3 && w == encL 4 (immI w) (rdN w) (rs1N w))
  else if op w = 0x63#7 then
    (immB w).toNat % 4 == 0 &&
    (f3 w == 0#3 || f3 w == 1#3 || f3 w == 6#3 || f3 w == 7#3) &&
    w == wB (f3 w) (.ofFin (rs1N w)) (.ofFin (rs2N w)) (brO w)
  else if op w = 0x6f#7 then
    (immJ w).toNat % 4 == 0 && w == wJ (.ofFin (rdN w)) (jalO w)
  else if op w = 0x67#7 then
    w == BitVec.ofNat 32 ((immI w).toNat <<< 20 ||| (rs1N w).val <<< 15 ||| (rdN w).val <<< 7 ||| 0x67)
  else false

end Link
