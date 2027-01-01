/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The decision. Nobody has to read this: `Box.box_promise` is about it. -/
import Box.Interface
namespace Box

def allowed : List Range → UInt64 → Bool
  | [], _ => false
  | r :: l, b => if r.first ≤ b ∧ b - r.first < r.count then true else allowed l b

/-- the 512 bytes at `address` lie in the program's memory -/
def inside (u : Setup) (address length : UInt64) : Bool :=
  if u.start ≤ address ∧ length ≤ u.length ∧ address - u.start ≤ u.length - length then true
  else false

def block (u : Setup) (c : Call) (rights : List Range) (act : UInt64 → UInt64 → Act) : Act :=
  if u.blocks ≤ c.a0 then .answer (errno 22)
  else if allowed rights c.a0 = false then .answer (errno 13)
  else if inside u c.a1 512 = false then .answer (errno 14)
  else act c.a0 (c.a1 - u.start)

def decideCall : Decide := fun u c =>
  if c.number = 93 then .stop
  else if c.number = 64 then
    if c.a0 ≠ 1 then .answer (errno 9)
    else if 512 < c.a2 then .answer (errno 22)
    else if inside u c.a1 c.a2 = false then .answer (errno 14)
    else .print (c.a1 - u.start) c.a2
  else if c.number = 0x10000 then block u c u.read .read
  else if c.number = 0x10001 then block u c u.write .write
  else .answer (errno 38)

end Box
