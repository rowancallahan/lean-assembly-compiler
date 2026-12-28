/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: the user programs of the two systems.
-/
import Sim.Machine

namespace Sim
open SEL4 Register

def sys (n : Int) : Prog := [.li A7 n, .ecall]
def putChar (r : Register) : Prog := [.addi A0 r 0] ++ sys (-9)
def info (label : Int) (len : Int) : Instr := .li A1 (label * 4096 + len)

/-- Doubles the first word of each message; prints the badge as a letter. -/
def server : Prog :=
  let start := [.li A0 1] ++ sys (-5)
  let loop := [.addi T1 A0 64, .add A2 A2 A2] ++ putChar T1 ++ [.li A0 1, info 0 1] ++ sys (-2)
  start ++ loop ++ [.j (-loop.length)]

/-- Call 1 (endpoint), 3 (empty slot), 1 without the right to receive, signal 2, call 0x51 (no such address). -/
def client1 : Prog :=
  [.li A0 1, info 0 1, .li A2 21] ++ sys (-1) ++ putChar A2
  ++ [.li A0 3, info 0 1] ++ sys (-1) ++ sys (-7)
  ++ [.li A0 2] ++ sys (-3) ++ sys (-7)
  ++ [.li A0 0x51, info 0 0] ++ sys (-1) ++ [.j 0]

/-- The same endpoint through two CNodes; then waits for the notification; then receives without the right. -/
def client2 : Prog :=
  [.li A0 0x12, info 0 1, .li A2 33] ++ sys (-1) ++ putChar A2
  ++ [.li A0 0x13] ++ sys (-5) ++ [.addi T0 A0 48] ++ putChar T0
  ++ [.li A0 0x12, info 0 1, .li A2 40] ++ sys (-1) ++ putChar A2
  ++ [.li A0 0x12] ++ sys (-5) ++ [.j 0]

/-- Prints "F" for each fault message and never replies. -/
def handler : Prog :=
  let loop := [.li A0 1] ++ sys (-5) ++ [.li T0 70] ++ putChar T0
  loop ++ [.j (-loop.length)]

def idle : Prog := [.j 0]
def ipcPrograms : List Prog := [idle, server, client1, client2, handler]

def spinner (n : Int) : Prog := [.li T0 0, .addi T0 T0 n, .j (-1)]
def spinPrograms : List Prog := [idle, spinner 1, spinner 2, spinner 3]

end Sim
