-- SPDX-License-Identifier: GPL-2.0-only
import BaseCode
/-! # One command on the files, as machine code: which operation is meant (`wanted` in spec/Wanted.lean), and what `strikes'` in spec/Strikes.lean says
In the language of start/base.lean, so only instructions that nano's decoder for Kraken knows. It lies at `AT` in each program of run.S that changes files; two instructions of run.S begin the process, put the number of the command into r10 and jump to the first byte here; run.S gets back a number at `STOP`.
It leaves this code at three places only, with `jr`: to the nano program `change`; to two instructions of run.S, `int 0x80` and `jmp r15` (the request in rax, what it is about in rdi and rsi; it changes rax only); and to the end. It has no stack.
`lean --run` writes the bytes. -/
namespace Rounds
open Code
def AT : Nat := 0x80001000
def OUTPUT : Nat := 0x82000000     -- of the nano program
def INPUT : Nat := 0x82400000      -- at most 1 MiB
def FULL : Nat := 0x100000
def ONE : Nat := 0x82600000        -- one block
def NEW : Nat := 0x82700000        -- the content
def NAMES : Nat := 0x82900000      -- how many in one byte, then the names, 11 bytes each; for `rename` the new one behind them
def V : Nat := 0x82F00000          -- numbers of 8 bytes: 0 the first block of the workspace, 8 how many it has, 16 the length of the content, 48 the length of the words, 64 1 as soon as a block was written, 80 where `int 0x80` is, 88 where `change` is, 96 where to go at the end, 104 the operation. 16 is the 0 of `sys` until a content is there
def GATE : Nat := 0x80000010       -- in run.S, always at these places: `int 0x80` and `jmp r15`; where to go at the end; and the nano program `change`
def STOP : Nat := 0x80000018
def NANO : Nat := 0x80002000
def TYPED : Nat := 0x81000000      -- from `sys`, read only: the words
def RIGHTS : Nat := 0x801FF100     -- from `sys`, read only: how many spaces to read, how many to write, 8 spaces to read, 8 to write
def WORK : Nat := 0x88000000
def TOP : Nat := 0x8AC00000
/-! labels. At the end r8 is 0: done, 1 to 6: the reason of the nano program, 7: its output makes no sense, 8: too long, 9: the system answered rax, and not 0, to request r2, 10 to 14: `Unclear` in spec/Wanted.lean, 15: the disk does not say when a block is written -/
def round := 1
def back := 2
def record := 3
def ask := 4
def fill := 5
def copy := 6
def no := 7
def broken := 8
def long := 9
def ended := 10
def read := 11
def write := 12
def fresh := 13
def flush := 14
def over := 15
def both := 16
def load := 17
def got := 18
def begin := 40
def minus1 : Nat := 0xFFFFFFFF
def code : List Ins := List.flatten [
  -- a process begins: r10 is the number of the command, r7 and r6 are where the typed words are and how long they are, a 0 behind each. The three places, the length and the workspace, the first space to write, go to V. If there is none, the system refuses each request
  [.num 3 V, .num 0 GATE, .st 3 80 0, .num 0 NANO, .st 3 88 0, .num 0 STOP, .st 3 96 0, .st 3 48 6, .num 2 RIGHTS, .ld 0 2 144, .st 3 0 0, .ld 0 2 152, .st 3 8 0],
  -- the number, and behind it the words, to INPUT
  [.lab 48, .cmpi 6 (FULL - 1), .jcc atLeast long, .num 1 INPUT, .stb 1 0 10, .mov 1 6, .mov 6 7, .num 7 (INPUT + 1), .adr 15 46, .jmp copy, .lab 46, .num 1 INPUT, .mov 6 7, .sub 6 1],
  -- what is wanted? The nano program says it, for the words at INPUT, r6 bytes
  [.lab 47, .num 3 V, .num 7 INPUT, .num 2 WORK, .num 4 TOP, .num 8 OUTPUT, .adr 15 41, .ld 1 3 88, .jr 1, .even],
  -- its answer: a number, r10; how many bytes the names have, they; the content up to r14
  [.lab 41, .num 3 V, .cmpi 7 2, .jcc atLeast long, .num 5 OUTPUT, .mov 14 5, .add 14 6, .ld 10 5 0, .mov 1 10], low 10, [.shr 1 32, .mov 8 10, .cmpi 10 8, .jcc atLeast ended],
  [.lea 6 5 8, .num 7 NAMES, .adr 15 42, .jmp copy, .lab 42, .num 8 0, .cmpi 10 7, .jcc unequal 49],
  -- 7: only names were asked for. For `cp`, 26, it is the first file: it is read (6), and nothing is written
  [.num 7 INPUT, .ldb 1 7 0, .cmpi 1 26, .jcc unequal ended, .num 10 6, .st 3 104 10, .jmp begin],
  [.lab 49, .cmpi 10 6, .jcc unequal 43, .num 10 0, .jmp 44],
  [.lab 43, .mov 1 14, .sub 1 6, .st 3 16 1, .num 7 NEW, .adr 15 44, .jmp copy],
  -- before anything is written: does this disk say when a block is really there?
  [.lab 44, .st 3 104 10, .num 2 5, .mov 0 2, .adr 15 45, .ld 1 3 80, .jr 1, .lab 45, .num 8 15, .cmpi 0 0, .jcc unequal ended],
  -- the first state: 64 numbers of 4 bytes, then the names
  [.lab begin, .num 3 V, .num 7 INPUT, .num 2 (INPUT + 256), .num 0 0, .lab 20, .st 7 0 0, .lea 7 7 8, .cmp 7 2, .jcc below 20, .num 7 INPUT],
  [.ld 0 3 8, .mov 1 0, .shr 1 32, .cmpi 1 0, .jcc unequal long, .shl 0 32, .st 7 0 0],      -- 1: the blocks
  [.ld 0 3 16, .mov 1 0, .shr 1 32, .cmpi 1 0, .jcc unequal long, .num 6 NAMES, .ldb 9 6 0, .mov 1 9, .shl 1 32, .or 1 0, .st 7 8 1],      -- 2: the length of the content, 3: how many names
  [.ld 10 3 104, .mov 0 10, .shl 0 32, .st 7 184 0],      -- 47: the operation
  [.num 1 11, .mul 1 9, .cmpi 10 3, .jcc unequal 21, .lea 1 1 11, .lab 21, .lea 6 6 1, .lea 7 7 256, .adr 15 22, .jmp copy, .lab 22, .mov 12 7],
  -- a round: the input ends at r12
  [.lab round, .num 3 V, .num 7 INPUT, .mov 6 12, .sub 6 7, .num 2 WORK, .num 4 TOP, .num 8 OUTPUT, .adr 15 back, .ld 1 3 88, .jr 1, .even],
  -- its output: the length of the state, the state, which is the next input; then the records, r5 to r14
  [.lab back, .num 3 V, .cmpi 7 2, .jcc atLeast long, .num 5 OUTPUT, .mov 14 5, .add 14 6, .ld 1 5 0], low 1, [.cmpi 1 (FULL + 1), .jcc atLeast broken, .lea 6 5 4, .mov 5 6, .add 5 1, .cmp 14 5, .jcc below broken],
  [.num 7 INPUT, .adr 15 23, .jmp copy, .lab 23, .mov 12 7],
  -- the next record: r8 a, r9 b, r10 c, r11 the kind
  [.lab record, .cmp 5 14, .jcc equal round, .lea 0 5 16, .cmp 14 0, .jcc below broken, .ld 8 5 0, .mov 9 8], low 8, [.shr 9 32, .ld 10 5 8, .mov 11 10], low 10, [.shr 11 32, .mov 5 0],
  [.cmpi 11 1, .jcc equal read, .cmpi 11 2, .jcc equal write, .cmpi 11 3, .jcc equal fresh, .cmpi 11 4, .jcc equal flush, .cmpi 11 5, .jcc equal over, .cmpi 11 6, .jcc equal both, .cmpi 11 7, .jcc equal load, .cmpi 11 8, .jcc equal got, .jmp broken],
  -- 1: block a goes behind the state
  [.lab read, .num 0 (INPUT + FULL - 512 + 1), .cmp 12 0, .jcc atLeast broken, .mov 6 12, .num 2 1, .adr 13 24, .jmp ask, .lab 24, .lea 12 12 512, .jmp record],
  -- 2: block a, its bytes follow
  [.lab write, .lea 1 5 512, .cmp 14 1, .jcc below broken, .mov 6 5, .mov 5 1, .num 2 2, .adr 13 25, .jmp ask, .lab 25, .num 1 1, .st 3 64 1, .jmp record],
  -- 3: block a from byte b of the content on
  [.lab fresh, .mov 11 9, .num 10 0, .jmp fill],
  -- 6: block a: c bytes of block b, then the content from its beginning
  [.lab both, .cmpi 10 513, .jcc atLeast broken, .mov 11 8, .mov 8 9, .mov 9 11, .num 6 ONE, .num 2 1, .adr 13 26, .jmp ask, .lab 26, .mov 8 9, .num 11 0],
  -- ONE from byte r10 on gets the content from r11 on, and zeros behind its end; then it is block r8
  [.lab fill, .num 7 ONE, .add 7 10, .num 1 512, .sub 1 10, .ld 2 3 16, .num 6 NEW, .add 6 11],
  [.lab 27, .cmpi 1 0, .jcc equal 29, .num 0 0, .cmp 11 2, .jcc atLeast 28, .ldb 0 6 0, .lab 28, .stb 7 0 0, .lea 6 6 1, .lea 7 7 1, .lea 11 11 1, .lea 1 1 minus1, .jmp 27],
  [.lab 29, .num 6 ONE, .num 2 2, .adr 13 25, .jmp ask],
  -- 7: block a goes behind the content
  [.lab load, .ld 6 3 16, .cmpi 6 (0x200000 - 512 + 1), .jcc atLeast broken, .num 0 NEW, .add 6 0, .num 2 1, .adr 13 50, .jmp ask, .lab 50, .ld 0 3 16, .lea 0 0 512, .st 3 16 0, .jmp record],
  -- 8: the first file of `cp` is read, a bytes; now the second name (23), from the typed words on
  [.lab got, .ld 0 3 16, .cmp 0 8, .jcc below broken, .st 3 16 8, .num 10 23, .ld 6 3 48, .num 7 TYPED, .jmp 48],
  -- 4
  [.lab flush, .num 2 5, .mov 0 2, .adr 15 30, .ld 1 3 80, .jr 1, .lab 30, .cmpi 0 0, .jcc equal record, .jmp no],
  -- 5: a is 0, or the number of the reason
  [.lab over, .cmpi 8 7, .jcc below ended, .lab broken, .num 8 7, .jmp ended, .lab long, .num 8 8, .jmp ended, .lab no, .num 8 9],
  [.lab ended, .ld 1 3 96, .jr 1],
  -- request r2, block r8 of the workspace, to or from r6; then on at r13
  [.lab ask, .ld 1 3 8, .cmp 8 1, .jcc atLeast broken, .ld 7 3 0, .add 7 8, .mov 0 2, .adr 15 31, .ld 1 3 80, .jr 1, .lab 31, .cmpi 0 0, .jcc unequal no, .jr 13],
  -- r1 bytes from r6 to r7, one by one; then on at r15
  [.lab copy, .cmpi 1 0, .jcc equal 32, .ldb 0 6 0, .stb 7 0 0, .lea 6 6 1, .lea 7 7 1, .lea 1 1 minus1, .jmp copy, .lab 32, .jr 15]]
/-- the bytes, for the place `AT` -/
def bytes (l : List Ins) : List UInt8 := let ps := places AT l; let ls := labels ps; ps.flatMap fun (p, i) => i.bytes (fun n => (ls.lookup n).getD 0) p
end Rounds
def main : IO Unit := do
  let l := Rounds.code; let ls := Code.labels (Code.places Rounds.AT l)
  assert! (ls.map (·.1)).eraseDups.length == ls.length && l.all fun | .jcc _ n | .jmp n | .adr _ n => (ls.lookup n).isSome | _ => true      -- each label once, and none is missing
  (← IO.getStdout).write ⟨(Rounds.bytes l).toArray⟩
