-- SPDX-License-Identifier: GPL-2.0-only
import Header
import Text_seal
import Same
import Grow
/-! # The machine code of `seal.lean`: AES-256-XTS from the standard down to the bytes that run
For any correct compiler and any machine, as nano's theorem has them (`CompileCorrectLoaded`). Coded86.lean: nano's compiler, on x86-64 -/
set_option autoImplicit false
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
same NanoUser Seal m
/-- code for the text of `seal.lean` computes `Seal.m` -/
theorem code_computes : Trial.CodeComputesLoaded NanoUser.nano.src Seal.m := NanoUser.m.same ▸ NanoUser.nano.correct_loaded_if_read NanoUser.nano.reads
/-! ## No list gets over nano's limit: a `Buf` of 912 numbers, and 512 bytes -/
/-- one whose result is its last argument, with other numbers in it; one that only reads that -/
def s (n : Nat) : Grow.F × Grow.F := ((0, List.replicate (n - 1) 0 ++ [1]), (0, List.replicate (n - 1) 0 ++ [1]))
def r (n : Nat) : Grow.F × Grow.F := ((0, List.replicate n 0), (0, List.replicate (n - 1) 0 ++ [1]))
open Grow in def sizes : Grow.Table := [("mul", s 5), ("sqr", s 4), ("inv", s 2), ("sub", s 2), ("unsub", s 2), ("rows", w 2), ("unrows", w 2), ("next", w 2), ("second", w 2), ("shift", s 2), ("unshift", s 2), ("mix", s 2), ("premix", s 2), ("key", s 5), ("forth", s 4), ("back", s 4), ("all", s 3), ("into", s 6), ("empty", s 2), ("from'", r 5), ("sbox", s 4), ("side", s 3), ("one", w 1), ("round", w 2), ("grow", s 4), ("copy", s 5), ("plane", r 6), ("planes", s 4), ("expand", s 3), ("number", s 4), ("first", s 4), ("carry", r 3), ("double", s 4), ("take", s 5), ("give", ((0, [1, 0, 0, 0, 0, 1]), (0, [1, 0, 0, 0, 1, 1]))), ("groups", ((0, [64, 0, 0, 0, 0, 1]), (0, [64, 0, 0, 0, 1, 1]))), ("zeros", ((1, [1, 0, 1]), (2, [1, 0, 1]))), ("any", ((0, [0, 0, 0, 0, 1]), (0, [0, 0, 1, 0, 0]))), ("tell", ((0, [1, 0, 0, 0, 1]), (0, [1, 0, 1, 0, 1]))), ("look", ((100, [0, 0]), (200, [0, 1]))), ("m", ((600, [0]), (1700, [0])))]
open Grow in theorem seal_fits (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : ExprSpec.NoCap NanoUser.nano.src x := by room sizes x hx
/-! ## The two together -/
section
variable {machine : Machine} {executable writable : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA}
/-- `code` is started on `input` as nano's theorem asks: input, code and memory lie where the call says, and there is enough of it -/
structure Started (machine : Machine) (executable writable : machine.State → Nat → Prop) (code : CompiledA) (input : List UInt8) (start : machine.State) (call : Call) : Prop where
  started : StartCorrect machine start call code.code input
  mapped : LoaderMaps executable writable start call code.code
  memory : memoryNeeded code input ≤ call.workLength
  room : 512 ≤ call.outputLength
/-- **the machine code encrypts and decrypts as the standards say**: it comes to its end, and the output is `Xts.encrypt k n p` or `Xts.decrypt k n p` -/
theorem machine_seals (correct : CompileCorrectLoaded machine executable writable compile) {code : CompiledA} (compiled : compile (SrcC.mk NanoUser.nano.src) = some code)
    (e : UInt8) (e2 : e ≠ 2) {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512) {start : machine.State} {call : Call} (at' : Started machine executable writable code (Seal.input e k n p) start call) :
    ∃ (finish : machine.State), Finishes machine start call (if e = 0 then Xts.encrypt k n p else Xts.decrypt k n p) finish := by
  have q := code_computes machine executable writable compile correct code (Seal.input e k n p) start call
  have l : (Seal.input e k n p).length = 80 + p.length := (Seal.at_input e hk n p).2.2.2.2
  rw [Seal.seal_is e e2 hk hn hp small] at q
  refine q ⟨compiled, seal_fits _ (by omega), at'.started, at'.mapped, at'.memory, Nat.le_trans ?_ at'.room⟩
  split
  · rw [Xts.encrypt_length k n p (by omega)]; exact small
  · rw [Xts.decrypt, Xts.pieces_length]; omega
/-- **there and back**: the machine code, started a second time on what the first run gave, gives the content that was encrypted. For every key, every number of a block, every content -/
theorem machine_round_trip (correct : CompileCorrectLoaded machine executable writable compile) {code : CompiledA} (compiled : compile (SrcC.mk NanoUser.nano.src) = some code)
    {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512) {start : machine.State} {call : Call} (first : Started machine executable writable code (Seal.input 0 k n p) start call) :
    ∃ (c : List UInt8) (finish : machine.State), (Finishes machine start call c finish) ∧ (c = Xts.encrypt k n p) ∧
      (∀ {start' : machine.State} {call' : Call}, Started machine executable writable code (Seal.input 1 k n c) start' call' → ∃ (finish' : machine.State), Finishes machine start' call' p finish') := by
  obtain ⟨f, h⟩ := machine_seals correct compiled 0 (by decide) hk hn hp small first
  refine ⟨_, f, h, rfl, fun {s' c'} second => ?_⟩
  have l : (Xts.encrypt k n p).length = p.length := Xts.encrypt_length k n p (by omega)
  obtain ⟨f', h'⟩ := machine_seals correct compiled 1 (by decide) hk hn (by rw [show (if (0 : UInt8) = 0 then Xts.encrypt k n p else Xts.decrypt k n p) = Xts.encrypt k n p from rfl, l]; exact hp) (by rw [show (if (0 : UInt8) = 0 then Xts.encrypt k n p else Xts.decrypt k n p) = Xts.encrypt k n p from rfl, l]; exact small) second
  refine ⟨f', ?_⟩
  rw [show (if (1 : UInt8) = 0 then Xts.encrypt k n _ else Xts.decrypt k n (if (0 : UInt8) = 0 then Xts.encrypt k n p else Xts.decrypt k n p)) = p from Xts.decrypt_encrypt k n p (by omega)] at h'; exact h'
/-- **the machine code opens the header**: its first run gives the key that password and salt make, its second run on that key and the header gives `Header.answer`: a 1 and the disk key exactly if the line is accepted, else a 0. A line that cannot be a password gets no run: `Header.ask` -/
theorem machine_opens (correct : CompileCorrectLoaded machine executable writable compile) {code : CompiledA} (compiled : compile (SrcC.mk NanoUser.nano.src) = some code) {h line : List UInt8} (hh : h.length = 512) (hl : Header.Fine line)
    {start : machine.State} {call : Call} (first : Started machine executable writable code (Seal.input 0 (Header.full line ++ Header.salt h) 0 (List.replicate 64 0)) start call) :
    ∃ (d : List UInt8) (finish : machine.State), (Finishes machine start call d finish) ∧ (∀ {start' : machine.State} {call' : Call}, Started machine executable writable code (Seal.input 2 d 0 (Header.body h)) start' call' → ∃ (finish' : machine.State), Finishes machine start' call' (Header.answer h line) finish') := by
  have ks : (Header.full line ++ Header.salt h).length = 64 := Header.key_length hl.2.1 (by simp [Header.salt, hh])
  have l0 : (Seal.input 0 (Header.full line ++ Header.salt h) 0 (List.replicate 64 0)).length ≤ 2 ^ 20 := by rw [(Seal.at_input 0 ks 0 _).2.2.2.2, List.length_replicate]; decide
  have q := code_computes machine executable writable compile correct code (Seal.input 0 (Header.full line ++ Header.salt h) 0 (List.replicate 64 0)) start call
  rw [Header.first_run hh hl] at q
  obtain ⟨f, r⟩ := q ⟨compiled, seal_fits _ l0, first.started, first.mapped, first.memory, Nat.le_trans (by rw [Header.derive_length]; decide) first.room⟩
  refine ⟨_, f, r, fun {s' c'} second => ?_⟩
  have q := code_computes machine executable writable compile correct code (Seal.input 2 (Header.derive (Header.salt h) line) 0 (Header.body h)) s' c'
  rw [Header.second_run hh hl] at q
  have b : (Header.body h).length = 448 := by simp [Header.body, hh]
  have l2 : (Seal.input 2 (Header.derive (Header.salt h) line) 0 (Header.body h)).length ≤ 2 ^ 20 := by rw [(Seal.at_input 2 (Header.derive_length _ _) 0 _).2.2.2.2, b]; decide
  refine q ⟨compiled, seal_fits _ l2, second.started, second.mapped, second.memory, Nat.le_trans ?_ second.room⟩
  unfold Header.answer Header.opened; split
  · rename_i o; split at o
    · cases o; simp only [List.length_cons, List.length_take]; omega
    · cases o
  · decide
end
#print axioms machine_seals
#print axioms machine_round_trip
#print axioms machine_opens
