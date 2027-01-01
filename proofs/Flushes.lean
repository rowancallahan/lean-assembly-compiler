-- SPDX-License-Identifier: GPL-2.0-only
import Pressed
/-! # Record 14: all that was written to a disk is to be on it
The machine code between the twenty calls of the firmware (`Sites`, Disks.lean): whatever the calls give, it ends at the head of the loop with an answer, or the machine stops; no block changes; and the command that goes to the disk is one to flush. That a disk which says 0 has flushed is not said here. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal low)
open Code (vars real gate peek ask handle device sure kindOf bulk X NAMES)
variable [P : Progs] [F : Firm] [S : Scope] [Z : Hist]
def part_flush : List Ins := List.flatten [[.st 11 184 8, .num 0 0, .num 3 (Code.V + X), .num 2 (Code.V + X + 1536), .lab 240]]
theorem from_flush : behind Code.flush = part_flush ++ behind 240 := by decide +kernel
def part_240 : List Ins := List.flatten [[.st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 240], handle, [.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 0), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 241, .ld 14 11 32]]
theorem from_240 : behind 240 = part_240 ++ (.jr 14 :: (.lab 241 :: behind 241)) := by decide +kernel
def part_241 : List Ins := List.flatten [vars, [.cmpi 0 0, .jcc equal Code.block], [.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 1), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 242, .ld 14 11 32]]
theorem from_241 : behind 241 = part_241 ++ (.jr 14 :: (.lab 242 :: behind 242)) := by decide +kernel
def part_242 : List Ins := List.flatten [vars, sure, [.ld 2 11 X, .st 11 (X + 16) 2], real 1 (Code.V + X + 64), [.num 8 48, .ld 0 11 48], [.adr 15 243, .ld 14 11 32]]
theorem from_242 : behind 242 = part_242 ++ (.jr 14 :: (.lab 243 :: behind 243)) := by decide +kernel
def part_243 : List Ins := List.flatten [vars, [.ld 0 11 (X + 64)], kindOf 0x4a4d5d3f3ab14680 Code.block, kindOf 0x45af4abc9e498932 Code.ata, kindOf 0x41d9ea3608f74baa Code.scsi, kindOf 0x47b5c11acb871572 Code.usb, [.jmp Code.sad]]
theorem from_243 : behind 243 = part_243 ++ (behind 243).drop part_243.length := by decide +kernel
def part_block : List Ins := List.flatten [[.ld 8 11 184, .num 1 0, .num 2 0], device, [.ld 0 3 32], [.adr 15 217, .ld 14 11 32]]
theorem from_block : behind Code.block = part_block ++ (.jr 14 :: (.lab 217 :: behind 217)) := by decide +kernel
def part_217 : List Ins := List.flatten [vars, sure, [.jmp Code.glad]]
theorem from_217 : behind 217 = part_217 ++ (behind 217).drop part_217.length := by decide +kernel
def part_ata : List Ins := List.flatten [[.ld 1 11 (X + 16)], real 2 (Code.V + X + 24), real 8 (Code.V + X + 32), [.ld 0 11 (X + 64 + 40)], [.adr 15 244, .ld 14 11 32]]
theorem from_ata : behind Code.ata = part_ata ++ (.jr 14 :: (.lab 244 :: behind 244)) := by decide +kernel
def part_244 : List Ins := List.flatten [vars, sure, [.num 0 512, .st 11 (X + 40) 0, .ld 1 11 (X + 16)], real 2 (Code.V + X + 1024), real 8 (Code.V + X + 40), [.ld 0 11 (X + 64 + 24)], [.adr 15 245, .ld 14 11 32]]
theorem from_244 : behind 244 = part_244 ++ (.jr 14 :: (.lab 245 :: behind 245)) := by decide +kernel
def part_245 : List Ins := List.flatten [vars, sure, [.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 2), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 246, .ld 14 11 32]]
theorem from_245 : behind 245 = part_245 ++ (.jr 14 :: (.lab 246 :: behind 246)) := by decide +kernel
def part_246 : List Ins := List.flatten [vars, sure, [.ld 0 11 X, .st 11 (X + 48) 0], real 1 (NAMES + 48), real 2 (Code.V + X + 48), real 8 (Code.V + X + 8), [.ld 0 11 (0x1000 + 184)], [.adr 15 247, .ld 14 11 32]]
theorem from_246 : behind 246 = part_246 ++ (.jr 14 :: (.lab 247 :: behind 247)) := by decide +kernel
def part_247 : List Ins := List.flatten [vars, sure, [.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 3), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 248, .ld 14 11 32]]
theorem from_247 : behind 247 = part_247 ++ (.jr 14 :: (.lab 248 :: behind 248)) := by decide +kernel
def part_248 : List Ins := List.flatten [vars, sure, [.ld 2 11 X], real 1 (Code.V + X + 128), [.num 8 16, .ld 0 11 48], [.adr 15 249, .ld 14 11 32]]
theorem from_248 : behind 248 = part_248 ++ (.jr 14 :: (.lab 249 :: behind 249)) := by decide +kernel
def part_249 : List Ins := List.flatten [vars, real 1 (Code.V + X + 384), [.st 11 (X + 256) 1], real 1 (Code.V + X + 512), [.st 11 (X + 264) 1, .num 0 300000000, .st 11 (X + 272) 0, .num 0 2, .st 11 (X + 304) 0], [.ldb 0 11 (X + 1024 + 167), .shr 0 5, .num 1 1, .and 0 1, .mov 1 0, .add 0 1, .add 0 1, .lea 0 0 0xE7, .stb 11 (X + 514) 0], [.ld 0 11 (X + 32)], low 0, [.cmpi 0 0xFFFF, .jcc unequal 250, .num 0 0, .lab 250]]
theorem from_249 : behind 249 = part_249 ++ behind 250 := by decide +kernel
def part_250 : List Ins := List.flatten [[.shl 0 4, .lea 0 0 0xE0, .stb 11 (X + 519) 0], real 9 (Code.V + X + 256), [.num 10 0, .ld 1 11 X, .ld 2 11 (X + 24), .ld 8 11 (X + 32)], low 2, low 8, [.ld 0 11 (X + 136)], [.adr 15 251, .ld 14 11 32]]
theorem from_250 : behind 250 = part_250 ++ (.jr 14 :: (.lab 251 :: behind 251)) := by decide +kernel
def part_251 : List Ins := List.flatten [vars, sure, [.ldb 0 11 (X + 386), .num 1 0x21, .and 0 1], sure, [.jmp Code.glad]]
theorem from_251 : behind 251 = part_251 ++ (behind 251).drop part_251.length := by decide +kernel
def part_scsi : List Ins := List.flatten [[.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 4), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 252, .ld 14 11 32]]
theorem from_scsi : behind Code.scsi = part_scsi ++ (.jr 14 :: (.lab 252 :: behind 252)) := by decide +kernel
def part_252 : List Ins := List.flatten [vars, sure, [.ld 2 11 X], real 1 (Code.V + X + 128), [.num 8 40, .ld 0 11 48], [.adr 15 253, .ld 14 11 32]]
theorem from_252 : behind 252 = part_252 ++ (.jr 14 :: (.lab 253 :: behind 253)) := by decide +kernel
def part_253 : List Ins := List.flatten [vars, [.num 0 0x35, .stb 11 (X + 512) 0, .num 0 300000000, .st 11 (X + 256) 0], real 1 (Code.V + X + 384), [.st 11 (X + 280) 1], real 1 (Code.V + X + 512), [.st 11 (X + 288) 1, .num 0 0x200000000A, .st 11 (X + 304) 0], real 2 (Code.V + X + 256), [.num 8 0, .ld 1 11 X, .ld 0 11 (X + 160)], [.adr 15 254, .ld 14 11 32]]
theorem from_253 : behind 253 = part_253 ++ (.jr 14 :: (.lab 254 :: behind 254)) := by decide +kernel
def part_254 : List Ins := List.flatten [vars, sure, [.ldb 0 11 (X + 306), .ldb 1 11 (X + 307), .or 0 1], sure, [.jmp Code.glad]]
theorem from_254 : behind 254 = part_254 ++ (behind 254).drop part_254.length := by decide +kernel
def part_usb : List Ins := List.flatten [[.ld 1 11 (X + 8)], real 2 (NAMES + 16 * 5), real 8 (Code.V + X), [.ld 0 11 (0x1000 + 152)], [.adr 15 255, .ld 14 11 32]]
theorem from_usb : behind Code.usb = part_usb ++ (.jr 14 :: (.lab 255 :: behind 255)) := by decide +kernel
def part_255 : List Ins := List.flatten [vars, sure, [.ld 2 11 X], real 1 (Code.V + X + 128), [.num 8 104, .ld 0 11 48], [.adr 15 256, .ld 14 11 32]]
theorem from_255 : behind 255 = part_255 ++ (.jr 14 :: (.lab 256 :: behind 256)) := by decide +kernel
def part_256 : List Ins := List.flatten [vars, real 2 (Code.V + X + 896), [.ld 1 11 X, .ld 0 11 (X + 128 + 64)], [.adr 15 257, .ld 14 11 32]]
theorem from_256 : behind 256 = part_256 ++ (.jr 14 :: (.lab 257 :: behind 257)) := by decide +kernel
def part_257 : List Ins := List.flatten [vars, sure, [.ldb 0 11 (X + 903), .cmpi 0 0x50, .jcc unequal Code.sad, .lab 258]]
theorem from_257 : behind 257 = part_257 ++ behind 258 := by decide +kernel
def part_258 : List Ins := List.flatten [[.ld 2 11 (X + 736), .ldb 0 11 (X + 900), .cmp 2 0, .jcc atLeast 262], real 8 (Code.V + X + 928), [.ld 1 11 X, .ld 0 11 (X + 128 + 72)], [.adr 15 259, .ld 14 11 32]]
theorem from_258 : behind 258 = part_258 ++ (.jr 14 :: (.lab 259 :: behind 259)) := by decide +kernel
def part_259 : List Ins := List.flatten [vars, sure, [.ld 2 11 (X + 736), .lea 2 2 1, .st 11 (X + 736) 2, .ldb 0 11 (X + 931), .num 1 3, .and 0 1, .cmpi 0 2, .jcc unequal 258, .ldb 0 11 (X + 930), .cmpi 0 128, .jcc below 260, .ld 1 11 (X + 720), .cmpi 1 0, .jcc unequal 258, .st 11 (X + 720) 0, .jmp 258]]
theorem from_259 : behind 259 = part_259 ++ (behind 259).drop part_259.length := by decide +kernel
def part_260 : List Ins := List.flatten [[.ld 1 11 (X + 728), .cmpi 1 0, .jcc unequal 258, .st 11 (X + 728) 0, .jmp 258]]
theorem from_260 : behind 260 = part_260 ++ (behind 260).drop part_260.length := by decide +kernel
def part_262 : List Ins := List.flatten [[.ld 0 11 (X + 720), .cmpi 0 0, .jcc equal Code.sad, .ld 0 11 (X + 728), .cmpi 0 0, .jcc equal Code.sad], [.num 0 0x53594E4343425355, .st 11 (X + 512) 0, .num 0 0x350A, .stb 11 (X + 526) 0, .shr 0 8, .stb 11 (X + 527) 0], [.ld 0 11 (X + 136), .st 11 (X + 672) 0, .num 0 3000, .st 11 (X + 680) 0], real 1 (Code.V + X + 712), [.st 11 (X + 688) 1, .num 0 31, .st 11 (X + 704) 0], real 8 (Code.V + X + 512), real 9 (Code.V + X + 704), real 10 (Code.V + X + 672), [.ld 1 11 X, .ld 2 11 (X + 728), .ld 0 11 112, .lea 0 0 0x5400], [.adr 15 263, .ld 14 11 32]]
theorem from_262 : behind 262 = part_262 ++ (.jr 14 :: (.lab 263 :: behind 263)) := by decide +kernel
def part_263 : List Ins := List.flatten [vars, sure, [.ld 0 11 (X + 704), .cmpi 0 31, .jcc unequal Code.sad], [.ld 0 11 (X + 136), .st 11 (X + 672) 0, .num 0 30000, .st 11 (X + 680) 0], real 1 (Code.V + X + 712), [.st 11 (X + 688) 1, .num 0 13, .st 11 (X + 704) 0], real 8 (Code.V + X + 384), real 9 (Code.V + X + 704), real 10 (Code.V + X + 672), [.ld 1 11 X, .ld 2 11 (X + 720), .ld 0 11 112, .lea 0 0 0x5400], [.adr 15 264, .ld 14 11 32]]
theorem from_263 : behind 263 = part_263 ++ (.jr 14 :: (.lab 264 :: behind 264)) := by decide +kernel
def part_264 : List Ins := List.flatten [vars, sure, [.ld 0 11 (X + 704), .cmpi 0 13, .jcc unequal Code.sad], [.ld 0 11 (X + 384), .num 1 0x53594E4353425355, .cmp 0 1, .jcc unequal Code.sad, .ldb 0 11 (X + 396)], sure, [.jmp Code.glad]]
theorem from_264 : behind 264 = part_264 ++ (behind 264).drop part_264.length := by decide +kernel
/-! ## What stays, and how a piece may end -/
/-- only number 23 of the base, which holds the disk's number, and the place for the firmware's answers have changed -/
structure Inv (c : Cpu) (m' : Mem) : Prop where
  same : ∀ (a : Nat), (a < 2159018168 ∨ (2159018176 ≤ a ∧ a < 2159030272) ∨ 2159031808 ≤ a) → m' a = c.mem a
  disk : ld8 m' 2159018168 = c.reg 8
theorem Inv.off {c : Cpu} {m' : Mem} {x : Nat} {l : List UInt8} (h : Inv c m') (lo : 2159030272 ≤ x) (hi : x + l.length ≤ 2159031808) : Inv c (write m' x l) :=
  ⟨fun a ha => (write_off _ _ _ _ (by omega)).trans (h.same a ha), (ld_congr fun a h1 h2 => write_off _ _ _ _ (by omega)).trans h.disk⟩
theorem Inv.word {c : Cpu} {m' : Mem} {x : Nat} {v : UInt64} (h : Inv c m') (lo : 2159030272 ≤ x) (hi : x + 8 ≤ 2159031808) : Inv c (write m' x (word v)) := h.off lo (by rw [word_len]; exact hi)
theorem Inv.byte {c : Cpu} {m' : Mem} {x : Nat} {v : UInt8} (h : Inv c m') (lo : 2159030272 ≤ x) (hi : x + 1 ≤ 2159031808) : Inv c (write m' x [v]) := h.off lo hi
/-- a record 14, just read -/
structure Told14 [S : Scope] (r : List UInt8) (p : Nat) (m : Mem) (c : Cpu) : Prop where
  at' : At (r.drop 16) (p + 16) c
  mem : view c.mem = view m
  home : Home c.mem
  kind : nat4 r 12 = 14
  disk : (c.reg 8).toNat = nat4 r 0
  sync : S.sync
variable {r : List UInt8} {p : Nat} {m : Mem} {d : Disks} {c : Cpu}
theorem Inv.home {m' : Mem} (h : Inv c m') (H : Home c.mem) : Home m' := H.keep fun a ha => h.same a (by nums at ha; rw [num_DEV] at ha; omega)
theorem Told14.gate (T : Told14 r p m c) {m' : Mem} (h : Inv c m') : ld8 m' 2159018016 = F.gate := by have g := (h.home T.home).gate; nums at g; exact g
theorem tell14 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) (z5 : c1.reg 0 = 0 ∨ c1.reg 0 = 0xFFFFFFFFFFFFFFFB) : Leads (Asked r p m d d) (behind 233) c1 := by
  refine tell_ok fun c2 m2 => ?_
  have fr : ∀ (a : Nat), (a < 2159018168 ∨ (2159018176 ≤ a ∧ a < 2159030272) ∨ (2159031808 ≤ a ∧ a < Code.W + 0x1200018) ∨ Code.W + 0x1200020 ≤ a) → c2.mem a = c.mem a := fun a ha => by
    nums at ha; rw [m2, write_off _ _ _ _ (by rw [word_len]; nums; omega)]; exact h.same a (by omega)
  have k := T.kind
  refine .now (.inr (.inr ⟨rfl, T.at'.spared fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega), T.home.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega), fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i hi => ?_⟩))))))))), fun e => by omega, fun e => by omega, fun e => by omega, fun _ => by rw [m2, ld_same]; exact z5⟩))
  show c2.mem (Code.W + i) = view m i; rw [← T.mem]; unfold Sys.CEL at hi; exact fr _ (by nums; omega)
/-- how a piece ends: the record is done; a call of the firmware, at label `n`; or one of the pieces `ex` is next. `Y`, `Z`: what more is known of the memory then -/
def Out (r : List UInt8) (p : Nat) (m : Mem) (d : Disks) (c : Cpu) (n : Option Nat) (ex : List Nat) (Y Z : Mem → Prop) (l : List Ins) (c2 : Cpu) : Prop := (Asked r p m d d l c2) ∨
  (∃ (k : Nat), (n = some k) ∧ (l = .jr 14 :: (.lab k :: behind k)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place k) ∧ (Inv c c2.mem) ∧ (Command k c2.mem) ∧ (Y c2.mem)) ∨
  (∃ (x : Nat), (x ∈ ex) ∧ (l = behind x) ∧ (c2.reg 11 = 2159017984) ∧ (Inv c c2.mem) ∧ (Z c2.mem))
section
variable {n : Option Nat} {ex : List Nat} {Y Z : Mem → Prop} {c1 : Cpu}
theorem out_sad (T : Told14 r p m c) (h : Inv c c1.mem) : Leads (Out r p m d c n ex Y Z) (behind Code.sad) c1 := by
  refine Leads.mono (T := Asked r p m d d) ?_ fun _ _ h => .inl h
  rw [at_sad]; apply does; walk []; exact ⟨by decide +kernel, tell14 T (by exact h) (.inr rfl)⟩
theorem out_glad (T : Told14 r p m c) (h : Inv c c1.mem) : Leads (Out r p m d c n ex Y Z) (behind Code.glad) c1 := by
  refine Leads.mono (T := Asked r p m d d) ?_ fun _ _ h => .inl h
  rw [at_glad]; apply does; walk []; exact tell14 T (by exact h) (.inl rfl)
theorem out_stop (T : Told14 r p m c) (h : Inv c c1.mem) (no : F.disks ≤ nat4 r 0) : Leads (Out r p m d c n ex Y Z) (behind Code.stop) c1 := .now (.inl (.inl ⟨rfl, rfl, h.home T.home, .inr (.inl ⟨.inr (.inr (.inr T.kind)), .inl no⟩)⟩))
theorem out_exit {x : Nat} (hx : x ∈ ex) (g : c1.reg 11 = 2159017984) (h : Inv c c1.mem) (z : Z c1.mem) : Leads (Out r p m d c n ex Y Z) (behind x) c1 := .now (.inr (.inr ⟨x, hx, rfl, g, h, z⟩))
theorem out_call {k : Nat} (g : c1.reg 14 = F.gate) (g' : c1.reg 15 = place k) (h : Inv c c1.mem) (q : Command k c1.mem) (y : Y c1.mem) : Leads (Out r p m d c (some k) ex Y Z) (.jr 14 :: (.lab k :: behind k)) c1 := .now (.inr (.inl ⟨k, rfl, rfl, g, g', h, q, y⟩))
end
def Away (ws : List (Nat × Nat)) (a : Nat) : Prop := ∀ q ∈ ws, a < 2159030272 + q.1 ∨ 2159030272 + q.1 + q.2 ≤ a
/-- a piece, and what comes behind it -/
theorem pass (T : Told14 r p m c) {l : List Ins} {c1 : Cpu} (n : Nat) (ws : List (Nat × Nat)) (ex : List Nat) (Y Z : Mem → Prop) (hs : (n, ws) ∈ Sites) (room : ∀ q ∈ ws, q.1 + q.2 ≤ 1536) (hp : isPlace n) (L : Leads (Out r p m d c (some n) ex Y Z) l c1)
    (next : ∀ [Z : Hist] (c2 : Cpu) (m3 : Mem), Inv c c2.mem → Y m3 → (∀ (a : Nat), Away ws a → c2.mem a = m3 a) → Flow (Asked r p m d) d (behind n) c2) (E : ∀ x ∈ ex, ∀ (c2 : Cpu), c2.reg 11 = 2159017984 → Inv c c2.mem → Z c2.mem → Flow (Asked r p m d) d (behind x) c2) : Flow (Asked r p m d) d l c1 := by
  refine .code L ?_
  rintro l c2 (h | ⟨k, e, rfl, g, g', h, q, y⟩ | ⟨x, hx, rfl, g, h, z⟩)
  · exact .now h
  · cases e; refine .call g g' hp (.flush n ws hs g' q) (puts_of g' ((show ∀ q ∈ Sites, (place q.1 ≠ place 267) ∧ (place q.1 ≠ place 268) ∧ (place q.1 ≠ place 236) ∧ (place q.1 ≠ place 211) by decide +kernel) _ hs) fun _ => T.sync) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.flush n ws hs g' q
    have m3' : ∀ (a : Nat), Away ws a → c3.mem a = c2.mem a := fun a ha => m3 a fun q hq => by have := ha q hq; nums; omega
    exact next c3 c2.mem ⟨fun a ha => (m3' a fun q hq => by have := room q hq; omega).trans (h.same a ha), (ld_congr fun a h1 h2 => m3' a fun q hq => by omega).trans h.disk⟩ y m3'
  · exact E x hx c2 g h z
theorem goes {l : List Ins} {c1 : Cpu} (ex : List Nat) (Z : Mem → Prop) (L : Leads (Out r p m d c none ex (fun _ => True) Z) l c1)
    (E : ∀ x ∈ ex, ∀ (c2 : Cpu), c2.reg 11 = 2159017984 → Inv c c2.mem → Z c2.mem → Flow (Asked r p m d) d (behind x) c2) : Flow (Asked r p m d) d l c1 := by
  refine .code L ?_
  rintro l c2 (h | ⟨k, e, _⟩ | ⟨x, hx, rfl, g, h, z⟩)
  · exact .now h
  · cases e
  · exact E x hx c2 g h z
theorem other {k : Nat} {m' : Mem} (h : k ≠ 251 ∧ k ≠ 254 ∧ k ≠ 263) : Command k m' := ⟨fun e => absurd e h.1, fun e => absurd e h.2.1, fun e => absurd e h.2.2⟩
/-- `h`: the memory at the start of the piece is as it must be -/
macro "inv" h:term : tactic => `(tactic| repeat first | exact $h | refine Inv.word ?_ (by decide) (by decide) | refine Inv.byte ?_ (by decide) (by decide))
/-- the ends of a piece, after `walk`, but those at another piece; `leads`: these, too -/
macro "ends" T:term "," h:term : tactic => `(tactic| repeat' first
  | exact trivial | (apply And.intro) | (intro _) | (show isPlace _; decide +kernel)
  | (refine out_sad $T ?_; (try dsimp only); inv $h; done) | (refine out_glad $T ?_; (try dsimp only); inv $h; done) | (refine out_stop $T ?_ (by assumption); (try dsimp only); inv $h; done)
  | (refine out_call rfl rfl ?_ ?_ trivial; rotate_left; apply other; decide; (try dsimp only); inv $h; done))
macro "leads" h:term "," g:term "," z:term : tactic => `(tactic| all_goals (refine out_exit (by decide) $g ?_ $z; (try dsimp only); inv $h))
theorem ok_217 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 217) c1 := by
  refine goes (c := c) [] (fun _ => True) ?_ (by simp)
  have g := T.gate h
  rw [from_217]; apply does; unfold part_217; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_254 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 254) c1 := by
  refine goes (c := c) [] (fun _ => True) ?_ (by simp)
  have g := T.gate h
  rw [from_254]; apply does; unfold part_254; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_251 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 251) c1 := by
  refine goes (c := c) [] (fun _ => True) ?_ (by simp)
  have g := T.gate h
  rw [from_251]; apply does; unfold part_251; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_264 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 264) c1 := by
  refine goes (c := c) [] (fun _ => True) ?_ (by simp)
  have g := T.gate h
  rw [from_264]; apply does; unfold part_264; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_263 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 263) c1 := by
  refine pass T (c := c) 264 [(384, 128), (704, 16)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_264 T h2) (by simp)
  have g := T.gate h
  rw [from_263]; apply does; unfold part_263; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ld_byte (w : Mem) (x a : Nat) (b : UInt8) (h : a + 8 ≤ x ∨ x + 1 ≤ a) : ld8 (write w x [b]) a = ld8 w a := ld_congr fun i h1 h2 => write_off _ _ _ _ (by simp only [List.length_singleton]; omega)
/-- the command for ATA is FLUSH CACHE (0xE7) or FLUSH CACHE EXT (0xEA), whatever the disk says about itself -/
theorem ata_command (x : UInt8) : (x &&& 1) + (x &&& 1) + (x &&& 1) + 231 = 231 ∨ (x &&& 1) + (x &&& 1) + (x &&& 1) + 231 = 234 := by
  have e : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
    have h : (x &&& 1).toNat < 2 := by rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases (show (x &&& 1).toNat = 0 ∨ (x &&& 1).toNat = 1 by omega) with h | h
    · exact .inl (UInt8.toNat_inj.1 h)
    · exact .inr (UInt8.toNat_inj.1 h)
  rcases e with e | e <;> rw [e] <;> decide
theorem write_at (w : Mem) (x : Nat) (b : UInt8) : write w x [b] x = b := by simp [write]
theorem byte_word (w : Mem) (x a : Nat) (v : UInt64) (h : a < x ∨ x + 8 ≤ a) : write w x (word v) a = w a := write_off _ _ _ _ (by rw [word_len]; omega)
theorem byte_byte (w : Mem) (x a : Nat) (b : UInt8) (h : a < x ∨ x + 1 ≤ a) : write w x [b] a = w a := write_off _ _ _ _ (by simp only [List.length_singleton]; omega)
def Ata (m' : Mem) : Prop := m' 2159030786 = 231 ∨ m' 2159030786 = 234
theorem ok_250 (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) (z : Ata c1.mem) : Flow (Asked r p m d) d (behind 250) c1 := by
  refine pass T (c := c) 251 [(256, 256)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_251 T h2) (by simp)
  have g := T.gate h
  rw [from_250]; apply does; unfold part_250; try unfold real
  unfold X
  walk [g, g11, ld_byte]; refine out_call rfl rfl ?_ ⟨fun _ => ?_, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ trivial
  · inv h
  · dsimp only; nums; rw [byte_byte _ _ _ _ (by decide)]; exact z
theorem ok_249 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 249) c1 := by
  refine goes (c := c) [250] Ata ?_ (fun x hx c2 g2 h2 z => by simp only [List.mem_singleton] at hx; subst hx; exact ok_250 T g2 h2 z)
  have g := T.gate h
  rw [from_249]; apply does; unfold part_249; try unfold real
  unfold X
  walk [g, ld_byte]
  exact ⟨fun _ => out_exit (by decide) rfl (by inv h) (by dsimp only; unfold Ata; rw [write_at]; exact ata_command _), fun _ => ⟨by decide +kernel, out_exit (by decide) rfl (by inv h) (by dsimp only; unfold Ata; rw [write_at]; exact ata_command _)⟩⟩
theorem ok_block (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind Code.block) c1 := by
  refine pass T (c := c) 217 [] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_217 T h2) (by simp)
  have g := T.gate h; have hd := h.disk; have H := h.home T.home; have many := H.many; have few := H.few; have a := T.disk; have la := nat4_lt r 0; nums at many
  rw [from_block]; apply does; unfold part_block Code.device Code.real; simp only [num_DEV]
  have cm : (UInt64.ofNat F.disks ≤ c.reg 8) = (F.disks ≤ nat4 r 0) := by rw [UInt64.le_iff_toNat_le, a]; simp; omega
  by_cases lt : F.disks ≤ nat4 r 0
  · walk [g, g11, hd, many, cm, lt]; ends T, h
  have e8 : ((2159149056 : UInt64) + c.reg 8 <<< 6).toNat = 2159149056 + 64 * nat4 r 0 := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  generalize hz : (2159149056 : UInt64) + c.reg 8 <<< 6 = z at e8
  have m8 : (2159149056 + 64 * nat4 r 0 + 8) % 18446744073709551616 = 2159149056 + 64 * nat4 r 0 + 8 := by omega
  have m32 : (2159149056 + 64 * nat4 r 0 + 32) % 18446744073709551616 = 2159149056 + 64 * nat4 r 0 + 32 := by omega
  walk [g, g11, hd, many, cm, lt, hz, e8, m8, m32]
  exact ⟨fun _ => ⟨fun _ => ⟨fun _ => out_call rfl rfl h (other (by decide)) trivial, by omega⟩, by omega⟩, by omega⟩
theorem ok_253 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 253) c1 := by
  refine pass T (c := c) 254 [(256, 256)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_254 T h2) (by simp)
  have g := T.gate h
  rw [from_253]; apply does; unfold part_253; try unfold real
  unfold X
  walk [g, ld_byte]; refine out_call rfl rfl ?_ ⟨fun e => absurd e (by decide), fun _ => ?_, fun e => absurd e (by decide)⟩ trivial
  · inv h
  · dsimp only; nums; simp only [byte_word, write_at, Nat.reduceLT, Nat.reduceAdd, Nat.reduceLeDiff, or_true, true_or]
theorem ok_262 (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 262) c1 := by
  refine pass T (c := c) 263 [(704, 16)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_263 T h2) (by simp)
  have g := T.gate h
  rw [from_262]; apply does; unfold part_262; try unfold real
  unfold X
  walk [g, g11, ld_byte]; ends T, h
  refine out_call rfl rfl ?_ ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ => ?_⟩ trivial
  · inv h
  · dsimp only; nums; simp only [byte_word, write_at, Nat.reduceLT, Nat.reduceAdd, Nat.reduceLeDiff, or_true, true_or]; rfl
/-- of the USB interface's end points there are at most `N` still to look at -/
def Rest (N : Nat) (m' : Mem) : Prop := (m' 2159031172).toNat ≤ (ld8 m' 2159031008).toNat + N
theorem ok_260 (T : Told14 r p m c) (N : Nat) (next : ∀ (c1 : Cpu), c1.reg 11 = 2159017984 → Inv c c1.mem → Rest N c1.mem → Flow (Asked r p m d) d (behind 258) c1) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) (z : Rest N c1.mem) : Flow (Asked r p m d) d (behind 260) c1 := by
  refine goes (c := c) [258] (Rest N) ?_ (fun x hx c2 g2 h2 z => by simp only [List.mem_singleton] at hx; subst hx; exact next c2 g2 h2 z)
  rw [from_260]; apply does; unfold part_260 X
  walk [g11]
  refine ⟨fun _ => ⟨by decide +kernel, out_exit (by decide) g11 (by inv h) ?_⟩, fun _ => ⟨by decide +kernel, out_exit (by decide) g11 h z⟩⟩
  unfold Rest at z ⊢; dsimp only; rw [byte_word _ _ _ _ (by decide), ld_other' _ _ _ _ (by decide)]; exact z
theorem ok_258 (T : Told14 r p m c) (N : Nat) : ∀ [Hist] (c1 : Cpu), c1.reg 11 = 2159017984 → Inv c c1.mem → Rest N c1.mem → Flow (Asked r p m d) d (behind 258) c1 := by
  induction N with
  | zero =>
    intro _ c1 g11 h z; unfold Rest at z
    refine goes (c := c) [262] (fun _ => True) ?_ (fun x hx c2 g2 h2 _ => by simp only [List.mem_singleton] at hx; subst hx; exact ok_262 T g2 h2)
    have lt : (c1.mem 2159031172).toUInt64 ≤ ld8 c1.mem 2159031008 := UInt64.le_iff_toNat_le.2 (by simpa using z)
    rw [from_258]; apply does; unfold part_258 Code.real X
    walk [g11, lt]; ends T, h; leads h, g11, trivial
  | succ N ih =>
    intro _ c1 g11 h z; unfold Rest at z
    have g := T.gate h
    rcases Classical.em ((c1.mem 2159031172).toUInt64 ≤ ld8 c1.mem 2159031008) with lt | lt
    · refine goes (c := c) [262] (fun _ => True) ?_ (fun x hx c2 g2 h2 _ => by simp only [List.mem_singleton] at hx; subst hx; exact ok_262 T g2 h2)
      rw [from_258]; apply does; unfold part_258 Code.real X
      walk [g11, lt]; ends T, h; leads h, g11, trivial
    have lt' : (ld8 c1.mem 2159031008).toNat < (c1.mem 2159031172).toNat := by have := mt UInt64.le_iff_toNat_le.2 lt; simpa using this
    have big := (c1.mem 2159031172).toNat_lt
    refine pass T (c := c) 259 [(928, 16)] [] (fun m' => m' = c1.mem) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 m3 h2 y a => ?_) (by simp)
    · rw [from_258]; apply does; unfold part_258 Code.real X
      walk [g, g11, lt]; exact out_call rfl rfl h (other (by decide)) rfl
    · subst y
      have e1 : c2.mem 2159031172 = c1.mem 2159031172 := a _ (by simp [Away])
      have e2 : ld8 c2.mem 2159031008 = ld8 c1.mem 2159031008 := ld_congr fun i h1 h2 => a i (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; dsimp only; omega)
      have up : (ld8 c1.mem 2159031008 + 1).toNat = (ld8 c1.mem 2159031008).toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      refine goes (c := c) [258, 260] (Rest N) ?_ (fun x hx c3 g3 h3 z => ?_)
      · have g := T.gate h2
        rw [from_259]; apply does; unfold part_259 sure X
        have more : Rest N (write c2.mem 2159031008 (word (ld8 c1.mem 2159031008 + 1))) := by unfold Rest; rw [byte_word _ _ _ _ (by decide), ld_same, up, e1]; omega
        have more' : ∀ (v : UInt64), Rest N (write (write c2.mem 2159031008 (word (ld8 c1.mem 2159031008 + 1))) 2159030992 (word v)) := fun v => by unfold Rest at more ⊢; rw [byte_word _ _ _ _ (by decide), ld_other' _ _ _ _ (by decide)]; exact more
        walk [g, e2]; ends T, h2
        all_goals first | (leads h2, rfl, more; done) | (leads h2, rfl, (more' _); done)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
        · exact ih c3 g3 h3 z
        · exact ok_260 T N ih g3 h3 z
theorem ok_257 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 257) c1 := by
  refine goes (c := c) [258] (Rest 256) ?_ (fun x hx c2 g2 h2 z => by simp only [List.mem_singleton] at hx; subst hx; exact ok_258 T 256 c2 g2 h2 z)
  have z : ∀ (m' : Mem), Rest 256 m' := fun m' => by unfold Rest; have := (m' 2159031172).toNat_lt; omega
  rw [from_257]; apply does; unfold part_257 sure X
  walk []; ends T, h; leads h, rfl, (z _)
theorem ok_248 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 248) c1 := by
  refine pass T (c := c) 249 [(128, 16)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_249 T h2) (by simp)
  have g := T.gate h
  rw [from_248]; apply does; unfold part_248; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_247 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 247) c1 := by
  refine pass T (c := c) 248 [(0, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_248 T h2) (by simp)
  have g := T.gate h
  rw [from_247]; apply does; unfold part_247; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_246 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 246) c1 := by
  refine pass T (c := c) 247 [(48, 8), (8, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_247 T h2) (by simp)
  have g := T.gate h
  rw [from_246]; apply does; unfold part_246; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_245 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 245) c1 := by
  refine pass T (c := c) 246 [(0, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_246 T h2) (by simp)
  have g := T.gate h
  rw [from_245]; apply does; unfold part_245; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_244 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 244) c1 := by
  refine pass T (c := c) 245 [(1024, 512), (40, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_245 T h2) (by simp)
  have g := T.gate h
  rw [from_244]; apply does; unfold part_244; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_ata (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind Code.ata) c1 := by
  refine pass T (c := c) 244 [(24, 16)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_244 T h2) (by simp)
  have g := T.gate h
  rw [from_ata]; apply does; unfold part_ata; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g, g11]; ends T, h
theorem ok_252 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 252) c1 := by
  refine pass T (c := c) 253 [(128, 40)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_253 T h2) (by simp)
  have g := T.gate h
  rw [from_252]; apply does; unfold part_252; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_scsi (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind Code.scsi) c1 := by
  refine pass T (c := c) 252 [(0, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_252 T h2) (by simp)
  have g := T.gate h
  rw [from_scsi]; apply does; unfold part_scsi; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g, g11]; ends T, h
theorem ok_256 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 256) c1 := by
  refine pass T (c := c) 257 [(896, 16)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_257 T h2) (by simp)
  have g := T.gate h
  rw [from_256]; apply does; unfold part_256; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_255 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 255) c1 := by
  refine pass T (c := c) 256 [(128, 104)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_256 T h2) (by simp)
  have g := T.gate h
  rw [from_255]; apply does; unfold part_255; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_usb (T : Told14 r p m c) {c1 : Cpu} (g11 : c1.reg 11 = 2159017984) (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind Code.usb) c1 := by
  refine pass T (c := c) 255 [(0, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_255 T h2) (by simp)
  have g := T.gate h
  rw [from_usb]; apply does; unfold part_usb; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g, g11]; ends T, h
theorem ok_243 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 243) c1 := by
  refine goes (c := c) [Code.block, Code.ata, Code.scsi, Code.usb] (fun _ => True) ?_ (fun x hx c2 g2 h2 _ => ?_)
  · rw [from_243]; apply does; unfold part_243 Code.kindOf X
    walk []; ends T, h; leads h, rfl, trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl
    · exact ok_block T g2 h2
    · exact ok_ata T g2 h2
    · exact ok_scsi T g2 h2
    · exact ok_usb T g2 h2
theorem ok_242 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 242) c1 := by
  refine pass T (c := c) 243 [(64, 48)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_243 T h2) (by simp)
  have g := T.gate h
  rw [from_242]; apply does; unfold part_242; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h
theorem ok_241 (T : Told14 r p m c) {c1 : Cpu} (h : Inv c c1.mem) : Flow (Asked r p m d) d (behind 241) c1 := by
  refine pass T (c := c) 242 [(0, 8)] [Code.block] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_242 T h2) fun x hx c2 g2 h2 _ => by simp only [List.mem_singleton] at hx; subst hx; exact ok_block T g2 h2
  have g := T.gate h
  rw [from_241]; apply does; unfold part_241; try unfold sure
  try unfold device
  try unfold real
  try unfold X
  walk [g]; ends T, h; leads h, rfl, trivial
/-- the place for the answers becomes zeros, then the first question -/
theorem ok_240 (T : Told14 r p m c) (N : Nat) : ∀ (c1 : Cpu) (x : Nat), c1.reg 11 = 2159017984 → c1.reg 8 = c.reg 8 → Inv c c1.mem → (c1.reg 3).toNat = x → c1.reg 2 = 2159031808 → 2159030272 ≤ x → x + 8 * (N + 1) = 2159031808 → Flow (Asked r p m d) d (behind 240) c1 := by
  induction N with
  | zero =>
    intro c1 x g11 g8 h h3 h2 lo hi
    refine pass T (c := c) 241 [(0, 8)] [] (fun _ => True) (fun _ => True) (by decide) (by decide) (by decide +kernel) ?_ (fun c2 _ h2 _ _ => ok_241 T h2) (by simp)
    have h4 : Inv c (write c1.mem x (word (c1.reg 0))) := h.word lo (by omega)
    have g := T.gate h4
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have ge : ¬ c1.reg 3 + 8 < 2159031808 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; simp only [UInt64.reduceToNat] at this; omega
    have hd := h4.disk; have many := (h4.home T.home).many; nums at many; have few := T.home.few; have a := T.disk; have la := nat4_lt r 0
    have cm : (UInt64.ofNat F.disks ≤ c.reg 8) = (F.disks ≤ nat4 r 0) := by rw [UInt64.le_iff_toNat_le, a]; simp; omega
    have nh : Code.HANDLES = 2159083520 := rfl
    have e8 : F.disks > nat4 r 0 → ((2159083520 : UInt64) + c.reg 8 <<< 3).toNat = 2159083520 + 8 * nat4 r 0 := fun lt => by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
    rw [from_240]; apply does; unfold part_240 Code.handle Code.real X
    rcases Classical.em (F.disks ≤ nat4 r 0) with lt | lt
    · walk [h3, h2, ge, g11, g8, many, cm, lt]; exact ⟨fun _ _ => ⟨by decide +kernel, out_stop T h4 lt⟩, by omega⟩
    have e8 := e8 (by omega)
    generalize hz : (2159083520 : UInt64) + c.reg 8 <<< 3 = z at e8
    walk [h3, h2, ge, g11, g8, nh, many, cm, lt, hz, e8, g]
    exact ⟨fun _ _ => ⟨fun _ => out_call rfl rfl (h4.word (by decide) (by decide)) (other (by decide)) trivial, by omega⟩, by omega⟩
  | succ N ih =>
    intro c1 x g11 g8 h h3 h2 lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have lt : c1.reg 3 + 8 < 2159031808 := UInt64.lt_iff_toNat_lt.2 (by rw [p]; simp only [UInt64.reduceToNat]; omega)
    refine .code (U := fun l c2 => (∃ (y : Nat), (y = 240) ∧ (l = behind y)) ∧ (c2.reg 11 = 2159017984) ∧ (c2.reg 8 = c.reg 8) ∧ (Inv c c2.mem) ∧ ((c2.reg 3).toNat = x + 8) ∧ (c2.reg 2 = 2159031808)) ?_ ?_
    · rw [from_240]; apply does; unfold part_240 Code.handle Code.real X
      walk [h3, h2, lt]; exact ⟨fun _ _ => ⟨by decide +kernel, .now ⟨rfl, g11, g8, h.word lo (by omega), p, h2⟩⟩, by omega⟩
    · rintro l c2 ⟨⟨y, rfl, rfl⟩, g, g', h', h3', h2'⟩; exact ih c2 (x + 8) g g' h' h3' h2' (by omega) (by omega)
theorem flush_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 14) (sy : S.sync) : Flow (Asked r p m d) d (behind Code.flush) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have T : Told14 r p m c := ⟨h.at', h.mem, H, k, h.a, sy⟩
  refine .code (U := fun l c1 => (l = behind 240) ∧ (c1.reg 11 = 2159017984) ∧ (c1.reg 8 = c.reg 8) ∧ (Inv c c1.mem) ∧ ((c1.reg 3).toNat = 2159030272) ∧ (c1.reg 2 = 2159031808)) ?_ ?_
  · rw [from_flush]; apply does; unfold part_flush X; walk [ba]
    exact .now ⟨rfl, ba, rfl, ⟨fun a ha => write_off _ _ _ _ (by rw [word_len]; omega), ld_same _ _ _⟩, rfl, rfl⟩
  · rintro l c1 ⟨rfl, g, g', h', h3, h2⟩; exact ok_240 T 191 c1 _ g g' h' h3 h2 (by decide) (by decide)
/-- **record 14, from the head of the loop on**: it does what `Obey` says, or the machine stops -/
theorem does_flush (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 14) (sy : S.sync) : Flow (Asked r p c.mem d) d (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.flush) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 14 Code.flush (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩⟩)) ?_
  intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
  · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩)
  · exact flush_ok g (H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)) k sy
end Sand
