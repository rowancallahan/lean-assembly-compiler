-- SPDX-License-Identifier: GPL-2.0-only
import Runs1
import ClockNotes
import Begins
/-! # What becomes of one program
From the typed line on: the program of 36 bytes begins; it asks for block 2568, which the line allows, and gets it; it asks for block 0 and gets -13; it ends, and the prompt is back. Each step follows from `Believed`, for the machine of the example (`Goes3`). One way out is left: a program of nano gives up. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides Moving Ran movBytes)
open Deal (Its Says Fresh GoesOn)
open Sys (phase n8 CEL PRC TAB MEM ROW lay table Unmarked Mark)
attribute [local instance] able
/-- mov edi, 2568; mov esi, 0x82000000; mov eax, 1; int 0x80: read block 2568 to 0x82000000 -/
def first3 : List (Nat × Nat) := [(7, 2568), (6, 0x82000000), (0, 1)]
/-- mov edi, 0; mov eax, 1; int 0x80: read block 0 -/
def then2 : List (Nat × Nat) := [(7, 0), (0, 1)]
/-- mov eax, 0; int 0x80: end, with what is in rdi, 0 -/
def last1 : List (Nat × Nat) := [(0, 0)]
/-- **the program**, 36 bytes -/
def tiny : List UInt8 := movBytes first3 ++ [0xCD, 0x80] ++ movBytes then2 ++ [0xCD, 0x80] ++ movBytes last1 ++ [0xCD, 0x80]
theorem tiny_is : tiny = [0xBF, 8, 0x0A, 0, 0, 0xBE, 0, 0, 0, 0x82, 0xB8, 1, 0, 0, 0, 0xCD, 0x80, 0xBF, 0, 0, 0, 0, 0xB8, 1, 0, 0, 0, 0xCD, 0x80, 0xB8, 0, 0, 0, 0, 0xCD, 0x80] := by decide +kernel
/-- process 0 went on with the memory of `v`, did the moves `l` and asked: that is what `sys` finds in `t` -/
structure Did (l : List (Nat × Nat)) (v t : Sys.State) : Prop where
  phase : phase t = 8
  who : n8 t.mem (CEL + 112) = 0
  disk : t.disk = v.disk
  asks : Sys.kept t.mem 0 18 = 128
  rip : Sys.kept t.mem 0 16 = Sys.kept v.mem 0 16 + 5 * l.length + 2
  regs : ∀ (i : Nat), i < 16 → i ≠ 4 → Sys.kept t.mem 0 i = (Level.moved l (fun i => UInt64.ofNat (Sys.kept v.mem 0 i)) i).toNat
  mem : ∀ (i : Nat), i < 0x4000000 → t.mem (MEM 0 + i) = v.mem (MEM 0 + i)
  row : ∀ (i : Nat), i < 272 → t.mem (ROW 0 + i) = v.mem (ROW 0 + i)
  clock : Sys.kept t.mem 0 22 = 1
  marks : ∀ (i : Nat), Mark i → t.mem i = v.mem i
section
variable [Pr : Progs] {X : Type _} {P : X → State MachineData → State MachineData} {phys : Nat} {src : Nat → List UInt8} {comp : Nat → CompiledA} {N : Nat → Real → Real → Prop} {s : X86KState} {p : Nat → Real} {d : Disks} {b v : Sys.State} {D e : Nat}
/-- the machine has stopped: a program of nano has given up -/
def Quit (src : Nat → List UInt8) (comp : Nat → CompiledA) (r : Real) : Prop := (Bytes.Stopped r) ∧ (Full src comp r)
/-- **a process that goes on comes back**, and has done its moves -/
theorem Believed.back (A : Believed P phys src comp N s) (L : Later src comp p D b e) (E : Enters 0 v (p e)) (ng : ∀ (e' : Nat), ¬ Gone p D e e') {l : List (Nat × Nat)} (mv : Moving v.mem 0 l) :
    ∃ (e' : Nat), (e < e') ∧ ((∃ (t : Sys.State), (Stands b t (p e')) ∧ (Did l v t)) ∨ (Quit src comp (p e'))) := by
  obtain ⟨e', h1, h⟩ := L 0 v E
  refine ⟨e', h1, ?_⟩
  rcases h with ⟨t, T, p8, w, dk, ⟨m9, go, fx⟩, mk⟩ | ⟨st, g⟩
  rotate_left
  · exact .inr ⟨st, g.resolve_left (ng e')⟩
  obtain ⟨_, g2, g3⟩ : Level.Goes3 (PRC 0) (TAB 0) v.mem m9 := id go
  have Rt := g3 0 (by decide) rfl
  obtain ⟨r1, r2, r3, r4, r5⟩ := g2 0 l (by decide) rfl mv
  have bx := A.box 0 0 (by decide) _ _ go v.disk []
  have k : ∀ (i : Nat), i < 24 → Sys.kept t.mem 0 i = Sys.kept m9 0 i := fun i hi => Sys.n8_same fun a h1 h2 => fx a (.inr (.inr (.inl (by unfold PRC at h1 h2; omega))))
  have row : ∀ (i : Nat), i < 272 → m9 (ROW 0 + i) = v.mem (ROW 0 + i) := fun i hi => by
    rcases bx with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, g⟩ | ⟨e, _⟩
    all_goals first | (exfalso; revert e; decide) | skip
    exact g 0 (by decide) rfl Rt _ (by unfold ROW PRC; omega) (by unfold ROW PRC MEM; omega)
  exact .inl ⟨t, T, ⟨p8, w, dk, (k 18 (by decide)).trans r1, (k 16 (by decide)).trans r2, fun i hi n => (k i (by omega)).trans (r3 i hi n), fun i hi => (fx _ (.inr (.inr (.inr (by unfold MEM; omega))))).trans (r4 i hi), fun i hi => (fx _ (.inr (.inr (.inl (by unfold ROW PRC; omega))))).trans (row i hi), (k 22 (by decide)).trans r5, mk⟩⟩
/-- two things that hold whenever this round lets process `i` go on -/
theorem both {L : Prop} {t : Sys.State} {i : Nat} (hi : i < 4) {P Q : Prop → Sys.State → Prop} (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (g : GoesOn t i P) (h : GoesOn t i Q) : GoesOn t i fun f v => (P f v) ∧ (Q f v) := by
  obtain ⟨o, c, g1, g2, g3⟩ := g; obtain ⟨o', c', h1, h2, h3⟩ := h
  refine ⟨o, c, g1, g2, fun f v l q => ⟨g3 f v l q, ?_⟩⟩
  rw [List.append_assoc] at g1 h1
  obtain ⟨rfl, _⟩ := one_nine (g1 ▸ sz) (g1.symm.trans h1) g2 h2 (enc_nine i hi c).1 (enc_nine i hi c').1
  exact h3 f v l q
/-- it asks, no time has gone by, and the blocks have 512 bytes: `Asks` -/
theorem Believed.asked (A : Believed P phys src comp N s) {t : Sys.State} {r : Real} {l : List (Nat × Nat)} (S : Sys.Start b) (T : Stands b t r) (G : Did l v t) (um : (Unmarked v.mem) ∨ (Deal.Begun 1 v.mem)) (f5 : ∀ (i q : Nat), (v.disk i q).length = 512) (n6 : Sys.kept t.mem 0 0 ≠ 6) :
    (Deal.Asks b t 0) ∧ ((Unmarked t.mem) ∨ (Deal.Begun (Sys.kept t.mem 0 22) t.mem)) := by
  have u : (Unmarked t.mem) ∨ (Deal.Begun (Sys.kept t.mem 0 22) t.mem) := by
    have c : ∀ (a : Nat), CEL + 120 ≤ a → a + 8 ≤ CEL + 136 → n8 t.mem a = n8 v.mem a := fun a h1 h2 => Sys.n8_same fun i h3 h4 => G.marks i (by unfold Mark; omega)
    rw [G.clock]; exact um.imp (fun q => (c (CEL + 120) (by omega) (by omega)).trans q) fun q => ⟨(c _ (by omega) (by omega)).trans q.1, (c _ (by omega) (by omega)).trans q.2⟩
  obtain ⟨c, H, _⟩ := id T
  have cm := A.came H G.phase; rw [G.who] at cm
  exact ⟨⟨S, H.rounds, G.who, G.asks, cm.1, fun e => by rw [G.disk]; exact f5 _ _, .inl ⟨G.phase, Deal.early n6 u⟩⟩, u⟩
/-- from `o` on, the code of process 0 holds the 36 bytes -/
def Code0 (v : Sys.State) : Prop := ∀ (i : Nat), i < 36 → v.mem (MEM 0 + i) = tiny.getD i 0
theorem moves_at {l : List (Nat × Nat)} {o : Nat} (h : Code0 v) (r : Sys.kept v.mem 0 16 = 0x80000000 + o) (ok : (∀ y ∈ l, (y.1 < 8) ∧ (y.1 ≠ 4) ∧ (y.2 < 2 ^ 32)) ∧ (o + 5 * l.length + 2 ≤ 36)) (t : ∀ i < 5 * l.length + 2, tiny.getD (o + i) 0 = (movBytes l ++ [0xCD, 0x80]).getD i 0) : Moving v.mem 0 l :=
  ⟨ok.1, o, r, by have := ok.2; omega, fun i hi => by rw [Nat.add_assoc, h _ (by have := ok.2; omega)]; exact t i hi⟩
/-- how it goes on from the typed line (`m`): six later steps, and what is there -/
structure Whole (b : Sys.State) (k : Sandbox.Rights) (input data : List UInt8) (disks : Disks) (p : Nat → Real) (m : Nat) (e0 e1 e2 e3 e4 e5 e6 : Nat) (v0 t1 v1 t2 v2 t3 : Sys.State) : Prop where
  order : (m < e0) ∧ (e0 < e1) ∧ (e1 < e2) ∧ (e2 < e3) ∧ (e3 < e4) ∧ (e4 < e5) ∧ (e5 < e6)
  /-- it begins: its 36 bytes, its input, its rights, and nothing else -/
  begins : (Enters 0 v0 (p e0)) ∧ (Fresh 0 tiny input k v0)
  /-- it asks for block 2568, to 0x82000000 -/
  asks : (Stands b t1 (p e1)) ∧ (Sys.kept t1.mem 0 18 = 128) ∧ (Sys.kept t1.mem 0 0 = 1) ∧ (Sys.kept t1.mem 0 7 = 2568) ∧ (Sys.kept t1.mem 0 6 = 0x82000000)
  /-- the answer is 0, and there lie the 512 bytes of the block -/
  gets : (Enters 0 v1 (p e2)) ∧ (Sys.kept v1.mem 0 0 = 0) ∧ (Sys.slice v1.mem (lay 0 0x82000000) 512 = data)
  /-- it asks for block 0 -/
  asks0 : (Stands b t2 (p e3)) ∧ (Sys.kept t2.mem 0 18 = 128) ∧ (Sys.kept t2.mem 0 0 = 1) ∧ (Sys.kept t2.mem 0 7 = 0) ∧ (Sys.kept t2.mem 0 6 = 0x82000000)
  /-- the answer is -13, and no byte of its memory has changed -/
  refused : (Enters 0 v2 (p e4)) ∧ (Sys.kept v2.mem 0 0 = Deal.err 13) ∧ (∀ (i : Nat), i < 0x4000000 → v2.mem (MEM 0 + i) = t2.mem (MEM 0 + i))
  /-- it ends, and the prompt is back; no disk has changed -/
  ends : (Stands b t3 (p e5)) ∧ (Sys.kept t3.mem 0 18 = 128) ∧ (Sys.kept t3.mem 0 0 = 0) ∧ (Ended b (p e6)) ∧ ((p e6).disks = disks)
/-- the number of our disk is 0: the firmware has one -/
theorem one_disk {t : Sys.State} {r : Real} (T : Stands b t r) (f : phase t = 8) : n8 t.mem (CEL + 72) % 4294967296 = 0 := by
  obtain ⟨c, H, _⟩ := id T
  have h := (H.ours (.inr (by unfold Sys.starting; omega))).1
  have h : n8 t.mem (CEL + 72) < 1 := h
  omega
/-- the rights are those with which it began -/
theorem rights_at {t : Sys.State} {r : Real} {l : List (Nat × Nat)} (S : Sys.Start b) (T : Stands b t r) (G : Did l v t) : Sys.table t.mem (ROW 0) = Sys.table v.mem (ROW 0) := by
  obtain ⟨c, H, _⟩ := id T
  obtain ⟨_, _, _, _, Gd⟩ := (Sys.always H.rounds S).good
  exact (Sys.table_congr (fun i hi => G.row i hi) (Gd.inv.rows 0 (by decide)).1).1
/-- **the whole way of the program**, if the line `t` names the file with the 36 bytes, and its rights give block 2568 to read, but not block 0 -/
theorem Believed.story (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (full : Full512 d) {m : Nat} {t : Sys.State} {k : Sandbox.Rights} {name : List UInt8} {ws : List (List UInt8)} {data : List UInt8}
    (nf : ∀ (i j : Nat), m ≤ i → ¬ Failed p i j) (ng : ∀ (i j D : Nat), m ≤ i → ¬ Gone p D i j)
    (Ty : Typed p m b t k name ws) (Gv : Deal.Given t k) (file : Sandbox.program (Sys.blocks1 t) (Sys.part1 t) name = some tiny) (short : ¬ Long (Sys.part1 t) name)
    (f5 : Full512 t.disk) (yes : Sandbox.may k.read 2568) (no : ¬ Sandbox.may k.read 0) (dat : t.disk 0 2568 = data) :
    (∃ (e : Nat), (m < e) ∧ (Quit src comp (p e))) ∨ (∃ (e0 e1 e2 e3 e4 e5 e6 : Nat) (v0 t1 v1 t2 v2 t3 : Sys.State), Whole b k (Sandbox.input ws) data t.disk p m e0 e1 e2 e3 e4 e5 e6 v0 t1 v1 t2 v2 t3) := by
  have S := Ty.1.start
  obtain ⟨e0, h0, St, L0⟩ := A.starts full R m b t k name ws tiny Ty Gv file
  rcases St with ⟨v0, E0, dk0, Fr, um⟩ | ⟨l, _, _⟩ | ⟨w, st, _⟩
  rotate_left
  · exact (short l).elim
  · exact .inl ⟨e0, h0, st, (w.resolve_left (nf _ _ (Nat.le_refl m))).resolve_left (ng _ _ _ (Nat.le_refl m))⟩
  have rip0 : Sys.kept v0.mem 0 16 = 0x80000000 + 0 := Fr.regs 16 (by decide)
  have code0 : Code0 v0 := fun i hi => by
    rw [Fr.mem i (by omega)]; unfold Sys.image; rw [if_pos (show i < tiny.length from hi)]
  -- the first request
  obtain ⟨e1, h1, ⟨t1, T1, G1⟩ | q⟩ := A.back L0 E0 (fun e' => ng _ _ _ (by omega)) (moves_at (l := first3) code0 rip0 (by decide) (by decide +kernel))
  rotate_left
  · exact .inl ⟨e1, by omega, q⟩
  obtain ⟨a1, u1⟩ := A.asked S T1 G1 (.inl um) (by rw [dk0]; exact f5) (by rw [show Sys.kept t1.mem 0 0 = 1 from G1.regs 0 (by decide) (by decide)]; decide)
  have r10 : Sys.kept t1.mem 0 0 = 1 := G1.regs 0 (by decide) (by decide)
  have r17 : Sys.kept t1.mem 0 7 = 2568 := G1.regs 7 (by decide) (by decide)
  have r16 : Sys.kept t1.mem 0 6 = 0x82000000 := G1.regs 6 (by decide) (by decide)
  have tb1 : Sys.table t1.mem (ROW 0) = Sys.flat k := (rights_at S T1 G1).trans (by rw [← Fr.rights]; rfl)
  have run1 : Sys.running (phase t1) := .inl G1.phase
  have sz1 := (A.one_lap R S T1 run1).1
  obtain ⟨e2, h2, ⟨v1, E1, ⟨⟨dk1, w1⟩, bg1⟩, L1⟩ | ⟨st, g⟩⟩ := A.goes_on R S T1 run1 (i := 0) (by decide)
    (both (by decide) sz1 (Deal.read_round b t1 0 a1 r10 (by rw [tb1, r17]; exact yes) (by rw [r16]; decide)) (Deal.read_marks a1 G1.phase r10 u1))
  rotate_left
  · exact .inl ⟨e2, by omega, st, g.resolve_left (ng _ _ _ (by omega))⟩
  dsimp only at w1
  obtain ⟨⟨x1, y1⟩, z1⟩ := w1.resolve_right fun q => nf _ _ (by omega) q.1
  rw [G1.clock] at bg1; rw [r17, one_disk T1 G1.phase, G1.disk, dk0, dat] at z1
  rw [r16] at y1 z1
  have l0 : lay 0 0x82000000 = MEM 0 + 0x400000 := by decide
  rw [l0] at y1
  have keep1 : ∀ (i : Nat), 1 ≤ i → i < 24 → Sys.kept v1.mem 0 i = Sys.kept t1.mem 0 i := fun i h1 h2 => Sys.n8_same fun a h3 h4 => y1 a (.inr (.inr (.inl (by unfold PRC at h3 h4; omega)))) (by omega) (by unfold PRC at h3 h4; unfold MEM; omega)
  have code1 : Code0 v1 := fun i hi => (y1 _ (.inr (.inr (.inr (by unfold MEM; omega)))) (.inr (by unfold PRC MEM; omega)) (by omega)).trans ((G1.mem i (by omega)).trans (code0 i hi))
  have rip1 : Sys.kept v1.mem 0 16 = 0x80000000 + 17 := (keep1 16 (by decide) (by decide)).trans (G1.rip.trans (by rw [rip0]; rfl))
  -- the second one
  obtain ⟨e3, h3, ⟨t2, T2, G2⟩ | q⟩ := A.back L1 E1 (fun e' => ng _ _ _ (by omega)) (moves_at (l := then2) code1 rip1 (by decide) (by decide +kernel))
  rotate_left
  · exact .inl ⟨e3, by omega, q⟩
  have dv1 : v1.disk = t.disk := dk1.trans (G1.disk.trans dk0)
  obtain ⟨a2, u2⟩ := A.asked S T2 G2 (.inr bg1) (by rw [dv1]; exact f5) (by rw [show Sys.kept t2.mem 0 0 = 1 from G2.regs 0 (by decide) (by decide)]; decide)
  have r20 : Sys.kept t2.mem 0 0 = 1 := G2.regs 0 (by decide) (by decide)
  have r27 : Sys.kept t2.mem 0 7 = 0 := G2.regs 7 (by decide) (by decide)
  have r26 : Sys.kept t2.mem 0 6 = 0x82000000 := by
    refine (G2.regs 6 (by decide) (by decide)).trans ?_
    show (UInt64.ofNat (Sys.kept v1.mem 0 6)).toNat = _; rw [keep1 6 (by decide) (by decide), r16]; rfl
  have tv1 : Sys.table v1.mem (ROW 0) = Sys.flat k := by
    obtain ⟨c, H, _⟩ := id T1; obtain ⟨_, _, _, _, Gd⟩ := (Sys.always H.rounds S).good
    refine (Sys.table_congr (m := t1.mem) (m' := v1.mem) (fun i hi => (y1 _ (.inr (.inr (.inl (by unfold ROW PRC; omega)))) (.inr (by unfold ROW; omega)) (by unfold ROW PRC MEM; omega)).symm) (Gd.inv.rows 0 (by decide)).1).1.symm.trans tb1
  have tb2 : Sys.table t2.mem (ROW 0) = Sys.flat k := (rights_at S T2 G2).trans tv1
  have run2 : Sys.running (phase t2) := .inl G2.phase
  have sz2 := (A.one_lap R S T2 run2).1
  obtain ⟨e4, h4, ⟨v2, E2, ⟨dk2, x2, y2⟩, L2⟩ | ⟨st, g⟩⟩ := A.goes_on R S T2 run2 (i := 0) (by decide) (Deal.refused_round b t2 0 a2 (.inl ⟨r20, by rw [tb2, r27]; exact no⟩))
  rotate_left
  · exact .inl ⟨e4, by omega, st, g.resolve_left (ng _ _ _ (by omega))⟩
  rw [r20, r26, if_pos (by decide)] at x2
  have keep2 : ∀ (i : Nat), 1 ≤ i → i < 24 → Sys.kept v2.mem 0 i = Sys.kept t2.mem 0 i := fun i h1 h2 => Sys.n8_same fun a h3 h4 => y2 a (.inr (.inr (.inl (by unfold PRC at h3 h4; omega)))) (by omega) id
  have mem2 : ∀ (i : Nat), i < 0x4000000 → v2.mem (MEM 0 + i) = t2.mem (MEM 0 + i) := fun i hi => y2 _ (.inr (.inr (.inr (by unfold MEM; omega)))) (.inr (by unfold PRC MEM; omega)) id
  have code2 : Code0 v2 := fun i hi => (mem2 i (by omega)).trans ((G2.mem i (by omega)).trans (code1 i hi))
  have rip2 : Sys.kept v2.mem 0 16 = 0x80000000 + 29 := (keep2 16 (by decide) (by decide)).trans (G2.rip.trans (by rw [rip1]; rfl))
  -- the end
  obtain ⟨e5, h5, ⟨t3, T3, G3⟩ | q⟩ := A.back L2 E2 (fun e' => ng _ _ _ (by omega)) (moves_at (l := last1) code2 rip2 (by decide) (by decide +kernel))
  rotate_left
  · exact .inl ⟨e5, by omega, q⟩
  have r30 : Sys.kept t3.mem 0 0 = 0 := G3.regs 0 (by decide) (by decide)
  have d3 : t3.disk = t.disk := G3.disk.trans (dk2.trans (G2.disk.trans dv1))
  obtain ⟨e6, h6, Sv, _, _⟩ := A.serves full R e5 0 b t3 S T3 G3.phase G3.who
  have fin : (Ended b (p e6)) → ((p e6).disks = t3.disk) → (∃ (e : Nat), (m < e) ∧ (Quit src comp (p e))) ∨ (∃ (e0 e1 e2 e3 e4 e5 e6 : Nat) (v0 t1 v1 t2 v2 t3 : Sys.State), Whole b k (Sandbox.input ws) data t.disk p m e0 e1 e2 e3 e4 e5 e6 v0 t1 v1 t2 v2 t3) := fun a b =>
    .inr ⟨e0, e1, e2, e3, e4, e5, e6, v0, t1, v1, t2, v2, t3, ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨E0, Fr⟩, ⟨T1, G1.asks, r10, r17, r16⟩, ⟨E1, x1, z1⟩, ⟨T2, G2.asks, r20, r27, r26⟩, ⟨E2, x2, mem2⟩, ⟨T3, G3.asks, r30, a, b.trans d3⟩⟩⟩
  cases Sv with
  | answered _ _ n => exact (n r30).elim
  | on _ n => exact (n G3.asks).elim
  | started _ _ _ _ _ _ _ n => rw [r30] at n; cases n
  | not_started _ _ _ n => rw [r30] at n; cases n
  | ended _ n => exact absurd n (by decide)
  | finished _ _ a b => exact fin a b
  | late _ _ a b => exact fin a b
  | key _ _ _ _ _ _ a b => exact fin a b
  | gone g => exact (ng _ _ _ (by omega) g).elim
  | full g st => exact .inl ⟨e6, by omega, st, g⟩
end
end Sand.Bytes
