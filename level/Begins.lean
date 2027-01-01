-- SPDX-License-Identifier: GPL-2.0-only
import Stood
import NoKeys
import Granted
/-! # A program that is typed begins
The fifth promise of One.lean, `starts`, proved without anything open: Enter, the words, the second look at the disk, the rights, the search for the file (at most 3877 rounds), and the round in which the program begins. What each round of `sys` does is in proofs/ (Starts, Sure, Granted); here the machine goes through them. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides)
open Sys (phase n8 CEL PRC TAB MEM ROW lay table)
variable [Pr : Progs] [B : Boots] {X : Type _}
variable {P : X → State MachineData → State MachineData} {phys : Nat} {src : Nat → List UInt8} {comp : Nat → CompiledA} {N : Nat → Real → Real → Prop} {s : X86KState} {p : Nat → Real} {d : Disks}
/-- `sys` stands at the head of a round in the state `t'`, `n` rounds after the rights were asked for; or the machine has stopped for a reason that has a name, and no disk has changed -/
def Sought (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (b t v : Sys.State) (m e : Nat) : Prop :=
  (∃ (n : Nat) (t' : Sys.State), (Sys.Seeks n v t') ∧ (n ≠ 1) ∧ (Stands b t' (p e)) ∧ (phase t' = 3 ∨ phase t' = 9)) ∨
  ((Bytes.Stopped (p e)) ∧ (Failed p m e ∨ Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)) ∧ ((p e).disks = t.disk))
theorem bad_from {D m m' e : Nat} {f : Prop} (h : m ≤ m') (g : Failed p m' e ∨ Gone p D m' e ∨ f) : Failed p m e ∨ Gone p D m e ∨ f := g.imp (failed_from h) fun g => g.imp (gone_from h) id
/-- **the search comes to an end**: `k`, as many rounds as may still come -/
theorem Believed.seeks (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) {b t v : Sys.State} (S : Sys.Start b) {name : List UInt8} {m : Nat}
    (known : ∀ (n : Nat) (t' : Sys.State), Sys.Seeks n v t' → (∀ (e q : Nat), t'.disk e q = t.disk e q) ∧ (n8 t'.mem (CEL + 72) = n8 t.mem (CEL + 72)) ∧ (phase t' = 5 ∨ phase t' = 7 → (n ≤ 3877) ∧ (Sys.Takes.Sized True t'.next 0 (Sys.m t'.next))) ∧ (phase t' = 3 ∨ phase t' = 5 ∨ phase t' = 7 ∨ phase t' = 9)) (k : Nat) :
    ∀ (n : Nat) (t' : Sys.State) (e : Nat), 3877 < n + k → (m ≤ e) → Sys.Seeks n v t' → Stands b t' (p e) → (phase t' = 5 ∨ phase t' = 7) → ∃ (e' : Nat), (e ≤ e') ∧ (Sought src comp p b t v m e') := by
  induction k with
  | zero => intro n t' e h _ q _ f; have := ((known n t' q).2.2.1 f).1; omega
  | succ k ih =>
    intro n t' e h le q T f
    obtain ⟨kd, kn, ks, _⟩ := known n t' q
    obtain ⟨e1, l1, ⟨t1, r1, T1, _⟩ | ⟨h1, h2, h3⟩⟩ := A.quiet_round R S T (.inr (by unfold Sys.starting; omega)) (ks f).2
    · have q1 : Sys.Seeks (n + 1) v t1 := .more q f r1
      have n1 : n + 1 ≠ 1 := by cases q <;> omega
      obtain ⟨_, _, _, ph⟩ := known _ _ q1
      by_cases g : phase t1 = 5 ∨ phase t1 = 7
      · obtain ⟨e2, l2, w⟩ := ih (n + 1) t1 e1 (by omega) (by omega) q1 T1 g; exact ⟨e2, by omega, w⟩
      · exact ⟨e1, l1, .inl ⟨n + 1, t1, q1, n1, T1, by omega⟩⟩
    · exact ⟨e1, l1, .inr ⟨h1, by rw [kn] at h2; exact bad_from le h2, (h3 (by omega)).trans (funext fun e => funext fun q => kd e q)⟩⟩
/-- the output of the round in which a process begins, cut at record 9 -/
theorem go_cut (x o : List UInt8) : Sys.go x 0 o = o ++ (Sys.enc (9, UInt64.ofNat (PRC 0), UInt64.ofNat (TAB 0), 0) ++ Sys.nxt x 8 (Sys.pRC x 0 + 832) 472 []) := by
  have a1 : Sys.pRC x 0 = UInt64.ofNat (PRC 0) := by unfold Sys.pRC; decide
  have a2 : Sys.tAB x 0 = UInt64.ofNat (TAB 0) := by unfold Sys.tAB; decide
  unfold Sys.go; rw [nxt_behind, Sys.rcd_eq, a1, a2, List.append_assoc]
/-- **`starts`**: a program that is typed begins. Nothing is open here -/
theorem Believed.starts (A : Believed P phys src comp N s) (full : Full512 d) (R : ∀ (n : Nat), Run N s d n p) (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (f : List UInt8)
    (Ty : Typed p m b t k name ws) (Gv : Deal.Given t k) (file : Sandbox.program (Sys.blocks1 t) (Sys.part1 t) name = some f) :
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Started (Failed p m e) (Gone p d' m e) (Full src comp (p e)) (Long (Sys.part1 t) name) b f k ws t (p e)) ∧ (Later src comp p d' b e)) := by
  obtain ⟨En, T⟩ := Ty
  have S := En.start; have r0 := En.rounds; have E := A.endless R
  have f3 : phase t = 3 := En.waits
  obtain ⟨d0, L0, G, o, low, few⟩ := Sys.low_blocks S r0 (by rw [f3]; unfold Sys.starting; decide)
  have D0 : n8 t.mem (CEL + 72) = d0 := G.inv.ours
  have dm : n8 t.mem (CEL + 72) % 4294967296 = n8 t.mem (CEL + 72) := by omega
  dsimp only; rw [dm]
  have hE : ∀ (m : Sys.Mem), Sys.EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Sys.Real b) d0 m → ∀ (j : Nat), j < 4 → Sys.Right m j := fun m h => Sys.right_of (D := b.disk) (d := d0) S.2.2.2 rfl S.2.2.1 m h.1
  have sure := fun (x y : Sys.State) => Sys.typed_sure (t := x) (u := y) S r0 f3 En.key En.some En.most En.whole
  have stop : ∀ {e : Nat}, m ≤ e → Bytes.Stopped (p e) → (Failed p m e ∨ Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)) → (p e).disks = t.disk →
      ∃ (e : Nat), (m < e) ∧ (Started (Failed p m e) (Gone p (n8 t.mem (CEL + 72)) m e) (Full src comp (p e)) (Long (Sys.part1 t) name) b f k ws t (p e)) ∧ (Later src comp p (n8 t.mem (CEL + 72)) b e) := fun {e} h1 h2 h3 h4 => by
    refine ⟨e, ?_, .stopped h3 h2 h4, fun _ _ q => absurd h2 (q.not_stopped (by rw [E.code]; exact A.away))⟩
    rcases Nat.lt_or_eq_of_le h1 with l | l
    · exact l
    · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h2 I).elim
  -- Enter
  obtain ⟨e1, l1, ⟨t1, r1, T1, _⟩ | ⟨h1, h2, h3⟩⟩ := A.quiet_round R S T (.inr (by rw [f3]; unfold Sys.starting; decide)) (sure t t).1
  rotate_left
  · exact stop l1 h1 h2 (h3 (by omega))
  have p1 : phase t1 = 4 := (Sys.enter_round G f3 En.key En.some En.most t1 r1).1
  have G1 := Sys.run_stage hE G t1 r1
  have d1 : t1.disk = t.disk := funext fun e => funext fun q => Sys.quiet G (by omega) r1 e q
  have m1 : m < e1 := by
    rcases Nat.lt_or_eq_of_le l1 with l | l
    · exact l
    · subst l; have q : phase t1 = phase t := by unfold phase; rw [T1.same.1, T.same.1]
      omega
  -- the words
  obtain ⟨e2, l2, ⟨t2, r2, T2, _⟩ | ⟨h1, h2, h3⟩⟩ := A.quiet_round R S T1 (.inr (by rw [p1]; unfold Sys.starting; decide)) ((sure t1 t1).2.1 r1)
  rotate_left
  · exact stop (by omega) h1 (bad_from l1 (by rw [G1.inv.ours, ← D0] at h2; exact h2)) ((h3 (by omega)).trans d1)
  obtain ⟨_, _, _, _, _, f6, _, _, _, _, _, _, _, _, du⟩ := Sys.line_there S r0 f3 En.key En.some En.most En.whole r1 r2
  have G2 := Sys.run_stage hE G1 t2 r2
  have p2 : phase t2 = 6 := (Sys.cell G2 4 (by decide)).symm.trans f6
  have d2 : t2.disk = t.disk := funext fun e => funext fun q => du e q
  -- the second look
  obtain ⟨e3, l3, ⟨v, r3, T3, _⟩ | ⟨h1, h2, h3⟩⟩ := A.quiet_round R S T2 (.inr (by rw [p2]; unfold Sys.starting; decide)) ((sure t1 t2).2.2 r1 r2)
  rotate_left
  · exact stop (by omega) h1 (bad_from (show m ≤ e2 by omega) (by rw [G2.inv.ours, ← D0] at h2; exact h2)) ((h3 (by omega)).trans d2)
  have G3 := Sys.run_stage hE G2 v r3
  have d3 : v.disk = t.disk := funext fun e => funext fun q => (Sys.quiet G2 (by omega) r3 e q).trans (du e q)
  obtain ⟨p3, tk, _, _, _, Rd⟩ := Sys.typed_named S r0 f3 En.key En.some En.most En.whole En.last r1 r2 r3 En.means
  have TS := fun (n : Nat) (t' : Sys.State) (h : Sys.Seeks n v t') => Sys.typed_starts S r0 f3 En.key En.some En.most En.whole En.last En.full r1 r2 r3 En.means h
  have D512 : ∀ (q : Nat), (Sys.part1 t q).length = 512 := fun q => En.full _
  have known : ∀ (n : Nat) (t' : Sys.State), Sys.Seeks n v t' → (∀ (e q : Nat), t'.disk e q = t.disk e q) ∧ (n8 t'.mem (CEL + 72) = n8 t.mem (CEL + 72)) ∧ (phase t' = 5 ∨ phase t' = 7 → (n ≤ 3877) ∧ (Sys.Takes.Sized True t'.next 0 (Sys.m t'.next))) ∧ (phase t' = 3 ∨ phase t' = 5 ∨ phase t' = 7 ∨ phase t' = 9) := fun n t' h => by
    obtain ⟨⟨L, G'⟩, _, _, _, _, dk, _, So, _⟩ := TS n t' h
    refine ⟨dk, G'.inv.ours, fun q => ⟨Sys.found_ends So q, Sys.sought_sure G' D512 (Sys.entry_len name) So q⟩, ?_⟩
    cases So with
    | rights q _ => exact .inl q
    | none _ _ q => exact .inl q
    | asked _ _ _ _ _ _ H => exact .inr (.inl H.phase)
    | wanted _ _ _ _ _ _ _ _ H => exact .inr (.inr (.inl H.phase))
    | known _ _ _ _ _ _ _ _ H => exact .inr (.inr (.inr H.phase))
  -- the rights
  obtain ⟨e4, l4, ⟨w, r4, T4, _⟩ | ⟨h1, h2, h3⟩⟩ := A.quiet_round R S T3 (.inr (by rw [p3]; unfold Sys.starting; decide)) (Sys.Takes.grant_sized ((Sys.cell G3 4 (by decide)).trans p3))
  rotate_left
  · exact stop (by omega) h1 (bad_from (show m ≤ e3 by omega) (by rw [G3.inv.ours, ← D0] at h2; exact h2)) ((h3 (by omega)).trans d3)
  have p4 : phase w = 5 := by
    refine Sys.given_goes G3 p3 (by rw [tk]; exact Sys.few_typed (k := k) En.means) ?_ w r4
    rw [tk]; unfold Deal.Given at Gv ⊢; rw [G3.inv.limit.1, ← G.inv.limit.1, G3.inv.more.2.1, G3.inv.more.2.2.1, ← G.inv.more.2.1, ← G.inv.more.2.2.1]; exact Gv
  -- the search
  obtain ⟨e5, l5, ⟨n, x, q, n1, T5, px⟩ | ⟨h1, h2, h3⟩⟩ := A.seeks (src := src) (comp := comp) R S (name := name) (m := m) known 3877 1 w e4 (by omega) (by omega) (.first r4) T4 (.inl p4)
  rotate_left
  · exact stop (by omega) h1 h2 h3
  obtain ⟨⟨L, G5⟩, _, tab, _, inp, dk, Ld, So, ec, bg⟩ := TS n x q
  have dx : x.disk = t.disk := funext fun e => funext fun q => dk e q
  rcases px with px | px
  · -- too long
    obtain ⟨c, H, I⟩ := id T5
    have Ed : Ended b (p e5) := ⟨c, I, x, H, q.waits S (.more (.more (.more r0 r1) r2) r3) n1 px⟩
    exact ⟨e5, by omega, .long (Sys.back_why So (by rw [ec]; exact file) px n1) Ed (T5.same.2.1.symm.trans dx), fun _ _ q => absurd Ed (q.not_ended (by rw [E.code]; exact A.away))⟩
  · -- it begins
    cases So with
    | rights h => omega
    | none _ _ h => omega
    | asked _ _ _ _ _ _ H => have := H.phase; omega
    | wanted _ _ _ _ _ _ _ _ H => have := H.phase; omega
    | known read f' few' hr h1 h2 h0 tn H =>
      have ef : f' = f := by
        unfold Sandbox.program at file; rw [h1] at file; dsimp only at file; split at file
        · exact Option.some.inj file
        · cases file
      subst ef
      have tot : Fat.total (Sys.part1 t) < 2 ^ 32 := Fat.le_lt _ 4 _
      obtain ⟨_, o5, out, aft, um⟩ := bg f' px h1
      have sz := Sys.known_sure G5 D512 (Sys.entry_len name) (fun q m => by have := hr q m; omega) (by omega) (Sys.ready_given Rd) H h1 h2
      have out' : Sys.m x.next = Sys.go x.next 0 o5 := out
      obtain ⟨_, e6, l6, h6⟩ := A.lap_on R S T5 (.inr (by rw [px]; unfold Sys.starting; decide)) sz (.inr ⟨0, o5, out'⟩)
      have nx : n8 x.mem (CEL + 72) = n8 t.mem (CEL + 72) := G5.inv.ours
      rw [nx] at h6
      have cutx := out'.trans (go_cut x.next o5)
      obtain ⟨k1, k2⟩ := enc_nine 0 (by decide) (Sys.nxt x.next 8 (Sys.pRC x.next 0 + 832) 472 [])
      have ev : o5.length % 16 = 0 := by
        obtain ⟨lr, e, _⟩ := sz
        have h := congrArg List.length (e.symm.trans cutx); rw [Sys.records_length, List.length_append, List.length_append, Sys.enc_length, nxt_len] at h; omega
      rcases h6 with ⟨i, z, o6, w6, l, hi, E1, h4, h5, ⟨k9, ka⟩, h7, h8⟩ | ⟨z, l, _, _, _, h7⟩ | ⟨h3, h4, h5⟩
      · obtain ⟨rfl, rfl⟩ := one_nine (h4 ▸ sz) (h4.symm.trans cutx) h5 ev k9 k1
        obtain rfl : i = 0 := by have := ka.symm.trans k2; unfold PRC at this; omega
        obtain ⟨M, _, dz, el⟩ := aft z (Sys.log_exec h7.log)
        have un : n8 z.mem (CEL + 48) = n8 t.mem (CEL + 48) := el.1.1.2.2.2.2.trans (Sys.unit_kept r0 S (by rw [show n8 t.mem (CEL + 32) = 3 from f3]; decide)).symm
        have key28 := Sys.typed_keys28 S r0 f3 En.key En.some En.most En.whole En.last r1 r2 r3 En.means
        have kb : KeysBegin z := by
          have same : ∀ (a : Nat), 0x12000E0 ≤ a → a + 8 ≤ 0x1200140 → n8 z.mem a = n8 v.mem a := fun a h1 h2 => Sys.n8_congr fun j hj => ((um z (Sys.log_exec h7.log)).2 _ (by unfold Sys.Held; omega)).trans (Sys.given_off _ _ (by omega))
          have k2 := key28.2
          have C : CEL = 0x1200000 := rfl
          exact fun i hi => (same _ (by omega) (by omega)).trans (k2 i hi)
        have row : ∀ (i : Nat), i < 272 → z.mem (ROW 0 + i) = v.mem (Sys.NEW + i) := fun i hi => M.rights i hi
        have pg : ∀ (i : Nat), i < 64 → z.mem (0x1370000 + i) = v.mem (0x1370000 + i) := fun i hi => M.page i hi
        refine ⟨e6, ?_, .begins z E1 (dz.trans dx) ⟨fun i hi => (M.mem i hi).trans (Sys.image_congr (fun j hj => (pg j hj).symm) (fun j hj => (row j hj).symm) i), M.regs, ⟨M.mx, M.low⟩, ?_⟩ (um z (Sys.log_exec h7.log)).1 un kb, h8⟩
        · omega
        · obtain ⟨e, _⟩ := Sys.table_congr (m := v.mem) (m' := z.mem) (a := Sys.NEW) (a' := ROW 0) (fun i hi => (row i hi).symm) (Sys.few_table (k := k) tab (Sys.few_typed En.means))
          refine Sys.table_word (e.symm.trans tab) (.trans (Sys.n8_congr fun i hi => ?_) key28.1) (Sys.typed_screen En.means)
          rw [(um z (Sys.log_exec h7.log)).2 _ (by unfold Sys.Held Sys.WORD Sys.PRC; omega)]; unfold Sys.given Sys.WORD Sys.PRC
          have C : CEL = 0x1200000 := rfl
          rw [if_neg (by omega), if_pos (by omega)]; exact congrArg v.mem (by omega)
      · exact absurd k1 (heeds_none h7 _ _ cutx ev)
      · exact stop (by omega) h3 (bad_from (show m ≤ e5 by omega) (h4.imp (fun q => q.2) id)) ((h5 (by omega)).trans dx)
/-- **all six promises for the machine, from `Believed` alone** -/
theorem promises (A : Believed P phys src comp N s) : Promises src comp N s :=
  promises_from A (fun _ _ R => A.stands R) fun _ _ full R m b t k name ws f Ty Gv file => A.starts full R m b t k name ws f Ty Gv file
end Sand.Bytes
