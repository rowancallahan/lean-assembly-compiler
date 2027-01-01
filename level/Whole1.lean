-- SPDX-License-Identifier: GPL-2.0-only
import Script
import Story
import Boots2
import Disk1
/-! # One whole run
A machine that has everything of `Believed`, a disk with a program of 36 bytes, and a run from the first instruction on: `r:2 w:2 S a x` and Enter are typed, the program begins, reads block 2568, is refused block 0, and ends; the prompt is back. Or, at some step, a program of nano gives up; that they do not is not proved here. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Sys (phase n8 CEL PRC TAB MEM ROW table M0 M25 Begins1 Loose Rcs kd ra rb rc)
attribute [local instance] able
/-- the machine has stopped, and a program of nano gives nothing on the bytes that lie in its input -/
def Gave (src : Nat → List UInt8) (comp : Nat → CompiledA) (r : Real) : Prop := (Bytes.Stopped r) ∧ (∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (semOf (src k) (comp k) (Base.slice (view (memOf r.cpu)) 0 n) = none))
theorem Quit.gave {src : Nat → List UInt8} {comp : Nat → CompiledA} {r : Real} (h : Quit src comp r) : Gave src comp r := by
  obtain ⟨st, k, n, h1, h2, _, h3⟩ := h; exact ⟨st, k, n, h1, h2, h3⟩
/-! ## Nothing else stops the 25 rounds -/
/-- a record that fits is not refused -/
theorem no_refuse [P : Progs] {t : Sys.State} {l : List Sys.Rec} (e : Sys.m t.next = l.flatMap Sys.enc) (ok : l.all Sys.fits1 = true) : ¬ Refuses (F := Boots.firm (B := able)) t := by
  rintro ⟨o, r, h1, h2, h3, h4⟩
  obtain ⟨l1, l2, e1, _, e3⟩ := flat_cut l o r (e.symm.trans h1) h2
  cases l2 with
  | nil => exact h3 (by rw [e3]; rfl)
  | cons q l2 =>
    have fq := List.all_eq_true.1 ok q (by rw [e1]; simp)
    have h16 : r.take 16 = Sys.enc q := by rw [e3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
    obtain ⟨f0, f4, f8, f12⟩ := nat4_enc h16
    have l16 : 16 ≤ r.length := by rw [e3, List.flatMap_cons, List.length_append, Sys.enc_length]; omega
    have g0 : Base.nat4 r 0 = ra q := f0
    have g4 : Base.nat4 r 4 = rb q := f4
    have g8 : Base.nat4 r 8 = rc q := f8
    have g12 : Base.nat4 r 12 = kd q := f12
    have sz : Code.SIZE = 0x12000000 := by decide
    have ow : Code.OWN = 0x2000000 := by decide
    have dk : Firm.disks (self := Boots.firm (B := able)) = 1 := rfl
    have wh := able_whole
    unfold Sys.fits1 at fq; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fq
    rcases h4 with h | h | h
    · unfold Odd at h; rw [g0, g4, g8, g12, sz] at h; omega
    · unfold Ill at h; rw [g0, g8, g12, sz, ow, dk] at h
      rcases h with h | ⟨k, h | h | h⟩ | h | h | h
      · omega
      · omega
      · have a0 : ra q = 0 := by omega
        rw [a0] at h; exact h wh
      · exact h
      · omega
      · omega
      · omega
    · rw [g12] at h
      have k : kd q = 1 ∨ kd q = 2 ∨ kd q = 3 ∨ kd q = 4 ∨ kd q = 5 ∨ kd q = 6 ∨ kd q = 8 ∨ kd q = 9 ∨ kd q = 10 ∨ kd q = 11 ∨ kd q = 12 ∨ kd q = 13 ∨ kd q = 14 ∨ kd q = 15 ∨ kd q = 16 := by omega
      have all : ∀ k ∈ [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16], ∃ q ∈ Code.kinds, q.1 = k := by decide
      obtain ⟨y, y1, y2⟩ := all (kd q) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact k)
      exact h y y1 y2
/-- only the rounds 1 to 5 run a program that checks, and these do not look for a key -/
theorem checks_all : ∀ n < 25, ((Rcs n).all fun r => !(kd r == 3 && (ra r == 4 || ra r == 5))) = true ∨ ((Rcs n).any (fun r => kd r == 5) = false) := by decide +kernel
theorem some_give {k : Nat} {x : List UInt8} (h : k = 4 ∨ k = 5) (g : (Sys.gives' k x).length = Sys.size' k) : six.sem k x ≠ [] := fun z => by
  have z : sixGive k x = [] := z
  obtain ⟨_, _, _, _, g4, g5⟩ := six_give x
  unfold Sys.gives' Sys.size' at g
  rcases h with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, ← g4, z, List.length_nil] at g; omega
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl, ← g5, z, List.length_nil] at g; omega
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA}
theorem safe1 {n : Nat} {t : Sys.State} (h : Begins1 Disk1.disk n t) (hn : n < 25) : Safe (P := named src comp) t := by
  letI P : Progs := named src comp
  have e := Sys.out_near h hn
  refine ⟨no_refuse (P := named src comp) e (Sys.fits_all n hn), ?_⟩
  rintro k n' m k45 C z
  obtain ⟨o, r, D, h1, h2, h3, h4, h5, E⟩ := C
  obtain ⟨l1, l2, e1, e2, e3⟩ := flat_cut (Rcs n) o r (e.symm.trans h1) h2
  cases l2 with
  | nil => rw [e3] at h3; exact absurd h3 (by decide)
  | cons q l2 =>
    have h16 : r.take 16 = Sys.enc q := by rw [e3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
    obtain ⟨f0, f4, _, f12⟩ := nat4_enc h16
    have g0 : ra q = k := f0.symm.trans h4
    have g4 : rb q = n' := f4.symm.trans h5
    have g12 : kd q = 3 := f12.symm.trans h3
    have no5 : (Rcs n).any (fun r => kd r == 5) = false := (checks_all n hn).resolve_left fun a => by
      have := List.all_eq_true.1 a q (by rw [e1]; simp); rw [g12, g0] at this; rcases k45 with rfl | rfl <;> exact absurd this (by decide)
    have small : n < 11 := by
      refine Nat.lt_of_not_le fun l => ?_
      have a : ∀ n < 25, 11 ≤ n → (Rcs n).any (fun r => kd r == 5) = true := by decide +kernel
      rw [a n hn l] at no5; cases no5
    have g := Sys.calls_give (key := 0) (s := ((Sys.Ts n).1, Sys.gap n)) ⟨h.disk, h.mem, h.next⟩ (Sys.does (fun q hq => Disk1.first2 q hq) hn 0 (.inr (.inr rfl))) (Sys.okl_all n hn) no5 l1 l2 q ⟨m, D, t.next⟩ e1 g12 (by rw [g0]; exact k45) (by rw [← e2]; exact E)
    rw [g0, g4] at g
    exact some_give k45 g z
theorem want_small (i : Nat) : Sys.want i < 65536 := by
  by_cases h : i < 25
  · have : ∀ i < 25, Sys.want i < 65536 := by decide +kernel
    exact this i h
  · unfold Sys.want Sys.keyAt; rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show 14 ≤ i - 11; omega)]; decide
/-- **what stands there when Enter is pressed** -/
theorem line_typed {b t : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (h : Begins1 Disk1.disk 25 t) :
    (Sys.Entered b t ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ [83] [[97], [120]]) ∧ (Deal.Given t ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩) ∧ (Sys.lineOf t = "r:2 w:2 S a x".toUTF8.toList) ∧ (Sys.part1 t = Disk1.part) ∧ (Sys.blocks1 t = 2560) := by
  have C : CEL = 0x1200000 := rfl
  have near := h.same (by decide)
  have cell : ∀ (k : Nat), k < 64 → k ≠ 1 → k ≠ 6 → n8 t.mem (CEL + 8 * k) = n8 M25 (CEL + 8 * k) := fun k a b c => Sys.n8_congr fun i hi => near _ (by unfold Loose; omega)
  have c4 : phase t = 3 := (cell 4 (by decide) (by decide) (by decide)).trans (Sys.at_phase (d := Disk1.disk))
  have c2 : n8 t.mem (CEL + 16) = 13 := (cell 2 (by decide) (by decide) (by decide)).trans Sys.at_key
  have c12 : n8 t.mem (CEL + 96) = 13 := (cell 12 (by decide) (by decide) (by decide)).trans Sys.at_long
  have c9 : n8 t.mem (CEL + 72) = 0 := (cell 9 (by decide) (by decide) (by decide)).trans Sys.at_disk
  have c10 : n8 t.mem (CEL + 80) = 2999 := (cell 10 (by decide) (by decide) (by decide)).trans Sys.at_last
  have li : Sys.lineOf t = "r:2 w:2 S a x".toUTF8.toList := by
    have l : Sys.slice t.mem Sys.LIN 13 = Sys.slice M25 Sys.LIN 13 := by
      unfold Sys.slice; refine List.map_congr_left fun i hi => near _ ?_
      have := List.mem_range.1 hi; have e : Sys.LIN = 0x1321000 := rfl; unfold Loose; omega
    have w : Sys.slice M25 Sys.LIN 13 = "r:2 w:2 S a x".toUTF8.toList := by decide +kernel
    unfold Sys.lineOf; rw [c12, l, w]
  have b0 : Disk1.disk (0 % 4294967296) 0 = Sys.mark0 := Disk1.first2 0 (by decide)
  refine ⟨⟨S, r, c4, c2, by rw [c12]; decide, by rw [c12]; decide, by rw [li]; decide +kernel, by rw [c10]; decide, fun e => by rw [h.disk]; exact Disk1.full _ _, ?_⟩, ⟨?_, ?_⟩, li, ?_, ?_⟩
  · rw [li]; unfold Sys.layoutOf; rw [c9, c10, h.disk, b0]; decide +kernel
  · have l : table t.mem Sys.LIM = table M25 Sys.LIM := by
      have few : Sys.Few M25 Sys.LIM := by unfold Sys.Few; decide +kernel
      have L : Sys.LIM = 0x1338110 := rfl
      exact (Sys.table_congr (fun i hi => (near _ (by unfold Loose; omega)).symm) few).1.symm
    rw [l]; decide +kernel
  · have c26 : n8 t.mem (CEL + 208) = n8 M25 (CEL + 208) := cell 26 (by decide) (by decide) (by decide)
    have c27 : n8 t.mem (CEL + 216) = n8 M25 (CEL + 216) := cell 27 (by decide) (by decide) (by decide)
    rw [c26, c27]; decide +kernel
  · funext q; unfold Sys.part1; rw [c9, h.disk, b0, show Sys.begin1 Sys.mark0 = 8 by decide +kernel]; rfl
  · unfold Sys.blocks1; rw [c9, h.disk, b0]; decide +kernel
/-- a run that is the machine's up to step `m`, and from there on, has no end -/
theorem no_end [P : Progs] {K : Nat → Option Nat} {s : X86KState} {d : Disks} {m : Nat} {C : UInt64 → Option UInt8} (U : Upto K ⟨s, d⟩ m C) (o : On K (play K ⟨s, d⟩) m) : Unending (fun k => Plays (K k)) s d (play K ⟨s, d⟩) := fun n => ⟨rfl, fun k hk => by
  by_cases h : k < m
  · exact (U.steps k (Nat.zero_le k) h).1
  · exact (o n k (by omega) hk).1⟩
/-- **THE WHOLE RUN.** `src`, `comp`: nano's six texts and what its compiler makes of them, as in `Believed.programs`. There are keys `K` such that the machine has every line of `Believed`, its run `p` has no end, and in this run the line is typed and everything follows that `Whole` says, or a program of nano gives up -/
theorem whole_run (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) :
    ∃ (K : Nat → Option Nat), (letI : Progs := named src comp; (Believed Level.mover 36 src comp (fun k => Plays (K k)) (ableOf comp s0)) ∧
      (let p := play K ⟨ableOf comp s0, Disk1.disk⟩; (Unending (fun k => Plays (K k)) (ableOf comp s0) Disk1.disk p) ∧
        ((∃ (e : Nat), Gave src comp (p e)) ∨
         (∃ (m : Nat) (b t : Sys.State), (Typed p m b t ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ [83] [[97], [120]]) ∧ (Sys.lineOf t = "r:2 w:2 S a x".toUTF8.toList) ∧
          ((∃ (e : Nat), Gave src comp (p e)) ∨ (∃ (e0 e1 e2 e3 e4 e5 e6 : Nat) (v0 t1 v1 t2 v2 t3 : Sys.State), Whole b ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ (Sandbox.input [[97], [120]]) Disk1.secret Disk1.disk p m e0 e1 e2 e3 e4 e5 e6 v0 t1 v1 t2 v2 t3)))))) := by
  letI P : Progs := named src comp
  let r0 : Real := ⟨ableOf comp s0, Disk1.disk⟩
  have L : Loaded (P := named src comp) (B := able) src comp (ableOf comp s0) := able_loaded comp s0 made sem fit
  have bel := fun K => plays_believed s0 K made sem fit
  have box := L.box
  have stop : ∀ {K : Nat → Option Nat} {m : Nat}, Upto K r0 m (ableOf comp s0).code → Bytes.Stopped (play K r0 m) → Unending (fun k => Plays (K k)) (ableOf comp s0) Disk1.disk (play K r0) := fun {K m} U st => by
    obtain ⟨l, c, o, I⟩ := st
    exact no_end U (stopped_on L.programs L.away (play_runs K r0) U.small o I U.code)
  -- the start, without a key
  obtain ⟨e, G0, c0, d0, h⟩ := first_plays (K := fun _ => none) (p := play (fun _ => none) r0) L rfl (play_runs _ r0) (fun _ x h => by cases h) rfl
  have U0 : Upto (fun _ => none) r0 e (ableOf comp s0).code := ⟨fun _ x h => (by cases h), G0, c0⟩
  rcases h with ⟨st, po⟩ | ⟨c1, rd, S, T⟩
  · exact ⟨_, bel _, stop U0 st, .inl ⟨e, st, 0, 512, by decide, by decide, po⟩⟩
  obtain ⟨known, pu⟩ := able_start rd
  have b0 : Begins1 Disk1.disk 0 ⟨view c1.mem, (play (fun _ => none) r0 0).disks, Base.slice (view c1.mem) 0 512⟩ := by
    refine ⟨rfl, fun i lt ni => known i ?_, ?_, fun i _ => ?_⟩
    · have q : ∀ (a b : Nat), (a, b) ∈ (Sys.Ts 0).1 → ¬ (a ≤ i ∧ i < b) := fun a b m z => ni ⟨_, m, z⟩
      have q1 := q 0x1300008 0x1300010 (by decide +kernel); have q2 := q 0x1370000 0x1370040 (by decide +kernel); have q3 := q 0x2000000 (2 ^ 40) (by decide +kernel)
      unfold Known1; omega
    · rw [Base.slice_len]; decide +kernel
    · by_cases h : i < 512
      · have z : view c1.mem i = 0 := (known i (by unfold Known1; omega)).trans (by unfold M0; exact Sys.patch_out i (by omega))
        have l : i < (Base.slice (view c1.mem) 0 512).length := by rw [Base.slice_len]; exact h
        have g := Base.slice_get (view c1.mem) 0 512 i h
        rw [g, Nat.zero_add, z]; show _ = Sys.z0.getD i 0; unfold Sys.z0; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl
      · show _ = Sys.z0.getD i 0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [Base.slice_len]; omega), List.getElem?_eq_none (show Sys.z0.length ≤ i by unfold Sys.z0; rw [List.length_replicate]; omega)]
  have run : ∀ {n : Nat} {t : Nat → Sys.State}, n ≤ 25 → Chain _ Sys.want n t → Begins1 Disk1.disk n (t n) := fun {n t} hn Ch =>
    Sys.near (fun q hq => Disk1.first2 q hq) b0 t Ch.first n hn Ch.round Ch.key
  -- the keys
  obtain ⟨K, m, U, h⟩ := types L.programs L.away box S pu want_small (N := 25) (fun n t hn Ch => safe1 (run (by omega) Ch) hn) U0 T 25 (Nat.le_refl 25)
  rcases h with ⟨t, Ch, T1⟩ | ⟨st, k, n, h1, h2, _, h4⟩
  rotate_left
  · exact ⟨K, bel K, stop U st, .inl ⟨m, st, k, n, h1, h2, h4⟩⟩
  obtain ⟨U1, eq⟩ := U.press (x := 0) (by decide)
  rw [← eq] at T1
  have on := stands_on L.programs L.away (play_runs (press1 K m 0) r0) U1.small box S pu T1 U1.code
  have un := no_end U1 on
  have rs : ∀ (n : Nat), n ≤ 25 → Sys.Rounds _ (t n) := fun n => by
    induction n with
    | zero => intro _; rw [Ch.first]; exact .none _
    | succ n ih => intro hn; exact .more (ih (by omega)) (Ch.round n (by omega))
  obtain ⟨En, Gv, li, pa, bl⟩ := line_typed S (rs 25 (Nat.le_refl 25)) (run (Nat.le_refl 25) Ch)
  have dt : (t 25).disk = Disk1.disk := (run (Nat.le_refl 25) Ch).disk
  refine ⟨press1 K m 0, bel _, un, .inr ⟨m, _, t 25, ⟨En, T1⟩, li, ?_⟩⟩
  have st := (bel (press1 K m 0)).story un (fun a q => Disk1.full a q) (fun i j hi => not_failed fun k a b => on j k (by omega) b) (fun i j D hi => not_gone (fun k a b => on j k (by omega) b) D) ⟨En, T1⟩ Gv (by rw [pa, bl]; exact Disk1.there) (by
    rw [pa]; rintro ⟨read, w, l⟩; have := Disk1.short w; omega) (by rw [dt]; exact fun a q => Disk1.full a q) (by decide) (by decide) (data := Disk1.secret) (by rw [dt]; decide +kernel)
  rw [dt] at st
  exact st.imp (fun ⟨e, _, q⟩ => ⟨e, q.gave⟩) id
end
end Sand.Bytes
