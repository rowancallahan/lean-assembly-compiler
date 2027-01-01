-- SPDX-License-Identifier: GPL-2.0-only
import Keyed
import Machine86
import Starts
/-! # The program file is loaded and started
`typed_starts` (proofs/Starts.lean) says what lies in the memory of process 0 before its first step, for any program file. Here the file is one of files/process/build.sh, and it follows that all is as `machine_files` (Machine86.lean) wants it: `Now`, `Handed`, `Begins`. -/
set_option autoImplicit false
namespace Carry
open Proven.Top Proven.Top.Alloc X86K Code Asm JT NanoMain
theorem head_len (n : Nat) : (head n).length = 15 := by unfold head; rw [List.length_append, show (bs (C.e103 (bpush [] 233) 4081)).length = 5 by decide +kernel]; rfl
end Carry
namespace Joined
open Proven.Top X86K
open Box.X64 (Fetch Choice cpuOf pcOf why go)
open Files (Order Cmd)
/-- **the program file `f` is the one that was built** for the command `cmd`: at 0 its number and the jump to rounds.lean, at 0x10 `int 0x80` and `jmp r15`, at 0x1000 rounds.lean, at 0x2000 what nano's compiler makes of files/nano/change.lean; what lies between these is not looked at. files/process/build.sh compares each of these pieces -/
structure Built (f : List UInt8) (cmd : Cmd) (comp : Proven.Top.Alloc.CompiledA) : Prop where
  made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp
  short : comp.code.length ≤ 0x100000
  pieces : ∀ (i : Nat) (b : UInt8), Carry.coding cmd comp.code (0x80000000 + i) = some b → f[i]? = some b
/-- the code of the process, as Kraken wants it: these pieces, where the process has them -/
def codeOf (cmd : Cmd) (comp : Proven.Top.Alloc.CompiledA) : UInt64 → Option UInt8 := fun x => Carry.coding cmd comp.code x.toNat
theorem coding_low {cmd : Cmd} {l : List UInt8} (a : Nat) (h : ¬ (0x80000000 ≤ a ∧ a < 0x80002000 + l.length)) : Carry.coding cmd l a = none := by
  have hl : (Carry.head cmd.start.toNat).length = 15 := Carry.head_len _
  unfold Carry.coding; split
  · exact List.getElem?_eq_none (by omega)
  repeat (split; · omega)
  rfl
theorem ld8_view (m : Nat → UInt8) (a : Nat) : (Asm.ld8 m a).toNat = Sys.n8 m a := by
  have l : ∀ (b : Nat), Base.slice m b 8 = [m b, m (b + 1), m (b + 2), m (b + 3), m (b + 4), m (b + 5), m (b + 6), m (b + 7)] := fun b => rfl
  have b0 := (m a).toNat_lt; have b1 := (m (a + 1)).toNat_lt; have b2 := (m (a + 2)).toNat_lt; have b3 := (m (a + 3)).toNat_lt; have b4 := (m (a + 4)).toNat_lt; have b5 := (m (a + 5)).toNat_lt; have b6 := (m (a + 6)).toNat_lt; have b7 := (m (a + 7)).toNat_lt
  unfold Asm.ld8; rw [l, UInt64.toNat_ofNat']; unfold Sys.n8 Base.nat8 Base.nat4; simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reducePow]; omega
/-- there is such a file, if nano's compiler takes the text and what it gives leaves room in 1 MiB -/
theorem built_some (cmd : Cmd) {comp : Proven.Top.Alloc.CompiledA} (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0xFE000) : ∃ (f : List UInt8), (Built f cmd comp) ∧ (f.length ≤ 0x100000) := by
  refine ⟨(List.range (0x2000 + comp.code.length)).map fun i => (Carry.coding cmd comp.code (0x80000000 + i)).getD 0, ⟨made, by omega, fun i b h => ?_⟩, by rw [List.length_map, List.length_range]; omega⟩
  have r : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80002000 + comp.code.length := Classical.byContradiction fun z => by rw [coding_low _ z] at h; cases h
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, h]; rfl
/-- a table with one space to write -/
theorem table_one {m : Sys.Mem} {a : Nat} {p : Sandbox.Space} (h : (Sys.table m a).write = [p]) : (Sys.n8 m (a + 144) = p.first) ∧ (Sys.n8 m (a + 152) = p.count) := by
  unfold Sys.table at h; dsimp only at h; generalize Sys.n8 m (a + 8) = n at h
  cases n with
  | zero => cases h
  | succ n => unfold Sys.sp at h; injection h with h _; subst h; exact ⟨rfl, rfl⟩
/-- **the process in the memory `m` is one that `Handed` speaks of** -/
theorem placed (some_state : X86KState) (d : Nat → List UInt8) {m : Sys.Mem} {f : List UInt8} {cmd : Cmd} {comp : Proven.Top.Alloc.CompiledA} {words : List _root_.Text} {e k : Nat → UInt8} {p : Sandbox.Space} (B : Built f cmd comp)
    (M : Sys.Made' f (Carry.spoken words) e k (Sys.first (Carry.spoken words).length) m) (few : (Carry.spoken words).length ≤ 256) (sf : f.length ≤ 0x100000) (ends : ∀ w ∈ words, 0 ∉ w) (row : Sys.table m (Sys.ROW 0) = ⟨[p], [p], false, false, false⟩) (range : p.count < 2 ^ 32) :
    ∃ (E : Carry.Env) (K : X86KState), (Carry.Handed E comp d p cmd words K) ∧ (At K m False) ∧ (K.code = codeOf cmd comp) := by
  obtain ⟨dm, hd⟩ := Carry.mem_some fun x => if Carry.sees x.toNat 1 ∨ (Rounds.WORK ≤ x.toNat ∧ x.toNat < Rounds.TOP) then some (m (Sys.lay 0 x.toNat)) else none
  let E : Carry.Env := ⟨Files.coded, UInt64.ofNat Rounds.GATE, UInt64.ofNat Rounds.NANO, UInt64.ofNat Rounds.STOP, p.first, p.count, Carry.view d p, Carry.spoken words⟩
  let K : X86KState := { some_state with code := codeOf cmd comp, core := { some_state.core with pc := Int64.ofNat 0x80000000, data := { cpuOf m (Sys.PRC 0) with dmem := dm } } }
  have fl := M.mem
  have ds : ∀ a < 2 ^ 64, K.core.data.dmem[BitVec.ofNat 64 a]? = if Carry.sees a 1 ∨ (Rounds.WORK ≤ a ∧ a < Rounds.TOP) then some (m (Sys.lay 0 a)) else none := fun a ha => by
    show dm[BitVec.ofNat 64 a]? = _; rw [hd]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have mm : ∀ a, Carry.sees a 1 → Carry.memOf K a = m (Sys.lay 0 a) := fun a o => by
    unfold Carry.memOf; rw [if_pos o, ds a (by unfold Carry.sees Carry.can at o; omega), if_pos (.inl o)]; rfl
  have reg : ∀ j, j < 16 → rg K.core.data j = UInt64.ofNat (Sys.first (Carry.spoken words).length j) := fun j hj => by
    have e : rg K.core.data j = Box.X64.reg m (Sys.PRC 0) j := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [e]; unfold Box.X64.reg; exact congrArg _ (M.regs j (by omega))
  have pcs : pcOf m (Sys.PRC 0) = Int64.ofNat 0x80000000 := by unfold pcOf; exact congrArg _ (M.regs 16 (by decide))
  have piece : ∀ (a : Nat) (b : UInt8), Carry.coding cmd comp.code a = some b → (0x80000000 ≤ a ∧ a < 0x80200000) ∧ (m (Sys.lay 0 a) = b) := fun a b h => by
    have r : 0x80000000 ≤ a ∧ a < 0x80002000 + comp.code.length := Classical.byContradiction fun z => by rw [coding_low a z] at h; cases h
    have := B.short; refine ⟨by omega, ?_⟩
    have g := B.pieces (a - 0x80000000) b (by rw [show 0x80000000 + (a - 0x80000000) = a by omega]; exact h)
    have l : a - 0x80000000 < f.length := by
      rcases Nat.lt_or_ge (a - 0x80000000) f.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at g; cases g
    unfold Sys.lay Sys.MEM; rw [if_pos (by omega), show 0x2000000 + 0x4000000 * 0 + (a - 0x80000000) = 0x2000000 + (a - 0x80000000) by omega, fl _ (by omega)]
    unfold Sys.image; rw [if_pos l, List.getD_eq_getElem?_getD, g]; rfl
  have A : At K m False := by
    refine ⟨rfl, by rw [if_neg (fun z => z)]; exact pcs, fun x b e => ?_, fun a b e => piece _ _ e⟩
    have e : dm[x]? = some b := e; rw [hd] at e; split at e
    · rename_i z; injection e with e; exact ⟨areas z, e⟩
    · cases e
  have hl : (Carry.head cmd.start.toNat).length = 15 := Carry.head_len _
  have len := Carry.all_length
  have rw8 := table_one (congrArg Sandbox.Rights.write row)
  have eP : Sys.ROW 0 = 0x1330400 := rfl
  have num8 : ∀ (b n : Nat), n < 2 ^ 64 → (∀ (i : Nat), b ≤ i → i < b + 8 → Carry.sees i 1) → Sys.n8 (fun i => m (Sys.lay 0 i)) b = n → Asm.ld8 (Carry.memOf K) b = UInt64.ofNat n := fun b n hn o h => by
    apply UInt64.toNat_inj.1; rw [ld8_view, Carry.un n hn, ← h]
    exact Sys.n8_congr fun i hi => mm _ (o _ (by omega) (by omega))
  have right : ∀ (i : Nat), i < 272 → m (Sys.lay 0 (0x801FF100 + i)) = m (0x1330400 + i) := fun i hi => by
    rw [M.rights i hi]; unfold Sys.lay Sys.MEM; rw [if_pos (by omega), show 0x2000000 + 0x4000000 * 0 + (0x801FF100 + i - 0x80000000) = 0x2000000 + (0x1FF100 + i) by omega, fl _ (by omega)]
    unfold Sys.image; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  refine ⟨E, K, ⟨⟨fun x hx i hi => ?_, fun a o => ?_, fun a o1 o2 => ?_, fun a o1 o2 o3 => ?_⟩, ⟨B.made, rfl, by show _ ≤ (UInt64.ofNat Rounds.NANO).toNat ∧ (UInt64.ofNat Rounds.NANO).toNat % 4 = 0; decide, by have := B.short; show (UInt64.ofNat Rounds.NANO).toNat + _ ≤ _; rw [Carry.un _ (by decide)]; simp only [Rounds.NANO]; omega, fun i h => ?_, fun i h => ?_⟩, (by decide +kernel : UInt64.ofBitVec (Int64.ofNat 0x80000000).toBitVec = 0x80000000), fun i hi => ?_, ?_, rfl, rfl⟩, A, rfl⟩
  · obtain ⟨g1, g2, g3⟩ := Carry.image x hx
    have e : (UInt64.ofNat x.1 + i.toUInt64).toNat = x.1 + i := by rw [Carry.add_off]; exact Carry.un _ (by omega)
    show Carry.coding _ _ _ = _; unfold Carry.coding; rw [e, if_neg (by omega), if_pos (by omega)]
    have := congrArg (·[i]?) g3; rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at this
    rw [← this, show x.1 + i - 0x80001000 = x.1 - 0x80001000 + i by omega]
  · rw [ds a (by unfold Carry.sees Carry.can at o; omega), if_pos (.inl o)]; rfl
  · rw [ds a (by simp only [Rounds.TOP] at o2; omega), if_pos (.inr ⟨o1, o2⟩)]; rfl
  · rw [ds a (by omega), if_neg]; rintro (z | z); exact o3 z; simp only [Rounds.WORK, Rounds.TOP] at z; omega
  · have e : (UInt64.ofNat Rounds.NANO + i.toUInt64).toNat = 0x80002000 + i := by have := B.short; rw [Carry.add_off]; exact Carry.un _ (by simp only [Rounds.NANO]; omega)
    show Carry.coding _ _ (UInt64.ofNat Rounds.NANO + i.toUInt64).toNat = _; unfold Carry.coding; rw [e, if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem h
  · have e : (UInt64.ofNat Rounds.GATE + i.toUInt64).toNat = 0x80000010 + i := by rw [Carry.add_off]; exact Carry.un _ (by simp only [Rounds.GATE]; omega)
    show Carry.coding _ _ (UInt64.ofNat Rounds.GATE + i.toUInt64).toNat = _; unfold Carry.coding; rw [e, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem h
  · have e : ((0x80000000 : UInt64) + i.toUInt64).toNat = 0x80000000 + i := by rw [show (0x80000000 : UInt64) = UInt64.ofNat 0x80000000 from rfl, Carry.add_off]; exact Carry.un _ (by omega)
    show Carry.coding _ _ _ = _; unfold Carry.coding; rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hi
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, ends, ?_, ?_, rfl, by show p.count < _; omega, ?_⟩
    · rw [← Carry.cpuOf_reg _ 7 (by decide)]; exact reg 7 (by decide)
    · rw [← Carry.cpuOf_reg _ 6 (by decide)]; exact reg 6 (by decide)
    · refine List.ext_getElem (by simp [Base.slice]) fun i h1 h2 => ?_
      simp only [Base.slice, List.getElem_map, List.getElem_range]
      refine (mm _ (by unfold Carry.sees; omega)).trans ?_
      unfold Sys.lay Sys.MEM; rw [if_neg (by omega), if_pos (by omega), show 0x2000000 + 0x4000000 * 0 + 0x200000 + (0x81000000 + i - 0x81000000) = 0x2000000 + (0x200000 + i) by omega, fl _ (by omega)]
      unfold Sys.image; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    · refine num8 _ _ (show p.first < 2 ^ 64 by rw [← rw8.1]; exact Sys.n8_lt _ _) (fun i i1 i2 => by unfold Carry.sees; omega) (Eq.trans (Sys.n8_congr fun i hi => ?_) rw8.1)
      rw [eP]; exact (congrArg (fun x => m (Sys.lay 0 x)) (show 0x801FF190 + i = 0x801FF100 + (0x90 + i) by omega)).trans ((right _ (by omega)).trans (congrArg m (by omega)))
    · refine num8 _ _ (show p.count < 2 ^ 64 by rw [← rw8.2]; exact Sys.n8_lt _ _) (fun i i1 i2 => by unfold Carry.sees; omega) (Eq.trans (Sys.n8_congr fun i hi => ?_) rw8.2)
      rw [eP]; exact (congrArg (fun x => m (Sys.lay 0 x)) (show 0x801FF198 + i = 0x801FF100 + (0x98 + i) by omega)).trans ((right _ (by omega)).trans (congrArg m (by omega)))
    · refine num8 _ 0 (by decide) (fun i i1 i2 => by unfold Carry.sees Carry.can; omega) (Sys.n8_poke (v := 0) (fun i hi => ?_) (by decide))
      show m (Sys.lay 0 (2196766736 + i)) = _
      unfold Sys.lay Sys.MEM; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 0x2000000 + 0x4000000 * 0 + 0x400000 + (2196766736 + i - 0x82000000) = 0x2000000 + (0x400000 + (2196766736 - 0x82000000) + i) by omega, fl _ (by omega)]
      unfold Sys.image; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
/-- **the round in which the program begins**: `s` is in state 9, and in this round come the records `o`, record 9 for process 0, and what brings the next round (`go`); behind it all is as `machine_files` wants it -/
theorem started (some_state : X86KState) {X : Sys.Mem → Prop} {L Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {fetch : Fetch} {s u : Sys.State} {o f : List UInt8} {l : List Order} {cmd : Cmd} {comp : Proven.Top.Alloc.CompiledA} {words : List _root_.Text} {e k : Nat → UInt8} {p : Sandbox.Space}
    (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (G : Sys.Good X False L D d s) (p9 : Sys.phase s = 9) (Ld : Sys.Loads Kr s) (full : ∀ (b : Nat), (s.disk d b).length = 512) (B : Built f cmd comp) (few : (Carry.spoken words).length ≤ 256) (sf : f.length ≤ 0x100000) (ends : ∀ w ∈ words, 0 ∉ w) (range : p.count < 2 ^ 32)
    (row : ∀ (m : Sys.Mem), (∀ (i : Nat), i < 272 → m (0x1330400 + i) = k i) → Sys.table m (Sys.ROW 0) = ⟨[p], [p], false, false, false⟩) (eo : Sys.m s.next = Sys.go s.next 0 o)
    (H : Sys.After o s (fun q => (Sys.Made' f (Carry.spoken words) e k (Sys.first (Carry.spoken words).length) q.mem) ∧ (Sys.n8 q.mem 0x1200070 = 0) ∧ (q.disk = s.disk) ∧ (X q.mem))) (Hw : Sys.After o s fun q => Sys.n8 q.mem (Sys.WORD 0) = 0) (g : Sys.Log (Nine fetch) d (Sys.m s.next) s u l) :
    (Now X L Kr D d p u) ∧ (u.disk = s.disk) ∧ (∃ (E : Carry.Env) (K : X86KState), (Carry.Handed E comp (u.disk d) p cmd words K) ∧ ((Begins fetch E.stop K u) ∨ (EndsAtOnce fetch E.stop K u)) ∧ (K.code = codeOf cmd comp)) := by
  have R := Sys.run_begins hX G p9 Ld u (Sys.log_exec g)
  have fu := Sys.log_full g full
  rw [eo] at g; obtain ⟨_, q, w, _, lg, ⟨n9, qu, p8⟩⟩ := Sys.go_log g
  obtain ⟨M, c14, dk, xq⟩ := H q (Sys.log_exec lg)
  have r0 := hX _ xq 0 (by decide)
  have pg : Paged q.mem := ⟨r0.1, r0.2.1, r0.2.2.1⟩
  have N := n9.2.2.1 rfl
  obtain ⟨n1, n2⟩ := nine_keeps pg N
  have sm : ∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → u.mem i = q.mem i := fun i f hi o => (qu.mem i f).trans (n1 i hi o)
  have du : u.disk = s.disk := (qu.disk.trans n2).trans dk
  have rq := row _ M.rights
  have ru : Sys.table u.mem (Sys.ROW 0) = ⟨[p], [p], false, false, false⟩ := row _ fun i hi => (sm _ (by unfold Sys.Fixed; omega) (by omega) (by unfold Sys.PRC; omega)).trans (M.rights i hi)
  have rw0 : Sys.n8 u.mem (Sys.WORD 0) = 0 := (Sys.n8_congr fun i hi => sm _ (by unfold Sys.Fixed Sys.WORD Sys.PRC; omega) (by unfold Sys.WORD Sys.PRC; omega) (by unfold Sys.WORD; omega)).trans (Hw q (Sys.log_exec lg))
  refine ⟨⟨R, (Sys.n8_congr fun i hi => sm _ (by unfold Sys.Fixed Sys.CEL; omega) (by unfold Sys.CEL; omega) (by unfold Sys.CEL Sys.PRC; omega)).trans c14, .inl p8, (fun z => by rw [p8] at z; cases z), (fun z => by rw [p8] at z; cases z), fu, by unfold Sys.rightsOf Sys.rightsIn; rw [ru, rw0]; rfl⟩, du, ?_⟩
  obtain ⟨E, K, Hd, A, kc⟩ := placed some_state (u.disk d) B M few sf ends rq range
  refine ⟨E, K, Hd, ?_, kc⟩
  obtain ⟨c, n, z, q', C⟩ := N rfl
  have hz := at_held (q := z) A C.cpu C.pc (fun i hi => C.before i hi) r0.2.2.1
  have e8 : Sys.real u.mem = Sys.real q.mem := Sys.n8_congr fun i hi => sm _ (by unfold Sys.Fixed Sys.CEL; omega) (by unfold Sys.CEL; omega) (by unfold Sys.CEL Sys.PRC; omega)
  have e7 : Sys.n8 u.mem (Sys.CEL + 56) = Sys.n8 q.mem (Sys.CEL + 56) := Sys.n8_congr fun i hi => sm _ (by unfold Sys.Fixed Sys.CEL; omega) (by unfold Sys.CEL; omega) (by unfold Sys.CEL Sys.PRC; omega)
  obtain ⟨c1, c2⟩ := Box.X64.cpuOf_congr (m := w.mem) (m' := u.mem) (a := Sys.PRC 0) fun i hi => qu.mem _ (by unfold Sys.Fixed Sys.PRC; omega)
  have wy : why u.mem (Sys.PRC 0) = why w.mem (Sys.PRC 0) := fixed_why qu.mem
  have all : ∀ (R : (Nat → Choice) → Nat → Box.X64.Sys → Prop), R c n z → FirstRun fetch K u R := fun R rr => by
    refine ⟨c, n, z, q', rr, by rw [e8, e7]; exact hz, by rw [e8]; exact C.steps, c1.trans C.cpu', ?_, fun i hi => ?_, fun a => ?_⟩
    · rw [c2, C.pc']; by_cases a : Asking u
      · rw [if_pos a, if_pos (wy.symm.trans a)]
      · rw [if_neg a, if_neg fun h => a (wy.trans h)]
    · rw [e8, qu.mem _ (by unfold Sys.Fixed Sys.MEM; omega)]; exact C.after _ (by unfold Sys.MEM; omega) (by unfold Sys.MEM Sys.PRC; omega)
    · rw [e8]; exact (C.asks (wy.symm.trans a)).1
  by_cases e : Comes (Sys.real u.mem + Sys.TAB 0) fetch c E.stop n z
  · exact .inr (all _ e)
  · exact .inl (all _ e)
/-- **From Enter to the running command.** `s`: `sys` waits for a key, and it is Enter; the line gives the program `w` the partition `p` to read and to write (`r:3 w:3`), and nothing else, and the words `words`. On partition 1 there is a file with this name, and it is the one that was built for `cmd`. Then, three rounds later (`v`), the file is looked for, and when it is known (`t9`, state 9), the round that follows leads to a state `z` as `machine_files` wants it: `Now`, `Handed` and `Begins`; or the process has come to its end in its first run (`EndsAtOnce`). The disk is as it was at Enter -/
theorem typed_files (some_state : X86KState) {fetch : Fetch} {b s t u v t9 z : Sys.State} {l : List Order} {f w : List UInt8} {cmd : Cmd} {comp : Proven.Top.Alloc.CompiledA} {words : List _root_.Text} {p : Sandbox.Space} (B : Sys.Start b) (r : Sys.Rounds b s) (ph : Sys.phase s = 3) (key : Sys.n8 s.mem (Sys.CEL + 16) = 13) (n0 : 0 < Sys.n8 s.mem (Sys.CEL + 96)) (n2 : Sys.n8 s.mem (Sys.CEL + 96) ≤ 200) (no0 : 0 ∉ Sys.lineOf s) (big : Sys.n8 s.mem (Sys.CEL + 80) + 1 < 18446744073709551616)
    (hd : Sys.n8 s.mem (Sys.CEL + 72) < 4294967296) (full : ∀ (e : Nat), (s.disk (Sys.n8 s.mem (Sys.CEL + 72)) e).length = 512) (range : p.count < 2 ^ 32)
    (r1 : Sys.Round s t) (r2 : Sys.Round t u) (r3 : Sys.Round u v) (e : Sandbox.line (Sys.layoutOf s) (Sys.lineOf s) = .runs ⟨[p], [p], false, false, false⟩ w words) (file : Fat.file (Sys.part1 s) [Sandbox.entry w] = some f) (built : Built f cmd comp)
    {n : Nat} (h : Sys.Seeks n v t9) (p9 : Sys.phase t9 = 9) (g : Sys.Log (Nine fetch) (Sys.n8 s.mem (Sys.CEL + 72)) (Sys.m t9.next) t9 z l) :
    ∃ (X : Sys.Mem → Prop) (L : Sandbox.Rights) (E : Carry.Env) (K : X86KState), (∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) ∧ (Now X L ⟨[p], [p], false, false, false⟩ b.disk (Sys.n8 s.mem (Sys.CEL + 72)) p z) ∧ (z.disk = s.disk) ∧
      (Carry.Handed E comp (z.disk (Sys.n8 s.mem (Sys.CEL + 72))) p cmd words K) ∧ ((Begins fetch E.stop K z) ∨ (EndsAtOnce fetch E.stop K z)) ∧ (K.code = codeOf cmd comp) := by
  obtain ⟨⟨L, G⟩, _, tm, ez, few, dk, Ld, _, _, S⟩ := Sys.typed_starts B r ph key n0 n2 no0 big (fun e => by rw [Nat.mod_eq_of_lt hd]; exact full e) r1 r2 r3 e h
  obtain ⟨sf, o, eo, H⟩ := S f p9 file
  have hX : ∀ (m : Sys.Mem), Sys.EL b.mem b.disk (Sys.n8 b.mem 0x1300010) (Sys.n8 b.mem 0x1300018) (Sys.Real b) (Sys.n8 s.mem (Sys.CEL + 72)) m → ∀ (j : Nat), j < 4 → Sys.Right m j := fun m h => Sys.right_of (D := b.disk) (d := Sys.n8 s.mem (Sys.CEL + 72)) B.2.2.2 rfl B.2.2.1 m h.1
  have st : t9.disk = s.disk := funext fun e => funext fun q => dk e q
  have fw : Sys.Few v.mem Sys.NEW := by
    have a : (Sys.sp (Sys.n8 v.mem Sys.NEW) v.mem (Sys.NEW + 16)).length = 1 := by have := congrArg (fun k => k.read.length) tm; exact this
    have b : (Sys.sp (Sys.n8 v.mem (Sys.NEW + 8)) v.mem (Sys.NEW + 144)).length = 1 := by have := congrArg (fun k => k.write.length) tm; exact this
    have sl : ∀ (n : Nat) (m : Sys.Mem) (a : Nat), (Sys.sp n m a).length = n := fun n => by induction n with | zero => intro m a; rfl | succ n ih => intro m a; unfold Sys.sp; rw [List.length_cons, ih]
    rw [sl] at a b; unfold Sys.Few; omega
  have row : ∀ (m : Sys.Mem), (∀ (i : Nat), i < 272 → m (0x1330400 + i) = v.mem (Sys.NEW + i)) → Sys.table m (Sys.ROW 0) = ⟨[p], [p], false, false, false⟩ := fun m h => by
    obtain ⟨t1, _⟩ := Sys.table_congr (m := v.mem) (m' := m) (a := Sys.NEW) (a' := Sys.ROW 0) (fun i hi => (h i hi).symm) fw; exact t1.symm.trans tm
  obtain ⟨N, dz, E, K, a1, a2, a3⟩ := started some_state hX G p9 Ld (fun q => by rw [st]; exact full q) built few sf ez range row eo H.1 (fun q hq => by
    have C : Sys.CEL = 0x1200000 := rfl
    obtain ⟨_, _, _, _, _, _, k, _⟩ := Sys.typed_all B r ph key n0 n2 no0 big r1 r2 r3 e
    refine (Sys.n8_congr fun i hi => ?_).trans k
    rw [(H.2 q hq).2 _ (by unfold Sys.Held Sys.WORD Sys.PRC; omega)]; unfold Sys.given Sys.WORD Sys.PRC
    rw [if_neg (by omega), if_pos (by omega)]; exact congrArg v.mem (by omega)) g
  exact ⟨_, L, E, K, hX, N, dz.trans st, a1, a2, a3⟩
/-! ## The same with the machine code of the base -/
section
variable [P : Sand.Progs] [F : Sand.Firm] {fetch : Fetch} {e : Nat}
/-- one run of the machine code behind the other -/
theorem flows_on [S : Sand.Scope] {T T' : Sand.Disks → List Code.Ins → Asm.Cpu → Prop} {d : Sand.Disks} {l : List Code.Ins} {c : Asm.Cpu} (h : Sand.Flows T' d l c) (w : ∀ (d : Sand.Disks) (l : List Code.Ins) (c : Asm.Cpu), T' d l c → Sand.Flows T d l c) : Sand.Flows T d l c := by
  induction h with
  | now h => exact w _ _ _ h
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | far a b _ ih => exact .far a b ih
  | ring a b g g' p r1 r2 s1 s2 s3 _ ih => exact .ring a b g g' p r1 r2 s1 s2 s3 ih
/-- the firmware is told to write no block at all, on no disk, not even one that would come out as it was -/
@[reducible] def calm : Sand.Scope := ⟨fun _ _ => True, fun _ _ => False, fun _ _ _ => True⟩
attribute [local instance] calm
omit P F in
/-- in a round in which no process asks, `sys` has no order to write -/
theorem no_order {b t : Sys.State} (B : Sys.Start b) (R : Sys.Rounds b t) (f : Sys.phase t ≠ 8 ∧ Sys.phase t ≠ 12) (e q : Nat) : ¬ Sys.Order t e q := fun o => by
  cases Sys.always R B with
  | begins G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | first d G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | tables d i _ G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | gates d G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | search d G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | mark d G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | limits d G => exact absurd (Sys.order_may G o).2 (Sys.no_may q)
  | runs d L G => have := Sys.order_asks G o; unfold Sys.phase at f; omega
/-- **a whole round of `sys`, record after record, by the machine code of the base**: it is a `Log`, and the next round begins; or the machine has stopped, and the disks are as at the begin of the round, for it is none in which `sys` writes -/
theorem round_code (means : Box.X64.Means F fetch) {b t : Sys.State} (B : Sys.Start b) (R : Sys.Rounds b t) (f : Sys.phase t ≠ 8 ∧ Sys.phase t ≠ 12) (n : Nat) :
    ∀ (d : Sand.Disks) (c : Asm.Cpu) (o r : List UInt8) (p : Nat) (l : List Order), r.length < n → Sys.Log (Nine fetch) e o t ⟨Sand.view c.mem, d, t.next⟩ l → Sys.m t.next = o ++ r → o.length % 16 = 0 → Sand.At r p c → Sand.Home c.mem → p = Sand.Code.REC + o.length →
      Sand.Flows (fun d' l' c' => ((Sand.Over l' c') ∧ (d' = t.disk)) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (∃ (u : Sys.State) (l : List Order), (Fits u d' c') ∧ (Sys.Log (Nine fetch) e (Sys.m t.next) t u l)))) d (Sand.behind Sand.Code.loop) c := by
  induction n with
  | zero => intro d c o r p l h; omega
  | succ n ih =>
    intro d c o r p l h lg whole even A H pl
    have dt : d = t.disk := Sand.quiet_at B R ⟨o, r, whole, even, Sys.log_exec lg⟩ f
    rcases Classical.em (r.length < 16) with sh | l16
    · have even' : r.length % 16 = 0 := by
        obtain ⟨l, h, _⟩ := Sys.m_made t.next; have := congrArg List.length (h.symm.trans whole); rw [Sys.records_length, List.length_append] at this; omega
      have r0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst r0; exact .code (Sand.does_other A (by decide)) fun l c1 u => .now (.inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, dt⟩)
    · have l16 : 16 ≤ r.length := by omega
      have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
      have rely := Sys.orders B.2.2.2 (show Sys.Real b = Sys.n8 b.mem 0x1300018 from rfl) B.2.2.1 (Sys.always R B) (show Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) by rw [whole, List.take_append_drop]) even lc (Sys.log_exec lg)
      rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)] at rely
      refine flows_on (went (x := t.next) means A H l16 rely (fun _ => trivial) (fun k6 => no_order B R f _ _ (Sand.writes_at whole even k6)) fun _ _ _ => trivial) ?_
      rintro d' l1 c' (u | ⟨rfl, H', ⟨A', g⟩ | ⟨e0, y, A', g⟩⟩)
      · exact .now (.inl ⟨u.1, u.2.trans dt⟩)
      · have lg := Sys.Log.snoc lg lc (by rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)]; exact g)
        exact ih _ _ (o ++ r.take 16) (r.drop 16) (p + 16) _ (by rw [List.length_drop]; omega) lg (by rw [whole, List.append_assoc, List.take_append_drop]) (by rw [List.length_append, lc]; omega) A' H' (by rw [List.length_append, lc]; omega)
      · have lg := Sys.Log.snoc lg lc (by rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)]; exact g)
        have hw : o ++ r.take 16 = Sys.m t.next := by have := whole; rw [← List.take_append_drop 16 r, e0, List.append_nil] at this; exact this.symm
        rw [hw] at lg; exact .now (.inr ⟨rfl, ⟨Sand.view c'.mem, d', y⟩, _, ⟨rfl, rfl, A', H'⟩, lg⟩)
/-- the same from the head of the loop at the begin of a round -/
theorem whole_round (means : Box.X64.Means F fetch) {b t : Sys.State} (B : Sys.Start b) (R : Sys.Rounds b t) (f : Sys.phase t ≠ 8 ∧ Sys.phase t ≠ 12) {d : Sand.Disks} {c : Asm.Cpu} (fits : Fits t d c) :
    Sand.Flows (S := calm) (fun d' l' c' => ((Sand.Over l' c') ∧ (d' = t.disk)) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (∃ (u : Sys.State) (l : List Order), (Fits u d' c') ∧ (Sys.Log (Nine fetch) e (Sys.m t.next) t u l)))) d (Sand.behind Sand.Code.loop) c := by
  have self : (⟨Sand.view c.mem, d, t.next⟩ : Sys.State) = t := by rw [← fits.mem, ← fits.disk]
  have lg0 : Sys.Log (Nine fetch) e [] t ⟨Sand.view c.mem, d, t.next⟩ [] := by rw [self]; exact .nil _
  have whole : Sys.m t.next = [] ++ Sys.m t.next := (List.nil_append _).symm
  have at0 := fits.at'
  have RC := round_code (fetch := fetch) (e := e) means B R f ((Sys.m t.next).length + 1) d c
  generalize hr : Sys.m t.next = r9 at RC whole at0
  exact RC [] r9 Sand.Code.REC [] (Nat.lt_succ_self _) lg0 whole rfl at0 fits.home rfl
theorem seeks_rounds {b v t : Sys.State} {n : Nat} (R : Sys.Rounds b v) (h : Sys.Seeks n v t) : Sys.Rounds b t := by
  induction h with
  | first g => exact .more R g
  | more _ _ g ih => exact .more (ih R) g
/-- **the search for the program file, by the machine code of the base**: `lim` says that it ends -/
theorem seek_code (means : Box.X64.Means F fetch) {b v : Sys.State} (B : Sys.Start b) (R : Sys.Rounds b v) (lim : ∀ (n : Nat) (t : Sys.State), Sys.Seeks n v t → (Sys.phase t = 5 ∨ Sys.phase t = 7) → n ≤ 3877) (k : Nat) :
    ∀ (n : Nat) (t : Sys.State) (d : Sand.Disks) (c : Asm.Cpu), 3877 < n + k → Sys.Seeks n v t → Fits t d c →
      Sand.Flows (fun d' l' c' => ((Sand.Over l' c') ∧ (∃ (n : Nat) (u : Sys.State), (Sys.Seeks n v u) ∧ (d' = u.disk))) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (∃ (n : Nat) (u : Sys.State), (Sys.Seeks n v u) ∧ (Fits u d' c') ∧ (¬ (Sys.phase u = 5 ∨ Sys.phase u = 7))))) d (Sand.behind Sand.Code.loop) c := by
  induction k with
  | zero =>
    intro n t d c hn h f; exact .now (.inr ⟨rfl, n, t, h, f, fun p => by have := lim n t h p; omega⟩)
  | succ k ih =>
    intro n t d c hn h f
    by_cases p : Sys.phase t = 5 ∨ Sys.phase t = 7
    · refine flows_on (whole_round (e := 0) means B (seeks_rounds R h) (by omega) f) ?_
      rintro d' l' c' (u' | ⟨rfl, z, l, fz, g⟩)
      · exact .now (.inl ⟨u'.1, n, t, h, u'.2⟩)
      · exact ih (n + 1) z d' c' (by omega) (.more h p (Sys.log_exec g)) fz
    · exact .now (.inr ⟨rfl, n, t, h, f, p⟩)
/-- the program that is built has nothing of rounds.lean or of nano's program at `stop`: there begins the message of run.S -/
theorem stop_bare (cmd : Cmd) (comp : Proven.Top.Alloc.CompiledA) : codeOf cmd comp (UInt64.ofNat Rounds.STOP) = none := by
  have e : (UInt64.ofNat Rounds.STOP).toNat = 0x80000018 := by decide +kernel
  unfold codeOf; rw [e]; unfold Carry.coding; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
/-- **A typed line on the machine code of the base, and the power is cut at any moment.** `s`: `sys` waits for a key, and it is Enter; the line names a program `w`, gives it the partition `p` to read and to write and nothing else, and has the words `words`; on partition 1 is a file with this name, the one that was built for `cmd`. The machine is at the head of the base's loop where the file is known (`t9`, state 9). Then the base's own machine code loads the program and starts it, and the disk stays as it was at Enter; and from then on, for any number `n` of records, as long as the command runs: whatever a cut leaves, at each head of the loop and in the middle of each record, the partition has the tree that it had at Enter, or the one after the operation that was typed, and all else on the disk is as it was. This ends with the record in which the process comes to the end of rounds.lean (`Passed`, `EndsAtOnce`), when the command is over, or if the machine has stopped.
Nothing is assumed any more of what `sys` has loaded, given and started; `Now`, `Handed` and `Begins` are proved (`typed_files`). Still to believe: the firmware (`Sand.Reply`), around.S and the processor (`Means`, `Reads`, `Ints`), the disk (`Stop`), nano's compiler for the programs of the base (`Progs`), and that the file on partition 1 is the one that was built (`Built`) -/
theorem typed_machine (some_state : X86KState) {fetch : Fetch} {b s t u v t9 : Sys.State} {f w : List UInt8} {cmd : Cmd} {comp : Proven.Top.Alloc.CompiledA} {words : List _root_.Text} {p : Sandbox.Space} (B : Sys.Start b) (r : Sys.Rounds b s) (ph : Sys.phase s = 3) (key : Sys.n8 s.mem (Sys.CEL + 16) = 13) (n0 : 0 < Sys.n8 s.mem (Sys.CEL + 96)) (n2 : Sys.n8 s.mem (Sys.CEL + 96) ≤ 200) (no0 : 0 ∉ Sys.lineOf s) (big : Sys.n8 s.mem (Sys.CEL + 80) + 1 < 18446744073709551616)
    (hd : Sys.n8 s.mem (Sys.CEL + 72) < 4294967296) (full : ∀ (e : Nat), (s.disk (Sys.n8 s.mem (Sys.CEL + 72)) e).length = 512) (range : p.count < 2 ^ 32)
    (r1 : Sys.Round s t) (r2 : Sys.Round t u) (r3 : Sys.Round u v) (e : Sandbox.line (Sys.layoutOf s) (Sys.lineOf s) = .runs ⟨[p], [p], false, false, false⟩ w words) (file : Fat.file (Sys.part1 s) [Sandbox.entry w] = some f) (built : Built f cmd comp)
    {n0' : Nat} (h : Sys.Seeks n0' v t9) (p9 : Sys.phase t9 = 9) (small : p.first + p.count ≤ 2 ^ 64) (means : Box.X64.Means F fetch) (reads : Flat.Reads fetch (codeOf cmd comp)) (ints : Ints fetch) {c : Asm.Cpu} (fits : Fits t9 t9.disk c) :
    Sand.Flows (S := calm) (fun d' l' c' => ((Sand.Over l' c') ∧ (d' = s.disk)) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (d' = s.disk) ∧ (∃ (z : Sys.State) (E : Carry.Env) (K : X86KState), (Fits z d' c') ∧ (Running z) ∧ (Carry.Handed E comp (s.disk (Sys.n8 s.mem (Sys.CEL + 72))) p cmd words K) ∧ (K.code = codeOf cmd comp) ∧ (((EndsAtOnce fetch E.stop K z) ∧ (∀ (x : UInt64), FirstEnd fetch E.stop K z x → Finished (s.disk (Sys.n8 s.mem (Sys.CEL + 72))) (d' (Sys.n8 s.mem (Sys.CEL + 72))) [] p cmd words x)) ∨ (∀ (n : Nat), Cuts (Harmless (s.disk (Sys.n8 s.mem (Sys.CEL + 72))) p cmd words) (Sys.n8 s.mem (Sys.CEL + 72)) (Must fetch E.stop (Settled fetch E.stop (Sys.n8 s.mem (Sys.CEL + 72)) (s.disk (Sys.n8 s.mem (Sys.CEL + 72))) p cmd words)) (Ended' fetch E.stop) n [] d' (Sand.behind Sand.Code.loop) c'))))) t9.disk (Sand.behind Sand.Code.loop) c := by
  obtain ⟨⟨L, G⟩, _, _, _, _, dk9, _⟩ := Sys.typed_starts B r ph key n0 n2 no0 big (fun e => by rw [Nat.mod_eq_of_lt hd]; exact full e) r1 r2 r3 e h
  have R9 : Sys.Rounds b t9 := seeks_rounds (.more (.more (.more r r1) r2) r3) h
  have hX := fun (m : Sys.Mem) (h : Sys.EL b.mem b.disk (Sys.n8 b.mem 0x1300010) (Sys.n8 b.mem 0x1300018) (Sys.Real b) (Sys.n8 s.mem (Sys.CEL + 72)) m) => Sys.right_of (D := b.disk) (d := Sys.n8 s.mem (Sys.CEL + 72)) B.2.2.2 rfl B.2.2.1 m h.1
  refine (whole_round (e := Sys.n8 s.mem (Sys.CEL + 72)) means B R9 (by omega) fits).mono ?_
  have d9 : t9.disk = s.disk := funext fun e => funext fun q => dk9 e q
  rintro d' l' c' (u' | ⟨rfl, z, l, fz, g⟩)
  · exact .inl ⟨u'.1, u'.2.trans d9⟩
  · obtain ⟨X, L', E, K, hX', N, dz, a1, a2, a3⟩ := typed_files some_state B r ph key n0 n2 no0 big hd full range r1 r2 r3 e file built h p9 g
    refine .inr ⟨rfl, fz.disk.symm.trans dz, z, E, K, fz, N.phase, by rw [← dz]; exact a1, a3, ?_⟩
    have bare : K.code E.stop = none := by rw [a3, a1.given.stop]; exact stop_bare cmd comp
    rcases a2 with a2 | a2
    rotate_left
    · refine .inl ⟨a2, fun x h => ?_⟩
      have F := ends_at_once N.full range (hX' _ N.runs.1.inv.more 0 (by decide)) (by rw [a3]; exact reads) ints a1 bare h
      rw [← fz.disk]; rw [dz] at F ⊢; exact F
    refine .inr fun n => ?_
    have := machine_files (n := n) means hd small range hX' N (by rw [a3]; exact reads) ints a1 a2 bare (by rw [← fz.disk] at fz; exact fz)
    rw [dz] at this; rw [← fz.disk, dz]; exact this
/-- **where a line may lead** (`enter_machine`): `d'`, `l'`, `c'`: the disks, the place in the code of the base, the processor; `e`: our disk. The machine has stopped before the next round, and nothing was written; or the prompt is back, nothing was written, the line is empty, and it came back in the first round of the search, where the rights are looked at, or after more than 3877 rounds; or the program runs (`Running`), and the disk is as at Enter: and then either the process has come to its end in its first run, and what register 8 says is true on the disk (`Finished`), or a power cut at any later moment leaves the old tree or the new one, and when the process has come to its end, what register 8 says is true (`Settled`) -/
def Entered (fetch : Fetch) (s : Sys.State) (e : Nat) (comp : Proven.Top.Alloc.CompiledA) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (d' : Sand.Disks) (l' : List Code.Ins) (c' : Asm.Cpu) : Prop :=
  ((Sand.Over l' c') ∧ (d' = s.disk)) ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (d' = s.disk) ∧ (∃ (t1 t2 v u : Sys.State) (n : Nat), (Sys.Round s t1) ∧ (Sys.Round t1 t2) ∧ (Sys.Round t2 v) ∧ (Sys.Seeks n v u) ∧ (Fits u d' c') ∧ (Sys.phase u = 3) ∧ (Sys.n8 u.mem (Sys.CEL + 96) = 0) ∧ ((n = 1) ∨ (3877 < n)))) ∨
      ((l' = Sand.behind Sand.Code.loop) ∧ (d' = s.disk) ∧ (∃ (z : Sys.State) (E : Carry.Env) (K : X86KState), (Fits z d' c') ∧ (Running z) ∧ (Carry.Handed E comp (s.disk e) p cmd words K) ∧ (K.code = codeOf cmd comp) ∧ (((EndsAtOnce fetch E.stop K z) ∧ (∀ (x : UInt64), FirstEnd fetch E.stop K z x → Finished (s.disk e) (d' e) [] p cmd words x)) ∨ (∀ (n : Nat), Cuts (Harmless (s.disk e) p cmd words) e (Must fetch E.stop (Settled fetch E.stop e (s.disk e) p cmd words)) (Ended' fetch E.stop) n [] d' (Sand.behind Sand.Code.loop) c'))))
/-- the state of `sys` in a machine at the head of the loop is one: so where no command runs, no state that fits is one in which a command runs. This is why `typed_machine` does not hold at once, at its start, state 9 -/
theorem not_yet {s z : Sys.State} {d : Sand.Disks} {c : Asm.Cpu} (f : Fits s d c) (r : ¬ Running s) (g : Fits z d c) : ¬ Running z := by
  have e : z.mem = s.mem := g.mem.trans f.mem.symm
  unfold Running Sys.phase at *; rw [e]; exact r
/-- **`Entered` does not hold at once, at Enter itself**: so `enter_machine` says something of what comes later. Without `Running` in the third case it could hold there -/
theorem enter_not_yet {fetch : Fetch} {s : Sys.State} {e : Nat} {comp : Proven.Top.Alloc.CompiledA} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {d : Sand.Disks} {c : Asm.Cpu} (f : Fits s d c) (ph : Sys.phase s = 3) (n0 : 0 < Sys.n8 s.mem (Sys.CEL + 96)) :
    ¬ Entered fetch s e comp p cmd words d (Sand.behind Sand.Code.loop) c := by
  rintro (⟨o, _⟩ | ⟨_, _, _, _, _, u, _, _, _, _, _, g, _, z, _⟩ | ⟨_, _, z, _, _, g, r, _⟩)
  · exact absurd o.1 (by decide +kernel)
  · rw [show u.mem = s.mem from g.mem.trans f.mem.symm] at z; omega
  · exact not_yet f (by unfold Running; omega) g r
/-- **From Enter on, all by the machine code of the base** (`Head`, `proofs/March.lean`, is what the machine keeps from its first instruction on). The machine stands at the head of the loop, `sys` waits for a key, and it is Enter; the line is as in `typed_files`, and the file is one that may be started (`Sandbox.program`, spec/Program.lean). Until the program runs the firmware is told to write no block (`calm`). Then the machine has stopped before the program ran, and nothing was written; or the prompt is back, nothing was written, and it came back in the first round of the search, where the rights are compared with the limits, or more than 3877 rounds were needed to find the file; or the program runs, and all that `typed_machine` says holds -/
theorem enter_machine (some_state : X86KState) {fetch : Fetch} {b s : Sys.State} {d : Sand.Disks} {c : Asm.Cpu} {f w : List UInt8} {cmd : Cmd} {comp : Proven.Top.Alloc.CompiledA} {words : List _root_.Text} {p : Sandbox.Space} (B : Sys.Start b) (at_ : Sand.Head b d c s [] (Sys.m s.next) Sand.Code.REC) (ph : Sys.phase s = 3) (key : Sys.n8 s.mem (Sys.CEL + 16) = 13) (n0 : 0 < Sys.n8 s.mem (Sys.CEL + 96)) (n2 : Sys.n8 s.mem (Sys.CEL + 96) ≤ 200) (no0 : 0 ∉ Sys.lineOf s) (big : Sys.n8 s.mem (Sys.CEL + 80) + 1 < 18446744073709551616)
    (hd : Sys.n8 s.mem (Sys.CEL + 72) < 4294967296) (full : ∀ (e : Nat), (s.disk (Sys.n8 s.mem (Sys.CEL + 72)) e).length = 512) (range : p.count < 2 ^ 32) (small : p.first + p.count ≤ 2 ^ 64)
    (e : Sandbox.line (Sys.layoutOf s) (Sys.lineOf s) = .runs ⟨[p], [p], false, false, false⟩ w words) (file' : Sandbox.program (Sys.blocks1 s) (Sys.part1 s) w = some f) (built : Built f cmd comp) (means : Box.X64.Means F fetch) (reads : Flat.Reads fetch (codeOf cmd comp)) (ints : Ints fetch) :
    Sand.Flows (S := calm) (Entered fetch s (Sys.n8 s.mem (Sys.CEL + 72)) comp p cmd words) d (Sand.behind Sand.Code.loop) c := by
  have file : Fat.file (Sys.part1 s) [Sandbox.entry w] = some f := by
    unfold Sandbox.program at file'; split at file'
    · rename_i e; split at file'
      · injection file' with q; rw [← q]; exact e
      · cases file'
    · cases file'
  have fits : Fits s d c := by
    have := at_.done; have := Sys.after_nil (Q := fun q => q = s) rfl _ this
    exact ⟨by rw [← this], by rw [← this], at_.at', at_.home⟩
  have R := at_.rounds
  obtain ⟨dn, L0, G0⟩ := Sys.started B R (by have : Sys.n8 s.mem (Sys.CEL + 32) = 3 := ph; rw [this]; unfold Sys.starting; decide)
  refine flows_on (whole_round (e := 0) means B R (by omega) fits) ?_
  rintro d1 l1 c1 (u1 | ⟨rfl, t, _, ft, g1⟩); · exact .now (.inl u1)
  have r1 : Sys.Round s t := Sys.log_exec g1
  have pt : Sys.phase t = 4 := (Sys.enter_round G0 ph key n0 n2 t r1).1
  have dt : t.disk = s.disk := funext fun e => funext fun q => Sys.quiet G0 (by omega) r1 e q
  refine flows_on (whole_round (e := 0) means B (.more R r1) (by omega) ft) ?_
  rintro d2 l2 c2 (u2 | ⟨rfl, u, _, fu, g2⟩); · exact .now (.inl ⟨u2.1, u2.2.trans dt⟩)
  have r2 : Sys.Round t u := Sys.log_exec g2
  obtain ⟨_, _, _, _, Gu, pu, _, _, _, _, _, _, _, _, du⟩ := Sys.line_there B R ph key n0 n2 no0 r1 r2
  have p6 : Sys.phase u = 6 := (Sys.cell Gu 4 (by decide)).symm.trans pu
  have du : u.disk = s.disk := funext fun e => funext fun q => du e q
  refine flows_on (whole_round (e := 0) means B (.more (.more R r1) r2) (by omega) fu) ?_
  rintro d3 l3 c3 (u3 | ⟨rfl, v, _, fv, g3⟩); · exact .now (.inl ⟨u3.1, u3.2.trans du⟩)
  have r3 : Sys.Round u v := Sys.log_exec g3
  have Rv : Sys.Rounds b v := .more (.more (.more R r1) r2) r3
  have p17 : Sys.phase v = 17 := (Sys.typed_named B R ph key n0 n2 no0 big r1 r2 r3 e).1
  have dv : v.disk = s.disk := funext fun e => funext fun q => (Sys.quiet Gu (by omega) r3 e q).trans (congrFun (congrFun du e) q)
  refine flows_on (whole_round (e := 0) means B Rv (by omega) fv) ?_
  rintro d4 l4 c4 (u4 | ⟨rfl, w', _, fw, g4⟩); · exact .now (.inl ⟨u4.1, u4.2.trans dv⟩)
  have T := fun (n : Nat) (t : Sys.State) (h : Sys.Seeks n v t) => Sys.typed_starts B R ph key n0 n2 no0 big (fun e => by rw [Nat.mod_eq_of_lt hd]; exact full e) r1 r2 r3 e h
  refine flows_on (seek_code means B Rv (fun n t h q => by obtain ⟨_, _, _, _, _, _, _, S, _⟩ := T n t h; exact Sys.found_ends S q) 3877 1 w' d4 c4 (by omega) (.first (Sys.log_exec g4)) fw) ?_
  rintro d5 l5 c5 (⟨o5, n5, z5, h5, e5⟩ | ⟨rfl, n, z, h, fz, np⟩)
  · obtain ⟨_, _, _, _, _, dk, _⟩ := T n5 z5 h5; exact .now (.inl ⟨o5, e5.trans (funext fun e => funext fun q => dk e q)⟩)
  obtain ⟨_, _, _, _, _, dk, _, S, _⟩ := T n z h
  have dz : z.disk = s.disk := funext fun e => funext fun q => dk e q
  have e5 := fz.disk
  have back : Sys.phase z = 3 → (n = 1) ∨ (3877 < n) := fun q => by
    rcases (Sys.typed_program B R ph key n0 n2 no0 big (fun e => by rw [Nat.mod_eq_of_lt hd]; exact full e) r1 r2 r3 e h).1 q with x | x | x
    · exact .inl x
    · rw [file'] at x; cases x
    · exact .inr x
  have empty : Sys.phase z = 3 → Sys.n8 z.mem (Sys.CEL + 96) = 0 := fun q => by
    cases h with
    | first r => exact Sys.Keyed.fresh_empty B ⟨v, Rv, r, .inl (by rw [p17]; decide), q⟩
    | more h0 p r => exact Sys.Keyed.fresh_empty B ⟨_, seeks_rounds Rv h0, r, .inl (by omega), q⟩
  cases S with
  | rights q _ => exact .now (.inr (.inl ⟨rfl, e5.symm.trans dz, t, u, v, z, n, r1, r2, r3, h, fz, q, empty q, back q⟩))
  | none _ _ q _ _ => exact .now (.inr (.inl ⟨rfl, e5.symm.trans dz, t, u, v, z, n, r1, r2, r3, h, fz, q, empty q, back q⟩))
  | asked _ _ _ _ _ _ H => exact absurd (.inl H.phase) np
  | wanted _ _ _ _ _ _ _ _ H => exact absurd (.inr H.phase) np
  | known _ _ _ _ _ _ _ _ H =>
    subst e5
    exact (typed_machine some_state B R ph key n0 n2 no0 big hd full range r1 r2 r3 e file built h H.phase small means reads ints fz).mono fun d l c q => q.elim .inl fun q => .inr (.inr q)
end
end Joined
