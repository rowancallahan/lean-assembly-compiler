-- SPDX-License-Identifier: GPL-2.0-only
import Down
import Any
/-! # Which instructions are proved to be as `Own` says
`Own` is an assumption about every instruction that ring 3 can run. Here it is **proved for the instructions that Kraken knows, and for no others** (`kraken_own`). Kraken has no `popfq`, no `mov` to a segment (its rule is `loadSeg` in Level.lean, but `Own` is not proved of it), no far jump, no `int`, no `syscall`, no x87: for those, and for all that Kraken does not know, `Own` stays an assumption about the processor.
The way: `keeps_own` takes any processor in ring 3 of which `Keeps` (code/Any.lean) is known, that a byte changes only where the page tables allow it, and puts it into the machine of Level.lean. The other parts of `Own` then come from the shape: such a processor is given only what a program can see, and gives back only registers that a program has.
Two things are left out of the picture. If an instruction does not go on, nothing happens here (the fault is `Step.other`). And if two addresses of the program lead to the same byte, and only one is written, then here one of the two values lies there afterwards, not always the new one; in our tables no two do (nano's `place_inj`). -/
set_option autoImplicit false
namespace Level
open Box.X64 (Processor Keeps Way.read Way.write Way.exec)
/-- a program's memory, given as what lies at each address -/
theorem mem_of (f : Nat → Option UInt8) : ∃ (d : DataMem), ∀ (x : BitVec 64), d[x]? = f x.toNat := by
  let g := fun (a : Nat) => (f a).map fun b => (BitVec.ofNat 64 a, b)
  have at' : ∀ {a : Nat} {y : BitVec 64 × UInt8}, a < 2 ^ 64 → g a = some y → (y.1.toNat = a) ∧ (f a = some y.2) := fun {a y} h e => by
    obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h], h1⟩
  refine ⟨.ofList (Box.X64.addresses.filterMap g), fun x => ?_⟩
  cases e : f x.toNat with
  | some u =>
    refine Std.ExtHashMap.getElem?_ofList_of_mem (k := x) (by simp) ?_ ?_
    · have q : Box.X64.addresses.Pairwise (· < ·) := by unfold Box.X64.addresses; exact List.pairwise_lt_range
      refine (q.imp_of_mem (S := fun a b => (a < b) ∧ (b < 2 ^ 64)) fun _ hb k => ⟨k, Box.X64.mem_addresses.1 hb⟩).filterMap _ fun a b ⟨l, m⟩ y hy z hz => ?_
      have h1 := (at' (Nat.lt_trans l m) hy).1; have h2 := (at' m hz).1
      rw [beq_eq_false_iff_ne]; intro e; rw [e] at h1; omega
    · exact List.mem_filterMap.2 ⟨x.toNat, Box.X64.mem_addresses.2 x.isLt, by show (f _).map _ = _; rw [e]; simp⟩
  | none =>
    refine Std.ExtHashMap.getElem?_ofList_of_contains_eq_false ?_
    rw [← Bool.not_eq_true, List.contains_iff_mem]; intro h; obtain ⟨y, k, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, ha, hy⟩ := List.mem_filterMap.1 k; have h := at' (Box.X64.mem_addresses.1 ha) hy; rw [h.1, h.2] at e; cases e
/-- what the program sees: each byte that the page tables `T` let it read -/
def sees (T : Nat → Option Page) (m : Mem) (a : Nat) : Option UInt8 := (T a).bind fun p => if p.user then some (m p.place) else none
noncomputable def memOf (f : Nat → Option UInt8) : DataMem := (mem_of f).choose
noncomputable def seen (T : Nat → Option Page) (m : Mem) : DataMem := memOf (sees T m)
theorem seen_at (T : Nat → Option Page) (m : Mem) (x : BitVec 64) : (seen T m)[x]? = sees T m x.toNat := (mem_of (sees T m)).choose_spec x
open Classical in
/-- real memory, when the program has left what it sees as `d` -/
noncomputable def after (T : Nat → Option Page) (m : Mem) (d : DataMem) : Mem := fun q =>
  if h : ∃ (b : UInt8) (x : BitVec 64) (p : Page), (T x.toNat = some p) ∧ (p.user = true) ∧ (p.place = q) ∧ (d[x]? = some b) then h.choose else m q
/-- the flags that a program may change: CF PF AF ZF SF TF DF OF NT AC ID -/
def free : Nat := 0x244DD5
/-- how the registers `W` of a processor in ring 3 lie in our machine: made of rip, the flags that it may change, rsp, and all others; and back, where the flags are given again: those that the processor `W` does not know stay -/
structure Shape (U W : Type) where
  get : Nat → Nat → Nat → U → W
  put : Nat → W → Nat × Nat × Nat × U
variable {U W : Type} {X : Type _}
/-- one instruction of the processor `P` in our machine -/
noncomputable def lift (h : Shape U W) (P : Processor W X) (x : X) (s : State U) : State U :=
  let T := translate s.mem s.rights.cr3
  match P (fun w a => may s.mem s.rights.cr3 (match w with | .read => .read | .write => .write | .exec => .run) a) x (h.get s.at'.rip (s.at'.flags &&& free) s.at'.rsp s.others) (seen T s.mem) with
  | none => s
  | some (w, d) => let r := h.put (s.at'.flags &&& free) w
    ⟨⟨r.1, s.at'.cs, (s.at'.flags &&& held 0x3FFFFF) ||| (r.2.1 &&& free), r.2.2.1, s.at'.ss⟩, r.2.2.2, s.rights, after T s.mem d, s.segs⟩
theorem held_same (f g : Nat) : held ((f &&& held 0x3FFFFF) ||| (g &&& free)) = held f := by
  unfold held free; rw [Nat.and_or_distrib_right, Nat.and_assoc f, Nat.and_assoc g, show 0x244DD5 &&& 0x1A3200 = 0 by decide, Nat.and_zero, Nat.or_zero, show 0x3FFFFF &&& 0x1A3200 &&& 0x1A3200 = 0x1A3200 by decide]
/-- **a processor that keeps to the page tables is one that `Own` allows** -/
theorem keeps_own (h : Shape U W) {P : Processor W X} (k : Keeps P) : Own (lift h P) := by
  have seg : ∀ (x : X) (s : State U), ((lift h P x s).at'.cs = s.at'.cs) ∧ ((lift h P x s).at'.ss = s.at'.ss) := fun x s => by unfold lift; dsimp only; split <;> exact ⟨rfl, rfl⟩
  refine ⟨fun x s r => by unfold State.ring; rw [(seg x s).1]; exact r, fun x s _ _ => seg x s, fun x s _ => ?_, fun x s _ => ?_, fun x s _ q no => ?_, fun x s t _ A => ?_⟩
  · unfold lift; dsimp only; split; rfl; exact held_same _ _
  · unfold lift; dsimp only; split <;> rfl
  · unfold lift; dsimp only; split; rfl
    rename_i w d e; show after _ s.mem d q = s.mem q; unfold after; split
    · rename_i g; obtain ⟨y, p, h1, h2, h3, h4⟩ := g.choose_spec
      have same := k _ _ _ _ _ _ e y fun m => no ⟨y.toNat, m, p, h1, h3⟩
      rw [h4, seen_at] at same; unfold sees at same; rw [h1] at same; simp only [Option.bind_some, h2, if_true] at same
      exact (Option.some.inj same).trans (congrArg s.mem h3)
    · rfl
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A; have a4 := funext a4
    have M : may t.mem t.rights.cr3 = may s.mem s.rights.cr3 := by unfold may; rw [a4]
    have V : seen (translate s.mem s.rights.cr3) t.mem = seen (translate s.mem s.rights.cr3) s.mem := by
      suffices h : sees (translate s.mem s.rights.cr3) t.mem = sees (translate s.mem s.rights.cr3) s.mem by unfold seen; rw [h]
      funext a; unfold sees; cases e : translate s.mem s.rights.cr3 a with
      | none => rfl
      | some p =>
        simp only [Option.bind_some]; split
        · rename_i u; rw [a5 a p e u]
        · rfl
    unfold lift; dsimp only; rw [M, a4, a1, a2, V]; split
    · exact ⟨a1, a2, a5, a6⟩
    · refine ⟨rfl, rfl, fun a p e u => ?_, a6⟩; show after _ t.mem _ _ = after _ s.mem _ _; unfold after; rw [a5 a p e u]
/-! ## Kraken -/
/-- a flag as a bit -/
def flag (i : Nat) (b : Bool) : Nat := if b then 2 ^ i else 0
/-- Kraken's registers and its next instruction, in our machine. rsp, the six flags of arithmetic and DF lie in the frame, all others in `others`; Kraken has no TF, NT, AC, ID: they stay as they are -/
def shape : Shape MachineData (MachineData × Int64) where
  get := fun rip f rsp u => ({ u with regs := { u.regs with rsp := UInt64.ofNat rsp }, status := ⟨bit 0 f, bit 2 f, bit 4 f, bit 6 f, bit 7 f, bit 11 f⟩, df := bit 10 f, dmem := ∅ }, Int64.ofNat rip)
  put := fun f w => (w.2.toUInt64.toNat, (f &&& 0x244100) ||| (flag 0 w.1.status.cf + flag 2 w.1.status.pf + flag 4 w.1.status.af + flag 6 w.1.status.zf + flag 7 w.1.status.sf + flag 11 w.1.status.of + flag 10 w.1.df), w.1.regs.rsp.toNat, { w.1 with dmem := ∅ })
/-- **every instruction that Kraken knows is as `Own` says**, whatever bytes `fetch` takes for it, and also one with `rep` that is left half done -/
theorem kraken_own (fetch : Box.X64.Fetch) : Own (lift shape (Box.X64.kraken fetch)) := keeps_own shape (Box.X64.kraken_keeps fetch)
/-- it does run in this machine, so the theorem is not about nothing: if the program sees the bytes 48 F7 F3 (`div rbx`) at rip, and rax is 7, rdx 0, rbx 2, then rax is 3, rdx 1 and rip 3 more -/
theorem runs {X : Type _} (x : X) (s : State MachineData) (h : s.at'.rip + 3 < 2 ^ 64) (b : ∀ (i : Nat), i < 3 → sees (translate s.mem s.rights.cr3) s.mem (s.at'.rip + i) = [0x48, 0xF7, 0xF3][i]?)
    (a : s.others.regs.rax = 7) (d : s.others.regs.rdx = 0) (c : s.others.regs.rbx = 2) : let t := lift shape Box.X64.divides x s; (t.others.regs.rax = 3) ∧ (t.others.regs.rdx = 1) ∧ (t.at'.rip = s.at'.rip + 3) := by
  have e : ∀ (i : Nat), i < 3 → ((Int64.ofNat s.at'.rip).toBitVec + BitVec.ofNat 64 i).toNat = s.at'.rip + i := fun i hi => by
    rw [BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have at' : ∀ (i : Nat), i < 3 → (seen (translate s.mem s.rights.cr3) s.mem)[(Int64.ofNat s.at'.rip).toBitVec + BitVec.ofNat 64 i]? = [0x48, 0xF7, 0xF3][i]? := fun i hi => by rw [seen_at, e i hi]; exact b i hi
  have h0 := at' 0 (by decide); have h1 := at' 1 (by decide); have h2 := at' 2 (by decide)
  unfold lift; dsimp only; unfold Box.X64.divides; dsimp only [shape]; rw [if_pos ⟨h0, h1, h2⟩, a, d, c]
  refine ⟨rfl, rfl, ?_⟩; show (Int64.ofNat s.at'.rip + 3).toBitVec.toNat = _; have := e 0 (by decide)
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat, show (3 : Int64).toBitVec.toNat = 3 by decide]; omega
/-- and so is a division, which Kraken does not know, written down in code/Any.lean; the same way is open for any other instruction -/
theorem division_own (fetch : Box.X64.Fetch) : Own (lift shape (Box.X64.either (Box.X64.kraken fetch) Box.X64.divides)) := keeps_own shape (Box.X64.division_too fetch)
end Level
