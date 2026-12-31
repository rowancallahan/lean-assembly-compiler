-- SPDX-License-Identifier: GPL-2.0-only
import Slice
/-! # One step of our own code in ring 0
**`step`**: Kraken's instructions as in Flat.lean, and the few that Kraken does not know, by the rules of Level.lean. The bytes are read through the page tables. `Comes`: where our code comes to, and what holds at each moment on the way. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch kraken)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
/-- the instructions that Kraken does not know -/
inductive Special where
  | iretq | hlt | seg (w : Which) | cli | lgdt | lidt | wrmsr | cr4 | cr0 | cr3 | ltr | lldt | dr7
/-- their bytes (volume 2). `mov` to a segment, to cr and dr, `ltr`, `lldt`: from rax; `lgdt [rbx]`, `lidt [rbx + 16]` -/
def special : List UInt8 → Option Special
  | [0x48, 0xCF] => some .iretq
  | [0xF4] => some .hlt
  | [0x8E, 0xD8] => some (.seg .ds)
  | [0x8E, 0xC0] => some (.seg .es)
  | [0x8E, 0xE0] => some (.seg .fs)
  | [0x8E, 0xE8] => some (.seg .gs)
  | [0xFA] => some .cli
  | [0x0F, 0x01, 0x13] => some .lgdt
  | [0x0F, 0x01, 0x5B, 0x10] => some .lidt
  | [0x0F, 0x30] => some .wrmsr
  | [0x0F, 0x22, 0xE0] => some .cr4
  | [0x0F, 0x22, 0xC0] => some .cr0
  | [0x0F, 0x22, 0xD8] => some .cr3
  | [0x0F, 0x00, 0xD8] => some .ltr
  | [0x0F, 0x00, 0xD0] => some .lldt
  | [0x0F, 0x23, 0xF8] => some .dr7
  | _ => none
/-- the bytes `l` lie at the next instruction, and may be run -/
def State.runs {U : Type} (s : State U) (l : List UInt8) : Prop := ∀ (i : Nat) (h : i < l.length), ∃ p, (translate s.mem s.rights.cr3 (s.at'.rip + i) = some p) ∧ (p.exec = true) ∧ (s.mem p.place = l[i])
/-- the state if there is no fault -/
def Answer.state {U : Type} : Answer U → Option (State U)
  | .goes s => some s
  | _ => none
def State.on {U : Type} (s : State U) (n : Nat) : State U := { s with at' := { s.at' with rip := s.at'.rip + n } }
/-- what each of them does. Only in ring 0: see `step` -/
def act (s : State MachineData) : Special → Option (State MachineData)
  | .cli => some ((cli s).on 1)
  | .lgdt => (loadTable false (rg s.others 3).toNat s).state.map (·.on 3)
  | .lidt => (loadTable true ((rg s.others 3).toNat + 16) s).state.map (·.on 4)
  | .wrmsr => (writeMsr ((rg s.others 1).toNat % 2 ^ 32) ((rg s.others 2).toNat % 2 ^ 32 * 2 ^ 32 + (rg s.others 0).toNat % 2 ^ 32) s).state.map (·.on 2)
  | .cr4 => (setCr4 (rg s.others 0).toNat s).state.map (·.on 3)
  | .cr0 => (setCr0 (rg s.others 0).toNat s).state.map (·.on 3)
  | .cr3 => (setCr3 (rg s.others 0).toNat s).state.map (·.on 3)
  | .ltr => (loadTask (rg s.others 0).toNat s).state.map (·.on 3)
  | .lldt => (loadLocal (rg s.others 0).toNat s).state.map (·.on 3)
  | .dr7 => (setDr7 (rg s.others 0).toNat s).state.map (·.on 3)
  | .iretq => (iretq s).state
  | .hlt => some (halt s)
  | .seg w => (loadSeg w (rg s.others 0).toNat s).state.map (·.on 2)
/-- **one instruction of our code `C` in ring 0**. `none`: a fault, or something of which our rules say nothing -/
noncomputable def step (C : Code) (c : Choice) (s : State MachineData) : Option (State MachineData) :=
  match step0 C.fetch (c, false) s with
  | some t => some t
  | none => (C.lines (s.at'.rip - C.base)).bind fun l => open Classical in if s.ring = 0 ∧ s.runs l then (special l).bind (act s) else none
noncomputable def steps (C : Code) (c : Nat → Choice) : Nat → State MachineData → Option (State MachineData)
  | 0, s => some s
  | n + 1, s => (steps C c n s).bind (step C (c n))
/-- from `s` our code comes, whatever it gets from outside, to a state with `Q`; and at each moment on the way, the first and the last too, `J` holds -/
def Comes (C : Code) (J : State MachineData → Prop) (s : State MachineData) (Q : State MachineData → Prop) : Prop :=
  ∀ (c : Nat → Choice), ∃ (n : Nat) (t : State MachineData), (steps C c n s = some t) ∧ (Q t) ∧ (∀ (j : Nat), j ≤ n → ∃ u, (steps C c j s = some u) ∧ (J u))
/-! ## Proofs -/
theorem steps_front (C : Code) (c : Nat → Choice) : ∀ (n k : Nat) (s : State MachineData), steps C c (n + k) s = (steps C c n s).bind (steps C (fun i => c (n + i)) k) := by
  intro n k s; induction k with
  | zero => show steps C c n s = _; cases steps C c n s <;> rfl
  | succ k ih => show (steps C c (n + k) s).bind _ = _; rw [ih]; cases steps C c n s <;> rfl
section
variable {C : Code} {J : State MachineData → Prop} {s : State MachineData} {Q R : State MachineData → Prop}
theorem Comes.here (j : J s) (q : Q s) : Comes C J s Q := fun _ => ⟨0, s, rfl, q, fun i hi => by cases Nat.le_zero.1 hi; exact ⟨s, rfl, j⟩⟩
theorem Comes.after (h : Comes C J s R) (k : ∀ (t : State MachineData), R t → Comes C J t Q) : Comes C J s Q := fun c => by
  obtain ⟨n, t, h1, h2, h3⟩ := h c; obtain ⟨n2, u, g1, g2, g3⟩ := k t h2 fun i => c (n + i)
  refine ⟨n + n2, u, by rw [steps_front, h1]; exact g1, g2, fun i hi => ?_⟩
  by_cases z : i ≤ n
  · exact h3 i z
  · obtain ⟨v, v1, v2⟩ := g3 (i - n) (by omega); exact ⟨v, by rw [show i = n + (i - n) by omega, steps_front, h1]; exact v1, v2⟩
theorem Comes.one {t : State MachineData} (h : ∀ (c : Choice), step C c s = some t) (j : J s) (j' : J t) (q : Q t) : Comes C J s Q := fun c => ⟨1, t, h _, q, fun i hi => by
  cases i with
  | zero => exact ⟨s, rfl, j⟩
  | succ i => cases Nat.le_zero.1 (Nat.le_of_succ_le_succ hi); exact ⟨t, h _, j'⟩⟩
theorem Comes.wide {J' : State MachineData → Prop} {Q' : State MachineData → Prop} (h : Comes C J s Q) (w : ∀ (t : State MachineData), J t → J' t) (w' : ∀ (t : State MachineData), Q t → Q' t) : Comes C J' s Q' := fun c => by
  obtain ⟨n, t, h1, h2, h3⟩ := h c; exact ⟨n, t, h1, w' _ h2, fun j hj => by obtain ⟨u, g1, g2⟩ := h3 j hj; exact ⟨u, g1, w _ g2⟩⟩
theorem steps_of {c : Nat → Choice} : ∀ {n : Nat} {t : State MachineData}, steps0 C.fetch (fun i => (c i, false)) n s = some t → steps C c n s = some t := by
  intro n; induction n with
  | zero => intro t h; exact h
  | succ n ih => intro t h; obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h; show (steps C c n s).bind _ = _; rw [ih h1]; show step C (c n) u = _; unfold step; rw [h2]
/-- an instruction that Kraken does not know -/
theorem step_special {o : Nat} {l : List UInt8} {x : Special} {t : State MachineData} (ip : s.at'.rip = C.base + o) (small : C.base + o < 2 ^ 64) (line : C.lines o = some l) (r0 : s.ring = 0) (r : s.runs l) (no : ∀ (pc : Int64), decode pc l = none) (e : special l = some x) (a : act s x = some t) (c : Choice) : step C c s = some t := by
  have f : ∀ (d : DataMem), C.fetch d (Int64.ofNat s.at'.rip) = none := fun d => by
    unfold Code.fetch; rw [ip, Int64.toBitVec_ofNat', show (BitVec.ofNat 64 (C.base + o) - BitVec.ofNat 64 C.base).toNat = o by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega, line]; dsimp only
    rw [no]; split <;> rfl
  have z : step0 C.fetch (c, false) s = none := by
    unfold step0 kraken; dsimp only; rw [show (shape.get s.at'.rip (s.at'.flags &&& free) s.at'.rsp s.others).2 = Int64.ofNat s.at'.rip from rfl, f]; rfl
  unfold step; rw [z]; dsimp only; rw [ip, Nat.add_sub_cancel_left, line]; rw [Option.bind_some, if_pos ⟨r0, r⟩, e]; exact a
end
end Level
