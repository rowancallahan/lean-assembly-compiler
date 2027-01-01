-- SPDX-License-Identifier: GPL-2.0-only
import Launch
/-! # There is such a machine
Everything that `start_way` assumes holds for one state, `begin'`: real places, our bytes, nano's tables, and page tables of a firmware that lead the first GiB to itself. So `start_way` speaks of something; the state that it ends in meets `Good` and `Ready`; and from there `round_trip` goes there and back. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice)
open Proven.Top X86K JT
def pl : Box.Places := ⟨0x1340000, 0x1000000, 0x2000000, 0x2200000, 0x2400000, 0x3400000, 22⟩
def wy : Gat.Ways := ⟨0x1008000, 0x10080A0, 0x1008038, 0x1008000, 0x1004000⟩
/-- our code as single bytes -/
def codeByte (k : Nat) : UInt8 := ((List.range 10).findSome? fun j => if j ≤ k then (wayLines (k - j)).bind fun l => l[j]? else none).getD 0
/-- byte `k` of a row of numbers of 8 bytes -/
def numbers (L : List Nat) (k : Nat) : UInt8 := UInt8.ofNat (L.getD (k / 8) 0 / 256 ^ (k % 8))
/-- the first program: at 2 GiB, interrupts off, all registers 0 -/
def first : Frame := ⟨0x80000000, 0x23, 0x2, 0x90000000, 0x1B⟩
def mem' (q : Nat) : UInt8 :=
  if 0x1004000 ≤ q ∧ q < 0x1005200 then codeByte (q - 0x1004000)
  else if 0x1007F50 ≤ q ∧ q < 0x1008000 then numbers (List.replicate 17 0 ++ [0x80000000, 0x23, 0x2, 0x90000000, 0x1B]) (q - 0x1007F50)
  else if 0x1009100 ≤ q ∧ q < 0x100911A then ([55, 0] ++ bytes 0x1008000 ++ [0, 0, 0, 0, 0, 0, 0xFF, 0x0F] ++ bytes 0x10080A0).getD (q - 0x1009100) 0
  else if 0x1500000 ≤ q ∧ q < 0x1502000 then (if q < 0x1501000 then numbers [0x1501003] (q - 0x1500000) else numbers [0x83] (q - 0x1501000))
  else if 0x1340000 ≤ q ∧ q < 0x1344000 then (Box.m pl.write).getD (q - 0x1340000) 0
  else if 0x1008000 ≤ q ∧ q < 0x1008038 then (Gat.m wy.write).getD (q - 0x1008000) 0
  else if 0x1008038 ≤ q ∧ q < 0x10080A0 then (Gat.m wy.write).getD (56 + (q - 0x1008038)) 0
  else if 0x10080A0 ≤ q ∧ q < 0x10090A0 then (Gat.m wy.write).getD (160 + (q - 0x10080A0)) 0
  else 0
/-- a firmware as UEFI leaves it: EFER with `syscall` on, cr4 with PGE and SSE, interrupts on -/
def begin' : State MachineData := ⟨⟨0x100508F, 0x38, 0x202, 0x1007FD8, 0x30⟩, { regs := { rdi := 0x1340000, rsi := 0x1008000, rbx := 0x1009100, r13 := 0x1007F50, r14 := 0x340624 } },
  ⟨0x80010033, 0x1500000, 0x668, 0xD01, 0x10, 0x1600000, 0x47, 0x1610000, 0xFFF, 0, 0, 0, 0x400, 36⟩, mem', ⟨⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩⟩⟩
/-! ## It meets what is assumed -/
theorem fits' : Fits 36 pl wy where
  small := by unfold Box.Places.Small Gat.Ways.Small; decide
  places := by constructor <;> (try unfold Box.Apart) <;> decide
  phys := by decide
  inside := by decide
  stack := by decide
theorem placed' : Placed pl wy 0x1009100 where
  room := by decide
  stack := fun q h1 h2 => by
    have h1 : 0x1008000 - 224 ≤ q := h1; have h2 : q < 0x1008000 := h2
    show (q < 0x1004000 ∨ 0x1004000 + 0x1200 ≤ q) ∧ (q < 0x1008000 ∨ 0x1008000 + 56 ≤ q) ∧ (q < 0x10080A0 ∨ 0x10080A0 + 4096 ≤ q) ∧ (q < 0x1008038 ∨ 0x1008038 + 104 ≤ q); omega
  segments := by decide
  pointers := by decide
theorem code_ok : ((List.range 0x1200).all fun o => match wayLines o with | none => true | some l => (List.range l.length).all fun i => l[i]? = some (codeByte (o + i))) = true := by decide +kernel
theorem laid' : Laid pl wy 0x1009100 mem' where
  code := fun o l h i hi => by
    have e := way_end h; have c := List.all_eq_true.1 code_ok o (List.mem_range.2 (by omega)); rw [h] at c; dsimp only at c
    have c := of_decide_eq_true (List.all_eq_true.1 c i (List.mem_range.2 hi)); rw [List.getElem?_eq_getElem hi] at c; have c := Option.some.inj c
    show mem' (0x1004000 + o + i) = _; unfold mem'; rw [if_pos (by omega), show 0x1004000 + o + i - 0x1004000 = o + i by omega]; exact c.symm
  tables := fun k hk => by
    show mem' (0x1340000 + k) = _; unfold mem'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  gates := ⟨fun k hk => by
      show mem' (0x1008000 + k) = _; unfold mem'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left],
    fun k hk => by show mem' (0x1008038 + k) = _; unfold mem'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left],
    fun k hk => by show mem' (0x10080A0 + k) = _; unfold mem'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]⟩
  gdt := by decide +kernel
  idt := by decide +kernel
/-- the firmware's tables: one entry in each of the two, all others are 0 -/
theorem fw_words : ((List.range 1024).all fun i => decide (word mem' (0x1500000 + i * 8) = if i = 0 then 0x1501003 else if i = 512 then 0x83 else 0)) = true := by decide +kernel
theorem fw_walk {m : Mem} (h : ∀ (q : Nat), 0x1500000 ≤ q → q < 0x1502000 → m q = mem' q) (a : Nat) : translate m 0x1500000 a = if a < 2 ^ 30 then some ⟨a, false, true, true⟩ else none := by
  have w : ∀ (i : Nat), i < 1024 → word m (0x1500000 + i * 8) = if i = 0 then 0x1501003 else if i = 512 then 0x83 else 0 := fun i hi =>
    (word_congr fun j hj => h _ (by omega) (by omega)).trans (of_decide_eq_true (List.all_eq_true.1 fw_words i (List.mem_range.2 hi)))
  have x3 : bits 30 9 a < 512 := Nat.mod_lt _ (by decide); have x4 : bits 39 9 a < 512 := Nat.mod_lt _ (by decide)
  have w4 := w (bits 39 9 a) (by omega); have w3 := w (512 + bits 30 9 a) (by omega)
  rw [show 0x1500000 + (512 + bits 30 9 a) * 8 = 0x1501000 + bits 30 9 a * 8 by omega] at w3
  unfold translate; by_cases c : canonical a = true
  case neg => rw [if_neg c]; unfold canonical at c; rw [decide_eq_true_eq] at c; rw [if_neg (by omega)]
  rw [if_pos c]; unfold canonical at c; rw [decide_eq_true_eq] at c
  have r : ∀ {x : Nat}, x ≠ 0 → bits 39 9 a = x ∨ bits 30 9 a = x → (if a < 2 ^ 30 then some (⟨a, false, true, true⟩ : Page) else none) = none := fun hx h => if_neg (by unfold bits at h; omega)
  rw [show bits 12 40 0x1500000 * 4096 = 0x1500000 by decide, walk]; dsimp only
  by_cases k4 : bits 39 9 a = 0
  case neg => rw [if_neg k4, if_neg (by omega)] at w4; rw [show bits (12 + 9 * 3) 9 a = bits 39 9 a from rfl, w4, r k4 (.inl rfl)]; rfl
  rw [if_pos k4] at w4; rw [show bits (12 + 9 * 3) 9 a = bits 39 9 a from rfl, w4, if_neg (by decide), if_neg (by decide), show bits 12 40 0x1501003 * 4096 = 0x1501000 by decide, walk]; dsimp only
  by_cases k3 : bits 30 9 a = 0
  case neg => rw [if_neg (by omega), if_neg (by omega)] at w3; rw [show bits (12 + 9 * 2) 9 a = bits 30 9 a from rfl, w3, r k3 (.inr rfl)]; rfl
  rw [if_neg (by omega), if_pos (by omega)] at w3; rw [show bits (12 + 9 * 2) 9 a = bits 30 9 a from rfl, w3, if_neg (by decide), if_pos (by decide), if_pos (by unfold bits at k3 k4; omega)]
  have : bits 0 52 0x83 / 2 ^ (12 + 9 * 2) * 2 ^ (12 + 9 * 2) + a % 2 ^ (12 + 9 * 2) = a := by rw [show bits 0 52 0x83 / 2 ^ (12 + 9 * 2) = 0 by decide]; unfold bits at k3 k4; omega
  rw [this]; rfl
theorem firmware' : Firmware 36 (early pl wy 0x1009100) begin' := by
  have up : ∀ (a : Nat), early pl wy 0x1009100 a = true → (0x1000000 ≤ a) ∧ (a < 0x1344000) := fun a h => by
    have h : (0x1004000 ≤ a ∧ a < 0x1004000 + 0x1200) ∨ (0x1340000 ≤ a ∧ a < 0x1340000 + 16384) ∨ (0x1008000 ≤ a ∧ a < 0x1008000 + 56) ∨ (0x1009100 ≤ a ∧ a < 0x1009100 + 26) := of_decide_eq_true h
    omega
  have T := fw_walk (m := mem') fun _ _ _ => rfl
  refine ⟨by decide, ⟨fun a h => ?_, fun a r e h => ?_, fun a h => by have := up a h; omega⟩, fun m h => ?_, by decide, ⟨by decide, by decide, by decide, by decide, rfl⟩⟩
  · have := up a h; exact ⟨_, (T a).trans (if_pos (by omega)), rfl, rfl, rfl⟩
  · have e := (T a).symm.trans e; split at e
    · cases e; rfl
    · cases e
  · refine funext fun a => (fw_walk (m := m) (fun q h1 h2 => h q ?_) a).trans (T a).symm
    cases z : early pl wy 0x1009100 q with | false => rfl | true => have := up q z; omega
theorem stopped' : Stopped wy.stack mem' first (fun _ => 0) 0 none where
  ss := by decide +kernel
  rsp := by decide +kernel
  flags := by decide +kernel
  cs := by decide +kernel
  rip := by decide +kernel
  code := by decide +kernel
  number := by decide +kernel
  regs := fun i hi => by
    have : ∀ (i : Fin 15), read8 mem' (wy.stack - 56 - 8 * (i.val + 1)) = 0 := by decide +kernel
    exact this ⟨i, hi⟩
/-- **the start, for this machine**: our code brings it into ring 3, and there `Good` and `Ready` hold as a whole -/
theorem begins : Comes (ours' wy.stubs) Low begin' fun u => ∃ (v : State MachineData), (∀ (c : Choice), step (ours' wy.stubs) c u = some v) ∧ (v.at' = first) ∧ (v.ring = 3) ∧ (Good (ours 36 pl wy) v) ∧ (Ready (small wy) (ours 36 pl wy) v) :=
  (start_way fits' placed' firmware' laid' (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) stopped' rfl rfl (by decide) (by decide)).wide (fun _ h => h) fun _ ⟨v, h1, h2, h3, _, _, _, h7, h8, _⟩ => ⟨v, h1, h2, h3, h7, h8⟩
/-- what the code in between must do at least (it is not written yet): go to `load` with rdi at the program -/
def turned (o : Ours) (u : State MachineData) : State MachineData := { u with at' := { u.at' with rip := o.stubs + 0x1040 }, others := { u.others with regs := u.others.regs.set (x86R64 7) (BitVec.ofNat 64 (o.stack - 176)) } }
/-- from outside comes nothing but 0 -/
def zeros : Choice := fun _ _ i => match i with | .bitvec w => (0 : BitVec w.bits) | .avx_bitvec w => (0 : BitVec w.bits) | .statusFlags => .mk false false false false false false | .bool => false
/-- **and there and back, for this machine**: there is a state `v` in ring 3 with all that is assumed; at `int 0x80` it comes to our code; and from there, `turned`, the program goes on behind `int 0x80` -/
theorem round_there : ∃ (v t : State MachineData), (v.at' = first) ∧ (Good (ours 36 pl wy) v) ∧ (Ready (small wy) (ours 36 pl wy) v) ∧ (trap v .asked 128 0x80000002 none = .goes t) ∧
    (Comes (ours' wy.stubs) (Moment (small wy) (ours 36 pl wy)) t fun u => Comes (ours' wy.stubs) (Moment (small wy) (ours 36 pl wy)) (turned (ours 36 pl wy) u) fun x => ∃ (v' : State MachineData), (∀ (c : Choice), step (ours' wy.stubs) c x = some v') ∧ (v'.at' = { first with rip := 0x80000002 }) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v'.others i = rg v.others i)) := by
  obtain ⟨_, u, _, ⟨v, _, h1, h2, G, R⟩, _⟩ := begins fun _ => zeros
  have T := trap_good G h2 .asked 128 0x80000002 none (by decide) (fun _ => rfl)
  refine ⟨v, _, h1, G, R, T, (round_trip R G h2 (by rw [h1]; decide) (by rw [h1]; decide) (by decide) (by decide) (by decide) (by decide) (fun _ h => by cases h) T).wide (fun _ h => h) fun u ⟨M, _, k⟩ => ?_⟩
  have K := M.keep (t := turned (ours 36 pl wy) u) rfl fun _ _ => rfl
  have M' : Moment (small wy) (ours 36 pl wy) (turned (ours 36 pl wy) u) := ⟨K.1, K.2, M.ring, M.off, M.nt, M.low, M.high, M.eight⟩
  refine (k (turned (ours 36 pl wy) u) M' rfl (by show (rg { u.others with regs := u.others.regs.set (x86R64 7) _ } 7).toNat = _; rw [rg_set u.others 7 7 (by decide) (by decide)]; unfold set; rw [if_pos rfl]; decide) fun _ _ _ => rfl).wide (fun _ h => h) fun x ⟨v', g1, g2, g3, _⟩ => ⟨v', g1, by rw [g2, h1], g3⟩
end Level
