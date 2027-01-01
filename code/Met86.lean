-- SPDX-License-Identifier: GPL-2.0-only
import Sand86
/-! # The assumptions about the firmware can be met
`kraken_never` speaks of all answers that `Gate` allows. If there were none, it would say nothing. `gate_met`: there is one to each question, from a firmware that copies when it is asked to copy, and for all else says 1, an error, and changes nothing. (That a real firmware keeps to `Gate` is assumed; this shows only that `Reply` and `Gives` do not contradict each other.) -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top X86K Asm JT
open _root_.Code (Ins)
variable [P : Progs] [B : Boots]
/-- the state after a call that writes `l` to `x`, with `z` in rax -/
theorem writes_met {s : X86KState} (R : Room s) (x : Nat) (l : List UInt8) (z : UInt64) (own : ∀ (y : Nat), x ≤ y → y < x + l.length → Own y) (hx : x + l.length < 2 ^ 64) :
    ∃ (s' : X86KState), (Comes s s') ∧ (rg s'.core.data 0 = z) ∧ (∀ (y : Nat), y < 2 ^ 64 → s'.core.data.dmem[BitVec.ofNat 64 y]? = if x ≤ y ∧ y < x + l.length then some (l.getD (y - x) 0) else s.core.data.dmem[BitVec.ofNat 64 y]?) := by
  let s' : X86KState := { s with core := { s.core with pc := ⟨⟨(rg s.core.data 15).toBitVec⟩⟩, data := { s.core.data with regs := s.core.data.regs.set64 .rax z.toBitVec, dmem := s.core.data.dmem ∪ l.At (BitVec.ofNat 64 x) } } }
  have dm : ∀ (y : Nat), y < 2 ^ 64 → s'.core.data.dmem[BitVec.ofNat 64 y]? = if x ≤ y ∧ y < x + l.length then some (l.getD (y - x) 0) else s.core.data.dmem[BitVec.ofNat 64 y]? := fun y hy => by
    show (s.core.data.dmem ∪ l.At (BitVec.ofNat 64 x))[BitVec.ofNat 64 y]? = _
    rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by omega)]
    have e : (BitVec.ofNat 64 y - BitVec.ofNat 64 x).toNat = if x ≤ y then y - x else 2 ^ 64 + y - x := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
    rw [e]; by_cases q : x ≤ y
    · rw [if_pos q]; by_cases q2 : y < x + l.length
      · rw [if_pos ⟨q, q2⟩, List.getElem?_eq_getElem (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show y - x < l.length by omega)]
      · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rw [if_neg q, if_neg (by omega), List.getElem?_eq_none (by omega)]; rfl
  refine ⟨s', ⟨rfl, rfl, fun y => ?_⟩, ?_, dm⟩
  · have := dm y.toNat y.isLt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; rw [this]; split
    · rename_i q; have := (R.own y.toNat y.isLt).2 (own _ q.1 q.2); rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; rw [this]; rfl
    · rfl
  · show UInt64.ofBitVec ((s.core.data.regs.set64 .rax z.toBitVec).get64 .rax) = z; rw [get64_set64]; rfl
/-- in our window it is a write to the memory of the model -/
theorem window_met {s : X86KState} (R : Room s) (x : Nat) (l : List UInt8) (z : UInt64) (lo : Code.REC ≤ x) (hi : x + l.length ≤ LIMIT) :
    ∃ (s' : X86KState), (Comes s s') ∧ (rg s'.core.data 0 = z) ∧ (memOf s' = Base.write (memOf s) x l) := by
  have low := B.boss_low; have bo : Sys.BOS = 536870912 := rfl; have lo' := lo; have hi' := hi; nums at lo' hi'
  obtain ⟨s', h1, h2, dm⟩ := writes_met R x l z (fun y h1 h2 => .inl (.inr ⟨by omega, by omega⟩)) (by omega)
  refine ⟨s', h1, h2, ?_⟩; funext y; unfold memOf Base.write
  by_cases hy : Mine y
  · simp only [hy, if_true]; simp only [Mine, num_LIMIT] at hy; rw [dm y (by omega)]; split <;> rfl
  · simp only [hy, if_false]; simp only [Mine, num_START, num_LIMIT] at hy; rw [if_neg (show ¬ (x ≤ y ∧ y < x + l.length) by omega)]
    exact ite_congr rfl (fun g => by nums at g; rw [bo] at g; rw [dm _ (by nums; show B.boss.toNat + _ < _; omega), if_neg (by nums; rw [bo]; show ¬ (_ ≤ B.boss.toNat + _ ∧ B.boss.toNat + _ < _); omega)]) fun _ => rfl
/-- in the window on BOSS, too -/
theorem boss_met {s : X86KState} (R : Room s) (b : Nat) (l : List UInt8) (z : UInt64) (lo : 0x8000 ≤ b) (hi : b + l.length ≤ 0xA000) :
    ∃ (s' : X86KState), (Comes s s') ∧ (rg s'.core.data 0 = z) ∧ (memOf s' = Base.write (memOf s) (Code.W + Sys.BOS + b) l) := by
  have low := B.boss_low; have bo : Sys.BOS = 536870912 := rfl
  obtain ⟨s', h1, h2, dm⟩ := writes_met R (B.boss.toNat + b) l z (fun y h1 h2 => .inr (.inr ⟨by show B.boss.toNat ≤ _; omega, by show _ < B.boss.toNat + _; omega⟩)) (by omega)
  refine ⟨s', h1, h2, ?_⟩; funext y; unfold memOf Base.write; rw [num_W, bo]; have fb : (Boots.firm).boss = B.boss := rfl
  by_cases hy : Mine y
  · simp only [hy, if_true]; simp only [Mine, num_START, num_LIMIT] at hy; rw [dm y (by omega), if_neg (show ¬ (2382364672 + 536870912 + b ≤ y ∧ y < 2382364672 + 536870912 + b + l.length) by omega), if_neg (by omega)]
  · simp only [hy, if_false]
    by_cases g : 2382364672 + 536870912 + 0x8000 ≤ y ∧ y < 2382364672 + 536870912 + 0xA000
    · rw [if_pos g, if_pos g, dm _ (by show B.boss.toNat + _ < _; omega)]
      by_cases q : 2382364672 + 536870912 + b ≤ y ∧ y < 2382364672 + 536870912 + b + l.length
      · rw [if_pos q, if_pos (by show _ ≤ B.boss.toNat + _ ∧ B.boss.toNat + _ < _; omega)]; exact congrArg (fun k => l.getD k 0) (show (Boots.firm).boss.toNat + (y - (2382364672 + 536870912)) - (B.boss.toNat + b) = y - (2382364672 + 536870912 + b) by rw [fb]; omega)
      · rw [if_neg q, if_neg (by show ¬ (_ ≤ B.boss.toNat + _ ∧ B.boss.toNat + _ < _); omega)]
    · rw [if_neg g, if_neg g, if_neg (by omega)]
/-- **what a fair firmware has**: its CopyMem is another function than all the others that are called, and no address of our window is, as a real address, one of BOSS -/
structure Fair (B : Boots) : Prop where
  read : ∀ (i : Nat), B.copy ≠ (Boots.firm (B := B)).read i
  write : ∀ (i : Nat), B.copy ≠ (Boots.firm (B := B)).write i
  others : ∀ f ∈ [B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], B.copy ≠ f
  forward : ∀ (n : Nat), n < 256 → B.copy ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800
  apart : ∀ (a b : Nat), a < LIMIT → b < 0x200000 → UInt64.ofNat a + B.add ≠ B.boss + UInt64.ofNat b
theorem num_one {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat e; simp at this; omega
theorem real_one {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : UInt64.ofNat a + B.add = UInt64.ofNat b + B.add) : a = b :=
  num_one ha hb (by have := congrArg (· - B.add) e; simpa using this)
theorem boss_one {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : B.boss + UInt64.ofNat a = B.boss + UInt64.ofNat b) : a = b :=
  num_one ha hb (by have := congrArg (· - B.boss) e; simpa [UInt64.add_comm] using this)
/-- a copy that must bring something that we look at: out of the firmware's memory, or to BOSS -/
def Brings (c : Cpu) : Prop := (∃ (a n : Nat), (c.reg 1 = UInt64.ofNat a + B.add) ∧ (c.reg 8 = UInt64.ofNat n) ∧ (B.Fixed (c.reg 2) n) ∧ (Shelf a n)) ∨
  (∃ (a b n : Nat), (c.reg 1 = B.boss + UInt64.ofNat b) ∧ (c.reg 2 = UInt64.ofNat (Code.W + a) + B.add) ∧ (c.reg 8 = UInt64.ofNat n) ∧ (a + n ≤ 0x12000000) ∧ (0x8000 ≤ b) ∧ (b + n ≤ 0xA000))
/-- **each question has an answer** -/
theorem gate_same (H : Fair B) {s : X86KState} (R : Room s) : ∃ (s' : X86KState), ∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩ := by
  -- all functions but CopyMem say 1; and so does CopyMem, if it brings nothing
  have calm : (¬ Flushing (cpuOf s) → ((cpuOf s).reg 0 = B.copy) → ¬ Brings (cpuOf s)) → ∃ (s' : X86KState), ∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩ := fun nb => by
    obtain ⟨s', h1, h2, h3⟩ := window_met R Code.REC [] 1 (Nat.le_refl _) (by decide)
    have m : (cpuOf s').mem = (cpuOf s).mem := by show memOf s' = memOf s; rw [h3]; exact write_nil _ _
    have z : ¬ (cpuOf s').reg 0 = 0 := by show ¬ rg s'.core.data 0 = 0; rw [h2]; decide
    refine ⟨s', fun d => ⟨h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩⟩
    · exact fun _ _ _ _ => ⟨rfl, fun _ _ => by rw [m], fun h => absurd h z⟩
    · exact fun _ _ _ _ => ⟨m, fun _ _ _ => rfl, fun h => absurd h z, fun _ _ h => h⟩
    · exact fun _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
    · exact fun a b n h0 h1 h2 h3 h4 h5 h6 => ⟨rfl, fun o => absurd (.inr ⟨a, b, n, h1, h2, h3, h4, h5, h6⟩) (nb o h0)⟩
    · exact fun _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
    · exact fun _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
    · exact fun _ _ => ⟨rfl, m⟩
    · exact fun _ _ => ⟨rfl, m⟩
    · exact fun _ _ => ⟨rfl, m⟩
    · exact fun _ _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
    · exact fun _ _ _ => ⟨rfl, m⟩
    · exact fun o a n h0 h1 h2 h3 h4 => absurd (.inl ⟨a, n, h1, h2, h3, h4⟩) (nb o h0)
    · exact fun _ _ _ _ _ _ _ _ => by rw [m]
    · exact fun _ _ _ _ _ => m
    · exact fun _ _ => m
    · exact fun _ _ _ _ _ _ => by rw [m]
    · exact fun _ _ _ _ => m
    · exact fun _ => m
    · exact fun _ _ => m
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => by rw [m], fun h => absurd h z⟩
    · exact fun _ _ _ _ _ _ _ => ⟨fun _ _ => by rw [m], fun h => absurd h z⟩
    · exact fun _ _ _ _ _ _ _ => ⟨fun _ _ => by rw [m], fun h => absurd h z⟩
    · exact fun _ _ _ _ _ _ => by rw [m]
  rcases Classical.em ((¬ Flushing (cpuOf s)) ∧ ((cpuOf s).reg 0 = B.copy) ∧ (Brings (cpuOf s))) with ⟨ns, h0, br⟩ | no
  · have f : ∀ g ∈ [B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], ¬ (cpuOf s).reg 0 = g := fun g hg e => H.others g hg (h0.symm.trans e)
    have w1 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).read i → A := fun e => absurd (h0.symm.trans e) (H.read _)
    have w2 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).write i → A := fun e => absurd (h0.symm.trans e) (H.write _)
    rcases br with ⟨a, n, h1, h8, h2, sh⟩ | ⟨a, b, n, h1, h2, h8, ha, hb, hc⟩
    · have sh' := sh; unfold Shelf at sh'; rw [num_DEV] at sh'; nums at sh'
      have ln : (B.rd ((cpuOf s).reg 2) n).length = n := by simp [Boots.rd]
      obtain ⟨s', k1, k2, k3⟩ := window_met R a (B.rd ((cpuOf s).reg 2) n) 0 (by nums; omega) (by rw [ln]; nums; omega)
      have m : (cpuOf s').mem = Base.write (cpuOf s).mem a (B.rd ((cpuOf s).reg 2) n) := k3
      have nb : ∀ {A : Prop} {b : Nat}, b < 0x200000 → (cpuOf s).reg 1 = B.boss + UInt64.ofNat b → A := fun hb e => absurd (h1.symm.trans e) (H.apart a _ (by nums; omega) hb)
      -- another way to name the same place
      have one : ∀ (x k : Nat), (cpuOf s).reg 1 = UInt64.ofNat x + B.add → (cpuOf s).reg 8 = UInt64.ofNat k → x + k ≤ 2 ^ 63 → (x = a) ∧ (k = n) := fun x k e1 e8 l => ⟨real_one (by omega) (by omega) (e1.symm.trans h1), num_one (by omega) (by omega) (e8.symm.trans h8)⟩
      have off : ∀ (x k : Nat), (cpuOf s).reg 1 = UInt64.ofNat x + B.add → (cpuOf s).reg 8 = UInt64.ofNat k → Sand.Room x k → ∀ (y : Nat), (y < x ∨ x + k ≤ y) → (cpuOf s').mem y = (cpuOf s).mem y := fun x k e1 e8 rm y hy => by
        obtain ⟨rfl, rfl⟩ := one x k e1 e8 (by unfold Sand.Room at rm; nums at rm; omega); rw [m]; unfold Base.write; rw [if_neg (by rw [ln]; omega)]
      refine ⟨s', fun d => ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩⟩
      · exact fun _ _ _ e => w1 e
      · exact fun _ _ _ e => w2 e
      · exact fun _ e => absurd e (f (B.fn 152) (by simp))
      · exact fun x k _ e1 e8 rm => ⟨rfl, off x k e1 e8 rm⟩
      · exact fun _ _ _ _ e _ _ _ _ _ => nb (by omega) e
      · exact fun e => absurd e (f (B.fn 96) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.keys + 8)) (by simp))
      · exact fun e => absurd e (f (B.fn 248) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.text + 8)) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.text + 40)) (by simp))
      · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
      · exact fun n hn e => absurd (h0.symm.trans e) (H.forward n hn)
      · intro _ x k _ e1 e8 _ sx; unfold Shelf at sx; rw [num_DEV] at sx; nums at sx; obtain ⟨rfl, rfl⟩ := one x k e1 e8 (by omega); exact m
      · exact fun x k _ e1 e8 rm => off x k e1 e8 rm
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun _ e => nb (b := 0) (by decide) (e.trans (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun _ _ e => absurd e (f _ (by simp))
      · exact fun _ e => absurd e (f _ (by simp))
    · have ln := Base.slice_len (cpuOf s).mem (Code.W + a) n
      obtain ⟨s', k1, k2, k3⟩ := boss_met R b (Base.slice (cpuOf s).mem (Code.W + a) n) 0 hb (by rw [ln]; exact hc)
      have m : (cpuOf s').mem = Base.write (cpuOf s).mem (Code.W + Sys.BOS + b) (Base.slice (cpuOf s).mem (Code.W + a) n) := k3
      have nw : ∀ {A : Prop} {x : Nat}, x < LIMIT → (cpuOf s).reg 1 = UInt64.ofNat x + B.add → A := fun hx e => absurd (e.symm.trans h1) (H.apart _ b hx (by omega))
      have nr : ∀ {A : Prop} {x k : Nat}, Sand.Room x k → (cpuOf s).reg 1 = UInt64.ofNat x + B.add → A := fun rm e => nw (by unfold Sand.Room at rm; nums at rm ⊢; omega) e
      refine ⟨s', fun d => ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩⟩
      · exact fun _ _ _ e => w1 e
      · exact fun _ _ _ e => w2 e
      · exact fun _ e => absurd e (f (B.fn 152) (by simp))
      · exact fun _ _ _ e _ rm => nr rm e
      · intro a' b' n' _ e1 e2 e8 ha' hb' hc'
        obtain rfl := boss_one (by omega) (by omega) (e1.symm.trans h1); obtain rfl := num_one (by omega) (by omega) (e8.symm.trans h8)
        have ea := real_one (by nums; omega) (by nums; omega) (e2.symm.trans h2); obtain rfl : a' = a := by omega
        exact ⟨rfl, fun _ => m⟩
      · exact fun e => absurd e (f (B.fn 96) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.keys + 8)) (by simp))
      · exact fun e => absurd e (f (B.fn 248) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.text + 8)) (by simp))
      · exact fun e => absurd e (f (B.w8 (B.text + 40)) (by simp))
      · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
      · exact fun n hn e => absurd (h0.symm.trans e) (H.forward n hn)
      · exact fun _ _ _ _ e _ _ sx => nw (by unfold Shelf at sx; rw [num_DEV] at sx; nums at sx ⊢; omega) e
      · exact fun _ _ _ e _ rm => nr rm e
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · intro _ e; have := boss_one (a := 0) (b := b) (by decide) (by omega) ((by simpa using e.symm : B.boss + UInt64.ofNat 0 = (cpuOf s).reg 1).trans h1); omega
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun e => absurd e (f _ (by simp))
      · exact fun _ _ e => absurd e (f _ (by simp))
      · exact fun _ e => absurd e (f _ (by simp))
  · exact calm fun o h b => no ⟨o, h, b⟩
theorem gate_met (H : Fair B) {r : Real} (R : Room r.cpu) : ∃ (r' : Real), Gate r r' := by obtain ⟨s', G⟩ := gate_same H R; exact ⟨_, G r.disks⟩
/-- around.S, too: `begin` changes nothing, and `enter` if the process has done nothing -/
theorem ring_met {s : X86KState} (R : Room s) (idle : ∀ (a b : Nat) (m : Sys.Mem), B.ring a b m m) : ∃ (s' : X86KState), (Begun s s') ∧ (Enter s s') := by
  obtain ⟨s', h1, _, h3⟩ := window_met R Code.REC [] 0 (Nat.le_refl _) (by decide)
  have m : memOf s' = memOf s := by rw [h3]; exact write_nil _ _
  exact ⟨s', ⟨h1, m⟩, h1, fun a b _ => ⟨view (memOf s), idle a b _, fun x _ => by show memOf s' x = _; rw [m]; rfl, fun i _ => by show view (memOf s') i = _; rw [m], fun i _ => by show view (memOf s') _ &&& _ = _; rw [m]⟩⟩
/-! ## A firmware with partitions, and a write that succeeds
The firmware has a handle for each partition, too: what is written to the whole disk is then different under both. `h` is what each handle would read; the model (`Disks`) sees only the whole disks. -/
open Classical in
/-- what the model sees of it -/
noncomputable def seen (h : Disks) : Disks := fun e q => if (Boots.firm (B := B)).whole e then h e q else []
/-- the handles are named apart: the write function of disk `i` is none of the others that are called, and only disk `i` has this place -/
structure Named (B : Boots) (i : Nat) : Prop where
  read : ∀ (j : Nat), B.w8 (B.block i + 32) ≠ B.w8 (B.block j + 24)
  others : ∀ f ∈ [B.copy, B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], B.w8 (B.block i + 32) ≠ f
  forward : ∀ (n : Nat), n < 256 → B.w8 (B.block i + 32) ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800
  this : ∀ (j : Nat), j < B.devs → B.block i = B.block j → i = j
/-- **a write that succeeds has an answer that `Gate` allows, although it changes what a partition shows**: `a` is the handle of a partition of disk `i` that begins at block `o`; after the write the firmware's own contents `h'` still agree in both handles, and the model sees just the one block -/
theorem gate_writes {s : X86KState} (R : Room s) {i a o : Nat} {q : UInt64} {h : Disks} (N : Named B i) (cl : Calls i q (cpuOf s)) (g0 : (cpuOf s).reg 0 = (Boots.firm (B := B)).write i) (g15 : (cpuOf s).reg 15 = place 209)
    (ne : a ≠ i) (part : ¬ (Boots.firm (B := B)).whole a) (alias' : ∀ (b : Nat), h a b = h i (b + o)) :
    ∃ (r' : Real) (h' : Disks), (Gate ⟨s, seen h⟩ r') ∧ (r'.disks = seen h') ∧ (rg r'.cpu.core.data 0 = 0) ∧ (h' i q.toNat = Base.slice (memOf s) Code.BUF 512) ∧ (∀ (b : Nat), h' a b = h' i (b + o)) := by
  classical
  obtain ⟨s', k1, k2, k3⟩ := window_met R Code.REC [] 0 (Nat.le_refl _) (by decide)
  have m : (cpuOf s').mem = (cpuOf s).mem := by show memOf s' = memOf s; rw [k3]; exact write_nil _ _
  let v : List UInt8 := Base.slice (memOf s) Code.BUF 512
  have vl : v.length = 512 := Base.slice_len _ _ _
  let h' : Disks := fun e b => if e = i ∧ b = q.toNat then v else if e = a ∧ b + o = q.toNat then v else h e b
  have wh : (Boots.firm (B := B)).whole i := cl.1
  have at' : seen h' i q.toNat = v := by unfold seen; rw [if_pos wh]; show (if _ then _ else _) = _; rw [if_pos ⟨rfl, rfl⟩]
  have off : ∀ (e b : Nat), (e ≠ i ∨ b ≠ q.toNat) → seen h' e b = seen h e b := fun e b x => by
    unfold seen; split
    · rename_i w; show (if _ then _ else if _ then _ else _) = _
      rw [if_neg (by omega), if_neg fun y => part (by rw [← y.1]; exact w)]
    · rfl
  have f : ∀ g ∈ [B.copy, B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], ¬ (cpuOf s).reg 0 = g := fun g hg e => N.others g hg (g0.symm.trans e)
  have one : ∀ {j : Nat} {q' : UInt64}, Calls j q' (cpuOf s) → (j = i) ∧ (q' = q) := fun c' => by
    obtain ⟨_, _, _, a1, _, a2, _⟩ := cl; obtain ⟨_, _, lt, b1, _, b2, _⟩ := c'; exact ⟨(N.this _ lt (a1.symm.trans b1)).symm, b2.symm.trans a2⟩
  refine ⟨⟨s', seen h'⟩, h', ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ n => absurd k2 n, fun e => absurd (g15.symm.trans e) (by decide +kernel), fun _ e => e.elim (fun e => absurd (g15.symm.trans e) (by decide +kernel)) fun e => absurd (g15.symm.trans e) (by decide +kernel), fun e => absurd (g15.symm.trans e) (by decide +kernel), fun e => absurd (g15.symm.trans e) (by decide +kernel), fun e _ => absurd e (f (B.fn 248) (by simp))⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl, k2, ?_, ?_⟩
  · exact fun j _ _ e => absurd (g0.symm.trans e) (N.read j)
  · intro j q' c' _; obtain ⟨rfl, rfl⟩ := one c'
    refine ⟨m, off, fun _ => at', fun e b l => ?_⟩
    by_cases x : e = j ∧ b = q'.toNat
    · rw [x.1, x.2]; exact (congrArg List.length at').trans vl
    · exact (congrArg List.length (off e b (by omega))).trans l
  · exact fun _ e => absurd e (f (B.fn 152) (by simp))
  · exact fun _ _ e => absurd e (f (B.copy) (by simp))
  · exact fun _ _ _ e => absurd e (f (B.copy) (by simp))
  · exact fun e => absurd e (f (B.fn 96) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.keys + 8)) (by simp))
  · exact fun e => absurd e (f (B.fn 248) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 8)) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 40)) (by simp))
  · intro n l e1 e2; exfalso; have e := g15.symm.trans e2; revert e; revert e1; unfold Sites; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide +kernel
  · exact fun n hn e => absurd (g0.symm.trans e) (N.forward n hn)
  · exact fun _ _ _ e => absurd e (f _ (by simp))
  · exact fun _ _ e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun _ _ e => absurd e (f _ (by simp))
  · exact fun _ e => absurd e (f _ (by simp))
  · intro w; exfalso; cases w with
    | look _ _ e _ _ _ _ => exact f _ (by simp) e
    | peek _ _ e _ _ _ => exact f _ (by simp) e
    | dog e _ _ _ _ => exact f _ (by simp) e
    | clear e _ => exact f _ (by simp) e
    | room e _ _ _ _ _ => exact f _ (by simp) e
    | zero e _ _ _ => exact f _ (by simp) e
    | put e _ _ _ => exact f _ (by simp) e
    | note e => exact f _ (by simp) e
    | stall e _ => exact f _ (by simp) e
    | devs e _ _ _ _ _ _ => exact f _ (by simp) e
    | open' _ _ e _ _ _ _ => exact f _ (by simp) e
    | ask _ e _ _ => exact f _ (by simp) e
  · show (if _ then _ else _) = _; rw [if_pos ⟨rfl, rfl⟩]
  · intro b; show (if _ then _ else if _ then _ else _) = (if _ then _ else if _ then _ else _)
    rw [if_neg fun x => ne x.1]; by_cases x : b + o = q.toNat
    · rw [if_pos ⟨rfl, x⟩, if_pos ⟨rfl, x⟩]
    · rw [if_neg fun y => x y.2, if_neg fun y => x y.2, if_neg fun y => ne y.1.symm]; exact alias' b
end Sand.Bytes
