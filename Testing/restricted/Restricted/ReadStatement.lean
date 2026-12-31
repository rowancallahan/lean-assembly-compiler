/- Reading: the statement, and a check that it is not empty. No proof of the statement here. -/
import Restricted.Instr
import Restricted.Confined
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

/-- Two states a program confined to `[lo, hi)` cannot tell apart: everything is equal except
memory outside the window. -/
structure Agree (lo hi : Nat) (s t : St) : Prop where
  regs : s.regs = t.regs
  choice : s.choiceState = t.choiceState
  tags : s.tags = t.tags
  cycles : s.cycleCount = t.cycleCount
  output : s.sailOutput = t.sailOutput
  mem : ∀ x, lo ≤ x → x < hi → s.mem[x]? = t.mem[x]?

/-- Two runs end alike: the same value or the same model error, in states that agree. A trap is a
value here (`.ok`), with its cause and target in the registers. -/
def Alike {α} (lo hi : Nat) :
    EStateM.Result (Error exception) St α → EStateM.Result (Error exception) St α → Prop
  | .ok a s, .ok b t => a = b ∧ Agree lo hi s t
  | .error e s, .error f t => e = f ∧ Agree lo hi s t
  | _, _ => False

/-- THE STATEMENT: one step from two states that agree ends alike. -/
def SameStep (lo hi : Nat) (s t : St) : Prop := ∀ n w, Alike lo hi (try_step n w s) (try_step n w t)

/- Not empty. `ld x3, -8(x2)` reads inside the code page; the two states differ above it. -/

/-- The state with eight bytes of value `v` from `a` on. -/
def withBytes (s : St) (a : Nat) (v : BitVec 8) : St :=
  { s with mem := s.mem.insert a v |>.insert (a+1) v |>.insert (a+2) v |>.insert (a+3) v
      |>.insert (a+4) v |>.insert (a+5) v |>.insert (a+6) v |>.insert (a+7) v }

theorem withBytes_out (s : St) (a : Nat) (v : BitVec 8) (x : Nat) (h : x < a ∨ a + 8 ≤ x) :
    (withBytes s a v).mem[x]? = s.mem[x]? := by
  have ne : ∀ k, k < 8 → (a + k == x) = false := fun k hk => by
    rw [beq_eq_false_iff_ne]; omega
  have z : (a == x) = false := ne 0 (by omega)
  simp [withBytes, Std.ExtHashMap.getElem?_insert, z, ne 1 (by omega), ne 2 (by omega),
    ne 3 (by omega), ne 4 (by omega), ne 5 (by omega), ne 6 (by omega), ne 7 (by omega)]

theorem withBytes_in (s : St) (a : Nat) (v : BitVec 8) (k : Nat) (h : k < 8) :
    (withBytes s a v).mem[a + k]? = some v := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [withBytes, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem_insert]

/-- A `machine` with 1s in the last eight bytes of the page and 0s at `0x80001008`, above it. -/
def pageState (cfg : Vector (BitVec 8) 64) (i : BitVec 32) : St :=
  withBytes (withBytes (machine i 0#64 .User cfg closedAdr) 0x80000FF8 1#8) 0x80001008 0#8

/-- The same, with 0xFF at `0x80001008`. -/
def otherState (cfg : Vector (BitVec 8) 64) (i : BitVec 32) : St :=
  withBytes (pageState cfg i) 0x80001008 0xFF#8

/-- Writing bytes changes memory only. -/
theorem agree_withBytes (lo hi : Nat) (s : St) (a : Nat) (v : BitVec 8) (h : hi ≤ a) :
    Agree lo hi s (withBytes s a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun x _ hx => (withBytes_out s a v x (by omega)).symm⟩

theorem agree_page (cfg : Vector (BitVec 8) 64) (i : BitVec 32) :
    Agree 0x80000000 0x80001000 (pageState cfg i) (otherState cfg i) :=
  agree_withBytes _ _ (pageState cfg i) 0x80001008 0xFF#8 (by omega)

theorem they_differ (cfg : Vector (BitVec 8) 64) (i : BitVec 32) :
    (pageState cfg i).mem[0x80001008]? = some 0#8 ∧
    (otherState cfg i).mem[0x80001008]? = some 0xFF#8 :=
  ⟨withBytes_in (withBytes (machine i 0#64 .User cfg closedAdr) 0x80000FF8 1#8) 0x80001008 0#8 0
    (by omega), withBytes_in (pageState cfg i) 0x80001008 0xFF#8 0 (by omega)⟩

/-- Bytes outside the code word and the data keep a state `Ready`. -/
theorem Ready.withBytes {s i d p cfg adr} (h : Ready s i d p cfg adr) (a : Nat) (v : BitVec 8)
    (low : 0x80000004 ≤ a) (away : a + 8 ≤ 0x80001000 ∨ 0x80001008 ≤ a) :
    Ready (withBytes s a v) i d p cfg adr := by
  refine { h with data := fun k hk => ?_, m0 := ?_, m1 := ?_, m2 := ?_, m3 := ?_ }
  · exact (withBytes_out s a v (0x80001000 + k) (by omega)).trans (h.data k hk)
  · exact (withBytes_out s a v 0x80000000 (by omega)).trans h.m0
  · exact (withBytes_out s a v 0x80000001 (by omega)).trans h.m1
  · exact (withBytes_out s a v 0x80000002 (by omega)).trans h.m2
  · exact (withBytes_out s a v 0x80000003 (by omega)).trans h.m3

/-- `ld x3, -8(x2)` with eight bytes of 1 at `0x80000FF8`. -/
theorem run_ld_inside (s : St) (h : Ready s 0xFF813183#32 0#64 .User closedCfg closedAdr)
    (d : ∀ k < 8, s.mem[0x80000FF8 + k]? = some 1#8) :
    ∃ t, try_step 0 false s = .ok false t ∧ t.regs.get? .x3 = some 0x0101010101010101#64 := by
  have := d 0 (by decide); have := d 1 (by decide); have := d 2 (by decide)
  have := d 3 (by decide); have := d 4 (by decide); have := d 5 (by decide)
  have := d 6 (by decide); have := d 7 (by decide)
  refine ⟨?_, ?w, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

theorem page_ready (cfg : Vector (BitVec 8) 64) (i : BitVec 32) :
    Ready (pageState cfg i) i 0#64 .User cfg closedAdr ∧
    Ready (otherState cfg i) i 0#64 .User cfg closedAdr := by
  have r := machine_ready i 0#64 .User cfg closedAdr
  have p : Ready (pageState cfg i) i 0#64 .User cfg closedAdr :=
    (r.withBytes 0x80000FF8 1#8 (by omega) (by omega)).withBytes _ _ (by omega) (by omega)
  exact ⟨p, p.withBytes _ _ (by omega) (by omega)⟩

theorem page_inside (cfg : Vector (BitVec 8) 64) (i : BitVec 32) :
    (∀ k < 8, (pageState cfg i).mem[0x80000FF8 + k]? = some 1#8) ∧
    (∀ k < 8, (otherState cfg i).mem[0x80000FF8 + k]? = some 1#8) := by
  have p : ∀ k < 8, (pageState cfg i).mem[0x80000FF8 + k]? = some 1#8 := fun k hk =>
    (withBytes_out (withBytes (machine i 0#64 .User cfg closedAdr) 0x80000FF8 1#8) 0x80001008 0#8
      (0x80000FF8 + k) (by omega)).trans
      (withBytes_in (machine i 0#64 .User cfg closedAdr) 0x80000FF8 1#8 k hk)
  exact ⟨p, fun k hk => (withBytes_out (pageState cfg i) 0x80001008 0xFF#8 (0x80000FF8 + k)
    (by omega)).trans (p k hk)⟩

/-- Both states run the `ld`, and `x3` comes out the same. -/
theorem read_witness : ∃ s t, try_step 0 false (pageState closedCfg 0xFF813183#32) = .ok false s ∧
    try_step 0 false (otherState closedCfg 0xFF813183#32) = .ok false t ∧
    s.regs.get? .x3 = some 0x0101010101010101#64 ∧
    t.regs.get? .x3 = some 0x0101010101010101#64 := by
  obtain ⟨p, q⟩ := page_ready closedCfg 0xFF813183#32
  obtain ⟨s, rs, vs⟩ := run_ld_inside _ p (page_inside _ _).1
  obtain ⟨t, rt, vt⟩ := run_ld_inside _ q (page_inside _ _).2
  exact ⟨s, t, rs, rt, vs, vt⟩

/- A wrong version. With entry 1 open (`wrongCfg`), `ld x3, 8(x2)` reads the bytes that differs. -/

theorem whole_word (y x : BitVec 64) : Sail.BitVec.updateSubrange y 63 0 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', hi]

theorem run_ld_above (s : St) (h : Ready s 0x00813183#32 0#64 .User wrongCfg closedAdr)
    (v : BitVec 8) (d : ∀ k < 8, s.mem[0x80001008 + k]? = some v) :
    ∃ t, try_step 0 false s = .ok false t ∧
      t.regs.get? .x3 = some (v ++ v ++ v ++ v ++ v ++ v ++ v ++ v) := by
  have := d 0 (by decide); have := d 1 (by decide); have := d 2 (by decide)
  have := d 3 (by decide); have := d 4 (by decide); have := d 5 (by decide)
  have := d 6 (by decide); have := d 7 (by decide)
  refine ⟨?_, ?w, ?_⟩
  case w =>
    ready_facts h
    sail_eval [*, ram, wrongCfg, closedCfg, closedAdr, hartSupports, matching_pma_region,
      matching_pma_region_bits_range, override_PMA, Functions.not]
    all_goals rfl
  all_goals simp [Std.ExtDHashMap.get?_insert, regval_into_reg, extend_value, whole_word, sign_extend,
    Sail.BitVec.signExtend]

theorem planted_read : ¬ SameStep 0x80000000 0x80001000
    (pageState wrongCfg 0x00813183#32) (otherState wrongCfg 0x00813183#32) := by
  intro same
  obtain ⟨p, q⟩ := page_ready wrongCfg 0x00813183#32
  obtain ⟨s, rs, vs⟩ := run_ld_above _ p 0#8 (fun k hk => withBytes_in
    (withBytes (machine _ 0#64 .User wrongCfg closedAdr) 0x80000FF8 1#8) 0x80001008 0#8 k hk)
  obtain ⟨t, rt, vt⟩ := run_ld_above _ q 0xFF#8 (fun k hk => withBytes_in
    (pageState wrongCfg 0x00813183#32) 0x80001008 0xFF#8 k hk)
  have h := same 0 false
  rw [rs, rt] at h
  have e := vs.symm.trans ((congrArg (·.get? .x3) h.2.regs).trans vt)
  revert e
  simp

end Restricted
