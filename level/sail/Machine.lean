-- SPDX-License-Identifier: GPL-2.0-only
import Iret
/-! # One machine for which all conditions of `iret_goes` hold: so they do not contradict each other
Page tables at 0x1000 and 0x2000 (one page of 1 GiB, each address is its own), the table of segments at 0x3000, the stack at 0x4000. -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
/-- the memory: these numbers of 8 bytes, and 0 -/
def words (a : Nat) : BitVec 64 := match a with
  | 0x1000 => 0x2027#64 | 0x2000 => 0xE7#64
  | 0x3018 => 0x00CFF3000000FFFF#64 | 0x3020 => 0x00AFFB000000FFFF#64
  | 0x4000 => 0x400000#64 | 0x4008 => 0x23#64 | 0x4010 => 0x202#64 | 0x4018 => 0x500000#64 | 0x4020 => 0x1B#64
  | _ => 0#64
def memory (q : BitVec 64) : BitVec 8 := (words (q.toNat / 8 * 8)).extractLsb' (8 * (q.toNat % 8)) 8
def data : SegDescCache := descOf 0x00CFF3000000FFFF#64
/-- the registers that count; all others are as in `s` -/
def St.ours (s : St) : St :=
  let a := (((({ s with mem := memory }.set .ept_active false).set .a20_enabled true).set .in_vmx_non_root false).set .CR0 0x80010033#64).set .EFER 0xD00#64
  let b := ((((a.set .CR4 0x24#64).set .CR3 0x1000#64).set .cur_mode .LongMode).set .locked_insn false).set .has_page1gb true
  let c := ((((b.set .ptc []).set .DR7 0x400#64).set .cur_cpl (0 : Nat)).set .NT 0#1).set .GPR (Vector.replicate 16 0x4000#64)
  (((c.set .GDTR_base 0x3000#64).set .GDTR_limit 0x27#16).set .SegReg (Vector.replicate 6 0x1B#16)).set .SegCache (Vector.replicate 6 data)
variable (s : St)
theorem ours_tables : s.ours.tables = ⟨fun q => s.ours.get q 8, 0x1000#64, true⟩ := by simp [St.tables, St.ours]
def number (a : BitVec 64) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => ((number (a + 1) n) ++ memory a).cast (by omega)
theorem ours_word (a : BitVec 64) (n : Nat) : s.ours.get a n = number a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [St.get, number, ih]; rfl
theorem ours_sit : Sit s.ours.tables s.ours := by
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  case refine_11 => intro e h; simp [St.ours] at h
  all_goals simp [St.ours] <;> decide
/-- each address below 1 GiB leads to itself -/
theorem ours_ends (x : BitVec 64) (h3 : place x 3 0x1000#64 = 0x1000#64) (h2 : place x 2 0x2000#64 = 0x2000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x) :
    ∃ r, Ends s.ours.tables x 3 s.ours.tables.first all_rights x r true ∧ r &&& 6#64 = 6#64 := by
  have f : s.ours.tables.first = 0x1000#64 := by rw [ours_tables]
  have e3 : s.ours.tables.at x 3 0x1000#64 = 0x2027#64 := by rw [Tables.at, h3, ours_tables]; simp only; rw [ours_word]; decide
  have e2 : s.ours.tables.at x 2 0x2000#64 = 0xE7#64 := by rw [Tables.at, h2, ours_tables]; simp only; rw [ours_word]; decide
  have b : s.ours.tables.big = true := by rw [ours_tables]
  have n : (0x2027#64 : BitVec 64) &&& 0xFFFFFFFFFF000#64 = 0x2000#64 := by decide
  have p := Ends.page (m := s.ours.tables) (x := x) 2 0x2000#64 (combine_rights all_rights 0x2027#64) (by rw [e2]; exact ⟨by decide, by decide, by rw [b]; decide⟩) (by rw [e2]; decide)
  rw [e2] at p
  have q := Ends.next (m := s.ours.tables) (x := x) 2 0x1000#64 all_rights _ _ _ (by rw [e3]; exact ⟨by decide, by decide, by rw [b]; decide⟩) (by rw [e3]; decide) (by rw [e3, n]; exact p)
  have z : (0xE7#64 : BitVec 64) &&& 0xFFFFFFFFFF000#64 = 0#64 := by decide
  rw [z, hx] at q
  exact ⟨_, by rw [f]; exact q, by decide⟩
theorem ours_leads (a : PTAccess) (ha : a = .PT_Read ∨ a = .PT_Implicit) (x : BitVec 64) (h3 : place x 3 0x1000#64 = 0x1000#64) (h2 : place x 2 0x2000#64 = 0x2000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x) : Leads s.ours.tables s.ours a x x := by
  obtain ⟨r, e, _⟩ := ours_ends s x h3 h2 hx
  have z : s.ours.regs .cur_cpl = 0 := by simp [St.ours]
  refine ⟨r, true, e, ?_, fun _ => rfl⟩
  rcases ha with rfl | rfl <;> simp [allowed, z]
theorem ours_slot (x v : BitVec 64) (h3 : place x 3 0x1000#64 = 0x1000#64) (h2 : place x 2 0x2000#64 = 0x2000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x)
    (c : canon x) (d : canon (x + 7#64)) (al : x.toNat % 8 = 0) (w : number x 8 = v) : Slot s.ours.tables s.ours x v :=
  ⟨c, d, al, x, ours_leads s _ (.inl rfl) x h3 h2 hx, by rw [ours_word]; exact w⟩
theorem ours_line (sel : BitVec 16) (x d : BitVec 64) (e : 0x3000#64 + (sel &&& 0xFFF8#16).setWidth 64 = x) (h3 : place x 3 0x1000#64 = 0x1000#64) (h2 : place x 2 0x2000#64 = 0x2000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x)
    (g : BitVec.access sel 2 = 0#1) (i : (sel &&& 0xFFF8#16).toNat + 7 ≤ 0x27) (al : x.toNat % 8 = 0) (w : number x 8 = d) : Line s.ours.tables s.ours sel d := by
  have b : s.ours.regs .GDTR_base = 0x3000#64 := by simp [St.ours]
  have l : s.ours.regs .GDTR_limit = 0x27#16 := by simp [St.ours]
  refine ⟨g, by rw [l]; exact i, by rw [b, e]; exact al, x, by rw [b, e]; exact ours_leads s _ (.inr rfl) x h3 h2 hx, by rw [ours_word]; exact w⟩
/-- **there is such a machine**, whatever the registers are that do not count; and from it `iretq` goes to ring 3, at 0x400000 -/
theorem ours_goes : Runs (exec_iret 64) (fun _ t => (t.regs .cur_cpl = (3 : Nat)) ∧ (t.regs .next_rip = some 0x400000#64) ∧ (gpr t 4 = 0x500000#64) ∧ (t.mem = memory)) (fun _ _ => False) s.ours := by
  have g : gpr s.ours 4 = 0x4000#64 := by simp [gpr, St.ours]
  have st (i : Nat) (h : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) : Stays s.ours 3 i := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [Stays, St.ours] <;> decide
  refine mono (iret_goes (ours_sit s) (by simp [St.ours]) (by simp [St.ours]) 0x400000#64 0x23#64 0x202#64 0x500000#64 0x1B#64 0x00AFFB000000FFFF#64 0x00CFF3000000FFFF#64
    (by rw [g]; exact ours_slot s _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by rw [g]; exact ours_slot s _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [g]; exact ours_slot s _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by rw [g]; exact ours_slot s _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [g]; exact ours_slot s _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (ours_line s _ 0x3020#64 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (ours_line s _ 0x3018#64 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨by decide, .inl (by decide), by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) st) (fun _ t h => ?_) (fun _ _ h => h)
  obtain ⟨p, _, rfl⟩ := h
  simp [St.flags, St.gone, St.gpr, gpr, vectorUpdate]
  rfl
/-- and there are registers at all -/
theorem some_registers : Nonempty St := by
  refine ⟨⟨fun r => ?_, fun _ => 0⟩⟩
  cases r <;> exact default
end Runs
