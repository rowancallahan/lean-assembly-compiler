/- Stores to devices, by hand. With the devices watched, the window holds none of them and an
access that passed the PMP check reaches none. -/
import Restricted.Mutual
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- The `w` bytes from `a` are inside the window, when the window is watched. -/
def InWindow [Scope] (a : physaddr) (w : Nat) : Prop :=
  match a with
  | .Physaddr x => Scope.on = true → Scope.lo ≤ x.toNat ∧ x.toNat + w ≤ Scope.hi

variable [Scope]

set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.clint_dispatch
set_option maxHeartbeats 0 in
keeps_callees LeanRV64D.Functions.mmio_write

/-- Walk down a function that writes device registers, when they are not watched. -/
macro "writes_dev" nd:ident : tactic => `(tactic| repeat' first
  | exact K_writeReg _ _ (by decide) (by decide) (fun h => absurd h (by simp [$nd:ident]))
  | refine K_throw_bind _ ?_ _
  | keeps_step)

section
variable [HooksOk] {s0 : St} (h0 : Start s0) (nd : Scope.dev = false)
include h0 nd

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.clint_dispatch (m : Bool) :
    K s0 (_root_.LeanRV64D.Functions.clint_dispatch m) := by
  unfold _root_.LeanRV64D.Functions.clint_dispatch; writes_dev nd

theorem keeps.LeanRV64D.Functions.reset_htif (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.reset_htif u) := by
  unfold _root_.LeanRV64D.Functions.reset_htif; writes_dev nd

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.clint_store (a : physaddr) (w : Nat) (d : BitVec (8 * w)) :
    K s0 (_root_.LeanRV64D.Functions.clint_store a w d) := by
  unfold _root_.LeanRV64D.Functions.clint_store; writes_dev nd

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.sig_store (a : physaddr) (w : Nat) (d : BitVec (8 * w)) :
    K s0 (_root_.LeanRV64D.Functions.sig_store a w d) := by
  unfold _root_.LeanRV64D.Functions.sig_store; writes_dev nd

set_option maxHeartbeats 0 in
theorem keeps.LeanRV64D.Functions.htif_store (a : physaddr) (w : Nat) (d : BitVec (8 * w)) :
    K s0 (_root_.LeanRV64D.Functions.htif_store a w d) := by
  unfold _root_.LeanRV64D.Functions.htif_store; writes_dev nd

end

/- No device takes an access inside a window that holds none. -/

theorem clint_no {lo hi x w : Nat} (clear : Clear lo hi 0x2000000 0xC0000)
    (inside : lo ≤ x ∧ x + w ≤ hi) : ¬ (0x2000000 ≤ x ∧ x + w ≤ 0x2000000 + 0xC0000) := by
  unfold Clear at clear; omega

theorem within_clint_no {x : BitVec 64} {w : Nat} {s : St} {s' : St} {b : Bool}
    (no : ¬ (0x2000000 ≤ x.toNat ∧ x.toNat + w ≤ 0x2000000 + 0xC0000))
    (h : within_clint (.Physaddr x) w s = .ok b s') : b = false := by
  unfold within_clint at h
  have have_ : plat_have_clint = true := by rfl
  have base : BitVec.toNatInt plat_clint_base = 0x2000000 := by rfl
  have size : BitVec.toNatInt plat_clint_size = 0xC0000 := by rfl
  simp only [have_, Functions.not, Bool.not_true, Bool.false_eq_true, ite_false, base, size] at h
  cases h
  have nat : BitVec.toNatInt x = (x.toNat : Int) := rfl
  simp only [nat, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  intro lower upper
  exact no ⟨by omega, by omega⟩

theorem within_sig_no {x : BitVec 64} {w : Nat} {s : St} {s' : St} {b : Bool}
    (no : ¬ (0xC000000 ≤ x.toNat ∧ x.toNat + w ≤ 0xC000000 + 0x20))
    (h : within_sig (.Physaddr x) w s = .ok b s') : b = false := by
  unfold within_sig at h
  have have_ : plat_have_sig = true := by rfl
  have base : BitVec.toNatInt plat_sig_base = 0xC000000 := by rfl
  have size : BitVec.toNatInt plat_sig_size = 0x20 := by rfl
  simp only [have_, Functions.not, Bool.not_true, Bool.false_eq_true, ite_false, base, size] at h
  cases h
  have nat : BitVec.toNatInt x = (x.toNat : Int) := rfl
  simp only [nat, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  intro lower upper
  exact no ⟨by omega, by omega⟩

/-- The model's overlap test with `tohost` fails for an access inside a window away from it. -/
theorem htif_apart (x c : BitVec 64) (w lo hi : Nat) (inside : lo ≤ x.toNat ∧ x.toNat + w ≤ hi)
    (away : hi < c.toNat ∨ c.toNat + 8 < lo) (room : c.toNat + 8 < 2^64) :
    (zopz0zI_u x (BitVec.addInt c 8) && zopz0zK_u (BitVec.addInt x w) c) = false := by
  have lt := x.isLt
  have nat : ∀ v : BitVec 64, BitVec.toNatInt v = (v.toNat : Int) := fun _ => rfl
  have eight : (c + BitVec.ofInt 64 8).toNat = c.toNat + 8 := by
    have e : (BitVec.ofInt 64 8).toNat = 8 := by rfl
    rw [BitVec.toNat_add, e]; omega
  have wide : (x + BitVec.ofInt 64 (w : Int)).toNat = (x.toNat + w) % 2^64 := by
    rw [BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  simp only [zopz0zI_u, zopz0zK_u, BitVec.addInt, nat, eight, wide, Bool.and_eq_false_imp,
    decide_eq_true_eq, decide_eq_false_iff_not]
  intro upper
  omega

theorem within_htif_no {x : BitVec 64} {w lo hi : Nat} {s s' : St} {b : Bool}
    (inside : lo ≤ x.toNat ∧ x.toNat + w ≤ hi)
    (clear : ∀ c, s.regs.get? .htif_tohost_base = some (some c) →
      Clear lo hi c.toNat 8 ∧ c.toNat + 8 < 2^64)
    (h : within_htif_writable (.Physaddr x) w s = .ok b s') : b = false := by
  unfold within_htif_writable at h
  dsimp only at h
  obtain ⟨o, s1, r, h⟩ := bind_ok h
  obtain ⟨rfl, got⟩ := readReg_ok r
  cases o with
  | none => cases h; rfl
  | some c =>
    cases h
    have ⟨away, room⟩ := clear c got
    unfold Clear at away
    exact htif_apart x c w lo hi inside away room

/-- The only way to a device. With the devices watched it takes none of the three exits. -/
theorem keeps.LeanRV64D.Functions.mmio_write [HooksOk] {s0 : St} (h0 : Start s0) (a : physaddr)
    (w : Nat) (d : BitVec (8 * w)) (inside : Scope.dev = true → InWindow a w) :
    K s0 (_root_.LeanRV64D.Functions.mmio_write a w d) := by
  unfold _root_.LeanRV64D.Functions.mmio_write
  by_cases dev : Scope.dev = true
  · cases a with
    | Physaddr x =>
      have within := inside dev (Scope.dev_on dev)
      have away := h0.away dev
      refine bind_fact (fun b => b = false)
        (keeps.LeanRV64D.Functions.within_clint h0 _ _)
        (fun _ _ _ _ e => within_clint_no (clint_no away.1 within) e) (fun b _ no => ?_)
      subst no
      simp only [Bool.false_eq_true, ite_false]
      refine bind_fact (fun b => b = false)
        (keeps.LeanRV64D.Functions.within_sig h0 _ _)
        (fun _ _ _ _ e => within_sig_no (by have := away.2.1; unfold Clear at this; omega) e)
        (fun b _ no => ?_)
      subst no
      simp only [Bool.false_eq_true, ite_false]
      refine bind_fact (fun b => b = false)
        (keeps.LeanRV64D.Functions.within_htif_writable h0 _ _)
        (fun _ s _ hs e => within_htif_no within (fun c got => away.2.2 c
          ((hs.regs _ (by simp [fixedRegs])).symm.trans got)) e)
        (fun b _ no => ?_)
      subst no
      simp only [Bool.false_eq_true, ite_false]
      exact KM.pure (m := SailM) ⟨trivial, trivial⟩
  · have nd : Scope.dev = false := by simpa using dev
    repeat' first
      | exact K_writeReg _ _ (by decide) (by decide) (fun h => absurd h dev)
      | keeps_step

end Restricted
