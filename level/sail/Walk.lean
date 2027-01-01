-- SPDX-License-Identifier: GPL-2.0-only
import Read
/-! # The page tables in the model: what a walk gives, if the tables have nothing to be written into -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
/-- the processor as we have it: 64-bit mode, four levels, no second layer of tables, no numbers for address spaces -/
structure Plain (s : St) : Prop where
  ept : s.regs .ept_active = false
  a20 : s.regs .a20_enabled = true
  vmx : s.regs .in_vmx_non_root = false
  paging : BitVec.access (s.regs .CR0) 31 = 1#1
  long : BitVec.access (s.regs .EFER) 10 = 1#1
  nx : BitVec.access (s.regs .EFER) 11 = 1#1
  four : BitVec.access (s.regs .CR4) 12 = 0#1
  pcid : BitVec.access (s.regs .CR4) 17 = 0#1
  mode : s.regs .cur_mode = .LongMode
  free : s.regs .locked_insn = false
instance : LawfulBEq PTAccess where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl
instance : LawfulBEq PTCKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl
theorem k1 : (PTCKind.PTC_Paging4 == PTCKind.PTC_Paging32) = false := rfl
theorem k2 : (PTCKind.PTC_Paging4 == PTCKind.PTC_PAE) = false := rfl
theorem k3 : (PTCKind.PTC_Paging4 == PTCKind.PTC_EPT) = false := rfl
theorem k4 : (PTCKind.PTC_Paging4 == PTCKind.PTC_Paging4) = true := rfl
/-- the place of the entry in the table at `t`, level `l`, for the address `x` -/
def place (x : BitVec 64) (l : Nat) (t : BitVec 64) : BitVec 64 := t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3
def mask (l : Nat) : BitVec 64 := shiftl (18446744073709551615#64) (12 + 9 * (l : Int)).toNat
def leaf (l : Nat) (e : BitVec 64) : Bool := l = 0 ∨ (BitVec.access e 7 = 1#1 ∧ l ≤ 2)
/-- bits that must be 0: an address of more than 39 bits (so many has the processor of this model), and some in the entry of a large page -/
def reserved (big : Bool) (l : Nat) (e : BitVec 64) : Bool := e &&& 0xFFF8000000000#64 ≠ 0#64 ∨ (3 ≤ l ∧ BitVec.access e 7 = 1#1) ∨ (l = 2 ∧ BitVec.access e 7 = 1#1 ∧ (big = false ∨ e &&& 0x3FFFE000#64 ≠ 0#64)) ∨ (l = 1 ∧ BitVec.access e 7 = 1#1 ∧ e &&& 0x1FE000#64 ≠ 0#64)
theorem reserved_eq (l : Nat) (e : BitVec 64) (s : St) (p : Plain s) (Q) (E) : Runs (pte_reserved .PTC_Paging4 l e) Q E s ↔ Q (reserved (s.regs .has_page1gb) l e) s := by
  simp only [pte_reserved]
  simp [bind', k1, k2, zeros, ones, sail_ones, p.nx]
  apply iff_of_eq; congr 1
/-- what this access may do with the rights `r` -/
def allowed (s : St) (r : BitVec 64) (a : PTAccess) : Bool :=
  let w := BitVec.access r 1 = 1#1 ∨ BitVec.access (s.regs .CR0) 16 = 0#1
  let three := s.regs .cur_cpl = 3
  match a with
  | .PT_Implicit => true
  | .PT_ImplicitWrite => w
  | .PT_Write => (three → BitVec.access r 2 = 1#1 ∧ BitVec.access r 1 = 1#1) ∧ w
  | .PT_Read => three → BitVec.access r 2 = 1#1
  | .PT_Execute => (three → BitVec.access r 2 = 1#1) ∧ BitVec.access r 63 = 0#1
theorem one (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  rcases x with ⟨x, h⟩; rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp
theorem allowed_eq (r : BitVec 64) (a : PTAccess) (s : St) (p : Plain s) (Q) (E) : Runs (check_pte_permissions r a) Q E s ↔ Q (allowed s r a) s := by
  simp only [check_pte_permissions]
  rcases one (BitVec.access r 1) with h1 | h1 <;> rcases one (BitVec.access r 2) with h2 | h2 <;> rcases one (BitVec.access r 63) with h3 | h3 <;> rcases one (BitVec.access (s.regs .CR0) 16) with h4 | h4 <;> by_cases h5 : s.regs .cur_cpl = 3 <;>
  cases a <;> simp [bind', ite', allowed, h1, h2, h3, h4, h5, p.nx]
theorem choose (s : St) (Q) (E) : Runs (ptc_choose ()) Q E s ↔ (Q true s ∧ Q (s.regs .ptc_always) s) := by
  simp only [ptc_choose]
  simp only [bind']
  have h (P : Bool → St → Prop) : Runs (PreSail.undefined_bool ()) P E s ↔ P true s ∧ P false s := by
    change (0 < 2 ∧ ∀ c : Fin 2, P (c == 0) s) ↔ _
    simp [Fin.forall_fin_two]
  rw [show Runs (undefined_bool ()) _ E s ↔ _ from h _]
  simp [bind']
/-- how the tables look from the processor: 8 bytes at a real address, and cr3 -/
structure Tables where
  read : BitVec 64 → BitVec 64
  first : BitVec 64
  big : Bool
def St.tables (s : St) : Tables := ⟨fun q => s.get q 8, s.regs .CR3 &&& 0xFFFFFFFFFF000#64, s.regs .has_page1gb⟩
variable (m : Tables) (x : BitVec 64)
def Tables.at (l : Nat) (t : BitVec 64) : BitVec 64 := m.read (place x l t)
/-- an entry is there, legal, and marked as used: so the processor writes nothing into it -/
def Tables.good (l : Nat) (e : BitVec 64) : Prop := (BitVec.access e 0 = 1#1) ∧ (BitVec.access e 5 = 1#1) ∧ (reserved m.big l e = false)
/-- the walk comes to the table `t` at level `l`, and the entries above it give the rights `r` -/
inductive Reach : Nat → BitVec 64 → BitVec 64 → Prop
  | top : Reach 3 m.first all_rights
  | down (l : Nat) (t r : BitVec 64) : Reach (l + 1) t r → m.good (l + 1) (m.at x (l + 1) t) → leaf (l + 1) (m.at x (l + 1) t) = false → Reach l (m.at x (l + 1) t &&& 0xFFFFFFFFFF000#64) (combine_rights r (m.at x (l + 1) t))
/-- and it ends at a page, at the real address `q`, with the rights `r`; `d`: the page is marked as written -/
inductive Ends : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Prop
  | page (l : Nat) (t r : BitVec 64) : m.good l (m.at x l t) → leaf l (m.at x l t) = true →
      Ends l t r ((m.at x l t &&& 0xFFFFFFFFFF000#64 &&& mask l) ||| (x &&& ~~~ mask l)) (combine_rights r (m.at x l t)) (BitVec.access (m.at x l t) 6 == 1#1)
  | next (l : Nat) (t r q r' : BitVec 64) (d : Bool) : m.good (l + 1) (m.at x (l + 1) t) → leaf (l + 1) (m.at x (l + 1) t) = false →
      Ends l (m.at x (l + 1) t &&& 0xFFFFFFFFFF000#64) (combine_rights r (m.at x (l + 1) t)) q r' d → Ends (l + 1) t r q r' d
/-- an old entry that the processor may use now: of ordinary page tables, with no number of an address space or of a virtual machine -/
def Live (e : ptc_entry) : Prop := (e.ptc_kind ≠ .PTC_EPT) ∧ (e.ptc_vpid = 0#16) ∧ (e.ptc_combined = false) ∧ ((e.ptc_global = true) ∨ (e.ptc_pcid = 0#12))
/-- each old entry that may be used is one that a walk would find now -/
def Known (c : List ptc_entry) : Prop := ∀ e ∈ c, Live e → (e.ptc_kind = .PTC_Paging4) ∧ (e.ptc_mask = mask e.ptc_level) ∧ (e.ptc_leaf = leaf e.ptc_level e.ptc_entry) ∧
  ∀ (x : BitVec 64), x &&& e.ptc_mask = e.ptc_addr → ∃ t, Reach m x e.ptc_level t e.ptc_rights ∧ (e.ptc_entry = m.at x e.ptc_level t) ∧ m.good e.ptc_level e.ptc_entry
def writes (a : PTAccess) : Bool := match a with | .PT_Write | .PT_ImplicitWrite => true | _ => false
variable {m x}
theorem Ends.of_reach {l : Nat} {t r q r' : BitVec 64} {d : Bool} (h : Reach m x l t r) (e : Ends m x 3 m.first all_rights q r' d) : Ends m x l t r q r' d := by
  induction h with
  | top => exact e
  | down l t r _ g f ih => cases ih with
    | page _ _ _ _ f' => rw [f] at f'; cases f'
    | next _ _ _ _ _ _ _ _ k => exact k
theorem St.tables_ptc (s : St) (c : List ptc_entry) : (s.set .ptc c).tables = s.tables := by simp [St.tables]; rfl
theorem St.set_set (s : St) (r : Register) (a b : RegisterType r) : (s.set r a).set r b = s.set r b := by
  simp only [St.set]; congr 1; funext q; split <;> rfl
theorem St.set_self (s : St) (r : Register) : s.set r (s.regs r) = s := by
  simp only [St.set]; congr 1; funext q; split
  · rename_i h; subst h; rfl
  · rfl
theorem fill (l : Nat) (y e r : BitVec 64) (b : Bool) (s : St) (p : Plain s) (Q : Unit → St → Prop) (E) (h : ∀ c, Known m c → Q () (s.set .ptc c)) (k : Known m (s.regs .ptc))
    (n : ∀ g, Known m [⟨.PTC_Paging4, 0, 0, false, 0, l, mask l, y, e, r, b, g⟩]) : Runs (ptc_fill .PTC_Paging4 l (mask l) y e r b) Q E s := by
  simp only [ptc_fill]
  simp [bind', choose, ite', bne, k3, ptc_cur_vpid, ptc_cur_pcid, p.vmx, p.pcid, p.ept, zeros]
  have j (g) : Known m (⟨.PTC_Paging4, 0, 0, false, 0, l, mask l, y, e, r, b, g⟩ :: s.regs .ptc) := fun e' h' => by
    rcases List.mem_cons.1 h' with rfl | h'
    · exact n _ _ (List.mem_singleton.2 rfl)
    · exact k _ h'
  refine ⟨h _ (j _), ?_⟩
  split
  · exact h _ (j _)
  · have := h _ k; rwa [St.set_self] at this
theorem no_marks (e : BitVec 64) (a : PTAccess) (h : BitVec.access e 5 = 1#1) (d : writes a = true → BitVec.access e 6 = 1#1) : ad_bits_to_set e a = 0#64 := by
  cases a <;> simp_all [ad_bits_to_set, writes, zeros, (by decide : ¬ (1#1 : BitVec 1) = 0#1)] <;> rfl
theorem leaf_true {l : Nat} {e : BitVec 64} (h : leaf l e = true) : l = 0 ∨ (BitVec.access e 7 = 1#1 ∧ l ≤ 2) := by simpa [leaf] using h
theorem leaf_false {l : Nat} {e : BitVec 64} (h : leaf l e = false) : ¬ (l = 0 ∨ (BitVec.access e 7 = 1#1 ∧ l ≤ 2)) := by simpa [leaf] using h
theorem mask_bit (l i : Nat) : (mask l).getLsbD i = (decide (i < 64) && decide (12 + 9 * l ≤ i)) := by
  have : (12 + 9 * (l : Int)).toNat = 12 + 9 * l := by omega
  have e : (18446744073709551615#64) = BitVec.allOnes 64 := by decide
  simp only [mask, shiftl, this, e, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases a : i < 64 <;> by_cases b : 12 + 9 * l ≤ i <;> simp [a, b] <;> omega
theorem same_bits {x y : BitVec 64} {l : Nat} (h : y &&& mask l = x &&& mask l) (i : Nat) (hi : 12 + 9 * l ≤ i) : y.getLsbD i = x.getLsbD i := by
  by_cases a : i < 64
  · have := congrArg (·.getLsbD i) h
    simpa only [BitVec.getLsbD_and, mask_bit, a, hi, decide_true, Bool.and_true, Bool.true_and] using this
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
theorem same_place {x y : BitVec 64} {l : Nat} (h : y &&& mask l = x &&& mask l) (k : Nat) (hk : l ≤ k) (t : BitVec 64) : place y k t = place x k t := by
  have : (12 + 9 * (k : Int)).toNat = 12 + 9 * k := by omega
  have e : shiftr y (12 + 9 * (k : Int)).toNat = shiftr x (12 + 9 * (k : Int)).toNat := by
    rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [shiftr, BitVec.getLsbD_ushiftRight]
    exact same_bits h _ (by omega)
  simp only [place, e]
theorem same_mask {x y : BitVec 64} {l : Nat} (h : y &&& mask l = x &&& mask l) : y &&& mask (l + 1) = x &&& mask (l + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, mask_bit]
  by_cases a : 12 + 9 * (l + 1) ≤ i
  · rw [same_bits h i (by omega)]
  · simp [a]
theorem Reach.same {y : BitVec 64} {l : Nat} {t r : BitVec 64} (g : Reach m x l t r) (h : y &&& mask l = x &&& mask l) : Reach m y l t r := by
  induction g with
  | top => exact .top
  | down l t r _ o f ih =>
    have e : m.at y (l + 1) t = m.at x (l + 1) t := by simp only [Tables.at, same_place (same_mask h) (l + 1) (Nat.le_refl _)]
    have := Reach.down (m := m) (x := y) l t r (ih (same_mask h)) (by rw [e]; exact o) (by rw [e]; exact f)
    rwa [e] at this
theorem known_new (l : Nat) (t r : BitVec 64) (g : Reach m x l t r) (o : m.good l (m.at x l t)) (gl : Bool) (b : Bool) (hb : b = leaf l (m.at x l t))
    : Known m [⟨.PTC_Paging4, 0, 0, false, 0, l, mask l, x &&& mask l, m.at x l t, r, b, gl⟩] := by
  intro e h _; cases List.mem_singleton.1 h
  exact ⟨rfl, rfl, hb, fun y hy => ⟨t, g.same hy, by simp only [Tables.at, same_place hy l (Nat.le_refl _)], o⟩⟩
theorem Plain.ptc {s : St} (p : Plain s) (c : List ptc_entry) : Plain (s.set .ptc c) := by
  constructor <;> simp [p.ept, p.a20, p.vmx, p.paging, p.long, p.nx, p.four, p.pcid, p.mode, p.free]
theorem allowed_ptc (s : St) (c : List ptc_entry) (r : BitVec 64) (a : PTAccess) : allowed (s.set .ptc c) r a = allowed s r a := by cases a <;> simp [allowed]
theorem walk (a : PTAccess) (l : Nat) (t r : BitVec 64) (s : St) (hm : s.tables = m) (p : Plain s) (Q : BitVec 64 → St → Prop) (E) (q r' : BitVec 64) (d : Bool)
    (g : Reach m x l t r) (e : Ends m x l t r q r' d) (k : Known m (s.regs .ptc)) (al : allowed s r' a = true) (dd : writes a = true → d = true)
    (h : ∀ c, Known m c → Q q (s.set .ptc c)) : Runs (lin_walk .PTC_Paging4 x a t l r none) Q E s := by
  induction e generalizing s with
  | page l t r o f =>
    have n := fun gl => known_new l t r g o gl true f.symm
    subst hm
    have nm : ad_bits_to_set (s.get (t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3) 8) a = 0#64 := no_marks _ a o.2.1 (fun w => beq_iff_eq.1 (dd w))
    have o1 : BitVec.access (s.get (t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3) 8) 0 = 1#1 := o.1
    have o3 : reserved (s.regs .has_page1gb) l (s.get (t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3) 8) = false := o.2.2
    have f' : l = 0 ∨ (BitVec.access (s.get (t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3) 8) 7 = 1#1 ∧ l ≤ 2) := leaf_true f
    have al' : allowed s (combine_rights r (s.get (t + shiftl (shiftr x (12 + 9 * (l : Int)).toNat &&& 511#64) 3) 8)) a = true := al
    rw [lin_walk]
    simp [bind', ite', read8 _ _ _ _ _ p.ept p.a20, zeros, ones, sail_ones, k1, k2, reserved_eq _ _ _ p, allowed_eq _ _ _ p, o1, o3, f', al', nm, leaf_frame]
    exact fill l _ _ r true s p _ _ h k n
  | next l t r q r' d o f e ih =>
    have n := fun gl => known_new (l + 1) t r g o gl false f.symm
    have g' := Reach.down l t r g o f
    subst hm
    have o1 : BitVec.access (s.get (t + shiftl (shiftr x (12 + 9 * (↑(l + 1) : Int)).toNat &&& 511#64) 3) 8) 0 = 1#1 := o.1
    have o2 : BitVec.access (s.get (t + shiftl (shiftr x (12 + 9 * (↑(l + 1) : Int)).toNat &&& 511#64) 3) 8) 5 = 1#1 := o.2.1
    have o3 : reserved (s.regs .has_page1gb) (l + 1) (s.get (t + shiftl (shiftr x (12 + 9 * (↑(l + 1) : Int)).toNat &&& 511#64) 3) 8) = false := o.2.2
    have f' := leaf_false f
    have f'' : BitVec.access (s.get (t + shiftl (shiftr x (12 + 9 * (↑(l + 1) : Int)).toNat &&& 511#64) 3) 8) 7 = 1#1 → ¬ (l ≤ 1) := fun h1 h2 => f' (Or.inr ⟨h1, by omega⟩)
    rw [lin_walk]
    simp [-Int.natCast_add, bind', ite', read8 _ _ _ _ _ p.ept p.a20, zeros, ones, sail_ones, k1, k2, reserved_eq _ _ _ p, allowed_eq _ _ _ p, o1, o2, o3]
    rw [ite_eq_right (fun h => f'' h.1 h.2)]
    refine fill (l + 1) _ _ r false s p _ _ (fun c kc => ?_) k n
    refine ih (s.set .ptc c) (s.tables_ptc c) (p.ptc c) g' (by simpa using kc) (by rw [allowed_ptc]; exact al) dd fun c' kc' => ?_
    rw [St.set_set]; exact h c' kc'
end Runs
