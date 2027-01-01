-- SPDX-License-Identifier: GPL-2.0-only
import There
import Disks
/-! # Is `Handed` true of the running machine?
`handed` and `taken` are computed on memories and registers as a debugger shows them (sandbox/assumed.py). `handed_ok`, `taken_ok`: if they say yes, then `Handed` and `Taken` (Joined.lean), the assumptions themselves, hold for that state. So nobody has to believe that the test asks the right thing. -/
set_option autoImplicit false
namespace Level
open Proven.Top X86K JT
/-! ## Ranges -/
def all (n : Nat) (f : Nat → Bool) : Bool := match n with | 0 => true | n + 1 => if f n then all n f else false
theorem all_ok {n : Nat} {f : Nat → Bool} (h : all n f = true) : ∀ (i : Nat), i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi; unfold all at h; split at h
    case isFalse => cases h
    rename_i e; by_cases q : i = n
    · subst q; exact e
    · exact ih h i (by omega)
/-! ## All that the firmware's page tables show
`W`: pieces `(from, length)` of real memory. Each page that touches one of them must lead to itself, and no table may lie in one. `v`: the address that the first entry of the table `t` is for -/
def meets (W : List (Nat × Nat)) (a n : Nat) : Bool := W.any fun w => decide (a < w.1 + w.2 ∧ w.1 < a + n)
theorem not_meets {W : List (Nat × Nat)} {a n q : Nat} (h : meets W a n = false) (h1 : a ≤ q) (h2 : q < a + n) : ∀ w ∈ W, ¬ (w.1 ≤ q ∧ q < w.1 + w.2) := fun w hw ⟨k1, k2⟩ => by
  unfold meets at h; rw [List.any_eq_false] at h; exact h w hw (decide_eq_true ⟨by omega, by omega⟩)
def spread (m : Mem) (W : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | l + 1, t, v => !meets W t 4096 && all 512 fun i =>
    let e := word m (t + i * 8); let size := 2 ^ (12 + 9 * l); let a := v + i * size
    if !canonical a then true
    else if !bit 0 e then true
    else if l = 0 ∨ (bit 7 e ∧ l ≤ 2) then let p := bits 0 52 e / size * size; (!meets W p size) || p == a
    else spread m W l (bits 12 40 e * 4096) a
theorem spread_ok {m : Mem} {W : List (Nat × Nat)} : ∀ (l : Nat) {t v a : Nat} {q : Page}, l ≤ 4 → canonical a = true → spread m W l t v = true → (v ≤ a) → (a < v + 2 ^ (12 + 9 * l)) → (v % 2 ^ (12 + 9 * l) = 0) →
    (∀ (r : Page), walk m l t a q = some r → (∃ w ∈ W, w.1 ≤ r.place ∧ r.place < w.1 + w.2) → r.place = a) ∧ (∀ (m' : Mem), (∀ (x : Nat), (∀ w ∈ W, ¬ (w.1 ≤ x ∧ x < w.1 + w.2)) → m' x = m x) → walk m' l t a q = walk m l t a q) := by
  intro l; induction l with
  | zero => intro t v a q _ _ _ _ _ _; exact ⟨fun r h => (by unfold walk at h; cases h), fun _ _ => rfl⟩
  | succ l ih =>
    intro t v a q l4 can h h1 h2 h3
    unfold spread at h; rw [Bool.and_eq_true, Bool.not_eq_true'] at h; obtain ⟨tab, ent⟩ := h
    have pw : 2 ^ (12 + 9 * (l + 1)) = 2 ^ (12 + 9 * l) * 512 := by rw [show 12 + 9 * (l + 1) = 12 + 9 * l + 9 by omega, Nat.pow_add]
    have pos : 0 < 2 ^ (12 + 9 * l) := Nat.two_pow_pos _
    rw [pw] at h2 h3; generalize hz : 2 ^ (12 + 9 * l) = z at *
    have iv : bits (12 + 9 * l) 9 a = (a - v) / z := by
      unfold bits; rw [hz]; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h3; rw [Nat.mul_assoc] at hk
      obtain ⟨x, rfl⟩ : ∃ x, a = v + x := ⟨a - v, by omega⟩
      have : x / z < 512 := (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm 512]; omega)
      rw [Nat.add_sub_cancel_left, hk, Nat.add_comm, Nat.add_mul_div_left _ _ pos, show 2 ^ 9 = 512 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
    have il : (a - v) / z < 512 := (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm 512]; omega)
    have E := all_ok ent _ il; dsimp only at E
    have dm := Nat.div_add_mod (a - v) z; have ml := Nat.mod_lt (a - v) pos
    have v0 : v % z = 0 := by obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h3; rw [hk, Nat.mul_assoc, Nat.mul_mod_right]
    have am : a % z = (a - v) % z := by obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero v0; obtain ⟨x, rfl⟩ : ∃ x, a = v + x := ⟨a - v, by omega⟩; rw [Nat.add_sub_cancel_left, hk, Nat.add_comm, Nat.add_mul_mod_self_left]
    generalize hi : (a - v) / z = i at *
    have comm : z * i = i * z := Nat.mul_comm _ _
    have c0 : canonical (v + i * z) = true := by
      unfold canonical at can ⊢; rw [decide_eq_true_eq] at can ⊢
      obtain ⟨y, hy⟩ : z ∣ 2 ^ 47 := by rw [← hz]; exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero v0
      obtain ⟨u, hu⟩ : z ∣ 2 ^ 64 - 2 ^ 47 := ⟨y * 131071, by rw [← Nat.mul_assoc, ← hy]⟩
      rcases can with c | c
      · exact .inl (by omega)
      · refine .inr ⟨?_, by omega⟩
        have e : v + i * z = z * (k + i) := by rw [hk, Nat.mul_add, comm]
        rw [e, hu]; refine Nat.mul_le_mul_left z (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := z) ?_)); rw [← hu, Nat.mul_succ, ← e]; omega
    rw [if_neg (by rw [c0]; decide)] at E
    have same : ∀ (m' : Mem), (∀ (x : Nat), (∀ w ∈ W, ¬ (w.1 ≤ x ∧ x < w.1 + w.2)) → m' x = m x) → word m' (t + i * 8) = word m (t + i * 8) := fun m' k => word_congr fun j hj => k _ (not_meets tab (by omega) (by omega))
    have next := ih (t := bits 12 40 (word m (t + i * 8)) * 4096) (v := v + i * z) (a := a) (q := ⟨0, q.user && bit 2 (word m (t + i * 8)), q.write && bit 1 (word m (t + i * 8)), q.exec && !bit 63 (word m (t + i * 8))⟩)
    refine ⟨fun r hr hw => ?_, fun m' k => ?_⟩
    · rw [walk] at hr; dsimp only at hr; rw [iv, hz] at hr
      split at hr
      · cases hr
      · rename_i b0; rw [if_neg b0] at E; split at hr
        · rename_i pg; rw [if_pos pg] at E; cases hr; dsimp only at hw ⊢
          rw [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at E
          rcases E with E | E
          · obtain ⟨w, hw, k⟩ := hw; exact absurd k (not_meets E (by omega) (by rw [am]; omega) w hw)
          · rw [E, am]; omega
        · rename_i pg; rw [if_neg pg] at E; exact (next (by omega) can E (by omega) (by omega) (by rw [Nat.add_mul_mod_self_right]; exact v0)).1 r hr hw
    · rw [walk, walk]; dsimp only; rw [iv, same m' k, hz]
      split
      · rfl
      · rename_i b0; rw [if_neg b0] at E; split
        · rfl
        · rename_i pg; rw [if_neg pg] at E; exact (next (by omega) can E (by omega) (by omega) (by rw [Nat.add_mul_mod_self_right]; exact v0)).2 m' k
/-- the same for all addresses: the lower half, and the upper one -/
def spreads (m : Mem) (W : List (Nat × Nat)) (cr3 : Nat) : Bool := let t := bits 12 40 cr3 * 4096; if spread m W 4 t 0 then spread m W 4 t (2 ^ 64 - 2 ^ 48) else false
theorem spreads_ok {m : Mem} {W : List (Nat × Nat)} {cr3 : Nat} (h : spreads m W cr3 = true) :
    (∀ (a : Nat) (r : Page), translate m cr3 a = some r → (∃ w ∈ W, w.1 ≤ r.place ∧ r.place < w.1 + w.2) → a = r.place) ∧ (∀ (m' : Mem), (∀ (x : Nat), (∀ w ∈ W, ¬ (w.1 ≤ x ∧ x < w.1 + w.2)) → m' x = m x) → translate m' cr3 = translate m cr3) := by
  unfold spreads at h; dsimp only at h; split at h
  case isFalse => cases h
  rename_i lo
  have p : ∀ (a : Nat), canonical a = true → (a < 2 ^ 48) ∨ (2 ^ 64 - 2 ^ 48 ≤ a ∧ a < 2 ^ 64 - 2 ^ 48 + 2 ^ 48) := fun a c => by unfold canonical at c; rw [decide_eq_true_eq] at c; omega
  refine ⟨fun a r k hw => ?_, fun m' k => funext fun a => ?_⟩
  · unfold translate at k; split at k
    · rename_i c; rcases p a c with q | q
      · exact ((spread_ok 4 (Nat.le_refl _) c lo (Nat.zero_le _) (by rw [Nat.zero_add]; exact q) (Nat.zero_mod _)).1 r k hw).symm
      · exact ((spread_ok 4 (Nat.le_refl _) c h q.1 q.2 (by decide)).1 r k hw).symm
    · cases k
  · unfold translate; split
    · rename_i c; rcases p a c with q | q
      · exact (spread_ok 4 (Nat.le_refl _) c lo (Nat.zero_le _) (by rw [Nat.zero_add]; exact q) (Nat.zero_mod _)).2 m' k
      · exact (spread_ok 4 (Nat.le_refl _) c h q.1 q.2 (by decide)).2 m' k
    · rfl
/-! ## `Handed` -/
section
variable (phys R B j x : Nat) (m : Sys.Mem) (s : State MachineData)
/-- the pieces that `once` needs -/
def need : List (Nat × Nat) := [(B + 0x4000, 0x1200), (R + Sys.TAB j, 16384), (B + 0x8000, 56), (x, 26)]
theorem need_early {a : Nat} : early (Sys.pl R B j) (Sys.ways B) x a = true ↔ ∃ w ∈ need R B j x, w.1 ≤ a ∧ a < w.1 + w.2 := by
  unfold early need Sys.pl Sys.ways; rw [decide_eq_true_eq]; simp
def openAt (a : Nat) : Bool := match translate s.mem s.rights.cr3 a with | some p => p.place == a && p.write && p.exec && decide (a < 2 ^ 64) | none => false
def firm : List Bool := [
  s.ring == 0, all 0x1200 fun i => openAt s (B + 0x4000 + i), all 16384 fun i => openAt s (R + Sys.TAB j + i), all 56 fun i => openAt s (B + 0x8000 + i), all 26 fun i => openAt s (x + i), spreads s.mem (need R B j x) s.rights.cr3,
  bit 14 s.at'.flags == false, bit 31 s.rights.cr0, bit 12 s.rights.cr4 == false && bit 17 s.rights.cr4 == false && bits 20 4 s.rights.cr4 == 0, bit 8 s.rights.efer && bit 10 s.rights.efer, bit 13 s.rights.dr7 == false, s.rights.phys == phys]
variable {phys R B j x : Nat} {m : Sys.Mem} {s : State MachineData}
theorem firm_ok (h : ∀ b ∈ firm phys R B j x s, b = true) : Firmware phys (early (Sys.pl R B j) (Sys.ways B) x) s := by
  unfold firm at h; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨⟨h9, h10⟩, h11⟩, ⟨h12, h13⟩, h14, h15⟩ := h
  have o : ∀ {a : Nat}, openAt s a = true → (∃ p, (translate s.mem s.rights.cr3 a = some p) ∧ (p.place = a) ∧ (p.write = true) ∧ (p.exec = true)) ∧ (a < 2 ^ 64) := fun {a} k => by
    unfold openAt at k; split at k
    · rename_i p e; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k; exact ⟨⟨p, e, k.1.1.1, k.1.1.2, k.1.2⟩, k.2⟩
    · cases k
  have e : ∀ (a : Nat), early (Sys.pl R B j) (Sys.ways B) x a = true → openAt s a = true := fun a k => by
    obtain ⟨w, hw, k1, k2⟩ := (need_early _ _ _ _).1 k; unfold need at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have at' : ∀ {n f : Nat}, all n (fun i => openAt s (f + i)) = true → f ≤ a → a < f + n → openAt s a = true := fun {n f} g g1 g2 => by have := all_ok g (a - f) (by omega); rwa [show f + (a - f) = a by omega] at this
    rcases hw with rfl | rfl | rfl | rfl
    · exact at' h2 k1 k2
    · exact at' h3 k1 k2
    · exact at' h4 k1 k2
    · exact at' h5 k1 k2
  obtain ⟨s1, s2⟩ := spreads_ok h6
  refine ⟨h1, ⟨fun a k => (o (e a k)).1, fun a r k w => s1 a r k ((need_early _ _ _ _).1 w), fun a k => (o (e a k)).2⟩, fun m' k => s2 m' fun q no => k q ?_, h7, ⟨h8, ⟨h9, h10, h11⟩, ⟨h12, h13⟩, h14, h15⟩⟩
  cases z : early (Sys.pl R B j) (Sys.ways B) x q with | false => rfl | true => exact absurd ((need_early _ _ _ _).1 z) fun ⟨w, hw, k⟩ => no w hw k
/-- the frame and the registers that lie on the stack -/
def frameIn (s : State MachineData) (S : Nat) : Frame := ⟨word s.mem (S - 40), word s.mem (S - 32), word s.mem (S - 24), word s.mem (S - 16), word s.mem (S - 8)⟩
def place (i : Nat) : Nat := if i < 4 then 64 + 8 * i else 56 + 8 * i
def regsIn (s : State MachineData) (S i : Nat) : UInt64 := read8 s.mem (S - place i)
theorem stopped_in {s : State MachineData} {S n : Nat} {code : Option Nat} (hn : word s.mem (S - 56) = n) (hc : word s.mem (S - 48) = code.getD 0) : Stopped S s.mem (frameIn s S) (regsIn s S) n code := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, hc, hn, fun i hi => ?_⟩
  unfold regsIn; rw [Nat.sub_sub]; congr 1
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
variable (phys R B j x m s)
/-- line by line, with names; `big`: the 288 MiB, looked at by the one who calls -/
def handed (big : Bool) : List (String × Bool) := let f := frameIn s (B + 0x21000); [
  ("apart", decide (R + 0x12000000 ≤ B ∨ B + 0x200000 ≤ R)), ("bits'", decide ((phys ≤ 52) ∧ (R + 0x12000000 ≤ 2 ^ phys) ∧ (B + 0x200000 ≤ 2 ^ phys))), ("memory", big),
  ("boss", all 0x2000 fun i => s.mem (B + (0x8000 + i)) == m (Sys.BOS + (0x8000 + i))), ("code", all 0x1200 fun o => match wayLines o with | none => true | some l => all l.length fun i => s.mem (B + 0x4000 + o + i) == l.getD i 0),
  ("at'", decide ((B ≤ x) ∧ (x + 26 ≤ B + 0x4000))), ("gdt", decide ((word s.mem x % 65536 = 55) ∧ (word s.mem (x + 2) = B + 0x8000))), ("idt", decide ((word s.mem (x + 16) % 65536 = 4095) ∧ (word s.mem (x + 16 + 2) = B + 0x9000))),
  ("firmware", (firm phys R B j x s).all id), ("rip", s.at'.rip == B + 0x4000 + 0x108F), ("rdi", (rg s.others 7).toNat == R + Sys.TAB j), ("rsi", (rg s.others 6).toNat == B + 0x8000), ("rbx", (rg s.others 3).toNat == x), ("r13", (rg s.others 13).toNat == B + 0x21000 - 176),
  ("r14", decide ((rg s.others 14).toNat ∈ cr4s)), ("rsp", decide ((B + 0x21000 - 176 ≤ s.at'.rsp) ∧ (s.at'.rsp ≤ B + 0x21000 - 40) ∧ ((B + 0x21000 - 40 - s.at'.rsp) % 8 = 0))),
  ("stopped", word s.mem (B + 0x21000 - 56) == 0 && word s.mem (B + 0x21000 - 48) == 0),
  ("context", all 16 (fun i => i == 4 || (regsIn s (B + 0x21000) i).toNat == Sys.kept m j i) && f.rsp == Sys.kept m j 4 && f.flags == (Sys.kept m j 17 &&& 0x254DD5) ||| 0x202 && (canonical (Sys.kept m j 16) == false || f.rip == Sys.kept m j 16)),
  ("ring3", decide ((f.cs = 0x23) ∧ (f.ss = 0x1B) ∧ (plain f = true) ∧ (loaded f.flags = f.flags) ∧ (f.rip < 2 ^ 64 ∧ f.cs < 2 ^ 64 ∧ f.flags < 2 ^ 64 ∧ f.rsp < 2 ^ 64 ∧ f.ss < 2 ^ 64)))]
variable {phys R B j x m s}
theorem handed_ok {big : Bool} (hb : big = true → ∀ (i : Nat), i < 0x12000000 → s.mem (R + i) = m i) (h : ∀ b ∈ handed phys R B j x m s big, b.2 = true) : Handed phys R B j x m s (frameIn s (B + 0x21000)) (regsIn s (B + 0x21000)) := by
  unfold handed at h; dsimp only at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ⟨h17, h17'⟩, ⟨⟨⟨h18, h19⟩, h20⟩, h21⟩, h22⟩ := h
  refine ⟨h1, h2, hb h3, fun i k1 k2 => ?_, fun o l e i hi => ?_, h6, h7, h8, firm_ok h9, h10, h11, h12, h13, h14, h15, h16, stopped_in h17 h17', ⟨fun i hi ne => ?_, h19, h20, fun c => ?_⟩, h22⟩
  · have := beq_iff_eq.1 (all_ok h4 (i - 0x8000) (by omega)); rwa [show 0x8000 + (i - 0x8000) = i by omega] at this
  · have := all_ok h5 o (by have := way_end e; omega); rw [e] at this; have := beq_iff_eq.1 (all_ok this i hi); rw [this]; simp [List.getD_eq_getElem?_getD, hi]
  · have := all_ok h18 i hi; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at this; exact this.resolve_left ne
  · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, c] at h21; exact h21.resolve_left (by decide)
/-! ## `Taken` -/
/-- `big`: the memory but for the context and the page tables; `same`: these tables; `high`: all behind the 288 MiB, as far as there is any -/
def taken (B j : Nat) (m9 : Sys.Mem) (e : State MachineData) (big same high : Bool) : List (String × Bool) := let f := frameIn e (B + 0x21000); [
  ("memory", big), ("tables", same), ("boss", high),
  ("context", all 16 (fun i => i == 4 || Sys.kept m9 j i == (regsIn e (B + 0x21000) i).toNat) && Sys.kept m9 j 4 == f.rsp && Sys.kept m9 j 16 == f.rip && Sys.kept m9 j 17 == f.flags && Sys.kept m9 j 18 == word e.mem (B + 0x21000 - 56) && Sys.kept m9 j 19 == word e.mem (B + 0x21000 - 48) && Sys.kept m9 j 21 == f.cs)]
theorem taken_ok {m9 : Sys.Mem} {e : State MachineData} {big same high : Bool} (h1 : big = true → ∀ (i : Nat), i < 0x12000000 → (i < Sys.PRC j ∨ Sys.PRC j + 1024 ≤ i) → (i < Sys.TAB j ∨ Sys.TAB j + 16384 ≤ i) → m9 i = e.mem (R + i)) (h2 : same = true → ∀ (i : Nat), Sys.TAB j ≤ i → i < Sys.TAB j + 16384 → m9 i = m i)
    (h3 : high = true → ∀ (i : Nat), 0x12000000 ≤ i → m9 i = m i) (h : ∀ b ∈ taken B j m9 e big same high, b.2 = true) : Taken R B j m m9 e := by
  unfold taken at h; dsimp only at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨k1, k2, k3, ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := h
  refine ⟨h1 k1, h2 k2, h3 k3, fun f regs n code S => ⟨fun i hi ne => ?_, c2.trans S.rsp, c3.trans S.rip, c4.trans S.flags, c5.trans S.number, c6.trans S.code, c7.trans S.cs⟩⟩
  have := all_ok c1 i hi; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at this; rw [this.resolve_left ne]; congr 1
  have a : ∀ (q : Nat) (h : q < 15), order[q]'h = i → place i = 56 + 8 * (q + 1) → regsIn e (B + 0x21000) i = regs i := fun q h a b => by
    unfold regsIn; rw [b, ← a, ← S.regs q h, Nat.sub_add_eq]
  by_cases lt : i < 4
  · exact a i (by omega) (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl) (by unfold place; rw [if_pos lt]; omega)
  · exact a (i - 1) (by omega) (by rcases (by omega : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) (by unfold place; rw [if_neg lt]; omega)
end
/-! ## On bytes: what a debugger has written to files -/
/-- real memory at a moment -/
def memIn (ram : ByteArray) (q : Nat) : UInt8 := ram.get! q
/-- the memory of `sys` in it: the 288 MiB at `R`, and the 8 KiB in BOSS -/
def sysIn (ram : ByteArray) (R B i : Nat) : UInt8 := if i < 0x12000000 then ram.get! (R + i) else if Sys.BOS + 0x8000 ≤ i ∧ i < Sys.BOS + 0xA000 then ram.get! (B + (i - Sys.BOS)) else 0
theorem sysIn_low {ram : ByteArray} {R B i : Nat} (h : i < 0x12000000) : sysIn ram R B i = ram.get! (R + i) := if_pos h
theorem sysIn_high {ram : ByteArray} {R B i : Nat} (h : 0x12000000 ≤ i) : sysIn ram R B i = if Sys.BOS + 0x8000 ≤ i ∧ i < Sys.BOS + 0xA000 then ram.get! (B + (i - Sys.BOS)) else 0 := if_neg (by omega)
/-- the same bytes, but for those that `skip` names; a MiB at a time, and byte after byte only where a MiB is not the same as a whole -/
def equal (a b : ByteArray) (f g : Nat) (skip : Nat → Bool) : Bool := all 288 fun c =>
  let x := a.extract (f + c * 1048576) (f + c * 1048576 + 1048576); let y := b.extract (g + c * 1048576) (g + c * 1048576 + 1048576)
  if x.size = 1048576 ∧ x = y then true else all 1048576 fun i => a.get! (f + (c * 1048576 + i)) == b.get! (g + (c * 1048576 + i)) || skip (c * 1048576 + i)
theorem get_extract {a : ByteArray} {f n i : Nat} (h : i < n) (s : (a.extract f (f + n)).size = n) : a.get! (f + i) = (a.extract f (f + n)).get! i := by
  have h1 : i < (a.extract f (f + n)).size := by omega
  have h2 : f + i < a.size := by rw [ByteArray.size_extract] at s; omega
  have e := ByteArray.getElem_extract (b := a) (start := f) (stop := f + n) (i := i) h1
  have g : ∀ (b : ByteArray) (k : Nat) (h : k < b.size), b.get! k = b[k] := fun b k h => by
    cases b with | mk d => show d[k]! = d[k]; exact getElem!_pos d k h
  rw [g _ _ h2, g _ _ h1, e]
theorem equal_ok {a b : ByteArray} {f g : Nat} {skip : Nat → Bool} (h : equal a b f g skip = true) (i : Nat) (hi : i < 0x12000000) : (a.get! (f + i) = b.get! (g + i)) ∨ (skip i = true) := by
  have c := all_ok h (i / 1048576) (by omega); dsimp only at c
  have e : i / 1048576 * 1048576 + i % 1048576 = i := by omega
  split at c
  · rename_i k; obtain ⟨k1, k2⟩ := k
    have x := get_extract (i := i % 1048576) (Nat.mod_lt _ (by decide)) k1; have y := get_extract (a := b) (i := i % 1048576) (Nat.mod_lt _ (by decide)) (by rw [← k2]; exact k1)
    rw [Nat.add_assoc, e] at x y; exact .inl (by rw [x, y, k2])
  · have := all_ok c (i % 1048576) (Nat.mod_lt _ (by decide)); rw [Bool.or_eq_true, beq_iff_eq, e] at this; exact this
/-- the page tables, but for the marks: the base takes those out itself, after `enter` (sandbox/base.lean, label 225), and `Back` (proofs/Disks.lean) leaves them open -/
def same4 (R B j : Nat) (a b : ByteArray) : Bool := all 16384 fun i => sysIn a R B (Sys.TAB j + i) &&& Sand.kept i == sysIn b R B (Sys.TAB j + i) &&& Sand.kept i
/-- so the memory `m9` of `Back` has the old tables, and all else from after `enter` -/
def afterwards (R B j : Nat) (r0 r3 : ByteArray) (i : Nat) : UInt8 := if Sys.TAB j ≤ i ∧ i < Sys.TAB j + 16384 then sysIn r0 R B i else sysIn r3 R B i
def high4 (B : Nat) (a b : ByteArray) : Bool := all 0x2000 fun i => a.get! (B + (0x8000 + i)) == b.get! (B + (0x8000 + i))
def but (j i : Nat) : Bool := decide ((Sys.PRC j ≤ i ∧ i < Sys.PRC j + 1024) ∨ (Sys.TAB j ≤ i ∧ i < Sys.TAB j + 16384))
/-- **for files**: `r0` the memory when `enter` is called, `r1` at `once`, `r2` behind `save`, `r3` when `enter` comes back. If all lines say yes, what is assumed of around.S was true this time -/
theorem files_ok {phys R B j x : Nat} {r0 r1 r2 r3 : ByteArray} {s e : State MachineData} (hj : j < 4) (hs : s.mem = memIn r1) (he : e.mem = memIn r2)
    (h : ∀ b ∈ handed phys R B j x (sysIn r0 R B) s (equal r1 r0 R R (fun _ => false)), b.2 = true) (h' : ∀ b ∈ taken B j (afterwards R B j r0 r3) e (equal r3 r2 R R (but j)) (same4 R B j r3 r0) (high4 B r3 r0), b.2 = true) :
    (Handed phys R B j x (sysIn r0 R B) s (frameIn s (B + 0x21000)) (regsIn s (B + 0x21000))) ∧ (Taken R B j (sysIn r0 R B) (afterwards R B j r0 r3) e) ∧ (∀ (i : Nat), (i < Sys.TAB j ∨ Sys.TAB j + 16384 ≤ i) → sysIn r3 R B i = afterwards R B j r0 r3 i) ∧ (∀ (i : Nat), i < 16384 → sysIn r3 R B (Sys.TAB j + i) &&& Sand.kept i = afterwards R B j r0 r3 (Sys.TAB j + i) &&& Sand.kept i) := by
  have tb : Sys.TAB j + 16384 ≤ 0x12000000 := by unfold Sys.TAB; omega
  have out : ∀ (i : Nat), (i < Sys.TAB j ∨ Sys.TAB j + 16384 ≤ i) → afterwards R B j r0 r3 i = sysIn r3 R B i := fun i hi => if_neg (by omega)
  have s4 : same4 R B j r3 r0 = true := h' ("tables", same4 R B j r3 r0) (by unfold taken; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine ⟨handed_ok (fun k i hi => ?_) h, taken_ok (fun k i hi n1 n2 => ?_) (fun k i h1 h2 => if_pos ⟨h1, h2⟩) (fun k i hi => ?_) h', fun i hi => (out i hi).symm, fun i hi => ?_⟩
  · rw [hs, sysIn_low hi]; exact (equal_ok k i hi).resolve_right (by decide)
  · rw [he, out i n2, sysIn_low hi]; exact (equal_ok k i hi).resolve_right (by unfold but; rw [decide_eq_true_eq]; omega)
  · have bo : Sys.BOS = 0x20000000 := rfl; rw [out i (by omega)]
    by_cases c : Sys.BOS + 0x8000 ≤ i ∧ i < Sys.BOS + 0xA000
    · have := beq_iff_eq.1 (all_ok k (i - Sys.BOS - 0x8000) (by omega)); rw [show 0x8000 + (i - Sys.BOS - 0x8000) = i - Sys.BOS by omega] at this; rw [sysIn_high hi, sysIn_high hi, if_pos c, if_pos c]; exact this
    · rw [sysIn_high hi, sysIn_high hi, if_neg c, if_neg c]
  · rw [show afterwards R B j r0 r3 (Sys.TAB j + i) = sysIn r0 R B (Sys.TAB j + i) from if_pos ⟨by omega, by omega⟩]; exact beq_iff_eq.1 (all_ok s4 i hi)
end Level
