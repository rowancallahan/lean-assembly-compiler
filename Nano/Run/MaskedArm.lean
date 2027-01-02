/- Nano/Run/MaskedArm: the A64 step facts of a machine whose steps stay inside their instruction hold on the masked machine too (`masked`, Nano/Run/ReturnTo: it stops at the return address and
shows no byte there): an instruction that the masked machine shows does not lie at the return address, and a store there is not permitted. -/
import Nano.Run.Masked
import Nano.Run.A64SemN
namespace JT
open Proven Proven.Top

variable {M : Machine} {X W : M.State → Nat → Prop} {ret : UInt64} {b : Option UInt8}

theorem word_shown {o : MachineState} {a w : Nat} (ha : a + 4 ≤ 2 ^ 64) (h : WordAt (hide ret o) a w) : WordAt o a w ∧ ¬ (a ≤ ret.toNat ∧ ret.toNat < a + 4) := by
  refine ⟨fun k hk => (shown (h k hk)).1, fun hr => (shown (h (ret.toNat - a) (by omega))).2 ?_⟩
  rw [show a + (ret.toNat - a) = ret.toNat by omega]; exact UInt64.ofNat_toNat

theorem hide_store8 {o : MachineState} {a : Nat} {y : UInt64} (h : ∀ k < 8, a + k ≠ ret.toNat) : hide ret (store8 o a y) = store8 (hide ret o) a y := by
  simp only [hide, store8]; congr 1; funext u
  by_cases e : u = ret
  · subst e; rw [ite_eq_left rfl, ite_eq_right (fun q => h (u.toNat - a) (by omega) (by omega)), ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right e]
theorem hide_store1 {o : MachineState} {a : Nat} {y : UInt64} (h : a ≠ ret.toNat) : hide ret (store1 o a y) = store1 (hide ret o) a y := by
  simp only [hide, store1]; congr 1; funext u
  by_cases e : u = ret
  · subst e; rw [ite_eq_left rfl, ite_eq_right (fun q => h q.symm), ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right e]
theorem kept8 {o : MachineState} {a : Nat} {y : UInt64} (h : ∀ k < 8, a + k ≠ ret.toNat) : (store8 o a y).memory ret = o.memory ret :=
  ite_eq_right fun q => h (ret.toNat - a) (by omega) (by omega)
theorem kept1 {o : MachineState} {a : Nat} {y : UInt64} (h : a ≠ ret.toNat) : (store1 o a y).memory ret = o.memory ret := ite_eq_right fun q => h q.symm

theorem word_ret (h : M.ramEnd ≤ 2 ^ 32) {s : M.State} {w : Nat} (hp : PcOK (masked M ret b) ((masked M ret b).observe s))
    (hw : WordAt ((masked M ret b).observe s) ((masked M ret b).observe s).programCounter.toNat w) :
    WordAt (M.observe s) (M.observe s).programCounter.toNat w ∧ ¬ ((M.observe s).programCounter.toNat ≤ ret.toNat ∧ ret.toNat < (M.observe s).programCounter.toNat + 4) :=
  word_shown (Nat.le_trans hp.2.2 (Nat.le_trans h (by decide))) hw

/-- **the block generator's step facts on the masked machine** -/
theorem maskedA64 (S : A64SemG M X W (GoesIn M X W)) : A64Sem (masked M ret b) X (notAt ret W) where
  map := S.map
  ram := S.ram
  align := S.align
  movz s d i hc hp hx hd hi hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.movz s d i hc.1 hp hx hd hi w) r hc.2 rfl
  movk s d i h hc hp hx hd hi hh hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.movk s d i h hc.1 hp hx hd hi hh w) r hc.2 rfl
  addi s d n i hc hp hx hd hn hi hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.addi s d n i hc.1 hp hx hd hn hi w) r hc.2 rfl
  subi s d n i hc hp hx hd hn hi hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.subi s d n i hc.1 hp hx hd hn hi w) r hc.2 rfl
  alu s op d n m hc hp hx h1 h2 hd hn hm hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.alu s op d n m hc.1 hp hx h1 h2 hd hn hm w) r hc.2 rfl
  cmpbr s c n m f hc hp hx h1 hn hm f1 f2 h8 hw hw' := by
    have h8' : (M.observe s).programCounter.toNat + 8 ≤ M.ramEnd := h8
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    obtain ⟨w', r'⟩ := word_shown (ret := ret) (o := M.observe s) (a := (M.observe s).programCounter.toNat + 4) (by have := S.ram.2; omega) hw'
    exact goes_masked (S.cmpbr s c n m f hc.1 hp hx h1 hn hm f1 f2 h8 w w') (by omega) hc.2 rfl
  cbz s t f hc hp hx ht f1 f2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.cbz s t f hc.1 hp hx ht f1 f2 w) r hc.2 rfl
  b s f hc hp hx f1 f2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.b s f hc.1 hp hx f1 f2 w) r hc.2 rfl
  bl s f hc hp hx f1 f2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.bl s f hc.1 hp hx f1 f2 w) r hc.2 rfl
  br s n hc hp hx hn hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.br s n hc.1 hp hx hn w) r hc.2 rfl
  ldr s t n f y hc hp hx ht hn h1 h2 h3 h4 h5 h6 hW hv hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    exact goes_masked (S.ldr s t n f y hc.1 hp hx ht hn h1 h2 h3 h4 h5 h6 (fun k hk => (hW k hk).1) (fun k hk => (shown (hv k hk)).1) w) r hc.2 rfl
  str s t n f hc hp hx ht hn h1 h2 h3 h4 h5 h6 hW hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    have := goes_masked (S.str s t n f hc.1 hp hx ht hn h1 h2 h3 h4 h5 h6 (fun k hk => (hW k hk).1) w) r hc.2 (kept8 fun k hk => (hW k hk).2)
    exact goes_to this (hide_store8 (fun k hk => (hW k hk).2))
  ldrb s t n f y hc hp hx ht hn h1 h2 h3 h4 hW hv hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.ldrb s t n f y hc.1 hp hx ht hn h1 h2 h3 h4 hW.1 (shown hv).1 w) r hc.2 rfl
  strb s t n f hc hp hx ht hn h1 h2 h3 h4 hW hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    have := goes_masked (S.strb s t n f hc.1 hp hx ht hn h1 h2 h3 h4 hW.1 w) r hc.2 (kept1 hW.2)
    exact goes_to this (hide_store1 (hW.2))

/-- **the native generator's step facts on the masked machine** -/
theorem maskedA64N (S : A64SemNG M X W (GoesIn M X W)) : A64SemN (masked M ret b) X (notAt ret W) where
  toA64SemG := maskedA64 S.toA64SemG
  movn s d i h hc hp hx hd hi hh hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.movn s d i h hc.1 hp hx hd hi hh w) r hc.2 rfl
  movzH s d i h hc hp hx hd hi hh hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.movzH s d i h hc.1 hp hx hd hi hh w) r hc.2 rfl
  cbnz s t f hc hp hx ht f1 f2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.cbnz s t f hc.1 hp hx ht f1 f2 w) r hc.2 rfl
  ldur s t n a f y hc hp hx ht hn f1 f2 h1 h2 h3 h4 hW hv hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    exact goes_masked (S.ldur s t n a f y hc.1 hp hx ht hn f1 f2 h1 h2 h3 h4 (fun k hk => (hW k hk).1) (fun k hk => (shown (hv k hk)).1) w) r hc.2 rfl
  stur s t n a f hc hp hx ht hn f1 f2 h1 h2 h3 h4 hW hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    have := goes_masked (S.stur s t n a f hc.1 hp hx ht hn f1 f2 h1 h2 h3 h4 (fun k hk => (hW k hk).1) w) r hc.2 (kept8 fun k hk => (hW k hk).2)
    exact goes_to this (hide_store8 (fun k hk => (hW k hk).2))
  ldp s t u n v1 v2 hc hp hx ht hu hn hne h1 h2 h3 hW hv1 hv2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw
    exact goes_masked (S.ldp s t u n v1 v2 hc.1 hp hx ht hu hn hne h1 h2 h3 (fun k hk => (hW k hk).1) (fun k hk => (shown (hv1 k hk)).1) (fun k hk => (shown (hv2 k hk)).1) w) r hc.2 rfl
  ldrbR s t n m y hc hp hx ht hn hm h1 h2 hW hv hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.ldrbR s t n m y hc.1 hp hx ht hn hm h1 h2 hW.1 (shown hv).1 w) r hc.2 rfl
  addLsl3 s d n m hc hp hx hd hn hm hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.addLsl3 s d n m hc.1 hp hx hd hn hm w) r hc.2 rfl
  lslI s d n sh hc hp hx hd hn h1 h2 hw := by
    obtain ⟨w, r⟩ := word_ret S.ram.2 hp hw; exact goes_masked (S.lslI s d n sh hc.1 hp hx hd hn h1 h2 w) r hc.2 rfl
end JT
