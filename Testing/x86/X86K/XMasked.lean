/- **The x86-64 block facts on a machine that stops at the return address** (`masked`, Nano/Run/ReturnTo): `maskedX86`, as for ARM (Nano/Run/MaskedArm). -/
import Nano.Run.Masked
import X86K.KSem
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc JT
variable {M : Machine} {X W : M.State → Nat → Prop} {ret : UInt64} {b : Option UInt8}

theorem block_ret {s : M.State} {B : List UInt8} (h : BlockAt (masked M ret b) X s B) :
    (BlockAt M X s B) ∧ ¬ ((M.observe s).programCounter.toNat ≤ ret.toNat ∧ ret.toNat < (M.observe s).programCounter.toNat + B.length) := by
  obtain ⟨hc, hb, hx, hn⟩ := h
  refine ⟨⟨hc.1, fun k hk => (shown (hb k hk)).1, hx, hn⟩, fun hr => (shown (hb (ret.toNat - (M.observe s).programCounter.toNat) (by omega))).2 ?_⟩
  show UInt64.ofNat ((M.observe s).programCounter.toNat + (ret.toNat - (M.observe s).programCounter.toNat)) = ret
  rw [show (M.observe s).programCounter.toNat + (ret.toNat - (M.observe s).programCounter.toNat) = ret.toNat by omega]; exact UInt64.ofNat_toNat

theorem hide_storeX {o : Proven.Top.MachineState} {n a w : Nat} {y : UInt64} (h : ∀ k < w, a + k ≠ ret.toNat) : hide ret (storeX o n a w y) = storeX (hide ret o) n a w y := by
  simp only [hide, storeX]; congr 1; funext u
  by_cases e : u = ret
  · subst e; rw [ite_eq_left rfl, ite_eq_right (fun q => h (u.toNat - a) (by omega) (by omega)), ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right e]
theorem kept_storeX {o : Proven.Top.MachineState} {n a w : Nat} {y : UInt64} (h : ∀ k < w, a + k ≠ ret.toNat) : (storeX o n a w y).memory ret = o.memory ret :=
  ite_eq_right fun q => h (ret.toNat - a) (by omega) (by omega)

/-- **the block facts on the masked machine** -/
theorem maskedX86 (S : X86SemG M X W (GoesIn M X W)) : X86Sem (masked M ret b) X (notAt ret W) where
  map := S.map
  ram := S.ram
  movI s d vl h1 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.movI s d vl h1 hB.1) hB.2 h0.1.2 rfl
  lea s d b f h1 h2 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.lea s d b f h1 h2 hB.1) hB.2 h0.1.2 rfl
  ld s d b f a vl h1 h2 h0 h4 h5 h6 h7 := by
    have hB := block_ret h0
    exact goes_masked (S.ld s d b f a vl h1 h2 hB.1 h4 h5 (fun k hk => (h6 k hk).1) (fun k hk => (shown (h7 k hk)).1)) hB.2 h0.1.2 rfl
  sd s t b f a h1 h2 h0 h4 h5 h6 := by
    have hB := block_ret h0
    exact goes_to (goes_masked (S.sd s t b f a h1 h2 hB.1 h4 h5 (fun k hk => (h6 k hk).1)) hB.2 h0.1.2 (kept_storeX (fun k hk => (h6 k hk).2))) (hide_storeX (fun k hk => (h6 k hk).2))
  sd0 s b f a h1 h0 h3 h4 h5 := by
    have hB := block_ret h0
    exact goes_to (goes_masked (S.sd0 s b f a h1 hB.1 h3 h4 (fun k hk => (h5 k hk).1)) hB.2 h0.1.2 (kept_storeX (fun k hk => (h5 k hk).2))) (hide_storeX (fun k hk => (h5 k hk).2))
  lbu s d b f a y h1 h2 h0 h4 h5 h6 := by
    have hB := block_ret h0
    exact goes_masked (S.lbu s d b f a y h1 h2 hB.1 h4 h5.1 (shown h6).1) hB.2 h0.1.2 rfl
  sb s t b f a h1 h2 h0 h4 h5 := by
    have hB := block_ret h0
    exact goes_to (goes_masked (S.sb s t b f a h1 h2 hB.1 h4 h5.1) hB.2 h0.1.2 (kept_storeX (fun k hk => by rw [show k = 0 by omega]; exact h5.2))) (hide_storeX (fun k hk => by rw [show k = 0 by omega]; exact h5.2))
  shI s x b d k h1 h2 h3 h4 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.shI s x b d k h1 h2 h3 h4 hB.1) hB.2 h0.1.2 rfl
  movR s b d h1 h2 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.movR s b d h1 h2 hB.1) hB.2 h0.1.2 rfl
  shI1 s x d k h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.shI1 s x d k h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  alu2 s p b c d h1 h2 h3 h4 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.alu2 s p b c d h1 h2 h3 h4 hB.1) hB.2 h0.1.2 rfl
  alu1 s p b d h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.alu1 s p b d h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  negAdd s b d h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.negAdd s b d h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  mul2 s b c d h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.mul2 s b c d h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  mul1 s b d h1 h2 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.mul1 s b d h1 h2 hB.1) hB.2 h0.1.2 rfl
  shC s x b d h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.shC s x b d h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  br s c a b f h1 h2 h3 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.br s c a b f h1 h2 h3 hB.1) hB.2 h0.1.2 rfl
  br0 s c a f h1 h2 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.br0 s c a f h1 h2 hB.1) hB.2 h0.1.2 rfl
  jmp s f h0 := by
    have hB := block_ret h0
    exact goes_masked (S.jmp s f hB.1) hB.2 h0.1.2 rfl
  jal s d f h1 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.jal s d f h1 hB.1) hB.2 h0.1.2 rfl
  jmpR s t h1 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.jmpR s t h1 hB.1) hB.2 h0.1.2 rfl
  div s q d g b h1 h2 h3 h4 h0 := by
    have hB := block_ret h0
    exact goes_masked (S.div s q d g b h1 h2 h3 h4 hB.1) hB.2 h0.1.2 rfl
end X86K
