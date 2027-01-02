/- Bridge.Real.Tiny: `Nat`, `Nat.succ` and number literals in a model of an `env` that has con-leche's `Nat` (`natLitSupported`). -/
import Bridge.Real.Stored
import ConLeche.Verify.EnvGuards

namespace Bridge.Real.Tiny
open ConLeche ConLeche.SetModel SetTheory Bridge

universe w
variable {V : Type w} [SetTheory V]

def natC : Expr := .const natName []
def succC : Expr := .const natSuccName []

/-- a stored level-free constant denotes its `cval` at `φ` -/
theorem den_const0 {env : Env} (M : Model V env) {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci)
    (hl : ci.toConstantVal.levelParams = []) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes M.cval env φ ρ (.const n []) (M.cval n φ) := by
  have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ) (us := []) h (by rw [hl]; rfl)
  rwa [hl] at this

/-- the three constants of con-leche's `Nat`, as stored -/
theorem nat_stored {env : Env} (hnat : natLitSupported env = true) : ∃ cN c0 c1,
    env.find? natName = some cN ∧ env.find? natZeroName = some c0 ∧ env.find? natSuccName = some c1 ∧
    cN.toConstantVal.levelParams = [] ∧ c0.toConstantVal.levelParams = [] ∧ c1.toConstantVal.levelParams = [] ∧
    cN.toConstantVal.type = .sort (.succ .zero) ∧ c0.toConstantVal.type = natC ∧ c1.toConstantVal.type = .forallE natC natC := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := natLitSupported_inv hnat
  exact ⟨_, _, _, h⟩

/-- the canonical numerals: `succ^k zero` -/
noncomputable def natV (M : Model V env) (φ : LevelParam → Nat) : Nat → V
  | 0 => M.cval natZeroName φ
  | k + 1 => app (M.cval natSuccName φ) (natV M φ k)

section
variable {env : Env} (M : Model V env) (hnat : natLitSupported env = true) (φ : LevelParam → Nat)
  (ρ : BVarIdx → V)
include hnat

theorem nat_den : Denotes M.cval env φ ρ natC (M.cval natName φ) := by
  obtain ⟨_, _, _, h, -, -, hl, -⟩ := nat_stored hnat
  exact den_const0 M h hl φ ρ

theorem nat_univ : M.cval natName φ ∈ˢ univ 1 := by
  obtain ⟨_, _, _, h, -, -, hl, -, -, hty, -⟩ := nat_stored hnat
  obtain ⟨T, hT, hm⟩ := const_mem M h φ (fun _ => M.cval natName φ)
  rw [hty] at hT
  cases hT; exact hm

theorem succ_den : Denotes M.cval env φ ρ succC (M.cval natSuccName φ) := by
  obtain ⟨_, _, _, -, -, h, -, -, hl, -⟩ := nat_stored hnat
  exact den_const0 M h hl φ ρ

theorem natV_mem (ρ : BVarIdx → V) : ∀ k, natV M φ k ∈ˢ M.cval natName φ
  | 0 => by
    obtain ⟨_, _, _, -, h, -, -, -, -, -, hty, -⟩ := nat_stored hnat
    obtain ⟨T, hT, hm⟩ := const_mem M h φ ρ
    rw [hty] at hT
    rw [Denotes_functional hT (nat_den M hnat φ ρ)] at hm; exact hm
  | k + 1 => by
    obtain ⟨_, _, _, -, -, h, -, -, -, -, -, hty⟩ := nat_stored hnat
    obtain ⟨T, hT, hm⟩ := const_mem M h φ ρ
    rw [hty] at hT
    obtain ⟨Bx, hB, hmB⟩ := mem_app hT hm (nat_den M hnat φ ρ) (natV_mem ρ k)
    rw [Denotes_functional hB (nat_den M hnat φ _)] at hmB; exact hmB

theorem lit_den : ∀ k, Denotes M.cval env φ ρ (.lit (.natVal k)) (natV M φ k)
  | 0 => by
    obtain ⟨_, _, _, -, h, -, -, hl, -⟩ := nat_stored hnat
    exact .natLit (den_const0 M h hl φ ρ)
  | k + 1 => .natLit (.app (succ_den M hnat φ ρ) (lit_den k))
end

end Bridge.Real.Tiny
