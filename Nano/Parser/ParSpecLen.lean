/- Nano/Parser/ParSpecLen: a spec-side typing fact (box G): a parse whose node is `len' x` (`.prim 1 _`) has type Nat.
(Par1's argument check accepts a `len'` node for a fuel parameter by its tag alone.) -/
import Nano.Parser.ParSpecTail
namespace ParSpec

/-- the result is not `len'`, or it is typed Nat -/
def LenTy (r : Nd × Ty × List Tok × Nat) : Prop := ∀ as, r.1 = .prim 1 as → r.2.1 = .s .nt

theorem primSig_one {t : Nat} {ps : List Ps} {rs : Sh} (h : primSig t = some (1, ps, rs)) : rs = .nt := by
  unfold primSig at h
  split at h <;> simp at h
  exact h.2.symm

/-- per parse function, with the tail flag off (`pLoop`: when its left operand is; `pCallDef`: a call node, never `len'`) -/
theorem lenTy_all (f : Nat) :
    (HE (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HB (fun _ _ tl _ _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HL (fun _ _ _ a ta ts nx e ty r nx' => LenTy (a, ta, ts, nx) → LenTy (e, ty, r, nx')) f) ∧
    (HA (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HC (fun _ _ _ _ _ e ty r nx' => LenTy (e, ty, r, nx')) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧ (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct (fun _ => { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ }) (fun _ => { op := ?_, one := ?_ })
    (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) (fun _ => { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ })
    (fun _ => { call := ?_ }) (fun _ => { nil := ?_, cons := ?_ })
    (fun _ => { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ })
    (fun _ => { last := ?_, more := ?_ }) f
  -- pExpr
  · intros; exact nofun
  · intros; exact nofun
  · intros; exact nofun
  · intro cx tl ts nx e ty r nx' _ _ nb; exact nb
  -- pBin
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ _ _ h; cases h
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl h; exact nl (na h)
  -- pLoop
  · intro cx minp a ta ts nx h; exact h
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl _; exact nl nofun
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ _ nl _; exact nl nofun
  -- pApp
  · intro cx tl t r nx pid ps rs as r1 nx1 hp _ _ _ as' e
    simp only [Nd.prim.injEq] at e; obtain ⟨rfl, _⟩ := e; exact congrArg _ (primSig_one hp)
  · intro cx tl ts nx e ty r nx' _ _ nt; exact nt
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ _ h; cases h
  · intros; exact nofun
  · intro cx tl n r nx e ty r' nx' _ _ _ nc _; exact nc
  -- pCallDef
  · intros; exact nofun
  -- pArgs
  · intros; trivial
  · intros; trivial
  -- pAtom
  · intros; exact nofun
  · intro cx tl r nx _ as e; simp at e
  · intro cx tl r nx _ as e; simp at e
  · intros; exact nofun
  · intros; exact nofun
  · intros; exact nofun
  · intro cx tl r nx e t r2 nx1 _ n1; exact n1
  · intros; exact nofun
  -- pTup
  · intros; trivial
  · intros; trivial

/-- with the tail flag off: a parse whose node is `len' …` has type Nat -/
theorem lenTy (f : Nat) : (∀ cx ts nx r, pExpr f cx false ts nx = some r → LenTy r) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → LenTy r) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → LenTy r) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → LenTy r) :=
  have h := lenTy_all f
  ⟨fun _ _ _ _ hr => h.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ _ hr => h.2.1 _ _ _ _ _ _ _ _ _ hr rfl,
    fun _ _ _ _ hr => h.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ hr => h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl⟩

end ParSpec
