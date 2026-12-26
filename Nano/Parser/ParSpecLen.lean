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

theorem LenTy_binU (k op : Nat) (a b : Nd) (t : Ty) (r : List Tok) (nx : Nat) : LenTy (binU k op a b, t, r, nx) := by
  intro as e; unfold binU maskU at e; split at e <;> cases e

theorem LenTy_shiftU (k op : Nat) (a : Nd) (n : Nat) (t : Ty) (r : List Tok) (nx : Nat) : LenTy (shiftU k op a n, t, r, nx) := by
  intro as e; unfold shiftU maskU at e; split at e <;> cases e

/-- per parse function, with the tail flag off (`pLoop`: when its left operand is; `pCallDef`: a call node, never `len'`) -/
theorem lenTy_all (f : Nat) :
    (HE (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HB (fun _ _ tl _ _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HL (fun _ _ _ a ta ts nx e ty r nx' => LenTy (a, ta, ts, nx) → LenTy (e, ty, r, nx')) f) ∧
    (HA (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧
    (HC (fun _ _ _ _ _ e ty r nx' => LenTy (e, ty, r, nx')) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun _ _ tl _ _ e ty r nx' => tl = false → LenTy (e, ty, r, nx')) f) ∧ (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  -- by default: nothing is asked, or the tail flag is on, or the result is a sub-result's (`n`), or visibly not `len'`
  all_goals first
    | (intros; trivial)
    | (intros; rename_i n h; exact n h)
    | (intros; rename_i n _; exact n)
    | (intros; intro _ h; cases h; done)
    | (intros; intro _ h; simp at h; done)
    | skip
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl h; exact nl (na h)
  case L.shift =>
    intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl _; exact nl nofun
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ _ nl _; exact nl nofun
  case L.binLU =>
    intro cx minp a ta t r nx op p b k r' nx2 e ty rr nxr _ _ _ _ _ _ _ _ nl _; exact nl (LenTy_binU _ _ _ _ _ _ _)
  case L.shiftU =>
    intro cx minp a k t n r' nx op p e ty rr nxr _ _ _ _ nl _; exact nl (LenTy_shiftU _ _ _ _ _ _ _)
  case L.binU =>
    intro cx minp a k t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nl _; exact nl (LenTy_binU _ _ _ _ _ _ _)
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ _ _ as' e
    simp only [Nd.prim.injEq] at e; obtain ⟨rfl, _⟩ := e; exact congrArg _ (primSig_one hp)

/-- with the tail flag off: a parse whose node is `len' …` has type Nat -/
theorem lenTy (f : Nat) : (∀ cx ts nx r, pExpr f cx false ts nx = some r → LenTy r) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → LenTy r) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → LenTy r) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → LenTy r) :=
  have h := lenTy_all f
  ⟨fun _ _ _ _ hr => h.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ _ hr => h.2.1 _ _ _ _ _ _ _ _ _ hr rfl,
    fun _ _ _ _ hr => h.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ hr => h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl⟩

end ParSpec
