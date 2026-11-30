/- Bridge.Gen.Hty: typing of the value encodings at the generator's table (`general_frag`'s `hty`), for every value
WITHOUT NESTED PAIRS (`flatV`). A nested pair's component `Prod.{0,0} A B` is typed at `Sort (max 1 1)`, not at
`Prod.mk`'s `Sort 1` (no level normalization, no type equation for it), see Gen.Frag. -/
import Bridge.Gen.Frag
import Bridge.Real.TabMono

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (LU8c u64C nm nm2)

/-- no pair inside a pair -/
def flatV : ExprSpec.V → Bool
  | .p a b => noP a && noP b
  | _ => true
where noP : ExprSpec.V → Bool | .p _ _ => false | _ => true

section
variable (ph : List (Name × Head))

theorem fragTab_pre {n : Name} {h : Head} (hl : fragPre.lookup n = some h) : fragTab ph n = some h :=
  lookup_append_some ph hl

theorem mono : ∀ n hd, NanoLDen.tab n = some hd → fragTab ph n = some hd := htabE_frag ph

theorem head' {eqs : List (Expr × Expr)} {Γ : List Expr} {n : Name} {us : List Level} {h : Head} {as : List Expr}
    {T : Expr} (ht : fragTab ph n = some h) (hl : us.length = h.ps.length)
    (ha : ArgsTy (fragTab ph) eqs Γ h.ps us h.Ts as []) (hT : substB as.reverse (inst h.ps us h.B) = T) :
    HasTy (fragTab ph) eqs Γ (apps (.const n us) as) T := hT ▸ HasTy.head ht hl ha

theorem i_buf : inst [] [] bufC = bufC := by decide +kernel
theorem i_u64 : inst [] [] u64C = u64C := by decide +kernel
theorem i_sort1 : inst [] [] (.sort (.succ .zero)) = .sort (.succ .zero) := by decide +kernel
theorem i_su : inst [nm "u", nm "v"] [.zero, .zero] (.sort (.succ pU)) = .sort (.succ .zero) := by decide +kernel
theorem i_sv : inst [nm "u", nm "v"] [.zero, .zero] (.sort (.succ pV)) = .sort (.succ .zero) := by decide +kernel
theorem i_b1 : inst [nm "u", nm "v"] [.zero, .zero] (.bvar 1) = .bvar 1 := by decide +kernel
theorem i_prod : inst [nm "u", nm "v"] [.zero, .zero] (Engine.apps prodC [.bvar 3, .bvar 2]) =
    Engine.apps (.const (nm "Prod") [.zero, .zero]) [.bvar 3, .bvar 2] := by decide +kernel

theorem hty_bnew : HasTy (fragTab ph) NanoLDen.eqs [] (.const (nm "bnew") []) bufC :=
  head' ph (as := []) (h := ⟨[], [], bufC⟩) (fragTab_pre ph (by decide +kernel)) rfl .nil
    (by show substB [] (inst [] [] bufC) = bufC; rw [i_buf]; rfl)

theorem hty_bpush {b x : Expr} (hb : HasTy (fragTab ph) NanoLDen.eqs [] b bufC)
    (hx : HasTy (fragTab ph) NanoLDen.eqs [] x u64C) :
    HasTy (fragTab ph) NanoLDen.eqs [] (apps (.const (nm "bpush") []) [b, x]) bufC :=
  head' ph (h := ⟨[], [bufC, u64C], bufC⟩) (fragTab_pre ph (by decide +kernel)) rfl
    (.cons (by show HasTy _ _ _ b (substB [] (inst [] [] bufC)); rw [i_buf]; exact hb)
      (.cons (by show HasTy _ _ _ x (substB [b] (inst [] [] u64C)); rw [i_u64]; exact hx) .nil))
    (by show substB [x, b] (inst [] [] bufC) = bufC; rw [i_buf]; rfl)

theorem hty_u64 (k : Nat) : HasTy (fragTab ph) NanoLDen.eqs [] (NanoLDen.u64ofC (NanoLDen.litC k)) u64C :=
  TabMono.hasTy_mono (mono ph) (NanoLDen.hty_u64of .lit)

theorem hty_encBuf : ∀ (ws : List UInt64) (acc : Expr), HasTy (fragTab ph) NanoLDen.eqs [] acc bufC →
    HasTy (fragTab ph) NanoLDen.eqs [] (ws.foldl (fun acc w => apps (.const (nm "bpush") [])
      [acc, NanoLDen.u64ofC (NanoLDen.litC w.toNat)]) acc) bufC
  | [], _, h => h
  | w :: ws, _, h => hty_encBuf ws _ (hty_bpush ph h (hty_u64 ph _))

theorem trS_uw : trS .uw = u64C := by decide +kernel
theorem trS_nt : trS .nt = Tiny.natC := by decide +kernel
theorem trS_ls : trS .ls = LU8c := by decide +kernel
theorem trS_bf : trS .bf = bufC := by decide +kernel
theorem trS_p (a b : Sh) : trS (.p a b) = apps (.const (nm "Prod") [.zero, .zero]) [trS a, trS b] := by
  simp only [trS, shTy, ExprSpec.apps, List.foldl, tr, trLevel, List.map]
  congr 1

/-- the type of a non-pair shape's values is `Sort 1` -/
theorem hty_sh : ∀ s : Sh, (∀ a b, s ≠ .p a b) → HasTy (fragTab ph) NanoLDen.eqs [] (trS s) (.sort (.succ .zero))
  | .uw, _ => trS_uw ▸ TabMono.hasTy_mono (mono ph) NanoLDen.hty_u64C
  | .nt, _ => trS_nt ▸ TabMono.hasTy_mono (mono ph) NanoLDen.hty_natC
  | .ls, _ => trS_ls ▸ TabMono.hasTy_mono (mono ph) (NanoLDen.ty0 (by decide +kernel))
  | .bf, _ => trS_bf ▸ head' ph (as := []) (h := ⟨[], [], .sort (.succ .zero)⟩) (fragTab_pre ph (by decide +kernel))
      rfl .nil (by show substB [] (inst [] [] _) = _; rw [i_sort1]; rfl)
  | .p a b, h => absurd rfl (h a b)

theorem hty_leaf : ∀ v : ExprSpec.V, flatV.noP v = true →
    HasTy (fragTab ph) NanoLDen.eqs [] (GenR.encV encBuf v) (trS (valSh v))
  | .w x, _ => by rw [show valSh (.w x) = .uw from rfl, trS_uw]; exact hty_u64 ph _
  | .n k, _ => by rw [show valSh (.n k) = .nt from rfl, trS_nt]; exact .lit
  | .l bs, _ => by
    rw [show valSh (.l bs) = .ls from rfl, trS_ls]
    exact TabMono.hasTy_mono (mono ph) (NanoLDen.hty_encL bs)
  | .b ws, _ => by
    rw [show valSh (.b ws) = .bf from rfl, trS_bf]
    exact hty_encBuf ph ws _ (hty_bnew ph)
  | .p _ _, h => by simp [flatV.noP] at h

theorem valSh_np : ∀ v : ExprSpec.V, flatV.noP v = true → ∀ a b, valSh v ≠ .p a b
  | .w _, _, _, _, h | .n _, _, _, _, h | .l _, _, _, _, h | .b _, _, _, _, h => by cases h
  | .p _ _, h, _, _, _ => by simp [flatV.noP] at h

def prodMkH : Head := ⟨[nm "u", nm "v"], [.sort (.succ pU), .sort (.succ pV), .bvar 1, .bvar 1], apps prodC [.bvar 3, .bvar 2]⟩

/-- **`hty` for every value without nested pairs** -/
theorem hty_flat : ∀ v : ExprSpec.V, flatV v = true →
    HasTy (fragTab ph) NanoLDen.eqs [] (GenR.encV encBuf v) (trS (valSh v))
  | .p a b, h => by
    simp only [flatV, Bool.and_eq_true] at h
    have ha := hty_leaf ph a h.1
    have hb := hty_leaf ph b h.2
    have hA := hty_sh ph (valSh a) (valSh_np a h.1)
    have hB := hty_sh ph (valSh b) (valSh_np b h.2)
    show HasTy _ _ _ (apps (.const (nm2 "Prod" "mk") [.zero, .zero]) [trS (valSh a), trS (valSh b),
      GenR.encV encBuf a, GenR.encV encBuf b]) (trS (.p (valSh a) (valSh b)))
    rw [trS_p]
    refine head' ph (n := nm2 "Prod" "mk") (h := prodMkH) (fragTab_pre ph (by decide +kernel)) rfl
      (.cons (by show HasTy _ _ _ _ (substB [] (inst [nm "u", nm "v"] [.zero, .zero] (.sort (.succ pU)))); rw [i_su]; exact hA)
        (.cons (by show HasTy _ _ _ _ (substB [_] (inst [nm "u", nm "v"] [.zero, .zero] (.sort (.succ pV)))); rw [i_sv]; exact hB)
          (.cons (by show HasTy _ _ _ _ (substB [_, _] (inst [nm "u", nm "v"] [.zero, .zero] (.bvar 1))); rw [i_b1]; exact ha)
            (.cons (by show HasTy _ _ _ _ (substB [_, _, _] (inst [nm "u", nm "v"] [.zero, .zero] (.bvar 1))); rw [i_b1]; exact hb) .nil))))
      ?_
    show substB _ (inst [nm "u", nm "v"] [.zero, .zero] (Engine.apps prodC [.bvar 3, .bvar 2])) = _
    rw [i_prod]; rfl
  | .w x, _ => hty_leaf ph (.w x) rfl
  | .n k, _ => hty_leaf ph (.n k) rfl
  | .l bs, _ => hty_leaf ph (.l bs) rfl
  | .b ws, _ => hty_leaf ph (.b ws) rfl
end

end Bridge.Gen
