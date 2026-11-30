/- Bridge.Close.LoopAuxIte: `AuxIte` from the shape check `xsh` (and the loop arms of a checked program). -/
import Bridge.Gen.Frag
import Bridge.Gen.XshOk
import Bridge.GenIte

namespace Bridge.Close.GF
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.GenR

def AuxIte (sig : String → Option (List Sh × Sh)) (kf : Nat) : Nat → List Sh → X → Prop
  | i, Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => (∃ sb, xsh sig kf (sv :: Γ) b = some sb) ∧ AuxIte sig kf (i + 1 + size t) Γ v ∧
        AuxIte sig kf (i + 1 + size t + size v) (sv :: Γ) b
    | none => True
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => AuxIte sig kf (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ∧
            AuxIte sig kf (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body
      | none => True
    | _ => True
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    (∃ s, xsh sig kf Γ t = some s) ∧
    AuxIte sig kf (i + 4 + size (.app (.c "ite" ls) T)) Γ c ∧
      AuxIte sig kf (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t ∧
      AuxIte sig kf (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f
  | i, Γ, .app f a => AuxIte sig kf (i + 1) Γ f ∧ AuxIte sig kf (i + 1 + size f) Γ a
  | _, _, _ => True

/-- `AuxIte` at every preorder index -/
def AI (sig : String → Option (List Sh × Sh)) (kf : Nat) (Γ : List Sh) (x : X) : Prop :=
  ∀ i, AuxIte sig kf i Γ x

/-- the head constant's name of an application spine -/
def hdn : X → String
  | .c n _ => n
  | .app f _ => hdn f
  | _ => ""

theorem hdn_apps : ∀ (as : List X) (f : X), hdn (ExprSpec.apps f as) = hdn f
  | [], _ => rfl
  | a :: as, f => by
    have := hdn_apps as (.app f a)
    simpa [ExprSpec.apps, hdn] using this

section
variable {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh}

theorem AI_c (n : String) (ls : List Nat) : AI sig kf Γ (.c n ls) := fun i => by simp [AuxIte]
theorem AI_nat (k : Nat) : AI sig kf Γ (.nat k) := fun i => by simp [AuxIte]
theorem AI_bv (k : Nat) : AI sig kf Γ (.bv k) := fun i => by simp [AuxIte]

theorem AI_app {f a : X} (hf : AI sig kf Γ f) (ha : AI sig kf Γ a) (h1 : hdn f ≠ "ite")
    (h2 : hdn f ≠ "Prod.casesOn") : AI sig kf Γ (.app f a) := by
  intro i
  rw [AuxIte.eq_4 sig kf i Γ f a ?_ ?_]
  · exact ⟨hf _, ha _⟩
  · intro ls A B Mo v T1 T2 body h _; subst h; simp [hdn] at h2
  · intro ls T c dd t h; subst h; simp [hdn] at h1

theorem AI_apps : ∀ (as : List X) (f : X), hdn f ≠ "ite" → hdn f ≠ "Prod.casesOn" → AI sig kf Γ f →
    (∀ a ∈ as, AI sig kf Γ a) → AI sig kf Γ (ExprSpec.apps f as)
  | [], f, _, _, hf, _ => hf
  | a :: as, f, h1, h2, hf, ha =>
    AI_apps as (.app f a) (by simpa [hdn] using h1) (by simpa [hdn] using h2)
      (AI_app hf (ha a (by simp)) h1 h2) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

end

/-- terms with no `lt`, no `ite` / `Prod.casesOn` constant -/
def plain : X → Bool
  | .c n _ => n != "ite" && n != "Prod.casesOn"
  | .nat _ => true
  | .bv _ => true
  | .app f a => plain f && plain a
  | _ => false

theorem plain_hdn : ∀ {x : X}, plain x = true → hdn x ≠ "ite" ∧ hdn x ≠ "Prod.casesOn"
  | .c n _, h => by simpa [plain, hdn] using h
  | .nat _, _ => by simp [hdn]
  | .bv _, _ => by simp [hdn]
  | .app f a, h => by
    simp only [plain, Bool.and_eq_true] at h
    simpa [hdn] using plain_hdn h.1
  | .lam _ _, h | .pi _ _, h | .lt _ _ _ _, h => by simp [plain] at h

theorem AI_plain {sig : String → Option (List Sh × Sh)} {kf : Nat} {Γ : List Sh} :
    ∀ {x : X}, plain x = true → AI sig kf Γ x
  | .c n ls, _ => AI_c n ls
  | .nat k, _ => AI_nat k
  | .bv k, _ => AI_bv k
  | .app f a, h => by
    simp only [plain, Bool.and_eq_true] at h
    exact AI_app (AI_plain h.1) (AI_plain h.2) (plain_hdn h.1).1 (plain_hdn h.1).2
  | .lam _ _, h | .pi _ _, h | .lt _ _ _ _, h => by simp [plain] at h

theorem plain_apps : ∀ (as : List X) (f : X), plain f = true → (∀ a ∈ as, plain a = true) →
    plain (ExprSpec.apps f as) = true
  | [], f, h, _ => h
  | a :: as, f, h, ha =>
    plain_apps as (.app f a) (by simp [plain, h, ha a (by simp)]) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem plain_shTy : ∀ s : Sh, plain (shTy s) = true
  | .uw => by decide
  | .bf => by decide
  | .ls => by decide
  | .nt => by decide
  | .p a b => by
    simp only [shTy]
    exact plain_apps _ _ (by decide) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact plain_shTy _)

open Bridge.Real.NanoTiny (spine_c)

theorem aux_core {sig : String → Option (List Sh × Sh)} (hI : sig "ite" = none) (hC : sig "Prod.casesOn" = none)
    {k kf : Nat} (hk : k ≤ kf)
    (IH : ∀ Γ x s, xsh sig k Γ x = some s → noNC x = true → AI sig kf Γ x)
    (Γ : List Sh) (n : String) (ls : List Nat) (as : List X) (s : Sh)
    (hx : xshApp sig (xsh sig k) Γ (ExprSpec.apps (.c n ls) as) = some s)
    (hn : noNC (ExprSpec.apps (.c n ls) as) = true) : AI sig kf Γ (ExprSpec.apps (.c n ls) as) := by
  unfold xshApp at hx
  rw [spine_c] at hx
  split at hx
  all_goals (trace_state; sorry)

end Bridge.Close.GF
