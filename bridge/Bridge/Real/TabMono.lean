/- Bridge.Real.TabMono: the engine's judgments are monotone in the head table (a program's table extends the
prelude's, so the library's conversions on closed encodings carry over). -/
import Bridge.Real.Conv

namespace Bridge.Real.TabMono
open ConLeche Bridge Bridge.Real Bridge.Real.Engine

section
variable {tab tab' : Tab} {eqs eqs' : List (Expr × Expr)} (h : ∀ n hd, tab n = some hd → tab' n = some hd)
  (he : ∀ p ∈ eqs, p ∈ eqs')
include h he

mutual
theorem hasTy_mono2 : ∀ {Γ : List Expr} {e T : Expr}, HasTy tab eqs Γ e T → HasTy tab' eqs' Γ e T
  | _, _, _, .sort => .sort
  | _, _, _, .conv h1 hp => .conv (hasTy_mono2 h1) (he _ hp)
  | _, _, _, .bvar hi => .bvar hi
  | _, _, _, .lit => .lit
  | _, _, _, .head htn hus ha => .head (h _ _ htn) hus (argsTy_mono2 ha)
  | _, _, _, .pi h1 h2 h3 => .pi (hasTy_mono2 h1) (hasTy_mono2 h2) h3
  | _, _, _, .lam h1 h1' h2 h3 h4 h5 => .lam (hasTy_mono2 h1) (hasTy_mono2 h1') h2 h3 h4 (hasTy_mono2 h5)
  | _, _, _, .app h1 h2 h3 => .app (hasTy_mono2 h1) (hasTy_mono2 h2) h3
theorem argsTy_mono2 : ∀ {Γ : List Expr} {ps : List Name} {us : List Level} {Ts as done : List Expr},
    ArgsTy tab eqs Γ ps us Ts as done → ArgsTy tab' eqs' Γ ps us Ts as done
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons h1 h2 => .cons (hasTy_mono2 h1) (argsTy_mono2 h2)
end

theorem argsC_mono2 : ∀ {Γ Ts as : List Expr}, ArgsC tab eqs Γ Ts as → ArgsC tab' eqs' Γ Ts as
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (hasTy_mono2 h he h1) (argsC_mono2 h2)

mutual
theorem conv_mono2 {thms : List Thm} {Γ : List Expr} : ∀ {a b T : Expr},
    Conv tab eqs thms Γ a b T → Conv tab' eqs' thms Γ a b T
  | _, _, _, .refl h1 => .refl (hasTy_mono2 h he h1)
  | _, _, _, .symm c => .symm (conv_mono2 c)
  | _, _, _, .trans c1 c2 => .trans (conv_mono2 c1) (conv_mono2 c2)
  | _, _, _, .cong h1 cl => .cong (hasTy_mono2 h he h1) (convL_mono2 cl)
  | _, _, _, .litS => .litS
  | _, _, _, .lit0 => .lit0
  | _, _, _, .inst hm ha => .inst hm (argsC_mono2 h he ha)
  | _, _, _, .beta c ha hb h0 => .beta (conv_mono2 c) (hasTy_mono2 h he ha) hb h0
theorem convL_mono2 {thms : List Thm} {Γ : List Expr} : ∀ {as bs Ts : List Expr},
    ConvL tab eqs thms Γ as bs Ts → ConvL tab' eqs' thms Γ as bs Ts
  | _, _, _, .nil => .nil
  | _, _, _, .cons c cl => .cons (conv_mono2 c) (convL_mono2 cl)
end
end

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} (h : ∀ n hd, tab n = some hd → tab' n = some hd)
include h
theorem hasTy_mono {Γ : List Expr} {e T : Expr} (d : HasTy tab eqs Γ e T) : HasTy tab' eqs Γ e T :=
  hasTy_mono2 h (fun _ hp => hp) d
theorem conv_mono {thms : List Thm} {Γ : List Expr} {a b T : Expr} (c : Conv tab eqs thms Γ a b T) :
    Conv tab' eqs thms Γ a b T := conv_mono2 h (fun _ hp => hp) c
end

/-- `tab'` extends `tab` -/
def TabExt (tab tab' : Tab) : Prop := ∀ n h, tab n = some h → tab' n = some h

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_ext (hx : TabExt tab tab') :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → infer tab' eqs Γ k e = some T
  | 0, _, _, h => by simp [infer] at h
  | k + 1, e, T, h => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            rw [hx n hd htn]; dsimp only
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_ext hx k _ _ _ _ _ hc.2)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_ext (hx : TabExt tab tab') :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_ext hx k ps us Ts as (a :: done) h.2⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_ext hx k a Ta hTa]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h | _ + 1, _, _, _ :: _, [], _, h => by simp [chkArgs] at h
end
end

end Bridge.Real.TabMono
