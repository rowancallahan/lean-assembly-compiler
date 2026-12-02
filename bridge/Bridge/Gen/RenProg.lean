/- Bridge.Gen.RenProg: the program checks survive `renameProg`. -/
import Bridge.Real.VType
import Bridge.Close.Rename
import Bridge.GenNorm
import Bridge.GenR
import Bridge.GenCases
import Bridge.GenScope
import Bridge.GenMain
import Bridge.Gen.Frag
import Bridge.Gen.ProgAll
import Bridge.Gen.MainSig

namespace Bridge.Gen.RenProg
open ConLeche Bridge Bridge.Real
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Close (renX renN renDom renameProg)

section ren
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false)
include hD

theorem renN_res {n : String} (hn : reserved n = true) : renN D n = n := by
  have : D.contains n = false := by
    rcases hc : D.contains n with _ | _
    · rfl
    · have := hD n (List.contains_iff_mem.mp hc); rw [hn] at this; cases this
  exact Bridge.Close.renN_of_not this

theorem renX_c {n : String} {ls : List Nat} (hn : reserved n = true) : renX D (.c n ls) = .c n ls := by
  simp [renX, renN_res hD hn]

theorem renX_shTy : ∀ s : Sh, renX D (shTy s) = shTy s
  | .uw => renX_c hD (by decide)
  | .nt => renX_c hD (by decide)
  | .bf => renX_c hD (by decide)
  | .ls => by simp [shTy, renX, renN_res hD (n := "List") (by decide), renN_res hD (n := "UInt8") (by decide)]
  | .p a b => by
    simp [shTy, ExprSpec.apps, renX, renN_res hD (n := "Prod") (by decide), renX_shTy a, renX_shTy b]

end ren

theorem spine_renX (D : List String) : ∀ e : X,
    ExprSpec.spine (renX D e) = (renX D (ExprSpec.spine e).1, (ExprSpec.spine e).2.map (renX D))
  | .app f a => by
    have := spine_renX D f
    simp only [renX, ExprSpec.spine]
    rcases hs : ExprSpec.spine f with ⟨h, as⟩
    rw [hs] at this
    simp only [Prod.mk.injEq] at this
    simp [this]
  | .c _ _ | .bv _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ | .nat _ => rfl

theorem renX_apps' (D : List String) (n : String) (ls : List Nat) (as : List X) :
    renX D (apps (.c n ls) as) = apps (.c (renN D n) ls) (as.map (renX D)) := by
  rw [Bridge.Close.renX_apps]; rfl

theorem mapM_ren {D : List String} {rec rec' : List Sh → X → Option Sh}
    (h : ∀ Γ e s, rec Γ e = some s → rec' Γ (renX D e) = some s) (Γ : List Sh) :
    ∀ {as : List X} {ss : List Sh}, as.mapM (rec Γ) = some ss → (as.map (renX D)).mapM (rec' Γ) = some ss
  | [], ss, hx => hx
  | a :: as, ss, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.map_cons] at hx ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := hx
    exact ⟨s, h _ _ _ hs, ss', mapM_ren h Γ hss, rfl⟩

/-- the generic arm of `xshApp` -/
theorem xshApp_gen {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {ls : List Nat} {as : List X} (hn : n ∉ resNames) :
    xshApp sig rec Γ (apps (.c n ls) as) = if ls = [] then
        (match sig n with
        | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
        | none => match primSig n with
          | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
          | none => none) else none := by
  have hb : n ∉ VType.binNames := fun h => hn (by simp [resNames, h])
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c]
  split
  all_goals first
    | (exfalso; simp_all [resNames, VType.binNames]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  simp only [binInst_none hb]
  rfl


theorem apps_append_one (f : X) (as : List X) (a : X) : apps f (as ++ [a]) = .app (apps f as) a := by
  induction as generalizing f with
  | nil => rfl
  | cons b as ih => exact ih (.app f b)

theorem apps_spine : ∀ e : X, apps (ExprSpec.spine e).1 (ExprSpec.spine e).2 = e
  | .app f a => by
    have := apps_spine f
    simp only [ExprSpec.spine]
    rcases hs : ExprSpec.spine f with ⟨h, as⟩
    rw [hs] at this
    simp only at this ⊢
    rw [apps_append_one, this]
  | .c _ _ | .bv _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ | .nat _ => rfl

theorem binInst_mem {n : String} {p : String × String} (h : binInst n = some p) : n ∈ VType.binNames := by
  unfold binInst at h; split at h <;> simp_all [VType.binNames]

theorem binInst_res {n : String} {i j : String} (h : binInst n = some (i, j)) :
    reserved i = true ∧ reserved j = true := by
  unfold binInst at h
  split at h <;> (cases h <;> exact ⟨by decide, by decide⟩)

theorem bin_res {n : String} (h : n ∈ VType.binNames) : reserved n = true := by
  simp only [VType.binNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prim_res {n : String} (h : VType.primSig n ≠ none) : reserved n = true := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have := primSig_names hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- the six special heads -/
def spec6 : List String := ["OfNat.ofNat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil"]

/-- the generic arm of `xshApp` -/
theorem xshApp_gen' {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {ls : List Nat} {as : List X} (hn : n ∉ spec6) :
    xshApp sig rec Γ (apps (.c n ls) as) = match binInst n with
      | some (i, j) =>
        match as with
        | [t1, t2, t3, inst, a, b] =>
          if ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = apps (X.c i [0]) [U, X.c j []] ∧
              rec Γ a = some Sh.uw ∧ rec Γ b = some Sh.uw then some Sh.uw else none
        | _ => none
      | none =>
        if ls = [] then
          match sig n with
          | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
          | none => match VType.primSig n with
            | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
            | none => none
        else none := by
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c]
  split
  all_goals first
    | (exfalso; simp_all [spec6]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  rfl

theorem renX_apps_fix {D : List String} (hD : ∀ n ∈ D, reserved n = false) {n : String} {ls : List Nat}
    {as : List X} (hn : reserved n = true) (has : ∀ a ∈ as, renX D a = a) :
    renX D (apps (.c n ls) as) = apps (.c n ls) as := by
  rw [renX_apps', renN_res hD hn, List.map_congr_left has, List.map_id']

theorem decHead_ren {D : List String} {d : X} {r : String} (hr : renN D r = r) (hne : r ≠ "")
    (h : decHead d = r) : decHead (renX D d) = r := by
  unfold decHead at h ⊢
  rw [spine_renX]
  generalize ExprSpec.spine d = sp at h ⊢
  obtain ⟨hd, as⟩ := sp
  dsimp only at h ⊢
  split at h
  · rename_i n heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    subst h
    simp only [renX, List.map_cons, List.map_nil]
    rw [hr]
  · exact absurd h.symm hne

theorem renX_U {D : List String} (hD : ∀ n ∈ D, reserved n = false) : renX D U = U :=
  renX_c hD (by decide)

theorem renN_B {D : List String} (hB : "instDecidableEqBool" ∉ D) :
    renN D "instDecidableEqBool" = "instDecidableEqBool" :=
  Bridge.Close.renN_of_not (by simpa using hB)

theorem iteCond_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {r r' : X → Option Sh}
    (h : ∀ e s, r e = some s → r' (renX D e) = some s) {c d : X} (hc : iteCond r c d = true) :
    iteCond r' (renX D c) (renX D d) = true := by
  unfold iteCond at hc ⊢
  rw [spine_renX]
  generalize ExprSpec.spine c = sp at hc ⊢
  obtain ⟨hd, as⟩ := sp
  dsimp only at hc ⊢
  split at hc
  · rename_i ls T I a b heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [renX, renN_res hD (n := "LT.lt") (by decide), List.map_cons, List.map_nil]
    simp only [decide_eq_true_eq] at hc ⊢
    rcases hc with ⟨h1, rfl, rfl, h4, h5, h6⟩ | ⟨h1, rfl, rfl, h4, h5, h6⟩
    · exact .inl ⟨h1, renX_U hD, renX_c hD (by decide), decHead_ren (renN_res hD (by decide)) (by decide) h4,
        h _ _ h5, h _ _ h6⟩
    · exact .inr ⟨h1, renX_c hD (by decide), renX_c hD (by decide),
        decHead_ren (renN_res hD (by decide)) (by decide) h4, h _ _ h5, h _ _ h6⟩
  · rename_i ls Bo q tt heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [renX, renN_res hD (n := "Eq") (by decide), List.map_cons, List.map_nil]
    rw [spine_renX]
    generalize ExprSpec.spine q = sp' at hc ⊢
    obtain ⟨hd', as'⟩ := sp'
    dsimp only at hc ⊢
    split at hc
    · rename_i ls' T I a b heq'
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl⟩ := heq'
      simp only [renX, renN_res hD (n := "BEq.beq") (by decide), List.map_cons, List.map_nil]
      simp only [decide_eq_true_eq] at hc ⊢
      obtain ⟨h1, rfl, rfl, h4, h5, hc⟩ := hc
      refine ⟨h1, renX_c hD (by decide), renX_c hD (by decide), h4, decHead_ren (renN_B hB) (by decide) h5, ?_⟩
      rcases hc with ⟨rfl, rfl, g3, g4⟩ | ⟨rfl, rfl, g3, g4⟩
      · refine .inl ⟨renX_U hD, ?_, h _ _ g3, h _ _ g4⟩
        simp [beqInstU, ExprSpec.apps, renX, renX_U hD,
          renN_res hD (n := "Std.PreorderPackage.toBEq") (by decide),
          renN_res hD (n := "Std.LinearPreorderPackage.toPreorderPackage") (by decide),
          renN_res hD (n := "Std.LinearOrderPackage.toLinearPreorderPackage") (by decide),
          renN_res hD (n := "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64") (by decide)]
      · refine .inr ⟨renX_c hD (by decide), ?_, h _ _ g3, h _ _ g4⟩
        exact renX_apps_fix hD (by decide) (by simp [renX_c hD (n := "Nat") (by decide),
          renX_c hD (n := "instDecidableEqNat") (by decide)])
    · cases hc
  · cases hc

theorem bin_not_spec6 {n : String} (h : n ∈ VType.binNames) : n ∉ spec6 := by
  revert n; decide

theorem prim_not_spec6 {n : String} (h : VType.primSig n ≠ none) : n ∉ spec6 := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have := primSig_names hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem spec6_res {n : String} (h : n ∈ spec6) : n ∈ resNames := by
  simp only [resNames, List.mem_append]; exact .inl (by simp only [spec6] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact h)

theorem xshApp_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {sig sig' : String → Option (List Sh × Sh)}
    (hsig : ∀ n p, sig n = some p → sig' (renN D n) = some p ∧ renN D n ∉ resNames)
    (hpr : ∀ n, VType.primSig n ≠ none → sig n = none → sig' n = none)
    {rec rec' : List Sh → X → Option Sh} (h : ∀ Γ e s, rec Γ e = some s → rec' Γ (renX D e) = some s)
    {Γ : List Sh} {e : X} {s : Sh} (hx : xshApp sig rec Γ e = some s) :
    xshApp sig' rec' Γ (renX D e) = some s := by
  have he := apps_spine e
  unfold xshApp at hx
  generalize hsp : ExprSpec.spine e = sp at hx he
  obtain ⟨hd, as⟩ := sp
  dsimp only at hx he
  subst he
  split at hx
  · rename_i _ ls k i heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "OfNat.ofNat" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX,
      renN_res hD (n := "UInt64") (by decide)]
    by_cases hc : ls = [0] ∧ i = (X.c "UInt64.instOfNat" []).app (X.nat k) ∧ k < 18446744073709551616
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl, h3⟩ := hc
      simpa [renX, renN_res hD (n := "UInt64.instOfNat") (by decide), h1, h3] using hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls k i heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "OfNat.ofNat" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX,
      renN_res hD (n := "Nat") (by decide)]
    by_cases hc : ls = [0] ∧ i = (X.c "instOfNatNat" []).app (X.nat k)
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl⟩ := hc
      simpa [renX, renN_res hD (n := "instOfNatNat") (by decide), h1] using hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls T c d t f heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "ite" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil]
    rcases hta : rec Γ t with _ | a <;> rcases hfb : rec Γ f with _ | b <;> rw [hta, hfb] at hx <;>
      simp only at hx <;> try (cases hx; done)
    rw [h _ _ _ hta, h _ _ _ hfb]
    simp only
    by_cases hc : a = b ∧ ls = [1] ∧ T = shTy a ∧ flatSh a = true ∧ iteCond (rec Γ) c d = true
    · rw [if_pos hc] at hx
      obtain ⟨h1, h2, rfl, h4, h5⟩ := hc
      rw [if_pos ⟨h1, h2, renX_shTy hD a, h4, iteCond_ren hD hB (h Γ) h5⟩]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls A B a b heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "Prod.mk" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil]
    rcases hta : rec Γ a with _ | sa <;> rcases hfb : rec Γ b with _ | sb <;> rw [hta, hfb] at hx <;>
      simp only at hx <;> try (cases hx; done)
    rw [h _ _ _ hta, h _ _ _ hfb]
    simp only
    by_cases hc : ls = [0, 0] ∧ A = shTy sa ∧ B = shTy sb ∧ flatSh sa = true ∧ flatSh sb = true
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl, rfl, h4, h5⟩ := hc
      rw [if_pos ⟨h1, renX_shTy hD sa, renX_shTy hD sb, h4, h5⟩]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls A B hh v T1 T2 body heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "Prod.casesOn" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX]
    rcases hv : rec Γ v with _ | sv <;> rw [hv] at hx
    · simp at hx
    rcases sv with _ | _ | _ | _ | ⟨l, r⟩ <;> try (simp at hx; done)
    rw [h _ _ _ hv]
    simp only at hx ⊢
    by_cases hc : A = shTy l ∧ B = shTy r ∧ T1 = shTy l ∧ T2 = shTy r
    · rw [if_pos hc] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      rw [if_pos ⟨renX_shTy hD l, renX_shTy hD r, renX_shTy hD l, renX_shTy hD r⟩]
      exact h _ _ _ hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls hh i z T body heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "Nat.casesOn" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX]
    rcases hza : rec Γ z with _ | a <;> rcases hsb : rec (Sh.nt :: Γ) body with _ | b <;> rw [hza, hsb] at hx <;>
      simp only at hx <;> try (cases hx; done)
    rw [h _ _ _ hza, h _ _ _ hsb]
    simp only
    by_cases hc : a = b
    · rw [if_pos hc] at hx; rw [if_pos hc]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls T heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "List.nil" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil]
    by_cases hc : ls = [0] ∧ T = X.c "UInt8" []
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl⟩ := hc
      simpa [renX, renN_res hD (n := "UInt8") (by decide), h1] using hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ n ls as' _ _ _ _ _ _ _ heq
    simp only [Prod.mk.injEq, X.c.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    rw [renX_apps']
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i, j⟩ := q
      have hnb := binInst_mem hbi
      have hrn : renN D n = n := renN_res hD (bin_res hnb)
      have hij := binInst_res hbi
      rw [hrn, xshApp_gen' (bin_not_spec6 hnb), hbi]
      rw [hbi] at hx
      dsimp only at hx ⊢
      rcases as with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨inst, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        (try (dsimp only at hx; cases hx; done))
      dsimp only at hx ⊢
      by_cases hc : ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = apps (X.c i [0]) [U, X.c j []] ∧
          rec Γ a = some Sh.uw ∧ rec Γ b = some Sh.uw
      · rw [if_pos hc] at hx
        obtain ⟨h1, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
        simp only [List.map_cons, List.map_nil]
        rw [if_pos ⟨h1, renX_U hD, renX_U hD, renX_U hD,
          renX_apps_fix hD hij.1 (fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact renX_U hD
            · exact renX_c hD hij.2), h _ _ _ ha, h _ _ _ hb⟩]
        exact hx
      · rw [if_neg hc] at hx; cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      by_cases hl : ls = []
      · rw [if_pos hl] at hx
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          obtain ⟨hs', hm⟩ := hsig n _ hs
          rw [hs] at hx; dsimp only at hx
          have hm6 : renN D n ∉ spec6 := fun h6 => hm (spec6_res h6)
          have hnb : renN D n ∉ VType.binNames := fun hb => hm (by simp [resNames, hb])
          rw [xshApp_gen' hm6, binInst_none hnb]; dsimp only
          rw [if_pos hl, hs']; dsimp only
          by_cases hmm : as.mapM (rec Γ) = some ps
          · rw [if_pos hmm] at hx; rw [if_pos (mapM_ren h Γ hmm)]; exact hx
          · rw [if_neg hmm] at hx; cases hx
        | none =>
          rw [hs] at hx; dsimp only at hx
          cases hp : VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            have hne : VType.primSig n ≠ none := by rw [hp]; simp
            have hrn := renN_res hD (prim_res hne)
            rw [hp] at hx; dsimp only at hx
            rw [hrn, xshApp_gen' (prim_not_spec6 hne), hbi]; dsimp only
            rw [if_pos hl, hpr n hne hs]; dsimp only; rw [hp]; dsimp only
            by_cases hmm : as.mapM (rec Γ) = some ps
            · rw [if_pos hmm] at hx; rw [if_pos (mapM_ren h Γ hmm)]; exact hx
            · rw [if_neg hmm] at hx; cases hx
          | none => rw [hp] at hx; cases hx
      · rw [if_neg hl] at hx; cases hx
  · cases hx

theorem xsh_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {sig sig' : String → Option (List Sh × Sh)}
    (hsig : ∀ n p, sig n = some p → sig' (renN D n) = some p ∧ renN D n ∉ resNames)
    (hpr : ∀ n, VType.primSig n ≠ none → sig n = none → sig' n = none) :
    ∀ (k : Nat) (Γ : List Sh) (x : X) (s : Sh), xsh sig k Γ x = some s → xsh sig' k Γ (renX D x) = some s
  | 0, _, _, _, hx => by simp [xsh] at hx
  | k + 1, Γ, .bv i, s, hx => hx
  | k + 1, Γ, .lt nd t v b, s, hx => by
    show xsh sig' (k + 1) Γ (.lt nd (renX D t) (renX D v) (renX D b)) = _
    simp only [xsh] at hx ⊢
    split at hx
    · rename_i sv hv
      rw [xsh_ren hD hB hsig hpr k Γ v sv hv]
      split at hx
      · rename_i ht
        simp only [ht, renX_shTy hD, ite_true]
        exact xsh_ren hD hB hsig hpr k _ b s hx
      · cases hx
    · cases hx
  | k + 1, Γ, .c n ls, s, hx => by
    show xsh sig' (k + 1) Γ (.c (renN D n) ls) = _
    simp only [xsh] at hx ⊢
    exact xshApp_ren hD hB hsig hpr (fun Γ e s h => xsh_ren hD hB hsig hpr k Γ e s h) hx
  | k + 1, Γ, .app f a, s, hx => by
    show xsh sig' (k + 1) Γ (.app (renX D f) (renX D a)) = _
    simp only [xsh] at hx ⊢
    exact xshApp_ren hD hB hsig hpr (fun Γ e s h => xsh_ren hD hB hsig hpr k Γ e s h) hx
  | k + 1, Γ, .lam _ _, s, hx | k + 1, Γ, .pi _ _, s, hx | k + 1, Γ, .nat _, s, hx => by simp [xsh] at hx

/-! ## the program level -/

/-- the renamed names: `m` stays, every other def moves under `nanoProg.` -/
def renS (n : String) : String := if n = "m" then n else "nanoProg." ++ n

theorem renN_casesOn {D : List String} {n : String} (h : renN D n = "Nat.casesOn") : n = "Nat.casesOn" := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
  · exact h

theorem noNC_renX {D : List String} : ∀ x : X, noNC x = true → noNC (renX D x) = true
  | .c n _, h => by
    simp only [noNC, renX, outside, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h ⊢
    exact fun e => h (renN_casesOn e)
  | .app f a, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX f h.1, noNC_renX a h.2⟩
  | .lam t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .pi t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .lt _ t v b, h => by
    simp only [noNC, renX, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noNC_renX t h.1.1, noNC_renX v h.1.2⟩, noNC_renX b h.2⟩
  | .bv _, _ | .nat _, _ => rfl

theorem shOf_eq : ∀ (x : X) (s : Sh), sigTy.shOf x = some s → x = shTy s
  | x, s, h => by
    by_cases hp : ∃ a b, x = .app (.app (.c "Prod" [0, 0]) a) b
    · obtain ⟨a, b, hx⟩ := hp
      rw [hx]
      rw [hx] at h
      simp only [sigTy.shOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨sa, ha, sb, hb, rfl⟩ := h
      have := shOf_eq a sa ha
      have := shOf_eq b sb hb
      simp only [shTy, ExprSpec.apps, *]
      rfl
    · unfold sigTy.shOf at h
      split at h <;> first
        | (cases h; rfl)
        | (exact absurd ⟨_, _, rfl⟩ hp)
        | (cases h)
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem shOf_shTy : ∀ s : Sh, sigTy.shOf (shTy s) = some s
  | .uw | .nt | .bf | .ls => rfl
  | .p a b => by
    show sigTy.shOf (.app (.app (.c "Prod" [0, 0]) (shTy a)) (shTy b)) = _
    simp only [sigTy.shOf, shOf_shTy a, shOf_shTy b]
    rfl

theorem sigTy_shTy (s : Sh) : sigTy (shTy s) = some ([], s) := by
  cases s with
  | p a b =>
    show sigTy (.app (.app (.c "Prod" [0, 0]) (shTy a)) (shTy b)) = _
    simp only [sigTy, Functor.map, Option.map]
    rw [show sigTy.shOf (.app (.app (.c "Prod" [0, 0]) (shTy a)) (shTy b)) = some (.p a b) from
      shOf_shTy (.p a b)]
  | _ => rfl

theorem sigTy_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (x : X) :
    ∀ (p : List Sh × Sh), sigTy x = some p → sigTy (renX D x) = some p := by
  induction x with
  | pi a r iha ihr =>
    intro p h
    simp only [sigTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, ⟨ps, res⟩, hr, hp⟩ := h
    subst hp
    have ha := shOf_eq a s hs
    subst ha
    have := ihr _ hr
    show sigTy (.pi (renX D (shTy s)) (renX D r)) = _
    rw [renX_shTy hD]
    simp only [sigTy, hs, this]
    rfl
  | _ =>
    all_goals
      intro p h
      simp only [sigTy, Functor.map, Option.map] at h
      split at h
      · rename_i s hs
        cases h
        rw [shOf_eq _ _ hs, renX_shTy hD]
        exact sigTy_shTy s
      · cases h

section prog
open Bridge.Close (renN_inj lookup_map_inj lookup_some_mem renX_mainX strip_renX)

theorem nano_head (s : String) : ("nanoProg." ++ s).toList.head? = some 'n' := by
  simp [String.toList_append]

theorem resNames_res : ∀ n ∈ resNames, reserved n = true := by decide
theorem resNames_head : ∀ n ∈ resNames, n.toList.head? ≠ some 'n' := by decide
theorem prim_head {n : String} (h : VType.primSig n ≠ none) : n.toList.head? ≠ some 'n' := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have := primSig_names hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem renN_cases (D : List String) (n : String) : renN D n = n ∨ renN D n = "nanoProg." ++ n := by
  unfold renN; split <;> simp

/-- (1) the renamed program's names -/
theorem renameProg_names (o : List (String × X × X)) :
    (renameProg o).map (·.1) = (o.map (·.1)).map renS := by
  simp only [renameProg, List.map_map]
  refine List.map_congr_left fun e he => ?_
  show renN (renDom o) e.1 = renS e.1
  unfold renS
  by_cases h : e.1 = "m"
  · rw [if_pos h]
    refine Bridge.Close.renN_of_not ?_
    cases hc : (renDom o).contains e.1
    · rfl
    · have := List.mem_filter.1 (List.contains_iff_mem.1 hc); simp [h] at this
  · rw [if_neg h]
    have hc : (renDom o).contains e.1 = true :=
      List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨e, he, rfl⟩, by simpa using h⟩)
    unfold renN
    rw [if_pos hc]

section
variable {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false)
include hres

theorem hD_of : ∀ n ∈ renDom o, reserved n = false := fun n hn => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
  exact hres e he

theorem keys_head {m : String} (hm : m ∈ (renameProg o).map (·.1)) :
    reserved m = false ∨ m.toList.head? = some 'n' := by
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hm
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 (show e' ∈ o.map _ from he')
  show reserved (renN (renDom o) e0.1) = false ∨ (renN (renDom o) e0.1).toList.head? = some 'n'
  rcases renN_cases (renDom o) e0.1 with h | h
  · rw [h]; exact .inl (hres e0 he0)
  · rw [h]; exact .inr (nano_head _)

theorem ren_lookup_none {n : String} (hn : reserved n = true) (hh : n.toList.head? ≠ some 'n') :
    (renameProg o).lookup n = none := by
  cases hl : (renameProg o).lookup n with
  | none => rfl
  | some p =>
    have hm := lookup_some_mem hl
    rcases keys_head hres hm with h | h
    · rw [hn] at h; cases h
    · exact absurd h hh

theorem sigOf_ren_none {n : String} (hn : reserved n = true) (hh : n.toList.head? ≠ some 'n') :
    sigOf (renameProg o) n = none := by
  simp [sigOf, ren_lookup_none hres hn hh]

/-- (4) -/
theorem sig_res_ren : sigOf (renameProg o) "Prod.casesOn" = none ∧ sigOf (renameProg o) "ite" = none :=
  ⟨sigOf_ren_none hres (by decide) (by decide), sigOf_ren_none hres (by decide) (by decide)⟩

theorem sigOf_ren {n : String} {p : List Sh × Sh} (h : sigOf o n = some p) :
    sigOf (renameProg o) (renN (renDom o) n) = some p ∧ renN (renDom o) n ∉ resNames := by
  unfold sigOf at h
  obtain ⟨⟨ty, v⟩, hl, hty⟩ := Option.bind_eq_some_iff.1 h
  have hn := lookup_some_mem hl
  refine ⟨?_, fun hm => ?_⟩
  · have := lookup_map_inj (renN (renDom o)) (fun p : X × X => (renX (renDom o) p.1, renX (renDom o) p.2)) o n
      (fun x hx hxe => renN_inj o hxe hx hn)
    have e : renameProg o = o.map fun e => (renN (renDom o) e.1, (fun p : X × X => (renX (renDom o) p.1,
      renX (renDom o) p.2)) e.2) := rfl
    simp only [sigOf]
    rw [e, this, hl]
    simp only [Option.map_some, Option.bind_some]
    exact sigTy_ren (hD_of hres) ty p hty
  · have hr := hres _ (Bridge.GenCases.lookup_mem hl)
    simp only at hr
    rcases renN_cases (renDom o) n with h' | h'
    · rw [h'] at hm; rw [resNames_res _ hm] at hr; cases hr
    · rw [h'] at hm; exact resNames_head _ hm (nano_head _)

theorem prim_ren {n : String} (hp : VType.primSig n ≠ none) (_ : sigOf o n = none) :
    sigOf (renameProg o) n = none :=
  sigOf_ren_none hres (prim_res hp) (prim_head hp)

theorem xsh_prog (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") (k : Nat) (Γ : List Sh) (x : X) (s : Sh)
    (h : xsh (sigOf o) k Γ x = some s) : xsh (sigOf (renameProg o)) k Γ (renX (renDom o) x) = some s :=
  xsh_ren (hD_of hres) (fun hm => by
      obtain ⟨e, he, h1⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
      exact hB e he h1) (fun n p hs => sigOf_ren hres hs) (fun n hp hs => prim_ren hres hp hs) k Γ x s h

theorem bodyOkB_ren (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") {kf : Nat} {d d' : Name} {ps : List Sh} {res : Sh}
    {b : X} (h : bodyOkB (sigOf o) kf d ps res b = true) :
    bodyOkB (sigOf (renameProg o)) kf d' ps res (renX (renDom o) b) = true := by
  unfold bodyOkB at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨noNC_renX b h1, xsh_prog hres hB _ _ _ _ h2⟩
  · right
    split at h
    · rename_i ls Mo fi z T s
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
      simp only [renX, renN_res (hD_of hres) (n := "Nat.casesOn") (by decide), Bool.and_eq_true, beq_iff_eq]
      have hz := xsh_prog hres hB _ _ _ _ h5
      have hs := xsh_prog hres hB _ _ _ _ h6
      have nz := noNC_renX (D := renDom o) z h3
      have ns := noNC_renX (D := renDom o) s h4
      refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, nz⟩, ns⟩, hz⟩, hs⟩, ?_⟩, ?_⟩
      · have := sc_N (sigOf (renameProg o)) ⟨(sig_res_ren hres).2, (sig_res_ren hres).1⟩ kf d'
          (loopZPos ls (renX (renDom o) Mo) fi) ps.reverse (renX (renDom o) z) res hz nz
        rwa [List.length_reverse] at this
      · have := sc_N (sigOf (renameProg o)) ⟨(sig_res_ren hres).2, (sig_res_ren hres).1⟩ kf d'
          (loopSPos ls (renX (renDom o) Mo) fi (renX (renDom o) z) (renX (renDom o) T)) (Sh.nt :: ps.reverse)
          (renX (renDom o) s) res hs ns
        simpa only [List.length_cons, List.length_reverse] using this
    · cases h

theorem entryOkB_ren (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") {kf : Nat} {e : String × X × X}
    (h : entryOkB (sigOf o) kf e = true) :
    entryOkB (sigOf (renameProg o)) kf (renN (renDom o) e.1, renX (renDom o) e.2.1, renX (renDom o) e.2.2) = true := by
  unfold entryOkB at h ⊢
  cases hs : sigTy e.2.1 with
  | none => rw [hs] at h; cases h
  | some q =>
    obtain ⟨ps, res⟩ := q
    rw [hs] at h
    simp only at h ⊢
    rw [sigTy_ren (hD_of hres) _ _ hs]
    simp only
    rw [strip_renX]
    cases hb : strip ps.length e.2.2 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨xsh_prog hres hB _ _ _ _ h.1, bodyOkB_ren hres hB h.2⟩

/-- (2) the program check survives the renaming.  `hB`: no def is called `instDecidableEqBool` (the one constant
the emitter's `==` conditions use that `reserved` does not list) -/
theorem progOkB_ren (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") {kf : Nat} (h : progOkB kf o = true) :
    progOkB kf (renameProg o) = true := by
  unfold progOkB at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact entryOkB_ren hres hB (h1 e0 he0)
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    show VType.primSig (renN (renDom o) e0.1) = none
    rcases renN_cases (renDom o) e0.1 with h' | h'
    · rw [h']; exact h2 e0 he0
    · rw [h']
      cases hp : VType.primSig ("nanoProg." ++ e0.1) with
      | none => rfl
      | some q => exact absurd (nano_head _) (prim_head (by rw [hp]; simp))
  · intro n hn
    have := ren_lookup_none hres (resNames_res n hn) (resNames_head n hn)
    simp [this]
  · have := xsh_prog hres hB _ _ _ _ h4
    rwa [renX_mainX o] at this

omit hres in
theorem sigTy_of_progOkB {kf : Nat} (h : progOkB kf o = true) : ∀ e ∈ o, sigTy e.2.1 ≠ none := by
  unfold progOkB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, _⟩, _⟩, _⟩ := h
  intro e he hn
  have := h1 e he
  unfold entryOkB at this
  rw [hn] at this
  cases this

/-- (3) -/
theorem sigFlatB_ren (hok : ∀ e ∈ o, sigTy e.2.1 ≠ none) (h : GenMain.sigFlatB o = true) :
    GenMain.sigFlatB (renameProg o) = true := by
  simp only [GenMain.sigFlatB, List.all_eq_true] at h ⊢
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  have := h e0 he0
  show (match sigTy (renX (renDom o) e0.2.1) with
    | some (ps, res) => ps.all flatSh && flatSh res
    | none => true) = true
  cases hs : sigTy e0.2.1 with
  | none => exact absurd hs (hok e0 he0)
  | some q => rw [hs] at this; rw [sigTy_ren (hD_of hres) _ _ hs]; exact this

omit hres in
theorem renN_m : renN (renDom o) "m" = "m" := by
  refine Bridge.Close.renN_of_not ?_
  cases hc : (renDom o).contains "m"
  · rfl
  · have := List.mem_filter.1 (List.contains_iff_mem.1 hc); simp at this

/-- (5) -/
theorem sigOf_m_ren {p : List Sh × Sh} (h : sigOf o "m" = some p) : sigOf (renameProg o) "m" = some p := by
  have := (sigOf_ren hres h).1
  rwa [renN_m] at this

end
end prog

/-! ## for programs the front end accepts -/

theorem emitXs_ren_prog {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ kf, progOkB kf (renameProg o) = true ∧ GenMain.sigFlatB (renameProg o) = true := by
  obtain ⟨-, hres⟩ := ProgAll.emitXs_names h
  have hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool" := fun e he hn => by
    have := hres e he; rw [hn] at this; exact absurd this (by decide)
  obtain ⟨kf, hp, hf⟩ := XshProg.progOk_emitXs h (MainSig.emitXs_main h)
  refine ⟨kf, progOkB_ren hres hB hp, sigFlatB_ren hres (fun e he hn => ?_) hf⟩
  exact sigTy_of_progOkB hp e he hn

theorem emitXs_sig_res_ren {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    sigOf (renameProg o) "Prod.casesOn" = none ∧ sigOf (renameProg o) "ite" = none :=
  sig_res_ren (ProgAll.emitXs_names h).2

theorem emitXs_main_ren {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    sigOf (renameProg o) "m" = some ([.ls], .ls) :=
  sigOf_m_ren (ProgAll.emitXs_names h).2 (MainSig.emitXs_main h)

end Bridge.Gen.RenProg
