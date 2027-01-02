/- Bridge.Common.Ren: facts about the renaming `Close.renX` / `Close.renN` (`Close/Rename.lean`) that need no program:
it commutes with `lift` / `inst` / `uses` / `dropHead`, it can be inverted on a constructor, and it fixes the reserved
names (so the shape types and `noNC`); and, at the end, that on a program's own names it is `Gen.renS`.
The one copy of each; `Gen/` and `Close/` both import this file. -/
import Bridge.Close.Rename
import Bridge.GenR
import Bridge.Gen.NamesOk

namespace Bridge.Close
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenR

/-! ## `renX` commutes with the term operations -/

theorem renX_lift (D : List String) (d : Nat) : ∀ (x : X) (k : Nat), renX D (X.lift d k x) = X.lift d k (renX D x)
  | .bv i, k => by simp [renX, X.lift]
  | .app f a, k => by simp [renX, X.lift, renX_lift D d f, renX_lift D d a]
  | .lam t b, k => by simp [renX, X.lift, renX_lift D d t, renX_lift D d b]
  | .pi t b, k => by simp [renX, X.lift, renX_lift D d t, renX_lift D d b]
  | .lt nd t w b, k => by simp [renX, X.lift, renX_lift D d t, renX_lift D d w, renX_lift D d b]
  | .c n ls, k => by simp [renX, X.lift]
  | .nat n, k => by simp [renX, X.lift]

theorem renX_inst (D : List String) (a : X) : ∀ (x : X) (k : Nat), renX D (X.inst a k x) = X.inst (renX D a) k (renX D x)
  | .bv i, k => by
    by_cases hi : i = k <;> by_cases hj : i < k <;> simp [renX, X.inst, hi, hj, renX_lift]
  | .app f b, k => by simp [renX, X.inst, renX_inst D a f, renX_inst D a b]
  | .lam t b, k => by simp [renX, X.inst, renX_inst D a t, renX_inst D a b]
  | .pi t b, k => by simp [renX, X.inst, renX_inst D a t, renX_inst D a b]
  | .lt nd t w b, k => by simp [renX, X.inst, renX_inst D a t, renX_inst D a w, renX_inst D a b]
  | .c n ls, k => by simp [renX, X.inst]
  | .nat n, k => by simp [renX, X.inst]

theorem renX_uses (D : List String) : ∀ (x : X) (k : Nat), X.uses k (renX D x) = X.uses k x
  | .bv i, k => by simp [renX, X.uses]
  | .app f a, k => by simp [renX, X.uses, renX_uses D f, renX_uses D a]
  | .lam t b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D b]
  | .pi t b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D b]
  | .lt nd t w b, k => by simp [renX, X.uses, renX_uses D t, renX_uses D w, renX_uses D b]
  | .c n ls, k => by simp [renX, X.uses]
  | .nat n, k => by simp [renX, X.uses]

theorem renX_dropHead (D : List String) : ∀ (x : X), renX D (X.dropHead x) = X.dropHead (renX D x)
  | .lt nd t w b => by
    simp only [renX, X.dropHead, renX_uses]
    split
    · simp [renX]
    · rw [renX_inst, renX_dropHead D b]; simp [renX]
  | .bv _ => rfl
  | .c _ _ => by simp [renX, X.dropHead]
  | .app _ _ => by simp [renX, X.dropHead]
  | .lam _ _ => by simp [renX, X.dropHead]
  | .pi _ _ => by simp [renX, X.dropHead]
  | .nat _ => rfl

/-! ## inversion: a renamed term with a given constructor comes from that constructor -/

theorem renX_eq_app {D : List String} {x p q : X} (h : renX D x = .app p q) :
    ∃ (p' : X) (q' : X), (x = .app p' q') ∧ (renX D p' = p) ∧ (renX D q' = q) := by
  cases x <;> simp only [renX, reduceCtorEq, X.app.injEq] at h
  · rename_i f a; exact ⟨f, a, rfl, h.1, h.2⟩

theorem renX_eq_lam {D : List String} {x p q : X} (h : renX D x = .lam p q) :
    ∃ (p' : X) (q' : X), (x = .lam p' q') ∧ (renX D p' = p) ∧ (renX D q' = q) := by
  cases x <;> simp only [renX, reduceCtorEq, X.lam.injEq] at h
  · rename_i f a; exact ⟨f, a, rfl, h.1, h.2⟩

theorem renX_eq_bv {D : List String} {x : X} {i : Nat} (h : renX D x = .bv i) : x = .bv i := by
  cases x <;> simp only [renX, reduceCtorEq] at h
  · exact h

theorem renX_eq_c {D : List String} {x : X} {n : String} {ls : List Nat} (h : renX D x = .c n ls) :
    ∃ (n' : String), (x = .c n' ls) ∧ (renN D n' = n) := by
  cases x <;> simp only [renX, reduceCtorEq, X.c.injEq] at h
  · rename_i m l; obtain ⟨h1, rfl⟩ := h; exact ⟨m, rfl, h1⟩

/-! ## names `renN` cannot produce, names it fixes -/

/-- a renamed name is `nanoProg.…`; a name that does not start with `nanoProg.` was not renamed -/
theorem renN_eq_of {D : List String} {n s : String} (hs : s.startsWith "nanoProg." = false)
    (h : renN D n = s) : n = s := by
  unfold renN at h
  split at h
  · subst h; simp at hs
  · exact h

/-- the same from the first character alone -/
theorem renN_head {D : List String} {n s : String} (h : renN D n = s) (hs : s.toList.head? ≠ some 'n') :
    n = s := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
    exact hs this.symm
  · exact h

theorem renN_pc {D : List String} {n : String} (h : renN D n = "Prod.casesOn") : n = "Prod.casesOn" :=
  renN_head h (by decide)

theorem renN_ite {D : List String} {n : String} (h : renN D n = "ite") : n = "ite" :=
  renN_head h (by decide)

theorem renN_casesOn {D : List String} {n : String} (h : renN D n = "Nat.casesOn") : n = "Nat.casesOn" :=
  renN_head h (by decide)

/-- the renamed names of an accepted program are not reserved -/
theorem renDom_res {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false) :
    ∀ n ∈ renDom o, reserved n = false := fun n hn => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hn).1
  exact hres e he

section res
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false)
include hD

theorem renN_res {n : String} (hn : reserved n = true) : renN D n = n := by
  have : D.contains n = false := by
    rcases hc : D.contains n with _ | _
    · rfl
    · have := hD n (List.contains_iff_mem.mp hc); rw [hn] at this; cases this
  exact renN_of_not this

theorem renX_c {n : String} {ls : List Nat} (hn : reserved n = true) : renX D (.c n ls) = .c n ls := by
  simp [renX, renN_res hD hn]

theorem renX_shTy : ∀ (s : Sh), renX D (shTy s) = shTy s
  | .uw | .b8 | .big | .w32 | .huge | .any => renX_c hD (by decide)
  | .nt => renX_c hD (by decide)
  | .bf => renX_c hD (by decide)
  | .ls => by simp [shTy, renX, renN_res hD (n := "List") (by decide), renN_res hD (n := "UInt8") (by decide)]
  | .p a b => by
    simp [shTy, ExprSpec.apps, renX, renN_res hD (n := "Prod") (by decide), renX_shTy a, renX_shTy b]

end res

theorem noNC_renX {D : List String} : ∀ (x : X), noNC x = true → noNC (renX D x) = true
  | .c n _, h => by
    simp only [noNC, renX, outside, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h ⊢
    exact fun e => h (renN_casesOn e)
  | .app f a, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX f h.1, noNC_renX a h.2⟩
  | .lam t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .pi t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .lt _ t w b, h => by
    simp only [noNC, renX, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noNC_renX t h.1.1, noNC_renX w h.1.2⟩, noNC_renX b h.2⟩
  | .bv _, _ | .nat _, _ => rfl

end Bridge.Close

/-! ## on the program's own names: `Gen.renS` (`Gen/NamesOk.lean`) -/

namespace Bridge.Gen
open ExprSpec

/-- on the program's own names `renN` is `renS` -/
theorem renN_renS {o : List (String × X × X)} {n : String} (hn : n ∈ o.map (·.1)) :
    Close.renN (Close.renDom o) n = renS n := by
  unfold Close.renN renS Close.renDom
  by_cases hm : n = "m"
  · subst hm; simp
  · have : ((o.map (·.1)).filter (· != "m")).contains n = true := by
      simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hn, hm⟩
    rw [ite_eq_left this, ite_eq_right hm]

/-- (1) the renamed program's names -/
theorem renameProg_names (o : List (String × X × X)) :
    (Close.renameProg o).map (·.1) = (o.map (·.1)).map renS := by
  unfold Close.renameProg
  simp only [List.map_map]
  exact List.map_congr_left fun e he => renN_renS (List.mem_map_of_mem he)

end Bridge.Gen
