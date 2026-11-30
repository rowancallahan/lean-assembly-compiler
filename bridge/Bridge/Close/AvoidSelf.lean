/- Bridge.Close.AvoidSelf (PROGCK-ALT-C): `avoidP_ren`'s `hself` for every program `emitXs` accepts: a def calls
itself only in a fuel loop (`emitXs_calls`), and an emitted def is `λ ps. b` with `b` a loop or `Nat.casesOn`-free
(`emitXs_form`), so a non-loop body has no self-call. -/
import Bridge.Close.AvoidNames
import Bridge.Gen.ShapeB
import Bridge.Close.LoopAvoid
import Bridge.Close.RecNodup

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

theorem renX_lamX' (D : List String) (b : X) : ∀ ts : List X,
    renX D (Gen.genDef.lamX' ts b) = Gen.genDef.lamX' (ts.map (renX D)) (renX D b)
  | [] => rfl
  | t :: ts => by
    have ih := renX_lamX' D b ts
    simp only [Gen.genDef.lamX', List.foldr_cons, List.map_cons, renX] at *; rw [ih]

theorem renX_piX' (D : List String) (r : X) : ∀ ts : List X,
    renX D (Gen.genDef.piX' ts r) = Gen.genDef.piX' (ts.map (renX D)) (renX D r)
  | [] => rfl
  | t :: ts => by
    have ih := renX_piX' D r ts
    simp only [Gen.genDef.piX', List.foldr_cons, List.map_cons, renX] at *; rw [ih]

/-- the shape constants -/
def shNames : List String := ["UInt64", "Buf", "List", "UInt8", "Nat", "Prod"]

theorem renX_shTy {D : List String} (hD : ∀ s ∈ shNames, s ∉ D) : ∀ s : Sh, renX D (shTy s) = shTy s
  | .uw => by simp [shTy, U, renX, renN, hD "UInt64" (by simp [shNames])]
  | .bf => by simp [shTy, renX, renN, hD "Buf" (by simp [shNames])]
  | .nt => by simp [shTy, renX, renN, hD "Nat" (by simp [shNames])]
  | .ls => by simp [shTy, renX, renN, hD "List" (by simp [shNames]), hD "UInt8" (by simp [shNames])]
  | .p a b => by
    simp [shTy, ExprSpec.apps, renX, renN, hD "Prod" (by simp [shNames]), renX_shTy hD a, renX_shTy hD b]

theorem consts_shTy : ∀ s : Sh, "Nat.casesOn" ∉ consts (shTy s)
  | .uw => by simp [shTy, U, consts]
  | .bf | .nt => by simp [shTy, consts]
  | .ls => by simp [shTy, consts]
  | .p a b => by simp [shTy, ExprSpec.apps, consts, consts_shTy a, consts_shTy b]

theorem consts_noNC : ∀ {x : X}, GenR.noNC x = true → "Nat.casesOn" ∉ consts x
  | .c n _, h => by simp [GenR.noNC, GenR.outside] at h; simp [consts]; exact fun e => h e.symm
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [GenR.noNC, Bool.and_eq_true] at h
    simp only [consts, List.mem_append, not_or]; exact ⟨consts_noNC h.1, consts_noNC h.2⟩
  | .lt _ t v b, h => by
    simp only [GenR.noNC, Bool.and_eq_true] at h
    simp only [consts, List.mem_append, not_or]; exact ⟨⟨consts_noNC h.1.1, consts_noNC h.1.2⟩, consts_noNC h.2⟩
  | .bv _, _ | .nat _, _ => by simp [consts]

theorem consts_lamX'_shTy (b : X) : ∀ ps : List Sh, "Nat.casesOn" ∈ consts (Gen.genDef.lamX' (ps.map shTy) b) →
    "Nat.casesOn" ∈ consts b
  | [], h => h
  | p :: ps, h => by
    simp only [List.map_cons, Gen.genDef.lamX', List.foldr_cons, consts, List.mem_append] at h
    rcases h with h | h
    · exact absurd h (consts_shTy p)
    · exact consts_lamX'_shTy b ps h

theorem consts_lamX_loop : ∀ (P : List Ps) (B : X), "Nat.casesOn" ∈ consts B → "Nat.casesOn" ∈ consts (lamX P B)
  | [], _, h => h
  | p :: P, B, h => by
    simp only [lamX, List.foldr_cons, consts, List.mem_append] at *
    exact .inr (consts_lamX_loop P B h)

/-- **`hself` for an accepted program** -/
theorem hself_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∀ ps res b,
      sigTy (renX (renDom o) ty) = some (ps, res) → strip ps.length (renX (renDom o) v) = some b → ¬ IsLoopB b →
      n ∉ callNames v := by
  intro j n ty v hj ps res b hs hb hl hn
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names h
  have hmem : (n, ty, v) ∈ o := List.mem_of_getElem? hj
  rcases Bridge.Gen.Calls.emitXs_calls h j n ty v hj n hn with ⟨j', hj', e1⟩ | ⟨-, P, R, f, zx, sx, hv, -⟩
  · -- an earlier def with the same name: impossible
    cases h1 : o[j']? with
    | none => simp [h1] at e1
    | some e =>
      simp only [h1, Option.map_some, Option.some.injEq] at e1
      have hlt : j' < (o.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.mp h1).1
      have hjl : j < (o.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
      have a1 := hnd.idxOf_getElem j' hlt
      have a2 := hnd.idxOf_getElem j hjl
      have g1 : (o.map (·.1))[j'] = n := by
        simp only [List.getElem_map]; rw [(List.getElem?_eq_some_iff.mp h1).2]; exact e1
      have g2 : (o.map (·.1))[j] = n := by
        simp only [List.getElem_map]; rw [(List.getElem?_eq_some_iff.mp hj).2]
      rw [g1] at a1; rw [g2] at a2; omega
  · obtain ⟨ps', res', b', hty, hval, hb'⟩ := Gen.ShapeB.emitXs_form h _ hmem
    simp only at hty hval
    have hNC : "Nat.casesOn" ∈ consts v := by
      rw [hv]; refine consts_lamX_loop P _ ?_
      simp [ExprSpec.apps, consts]
    rcases hb' with hb' | ⟨M, i, z, T, s, rfl⟩
    · rw [hval] at hNC
      exact consts_noNC hb' (consts_lamX'_shTy b' ps' hNC)
    · -- a loop body: `strip` lands on the loop, contradicting `¬ IsLoopB b`
      have hD : ∀ s ∈ shNames, s ∉ renDom o := fun s hs c => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp c).1
          have := hres e he
          simp only [shNames, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with h' | h' | h' | h' | h' | h' <;> rw [h'] at this <;> simp [reserved] at this
      have hNat : (renDom o).contains "Nat.casesOn" = false := by
        cases c : (renDom o).contains "Nat.casesOn"
        · rfl
        · exfalso
          obtain ⟨e, he, e'⟩ := List.mem_map.mp (List.mem_filter.mp (List.contains_iff_mem.mp c)).1
          have := hres e he
          rw [e'] at this; simp [reserved] at this
      rw [hty, renX_piX', List.map_map] at hs
      rw [show (renX (renDom o) ∘ shTy) = shTy from funext (renX_shTy hD), renX_shTy hD,
        Gen.ShapeB.sigTy_piX'] at hs
      cases hs
      rw [hval, renX_lamX', List.map_map, show (renX (renDom o) ∘ shTy) = shTy from funext (renX_shTy hD)] at hb
      have := Gen.ShapeB.strip_lamX'
        (renX (renDom o) (((((X.c "Nat.casesOn" [1]).app (M.lam (shTy res))).app (X.bv i)).app z).app (T.lam s)))
        (ps.map shTy)
      rw [List.length_map] at this
      rw [this] at hb
      cases hb
      exact hl ⟨[1], .lam (renX (renDom o) M) (renX (renDom o) (shTy res)), i, renX (renDom o) z,
        renX (renDom o) T, renX (renDom o) s, by simp only [renX, renN_of_not hNat]⟩

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

/-- **`ProgCkE`'s `allSuf` for every program `emitXs` accepts**, given the full-table typing (`hk`), the loop
groups' own check (`hlp`), the FL converse (`hFL`, `hdef`, emitter facts) and the loops' zero-arm body fact (`hz`) -/
theorem allSuf_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) (kf K : Nat)
    (hk : ∀ x ∈ genClose kf (renameProg o), x.isLp = false →
      kindB (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) x = true)
    (hlp : ∀ x ys, x :: ys <:+ genClose kf (renameProg o) →
      LpOk (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
        (groupsOf kf (renameProg o)) ys x)
    (hFL : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ Bridge.Gen.Calls.FL)
    (hdef : ∀ e ∈ o, fragC e.1 = false)
    (hz : ∀ e ∈ renameProg o, ∀ ps res ls Mo fi z T0 s, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) →
      avoidX auxLike z = true ∧ avoidX (lpL (trName e.1)) z = true) :
    allSuf (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K (sigOf (renameProg o)) kf
      (groupsOf kf (renameProg o)) (genClose kf (renameProg o)) = true := by
  obtain ⟨hR, hnd⟩ := recNames_emitXs h kf
  obtain ⟨hnames, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n :=
    fun j n ty v hj m hm => (Bridge.Gen.Calls.emitXs_calls h j n ty v hj m hm).imp id (fun h' => h'.1)
  exact allSuf_prog hR hk
    (avoidP_ren hnd hR hnames hdot hcalls (hfrag_of hFL hdef) (hself_emitXs h)
      (fun e he => hloop_of _ kf e (hcl_of hR e he) (hz e he)))
    hlp

end Bridge.Close
