/- Nano/Expr/EmitInv: **what `emitXs` checked**, as one unfolding. `emitXs_inv`: an accepted source lexes, desugars,
parses (last def the main), passes NumSpec, emits `o`, `o`'s names are distinct, unreserved and non-fragment, and the
def at the last body is `m : [.inp] → .ls`. Everything about the new emitXs that a later proof needs goes through it. -/
import Nano.Expr.ExprSpec
namespace ExprSpec
open ParSpec

theorem eraseDups_len_le' {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le' n (as.filter fun b => !b == a) (by simp at h; omega)
    simp; omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups' {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le' n (as.filter fun b => !b == a) (by simp at hn; omega)
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have hall : ∀ b ∈ as, (!b == a) = true := List.length_filter_eq_length_iff.mp hf
    have hfe : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr hall
    rw [hfe] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups' n as (by simp at hn; omega) h⟩
    have := hall a ha; simp at this

/-- **the unfolding of `emitXs`** -/
theorem emitXs_inv {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ t0 ts toks ds as, lexAll (src.length + 1) src = some t0 ∧ DsSpec.ds t0 = some ts ∧ tokens ts = some toks ∧
      pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as) ∧
      (match ds.getLast? with | some d => isMain d | none => false) = true ∧ NumSpec.numOkP as = true ∧
      emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) = some o ∧
      (o.map (·.1)).Nodup ∧ (∀ e ∈ o, reserved e.1 = false) ∧ namesB o = true ∧
      (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) = some ([109], [.inp], .ls) := by
  unfold emitXs at h
  rcases h1 : lexAll (src.length + 1) src with _ | t0 <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : DsSpec.ds t0 with _ | ts <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases h3 : tokens ts with _ | toks <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  refine ⟨t0, ts, toks, ds, as, rfl, h2, h3, hpd, ?_⟩
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  rcases hgl : ds.getLast? with _ | d <;> rw [hgl] at h <;> simp only at h
  · cases h
  by_cases hm : isMain d = true
  rotate_left
  · simp [hm] at h
  by_cases hn : NumSpec.numOkP as = true
  rotate_left
  · simp [hm, hn] at h
  simp only [hm, hn, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
  rcases he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) with _ | o' <;>
    rw [he] at h <;> simp only at h
  · cases h
  split at h
  · cases h
  rename_i hnm
  split at h
  rotate_left
  · cases h
  rename_i hnb
  split at h
  rotate_left
  · cases h
  rename_i hsg
  cases h
  simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
  obtain ⟨hdup, hres⟩ := hnm
  refine ⟨hm, hn, he, nodup_of_eraseDups' _ _ (Nat.le_refl _) hdup, fun e hm => ?_, hnb, by simpa using hsg⟩
  simp only [List.any_eq_false] at hres
  simpa using hres e.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)

/-- `pDefs` appends one def per body -/
theorem pDefs_length (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ds.length = defs.length + as.length
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, ts, ds, as, h => by
    unfold pDefs at h
    split at h
    · cases h
    · cases h; simp
    · rename_i f0 heq _
      obtain rfl : f = f0 := by omega
      obtain ⟨⟨di, da, r⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := pDefs_length fuel f _ _ _ _ hr
      simp at this ⊢; omega

/-- an accepted source has at least one body -/
theorem emitXs_as_ne {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ t0 ts toks ds as, lexAll (src.length + 1) src = some t0 ∧ DsSpec.ds t0 = some ts ∧ tokens ts = some toks ∧
      pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as) ∧ as ≠ [] ∧
      emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) = some o ∧
      (o.map (·.1)).Nodup ∧
      (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) = some ([109], [.inp], .ls) := by
  obtain ⟨t0, ts, toks, ds, as, h1, h2, h3, hpd, hm, -, he, hnd, -, -, hsg⟩ := emitXs_inv h
  refine ⟨t0, ts, toks, ds, as, h1, h2, h3, hpd, ?_, he, hnd, hsg⟩
  rintro rfl
  have := pDefs_length _ _ _ _ _ _ hpd
  simp at this; subst this; simp at hm

/-- `emitDef`'s type is the def's signature -/
theorem emitDef_ty' {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds nat di b = some (ty, v)) : ty = piX di.params (shTy di.res) := by
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  split at h
  · rename_i z s
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h

/-- entry `j` of `emitAllL` is def `i + j`, named by it and typed by its signature -/
theorem emitAllL_ty {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o →
    ∀ j, j < as.length → ∃ di v, ds[i + j]? = some di ∧ o[j]? = some (nameS di.name, piX di.params (shTy di.res), v)
  | _, _, [], _, _, _, j, hj => by simp at hj
  | _, [], _ :: _, _, o, h, _, _ => by simp [emitAllL] at h
  | i, n :: ns, da :: as, st, o, h, j, hj => by
    simp only [emitAllL] at h
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases h1 : annot da.body st with _ | ⟨b, st1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : ds[i]? with _ | di <;> rw [h2] at h <;> simp only at h
    · cases h
    rcases h3 : emitDef ds (fun s => n.contains s) di b with _ | ⟨t, v⟩ <;> rw [h3] at h <;> simp only at h
    · cases h
    rcases h4 : emitAllL ds (i + 1) ns as st1 with _ | rest <;> rw [h4] at h <;> simp at h
    subst h
    cases j with
    | zero => exact ⟨di, v, by simpa using h2, by rw [emitDef_ty' h3]; rfl⟩
    | succ j =>
      obtain ⟨di', v', e1, e2⟩ := emitAllL_ty h4 j (by simpa using hj)
      exact ⟨di', v', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2⟩

theorem lookup_nodup' : ∀ {o : List (String × X × X)} {n : String} {p : X × X}, (o.map (·.1)).Nodup → (n, p) ∈ o →
    o.lookup n = some p
  | [], _, _, _, h => by simp at h
  | (m, q) :: o, n, p, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · cases h1; simp
    · have hne : n ≠ m := fun he => hnd.1 (by rw [← he]; exact List.mem_map.mpr ⟨(n, p), h1, rfl⟩)
      have hb : (n == m) = false := by simpa using hne
      simp [List.lookup, hb, lookup_nodup' hnd.2 h1]

/-- **the main's entry**: an accepted source's table has `m : List UInt8 → List UInt8` -/
theorem emitXs_lookup_m {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ v, o.lookup "m" = some (piX [.inp] (shTy .ls), v) := by
  obtain ⟨_, _, _, ds, as, -, -, -, -, hne, he, hnd, hsg⟩ := emitXs_as_ne h
  have hj : as.length - 1 < as.length := by
    cases as with | nil => exact absurd rfl hne | cons _ _ => simp
  obtain ⟨di, v, e1, e2⟩ := emitAllL_ty he _ hj
  rw [Nat.zero_add] at e1
  rw [e1] at hsg
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsg
  obtain ⟨hn, hp, hr⟩ := hsg
  rw [hn, hp, hr] at e2
  exact ⟨v, lookup_nodup' hnd (List.mem_of_getElem? e2)⟩

end ExprSpec
