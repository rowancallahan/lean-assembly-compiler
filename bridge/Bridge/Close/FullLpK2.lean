/- Bridge.Close.FullLpK2 (PROGCK-ALT-C): `lpPartsK_full`'s side facts from the loop context: the renamed succ body
mentions no aux-shaped name (`hsA`), and the succ arm's record names are program names (`hcl`). -/
import Bridge.Close.FullLpK
import Bridge.Close.AvoidSelf

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

theorem lpCtx_sA {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    avoidX auxLike s = true := by
  obtain ⟨⟨src, h⟩, -, he, -, hb, -⟩ := hc
  obtain ⟨hnames, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n :=
    fun j n ty v hj m hm => (Bridge.Gen.Calls.emitXs_calls h j n ty v hj m hm).imp id (fun h' => h'.1)
  have hfrag := hfrag_of (Bridge.Gen.Calls.emitXs_FL h) (Bridge.Gen.Calls.emitXs_hdef h)
  obtain ⟨⟨n, ty, v⟩, hmem, rfl⟩ := List.mem_map.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  refine avoidX_of fun c hc => ?_
  have hcb : c ∈ xcsA (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) := by
    simp [xcsA, hc]
  rcases body_const hcalls (fun e he m hm hf => (hfrag e he m hm hf).2.2) hj hb hcb with
    ⟨m, hm, hf, hcm⟩ | ⟨j', -, e1, h1, hce⟩ | ⟨-, hce⟩
  · rw [hcm]; exact (hfrag _ hmem m hm hf).2.1
  · rw [hce]; exact pshape_auxLike (pshape_ren (hdot _ (List.mem_of_getElem? h1)))
  · rw [hce]; exact pshape_auxLike (pshape_ren (hdot _ hmem))

theorem lpCtx_cl {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∀ n ∈ recNames ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG), closeName n = true := by
  obtain ⟨⟨src, h⟩, -, he, -, -, -⟩ := hc
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hD := hD_ren hdot e he
  intro n hn
  obtain ⟨y, hy, hny⟩ := mem_recNames_map'.mp hn
  obtain ⟨t, ht, hty⟩ := List.mem_filterMap.mp hy
  have hpre := thmRK_pre _ kf _ _ _ _ (List.mem_reverse.mp ht) hty n hny
  obtain ⟨r, hr, hcr⟩ := hD
  exact closeName_of ⟨r, IsPre.root hpre hr, hcr⟩

end Bridge.Close
