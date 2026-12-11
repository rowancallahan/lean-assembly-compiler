/- Bridge.Close.AvoidNames (PROGCK-ALT-C): `avoidP_prog`'s `hD` and `hI` for the renamed program, from distinct,
dot-free def names: each renamed def name is `m` or `nanoProg.<s>`, so it has a program root, and distinct ones are
prefix-incomparable. -/
import Bridge.Close.AvoidCalls
import Bridge.Gen.NamesOk

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

/-- a renamed def name's shape -/
def PShape (N : Name) : Prop := N = .str .anonymous "m" ∨ ∃ a, N = .str (.str .anonymous "nanoProg") a

theorem pshape_root {N : Name} (h : PShape N) : ProgRoot N := by
  rcases h with rfl | ⟨a, rfl⟩
  · exact ⟨"m", rfl, by decide⟩
  · exact ⟨"nanoProg", rfl, by decide⟩

theorem pshape_incomp {A B : Name} (hA : PShape A) (hB : PShape B) (hne : A ≠ B) : Incomp A B := by
  have key : ∀ {A B : Name}, PShape A → PShape B → A ≠ B → ¬ IsPre A B := by
    intro A B hA hB hne h
    rcases hB with rfl | ⟨b, rfl⟩
    · rcases h with h | h
      · exact hne h
      · simp only [IsPre] at h; rcases hA with rfl | ⟨a, rfl⟩ <;> cases h
    · rcases h with h | h
      · exact hne h
      · rcases h with h | h
        · rcases hA with rfl | ⟨a, rfl⟩ <;> simp at h
        · simp only [IsPre] at h; rcases hA with rfl | ⟨a, rfl⟩ <;> cases h
  exact ⟨key hA hB hne, key hB hA (Ne.symm hne)⟩

theorem renN_renS {o : List (String × X × X)} {n : String} (hn : n ∈ o.map (·.1)) :
    renN (renDom o) n = renS n := by
  unfold renN renS renDom
  by_cases hm : n = "m"
  · subst hm; simp
  · have : (List.filter (fun x => x != "m") (List.map (fun x => x.1) o)).contains n = true := by
      simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hn, hm⟩
    rw [ite_eq_left this, ite_eq_right hm]

theorem pshape_ren {s : String} (h : '.' ∉ s.toList) : PShape (trName (renS s)) := by
  rw [trName_renS h]; split
  · rename_i e; subst e; exact .inl rfl
  · exact .inr ⟨s, rfl⟩

/-- **`hD` for the renamed program** -/
theorem hD_ren {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, ProgRoot (trName e.1) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  rw [renN_renS (List.mem_map_of_mem he0)]
  exact pshape_root (pshape_ren (hdot e0 he0))

/-- **`hI` (with the def itself) for the renamed program** -/
theorem hInc_ren {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ o1 e o2, renameProg o = o1 ++ e :: o2 → ∀ e1 ∈ o1 ++ [e], ∀ e' ∈ o2, Incomp (trName e1.1) (trName e'.1) := by
  intro o1 e o2 ho e1 he1 e' he'
  have hsh : ∀ x ∈ renameProg o, PShape (trName x.1) ∧ ∃ x0 ∈ o, x.1 = renS x0.1 := fun x hx => by
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    rw [renN_renS (List.mem_map_of_mem hx0)]
    exact ⟨pshape_ren (hdot x0 hx0), x0, hx0, rfl⟩
  have hm1 : e1 ∈ renameProg o := by
    rw [ho]; rcases List.mem_append.mp he1 with h | h
    · exact List.mem_append_left _ h
    · simp only [List.mem_singleton] at h; subst h; exact List.mem_append_right _ List.mem_cons_self
  have hm2 : e' ∈ renameProg o := by rw [ho]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he')
  obtain ⟨s1, x1, hx1, e1n⟩ := hsh e1 hm1
  obtain ⟨s2, x2, hx2, e2n⟩ := hsh e' hm2
  refine pshape_incomp s1 s2 fun h => ?_
  -- the renamed names are distinct by position
  have hnd' : ((renameProg o).map (·.1)).Nodup := by
    have : (renameProg o).map (·.1) = (o.map (·.1)).map renS := by
      simp only [renameProg, List.map_map]
      exact List.map_congr_left fun x hx => renN_renS (List.mem_map_of_mem hx)
    rw [this]; exact List.pairwise_map.2 (hnd.imp fun hne e => hne (renS_inj e))
  rw [ho, List.map_append, List.map_cons] at hnd'
  have hne : e1.1 ≠ e'.1 := by
    rcases List.mem_append.mp he1 with h1 | h1
    · exact fun e => (List.nodup_append.mp hnd').2.2 _ (List.mem_map_of_mem h1) _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem he')) e
    · simp only [List.mem_singleton] at h1; subst h1
      exact fun e => (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (e ▸ List.mem_map_of_mem he')
  apply hne
  rw [e1n, e2n] at h ⊢
  rw [trName_renS (hdot x1 hx1), trName_renS (hdot x2 hx2)] at h
  congr 1
  split at h <;> split at h <;> rename_i h1 h2
  · rw [h1, h2]
  · cases h
  · cases h
  · injection h with _ h

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames)

theorem pshape_auxLike {N : Name} (h : PShape N) : auxLike N = false := by
  rcases h with rfl | ⟨a, rfl⟩
  · decide
  · simp only [auxLike, isAuxName, Bool.or_eq_false_iff]
    refine ⟨by decide, ?_⟩
    unfold auxNameOf?; split
    · rename_i n e; simp only [Name.str.injEq] at e; obtain ⟨rfl, -⟩ := e; simp [isAuxName]
    · rfl

theorem pshape_ne_eq {A B : Name} (hA : PShape A) (hB : PShape B) : A ≠ B.str "eq" := by
  rcases hA with rfl | ⟨a, rfl⟩ <;> rcases hB with rfl | ⟨b, rfl⟩ <;> simp

/-- a body constant of the renamed program: a fragment constant (unchanged), or the renamed name of an earlier def
or of the def itself -/
theorem body_const {o : List (String × X × X)}
    (hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n)
    (hfragD : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∉ renDom o)
    {j : Nat} {n : String} {ty v : X} (h0 : o[j]? = some (n, ty, v)) {k : Nat} {b : X}
    (hb : strip k (renX (renDom o) v) = some b) {c : String} (hc : c ∈ xcsA b) :
    (∃ m ∈ consts v, fragC m = true ∧ c = m) ∨ (∃ j' < j, ∃ e1, o[j']? = some e1 ∧ c = renS e1.1) ∨
      (n ∈ callNames v ∧ c = renS n) := by
  rw [strip_renX] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [xcsA_eq] at hc
  obtain ⟨m, hm, rfl⟩ := consts_renX _ b0 c hc
  have hmv := consts_strip _ v b0 hb0 m hm
  have hmem : (n, ty, v) ∈ o := List.mem_of_getElem? h0
  cases hf : fragC m
  · have hcn : m ∈ callNames v := mem_callNames.mpr ⟨hmv, hf⟩
    rcases hcalls _ n ty v h0 m hcn with ⟨j', hj', hj⟩ | rfl
    · cases h1 : o[j']? with
      | none => simp [h1] at hj
      | some e1 =>
        simp only [h1, Option.map_some, Option.some.injEq] at hj
        refine .inr (.inl ⟨j', hj', e1, h1, ?_⟩)
        rw [← hj, renN_renS (List.mem_map_of_mem (List.mem_of_getElem? h1))]
    · exact .inr (.inr ⟨hcn, renN_renS (List.mem_map_of_mem hmem)⟩)
  · refine .inl ⟨m, hmv, hf, ?_⟩
    exact renN_of_not (by
      cases e : (renDom o).contains m
      · rfl
      · exact absurd (List.contains_iff_mem.mp e) (hfragD _ hmem m hmv hf))


theorem trName_renS_inj {a b : String} (ha : '.' ∉ a.toList) (hb : '.' ∉ b.toList)
    (h : trName (renS a) = trName (renS b)) : a = b := by
  rw [trName_renS ha, trName_renS hb] at h
  split at h <;> split at h <;> rename_i h1 h2
  · rw [h1, h2]
  · cases h
  · cases h
  · injection h with _ h

/-- **`hbody` for the renamed program**, from: fragment constants are no program names and not aux-shaped
(`hfrag`), and a non-loop body does not call its own def (`hself`) -/
theorem hbody_ren {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList)
    (hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n)
    (hfrag : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true →
      closeName (trName m) = false ∧ auxLike (trName m) = false ∧ m ∉ renDom o)
    (hself : ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∀ ps res b, sigTy (renX (renDom o) ty) = some (ps, res) →
      strip ps.length (renX (renDom o) v) = some b → ¬ IsLoopB b → n ∉ callNames v) :
    ∀ e ∈ renameProg o, ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → ¬ IsLoopB b →
      avoidX auxLike b = true ∧ avoidX (pdL (trName e.1)) b = true := by
  intro e he ps res b hs hb hl
  obtain ⟨⟨n, ty, v⟩, hmem, rfl⟩ := List.mem_map.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  simp only at hs hb ⊢
  rw [renN_renS (List.mem_map_of_mem hmem)]
  have hdn := hdot _ hmem
  have hD : PShape (trName (renS n)) := pshape_ren hdn
  have hdC : closeName (trName (renS n)) = true := closeName_of (pshape_root hD)
  have hdE : closeName ((trName (renS n)).str "eq") = true := closeName_of (progRoot_str (pshape_root hD) _)
  have cases := fun c (hc : c ∈ xcsA b) => body_const hcalls (fun e he m hm hf => (hfrag e he m hm hf).2.2) hj hb hc
  have hpos : ∀ j' < j, ∀ e1 : String × X × X, o[j']? = some e1 → e1.1 ≠ n := by
    intro j' hj' e1 h1 e'
    have hlt : j' < (o.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.mp h1).1
    have hjl : j < (o.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    have a1 := hnd.idxOf_getElem j' hlt
    have a2 := hnd.idxOf_getElem j hjl
    have g1 : (o.map (·.1))[j'] = n := by
      simp only [List.getElem_map]; rw [(List.getElem?_eq_some_iff.mp h1).2]; exact e'
    have g2 : (o.map (·.1))[j] = n := by
      simp only [List.getElem_map]; rw [(List.getElem?_eq_some_iff.mp hj).2]
    rw [g1] at a1; rw [g2] at a2; omega
  constructor
  · refine avoidX_of fun c hc => ?_
    rcases cases c hc with ⟨m, hm, hf, hcm⟩ | ⟨j', hj', e1, h1, hce⟩ | ⟨hn, -⟩
    · rw [hcm]; exact (hfrag _ hmem m hm hf).2.1
    · rw [hce]; exact pshape_auxLike (pshape_ren (hdot _ (List.mem_of_getElem? h1)))
    · exact absurd hn (hself j n ty v hj ps res b hs hb hl)
  · refine avoidX_of fun c hc => ?_
    rcases cases c hc with ⟨m, hm, hf, hcm⟩ | ⟨j', hj', e1, h1, hce⟩ | ⟨hn, -⟩
    · rw [hcm]
      have hc := (hfrag _ hmem m hm hf).1
      simp only [pdL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨fun e => (by rw [e, hdC] at hc; cases hc), fun e => (by rw [e, hdE] at hc; cases hc)⟩
    · rw [hce]
      have he1 := List.mem_of_getElem? h1
      simp only [pdL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨fun e => hpos j' hj' e1 h1 (trName_renS_inj (hdot _ he1) hdn e),
        pshape_ne_eq (pshape_ren (hdot _ he1)) hD⟩
    · exact absurd hn (hself j n ty v hj ps res b hs hb hl)

/-- **`allSuf_prog`'s `hav` for the renamed program** (`genClose kf (renameProg o)`), from `emitXs`-level facts on
the ORIGINAL program `o`:
* `hnd`: `ProgCk`'s distinct record names on the renamed program (ALT-B's `recNames_nodup`), `hR`: its `closeName`
  conjunct;
* `hnames`, `hdot`: distinct, dot-free def names (`NamesOk`);
* `hcalls`: `emitXs_calls`, weakened (an earlier def, or the def itself);
* `hfrag`: a fragment constant (`fragC`) of a body is no program name, not aux-shaped, and not renamed;
* `hself`: a non-loop body does not call its own def;
* `hloop`: a loop def's own records (ALT-B). -/
theorem avoidP_ren {kf : Nat} {o : List (String × X × X)}
    (hnd : (recNames (groupsOf kf (renameProg o))).Nodup)
    (hR : (recNames (groupsOf kf (renameProg o))).all closeName = true)
    (hnames : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList)
    (hcalls : ∀ j n ty v, o[j]? = some (n, ty, v) → ∀ m ∈ callNames v, Earlier o j m ∨ m = n)
    (hfrag : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true →
      closeName (trName m) = false ∧ auxLike (trName m) = false ∧ m ∉ renDom o)
    (hself : ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∀ ps res b,
      sigTy (renX (renDom o) ty) = some (ps, res) → strip ps.length (renX (renDom o) v) = some b → ¬ IsLoopB b →
      n ∉ callNames v)
    (hloop : ∀ e ∈ renameProg o, ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b →
      IsLoopB b → ∀ Aj x Bj, defRecs (sigOf (renameProg o)) kf e = Aj ++ x :: Bj →
        AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x) :
    ∀ x ys, x :: ys <:+ genClose kf (renameProg o) →
      AvoidP (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x :=
  avoidP_prog hnd (hD_ren hdot)
    (fun o1 e o2 ho e' he' => hInc_ren hnames hdot o1 e o2 ho e (List.mem_append_right _ (List.mem_singleton_self _))
      e' he')
    (hcl_of hR) (hbody_ren hnames hdot hcalls hfrag hself)
    (hcall_of' (hD_ren hdot) (hInc_ren hnames hdot) (callee_ren hcalls fun e he m hm hf => by
      have h := hfrag e he m hm hf
      rw [renN_of_not (by
        cases c : (renDom o).contains m
        · rfl
        · exact absurd (List.contains_iff_mem.mp c) h.2.2)]
      exact h.1))
    hloop

theorem FL_ok : Bridge.Gen.Calls.FL.all (fun m => !closeName (trName m) && !auxLike (trName m)) = true := by
  decide +kernel

/-- `hfrag` from: a body's fragment constants are among the emitter's fixed constants `FL` (the content of
`Calls.Cn`), and no def is named by a fragment name (`emitXs` forbids reserved def names) -/
theorem hfrag_of {o : List (String × X × X)}
    (hFL : ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ Bridge.Gen.Calls.FL)
    (hdef : ∀ e ∈ o, fragC e.1 = false) :
    ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true →
      closeName (trName m) = false ∧ auxLike (trName m) = false ∧ m ∉ renDom o := by
  intro e he m hm hf
  have h := List.all_eq_true.mp FL_ok m (hFL e he m hm hf)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, h.2, fun hd => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  rw [hdef e' he'] at hf; cases hf

end Bridge.Close
