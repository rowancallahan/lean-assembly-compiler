/- Bridge.Close.AvoidX (PROGCK-ALT-C): the cross-def avoidance (`hX` of `avoidP_genClose`). A record of def `e`
reads prelude names, its own aux names (extensions of `trName e.1`), and its callees (earlier defs). None of these
is a record name of a later def: those are extensions of the later def's name (`defRecs_names`), and def names are
pairwise prefix-incomparable. -/
import Bridge.Close.AvoidCls

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem IsPre.cmp : ∀ {a b n : Name}, IsPre a n → IsPre b n → IsPre a b ∨ IsPre b a
  | a, b, .anonymous, ha, hb => by simp only [IsPre] at ha hb; subst ha; subst hb; exact .inl (IsPre.refl _)
  | a, b, .str p s, ha, hb => by
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact .inl (IsPre.refl _)
      · exact .inr (.inr hb)
    · rcases hb with rfl | hb
      · exact .inl (.inr ha)
      · exact IsPre.cmp ha hb
  | a, b, .num p k, ha, hb => by
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact .inl (IsPre.refl _)
      · exact .inr (.inr hb)
    · rcases hb with rfl | hb
      · exact .inl (.inr ha)
      · exact IsPre.cmp ha hb

theorem IsPre.root : ∀ {D n : Name}, IsPre D n → ∀ {r}, nameRoot D = some r → nameRoot n = some r
  | _, .anonymous, h, r, hr => by simp only [IsPre] at h; subst h; simp [nameRoot] at hr
  | D, .str p s, h, r, hr => by
    rcases h with rfl | h
    · exact hr
    · have := IsPre.root h hr
      cases p with
      | anonymous => simp [nameRoot] at this
      | _ => simpa [nameRoot] using this
  | D, .num p k, h, r, hr => by
    rcases h with rfl | h
    · exact hr
    · have := IsPre.root h hr
      cases p with
      | anonymous => simp [nameRoot] at this
      | _ => simpa [nameRoot] using this


/-- prefix-incomparable names -/
def Incomp (a b : Name) : Prop := ¬ IsPre a b ∧ ¬ IsPre b a

theorem progRoot_not_ite {D : Name} (h : ProgRoot D) {n : Name} (hn : IsPre D n) {r : String}
    (hr : nameRoot n = some r) : iteRoots.contains r = false := by
  obtain ⟨r', hr', hc⟩ := h
  rw [IsPre.root hn hr'] at hr
  cases hr
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- **an extension of `D` is no record name of a def whose name is incomparable with `D`** -/
theorem notMem_defRecs (sig : String → Option (List Sh × Sh)) (kf : Nat) {D : Name} (hD : ProgRoot D)
    {e' : String × X × X} (hI : Incomp D (trName e'.1)) {n : Name} (hn : IsPre D n) :
    n ∉ recNames ((defRecs sig kf e').map RK.toG) := fun hm => by
  rcases defRecs_names sig kf e' n hm with h | ⟨r, hr, hc⟩
  · rcases IsPre.cmp hn h with h' | h'
    · exact hI.1 h'
    · exact hI.2 h'
  · rw [progRoot_not_ite hD hn hr] at hc; cases hc

/-! ## the constants of a source term -/

def xcsA : X → List String
  | .c n _ => [n]
  | .app f a | .lam f a | .pi f a => xcsA f ++ xcsA a
  | .lt _ t v b => xcsA t ++ xcsA v ++ xcsA b
  | _ => []

theorem avoidX_of {L : Name → Bool} : ∀ {x : X}, (∀ c ∈ xcsA x, L (trName c) = false) → avoidX L x = true
  | .c n _, h => by simp [avoidX, h n (by simp [xcsA])]
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [xcsA, List.mem_append] at h
    simp only [avoidX, Bool.and_eq_true]
    exact ⟨avoidX_of fun c hc => h c (.inl hc), avoidX_of fun c hc => h c (.inr hc)⟩
  | .lt _ t v b, h => by
    simp only [xcsA, List.mem_append] at h
    simp only [avoidX, Bool.and_eq_true]
    exact ⟨⟨avoidX_of fun c hc => h c (.inl (.inl hc)), avoidX_of fun c hc => h c (.inl (.inr hc))⟩,
      avoidX_of fun c hc => h c (.inr hc)⟩
  | .bv _, _ | .nat _, _ => rfl

/-! ## the cross-def avoidance -/

/-- the aux records of `auxEqs` avoid any program-named `L` that misses `d`'s aux names and the source's names -/
theorem auxRecs_avoid (sig : String → Option (List Sh × Sh)) (kf : Nat) {L : Name → Bool} (hNo : NoPre L)
    {d : Name} (hA : AuxOff L d) {i : Nat} {Γ : List Sh} {y : X} (hy : avoidX L y = true) :
    ∀ x ∈ (auxEqs sig kf d i Γ y).reverse.filterMap thmRK, AvoidP L x := by
  intro x hx
  obtain ⟨t, ht, hr⟩ := List.mem_filterMap.mp hx
  have htm := List.mem_reverse.mp ht
  obtain ⟨k, hk, hrhs, -⟩ := thmRK_form hr
  obtain ⟨q, Γ', y', e, -, -, hy'⟩ := auxEqs_rhs sig kf d i Γ y t htm (by rw [hk]; simp)
  refine avoidP_of (thmRK_shapes hNo sig kf d i Γ y t htm x hr) hrhs ?_
  rw [e]
  exact avoidC_N_from (fixOff_of hNo) (fun p _ => hA p) q Γ' y' (Nat.le_refl _) (hy' _ hy)

section
variable (sig : String → Option (List Sh × Sh)) (kf : Nat)

/-- the record names of the defs `o2` -/
def namesOf (o2 : List (String × X × X)) (n : Name) : Bool :=
  (recNames ((o2.flatMap (defRecs sig kf)).map RK.toG)).contains n

theorem namesOf_mem {o2 : List (String × X × X)} {n : Name} (h : namesOf sig kf o2 n = true) :
    ∃ e' ∈ o2, n ∈ recNames ((defRecs sig kf e').map RK.toG) := by
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp (List.contains_iff_mem.mp h)
  obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp hy
  exact ⟨e', he', mem_recNames_map.mpr ⟨y, hy', hny⟩⟩

/-- **a record of `e` avoids the record names of the later defs `o2`**, given: `e`'s name is incomparable with
theirs, record names are program names (`hcl`), and every program-named constant of the body is an earlier def's
name, itself incomparable with theirs (`hcall`) -/
theorem cross_def (e : String × X × X) (o2 : List (String × X × X)) (hD : ProgRoot (trName e.1))
    (hI : ∀ e' ∈ o2, Incomp (trName e.1) (trName e'.1))
    (hcl : ∀ e' ∈ o2, ∀ n ∈ recNames ((defRecs sig kf e').map RK.toG), closeName n = true)
    (hcall : ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b →
      ∀ c ∈ xcsA b, closeName (trName c) = true → ∀ e' ∈ o2, trName c ∉ recNames ((defRecs sig kf e').map RK.toG)) :
    ∀ x ∈ defRecs sig kf e, AvoidP (namesOf sig kf o2) x := by
  have hNo : NoPre (namesOf sig kf o2) := fun n hn => by
    obtain ⟨e', he', hm⟩ := namesOf_mem sig kf hn; exact hcl e' he' n hm
  have hAux : AuxOff (namesOf sig kf o2) (trName e.1) := fun j => by
    have g : ∀ n, IsPre (trName e.1) n → namesOf sig kf o2 n = false := fun n hn => by
      cases h : namesOf sig kf o2 n
      · rfl
      · obtain ⟨e', he', hm⟩ := namesOf_mem sig kf h
        exact absurd hm (notMem_defRecs sig kf hD (hI e' he') hn)
    exact ⟨g _ (isPre_kname _ j), fun t => g _ (isPre_kbname _ j t)⟩
  have hbody : ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b →
      avoidX (namesOf sig kf o2) b = true := fun ps res b hs hb => avoidX_of fun c hc => by
    cases h : namesOf sig kf o2 (trName c)
    · rfl
    · exfalso
      have hcn := hNo _ h
      obtain ⟨e', he', hm⟩ := namesOf_mem sig kf h
      exact hcall ps res b hs hb c hc hcn e' he' hm
  intro x hx
  cases hs : sigTy e.2.1 with
  | none => simp [defRecs, hs] at hx
  | some p =>
    obtain ⟨ps, res⟩ := p
    cases hb : strip ps.length e.2.2 with
    | none => simp [defRecs, hs, hb] at hx
    | some b =>
      have hB := hbody ps res b hs hb
      unfold defRecs at hx; rw [hs] at hx; simp only at hx; rw [hb] at hx; simp only at hx
      split at hx
      · rename_i ls Mo fi z T0 s'
        split at hx
        · simp only [avoidX, Bool.and_eq_true] at hB
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx
            obtain ⟨s, rfl⟩ := itRK_it ht; trivial
          · exact auxRecs_avoid sig kf hNo hAux hB.1.2 x hx
          · trivial
        · simp at hx
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx
          obtain ⟨s, rfl⟩ := itRK_it ht; trivial
        · exact auxRecs_avoid sig kf hNo hAux hB x hx
        · exact ⟨hB, hAux⟩

end

/-! ## the avoidance at every suffix of `genClose`, from program facts -/

/-- **`allSuf_prog`'s `hav` for `genClose`**, from program facts:
* `hnd`: `ProgCk`'s distinct record names;
* `hD`: every def name has a program root (`nanoProg`/`m`/…), and `hI`: def names are pairwise prefix-incomparable;
* `hcl`: every record name is a program name (`ProgCk`'s first conjunct, through `dedupRK`);
* `hbody`: a non-loop body mentions no aux-shaped name and not its own def;
* `hcall`: a program-named constant of a body is no record name of a LATER def (no forward calls);
* `hloop`: a loop def's own records (ALT-B). -/
theorem avoidP_prog {kf : Nat} {o : List (String × X × X)}
    (hnd : (recNames (groupsOf kf o)).Nodup)
    (hD : ∀ e ∈ o, ProgRoot (trName e.1))
    (hI : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ e' ∈ o2, Incomp (trName e.1) (trName e'.1))
    (hcl : ∀ e ∈ o, ∀ n ∈ recNames ((defRecs (sigOf o) kf e).map RK.toG), closeName n = true)
    (hbody : ∀ e ∈ o, ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → ¬ IsLoopB b →
      avoidX auxLike b = true ∧ avoidX (pdL (trName e.1)) b = true)
    (hcall : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true →
      ∀ e' ∈ o2, trName c ∉ recNames ((defRecs (sigOf o) kf e').map RK.toG))
    (hloop : ∀ e ∈ o, ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → IsLoopB b →
      ∀ Aj x Bj, defRecs (sigOf o) kf e = Aj ++ x :: Bj →
        AvoidP (fun n => (recNames ((x :: Bj).map RK.toG)).contains n) x) :
    ∀ x ys, x :: ys <:+ genClose kf o → AvoidP (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x :=
  avoidP_genClose hnd
    (fun e he => within_defRecs (sigOf o) kf e (hD e he) (hbody e he) (hloop e he))
    (fun o1 e o2 ho x hx => by
      have he : e ∈ o := ho ▸ List.mem_append_right _ List.mem_cons_self
      refine AvoidP.mono (fun n hn => ?_) (cross_def (sigOf o) kf e o2 (hD e he) (hI o1 e o2 ho)
        (fun e' he' => hcl e' (ho ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he')))
        (hcall o1 e o2 ho) x hx)
      simp only [Bool.and_eq_true] at hn
      exact hn.1)

/-! ## two of `avoidP_prog`'s hypotheses from simpler facts -/

theorem dd_cover : ∀ (F acc : List RK), ∀ y ∈ F, ∃ z ∈ F.foldl ddStepE acc, z.toG = y.toG
  | [], _, y, h => by simp at h
  | f :: F, acc, y, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∃ z ∈ ddStepE acc y, z.toG = y.toG := by
        unfold ddStepE; split
        · rename_i hd; obtain ⟨z, hz, e⟩ := List.any_eq_true.mp hd; exact ⟨z, hz, of_decide_eq_true e⟩
        · exact ⟨y, by simp, rfl⟩
      obtain ⟨z, hz, e⟩ := this
      exact ⟨z, (dd_prefix F _).subset hz, e⟩
    · exact dd_cover F _ y h

/-- `hcl` from `ProgCk`'s first conjunct: `dedupRK` keeps an equal copy of every record -/
theorem hcl_of {kf : Nat} {o : List (String × X × X)} (hR : (recNames (groupsOf kf o)).all closeName = true) :
    ∀ e ∈ o, ∀ n ∈ recNames ((defRecs (sigOf o) kf e).map RK.toG), closeName n = true := by
  intro e he n hn
  obtain ⟨y, hy, hny⟩ := mem_recNames_map.mp hn
  obtain ⟨z, hz, hzy⟩ := dd_cover (o.flatMap (defRecs (sigOf o) kf)) [] y (List.mem_flatMap.mpr ⟨e, he, hy⟩)
  refine List.all_eq_true.mp hR n (mem_recNames_map.mpr ⟨z, ?_, hzy ▸ hny⟩)
  show z ∈ dedupRK _
  rw [dedupRK_foldl]; exact hz

/-- `hcall` from "every program-named constant of a body is an EARLIER def's name" (emitXs_calls) and
incomparable def names -/
theorem hcall_of {kf : Nat} {o : List (String × X × X)}
    (hD : ∀ e ∈ o, ProgRoot (trName e.1))
    (hInc : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ e1 ∈ o1, ∀ e' ∈ o2, Incomp (trName e1.1) (trName e'.1))
    (hc : ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true → ∃ e1 ∈ o1, trName c = trName e1.1) :
    ∀ o1 e o2, o = o1 ++ e :: o2 → ∀ ps res b, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some b → ∀ c ∈ xcsA b, closeName (trName c) = true →
      ∀ e' ∈ o2, trName c ∉ recNames ((defRecs (sigOf o) kf e').map RK.toG) := by
  intro o1 e o2 ho ps res b hs hb c hc' hcn e' he'
  obtain ⟨e1, he1, hce⟩ := hc o1 e o2 ho ps res b hs hb c hc' hcn
  rw [hce]
  exact notMem_defRecs (sigOf o) kf (hD e1 (ho ▸ List.mem_append_left _ he1)) (hInc o1 e o2 ho e1 he1 e' he')
    (IsPre.refl _)

end Bridge.Close
