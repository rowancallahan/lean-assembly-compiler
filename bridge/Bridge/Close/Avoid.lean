/- Bridge.Close.Avoid (PROGCK-ALT-C): `kindB` at the FULL table gives `kindB` at the suffix table.

Every table read in `kindB` is an `infer` call (through `tyOk`, `sortTyB`, `decOk`, `nok`) or a lookup at a fixed
name. `infer` reads the table only at the head constants of the term it types (`infer_off`). So a record whose
checked terms avoid the names still to come (`AvoidK`) passes `kindB` at `tabOff tabF L` iff at `tabF`
(`kindB_off`), and `allSuf` follows from `kindB` at the full table plus a purely syntactic avoidance fact per
suffix (`allSuf_full`). -/
import Bridge.Close.Lists
import Bridge.Close.Restrict

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

section
variable {tab : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem avoidC_apps_of : ∀ {f : Expr} {as : List Expr}, avoidC L f = true → (∀ a ∈ as, avoidC L a = true) →
    avoidC L (apps f as) = true
  | _, [], h, _ => h
  | f, a :: as, h, ha => avoidC_apps_of (f := .app f a) (by simp [avoidC, h, ha a List.mem_cons_self])
      fun b hb => ha b (List.mem_cons_of_mem _ hb)

mutual
theorem infer_off : ∀ (k : Nat) {Γ : List Expr} (e : Expr), avoidC L e = true →
    infer (tabOff tab L) eqs Γ k e = infer tab eqs Γ k e
  | 0, _, _, _ => by simp [infer]
  | k + 1, Γ, e, ha => by
    unfold infer
    split
    · rfl
    · rfl
    · rfl
    · split
      · rename_i n us as hsp
        have he := spine_apps e
        rw [hsp] at he
        rw [he] at ha
        obtain ⟨hc, has⟩ := avoidC_apps ha
        simp only [avoidC, Bool.not_eq_true'] at hc
        rw [tabOff_ag tab L n hc]
        cases tab n with
        | none => rfl
        | some h => simp only [chkArgs_off k h.ps us h.Ts as [] has]
      · rfl
theorem chkArgs_off : ∀ (k : Nat) {Γ : List Expr} (ps : List Name) (us : List Level) (Ts as done : List Expr),
    (∀ a ∈ as, avoidC L a = true) →
    chkArgs (tabOff tab L) eqs Γ k ps us Ts as done = chkArgs tab eqs Γ k ps us Ts as done
  | 0, _, _, _, _, _, _, _ => by simp [chkArgs]
  | _ + 1, _, _, _, [], [], _, _ => by simp [chkArgs]
  | k + 1, Γ, ps, us, T :: Ts, a :: as, done, h => by
    simp only [chkArgs]
    rw [infer_off k a (h a List.mem_cons_self),
      chkArgs_off k ps us Ts as (a :: done) fun b hb => h b (List.mem_cons_of_mem _ hb)]
  | _ + 1, _, _, _, [], _ :: _, _, _ | _ + 1, _, _, _, _ :: _, [], _, _ => by simp [chkArgs]
end

theorem tyOk_off {Γ : List Expr} {k : Nat} {e S : Expr} (h : avoidC L e = true) :
    Engine.tyOk (tabOff tab L) eqs Γ k e S = Engine.tyOk tab eqs Γ k e S := by
  unfold Engine.tyOk; rw [infer_off k e h]

theorem sortTyB_off {k : Nat} {T : Expr} (h : avoidC L T = true) :
    sortTyB (tabOff tab L) eqs k T = sortTyB tab eqs k T := by
  unfold sortTyB; rw [infer_off k T h]

theorem decOk_off {Γ : List Expr} {k : Nat} {nc nd : Expr} (h : avoidC L nc = true) :
    decOk (tabOff tab L) eqs Γ k nc nd = decOk tab eqs Γ k nc nd := by
  unfold decOk deqOk
  split
  · simp only [avoidC, Bool.and_eq_true] at h
    simp only [tyOk_off h.1.2.1.2, tyOk_off h.1.2.2]
  · rfl

theorem decX_off {Γ : List Expr} {k : Nat} {Lc : List (Expr × Expr)} {nc nd td : Expr} (h : avoidC L nc = true) :
    decX (tabOff tab L) eqs Γ k Lc nc nd td = decX tab eqs Γ k Lc nc nd td := by
  unfold decX
  split
  · simp only [avoidC, Bool.and_eq_true] at h
    simp only [tyOk_off h.1.2.1.2, tyOk_off h.1.2.2]
  · rfl

end

/-! ## the constants of a normal form -/

/-- `x` mentions no constant whose translated name is in `L` -/
def avoidX (L : Name → Bool) : X → Bool
  | .c n _ => !L (trName n)
  | .app f a | .lam f a | .pi f a => avoidX L f && avoidX L a
  | .lt _ t v b => avoidX L t && avoidX L v && avoidX L b
  | _ => true

/-- the fixed prelude names a normal form or a shape type can mention -/
def fixS : List String := ["UInt64", "Buf", "List", "UInt8", "Nat", "Prod", "Prod.mk", "ite", "deq.u64", "deq.nat",
  "Eq", "UInt64.ofNat"]

def FixOff (L : Name → Bool) : Prop := ∀ s ∈ fixS, L (trName s) = false

/-- no aux name of def `d` is in `L` -/
def AuxOff (L : Name → Bool) (d : Name) : Prop := ∀ j, L (kname d j) = false ∧ ∀ t, L (kbname d j t) = false

section
variable {L : Name → Bool}

theorem avoidC_tr : ∀ {x : X}, avoidX L x = true → avoidC L (tr x) = true
  | .bv _, _ | .nat _, _ => rfl
  | .c n _, h => by simpa [avoidX, avoidC, tr] using h
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [avoidX, Bool.and_eq_true] at h
    simp [tr, avoidC, avoidC_tr h.1, avoidC_tr h.2]
  | .lt _ t v b, h => by
    simp only [avoidX, Bool.and_eq_true] at h
    simp [tr, avoidC, avoidC_tr h.1.1, avoidC_tr h.1.2, avoidC_tr h.2]

theorem avoidX_shTy (hF : FixOff L) : ∀ s : Sh, avoidX L (shTy s) = true
  | .uw => by simp [shTy, U, avoidX, hF "UInt64" (by simp [fixS])]
  | .bf => by simp [shTy, avoidX, hF "Buf" (by simp [fixS])]
  | .nt => by simp [shTy, avoidX, hF "Nat" (by simp [fixS])]
  | .ls => by simp [shTy, avoidX, hF "List" (by simp [fixS]), hF "UInt8" (by simp [fixS])]
  | .p a b => by
    simp [shTy, ExprSpec.apps, avoidX, hF "Prod" (by simp [fixS]), avoidX_shTy hF a, avoidX_shTy hF b]

theorem avoidC_trS (hF : FixOff L) (s : Sh) : avoidC L (trS s) = true := avoidC_tr (avoidX_shTy hF s)

theorem avoidC_bvarsE : ∀ n, ∀ a ∈ bvarsE n, avoidC L a = true
  | 0, _, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact avoidC_bvarsE n a h

theorem avoidC_decOf (hF : FixOff L) {nc nd : Expr} (hc : avoidC L nc = true) (hd : avoidC L nd = true) :
    avoidC L (decOf nc nd) = true := by
  have hu : L (nm2 "deq" "u64") = false := hF "deq.u64" (by simp [fixS])
  have hn : L (nm2 "deq" "nat") = false := hF "deq.nat" (by simp [fixS])
  unfold decOf
  split
  · simp_all [avoidC]
  · simp only [avoidC, Bool.and_eq_true] at hc
    split <;> simp_all [avoidC]
  · exact hd

theorem avoidC_N (hF : FixOff L) {d : Name} (hA : AuxOff L d) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), avoidX L x = true → avoidC L (N d i Γ x) = true := by
  intro i Γ x hx
  induction i, Γ, x using N.induct with
  | case1 | case3 => rfl
  | case2 n ls => simpa [N, avoidX, avoidC] using hx
  | case4 t b | case5 t b =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp [N, avoidC, avoidC_tr hx.1, avoidC_tr hx.2]
  | case6 i Γ nd t v b ih =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [N]
    refine avoidC_apps_of (by simp [avoidC, (hA i).1]) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact avoidC_bvarsE _ a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact ih hx.1.2
  | case7 i Γ ls A B Mo v T1 T2 body ih =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [N]
    refine avoidC_apps_of (by simp [avoidC, (hA i).1]) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact avoidC_bvarsE _ a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact ih (by simp_all)
  | case8 i Γ ls T c dd t f ihc ihd =>
    simp only [avoidX, Bool.and_eq_true] at hx
    have hc := ihc (by simp_all)
    have hd := ihd (by simp_all)
    simp only [N]
    refine avoidC_apps_of (by simpa [avoidC] using hF "ite" (by simp [fixS])) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact avoidC_tr (by simp_all)
    · exact hc
    · exact avoidC_decOf hF hc hd
    · exact avoidC_apps_of (by simp [avoidC, ((hA i).2 true)]) (avoidC_bvarsE _)
    · exact avoidC_apps_of (by simp [avoidC, ((hA i).2 false)]) (avoidC_bvarsE _)
  | case9 i Γ f a _ _ ihf iha =>
    simp only [avoidX, Bool.and_eq_true] at hx
    simp [N, avoidC, ihf hx.1, iha hx.2]

end

/-! ## `nok` and `kindB` at the restricted table -/

theorem all_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

section
variable {sig : String → Option (List Sh × Sh)} {kf K : Nat} {tab : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

theorem nok_off (hF : FixOff L) {d : Name} (hA : AuxOff L d) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), avoidX L x = true →
      nok sig kf K (tabOff tab L) eqs d i Γ x = nok sig kf K tab eqs d i Γ x := by
  intro i Γ x hx
  have hN := avoidC_N hF hA
  have hS := avoidC_trS hF
  revert hx
  induction i, Γ, x using nok.induct sig kf with
  | _ =>
    intro hx
    simp only [avoidX, Bool.and_eq_true] at hx
    simp_all only [nok, tyOk_off, decX_off]

/-- the `deq` equations mention no name of `L` -/
def DeqOff (L : Name → Bool) : Prop :=
  ∀ t ∈ deqThms, avoidC L t.S = true ∧ avoidC L t.lhs = true ∧ avoidC L t.rhs = true

theorem deqB_off (h : DeqOff L) : deqB (tabOff tab L) eqs K = deqB tab eqs K := by
  unfold deqB
  refine all_congr' fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [tyOk_off h1, tyOk_off h2, tyOk_off h3]

/-- **the avoidance condition** of a record: its checked terms mention no name of `L` -/
def AvoidK (sig : String → Option (List Sh × Sh)) (kf : Nat) (L : Name → Bool) : RK → Prop
  | .aux t _ _ => FixOff L ∧ (∀ T ∈ t.Ts, avoidC L T = true) ∧ avoidC L t.S = true ∧ avoidC L t.rhs = true
  | .cs envTs A B S rhs a0 b0 _ _ _ => FixOff L ∧ (∀ T ∈ envTs ++ [A, B], avoidC L T = true) ∧
      avoidC L a0 = true ∧ avoidC L b0 = true ∧ avoidC L S = true ∧ avoidC L rhs = true
  | .pd ps _ b n _ _ => FixOff L ∧ DeqOff L ∧ avoidX L b = true ∧ AuxOff L n ∧
      ∀ p ∈ auxRecs sig kf n 0 ps.reverse b, L p.1 = false
  | .it _ => FixOff L ∧ DeqOff L
  | .lp .. => True

theorem fix_off {L : Name → Bool} (hF : FixOff L) {s : String} (hs : s ∈ fixS) {n : Name} (e : trName s = n) :
    L n = false := e ▸ hF s hs

/-- **`kindB` restricts**: under `AvoidK`, the check at `tabOff tab L` is the check at `tab` -/
theorem kindB_off {R : List (List Ent)} : ∀ (x : RK), AvoidK sig kf L x →
    kindB (tabOff tab L) eqs K sig kf R x = kindB tab eqs K sig kf R x
  | .aux t k _, ⟨hF, hTs, hS, hr⟩ => by
    simp only [kindB, auxStepB]
    rw [tyOk_off hS, tyOk_off hr, all_congr' (l := t.Ts) (p := fun T => EngineLam.wfk 0 T && sortTyB (tabOff tab L) eqs K T)
        (q := fun T => EngineLam.wfk 0 T && sortTyB tab eqs K T) fun T hT => by rw [sortTyB_off (hTs T hT)],
      tabOff_ag tab L _ (fix_off hF (s := "Eq") (by simp [fixS]) (by decide))]
  | .cs envTs A B S rhs a0 b0 k n _, ⟨hF, hTs, ha0, hb0, hS, hr⟩ => by
    have hA := hTs A (by simp)
    have hB := hTs B (by simp)
    simp only [kindB, csB]
    rw [tabOff_ag tab L _ (fix_off hF (s := "Prod") (by simp [fixS]) (by decide)),
      tabOff_ag tab L _ (fix_off hF (s := "Prod.mk") (by simp [fixS]) (by decide)),
      all_congr' (l := envTs ++ [A, B]) (p := sortTyB (tabOff tab L) eqs K) (q := sortTyB tab eqs K)
        fun T hT => sortTyB_off (hTs T hT),
      tyOk_off hA, tyOk_off hB, tyOk_off ha0, tyOk_off hb0, tyOk_off hS, tyOk_off hS, tyOk_off hr]
  | .pd ps res b n en _, ⟨hF, hD, hb, hA, hR⟩ => by
    simp only [kindB, pdB]
    rw [tabOff_ag tab L _ (fix_off hF (s := "Prod") (by simp [fixS]) (by decide)), deqB_off hD,
      nok_off hF hA 0 ps.reverse b hb, tyOk_off (avoidC_N hF hA 0 _ b hb), tyOk_off (avoidC_trS hF res),
      all_congr' (l := ps) fun s _ => by rw [tyOk_off (avoidC_trS hF s)],
      all_congr' (l := auxRecs sig kf n 0 ps.reverse b) fun p hp => by rw [tabOff_ag tab L _ (hR p hp)]]
  | .it s, ⟨hF, hD⟩ => by
    simp only [kindB, itB]
    rw [deqB_off hD, tabOff_ag tab L _ (fix_off hF (s := "UInt64.ofNat") (by simp [fixS]) (by decide)),
      tyOk_off (avoidC_trS hF s)]
  | .lp .., _ => rfl

/-- a loop group's check, at the table of the names before it (`Close.LoopGroup`; ALT-B's `lpAt_of_full`) -/
def LpOk (tabF : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (R : List (List Ent)) (ys : List RK) : RK → Prop
  | .lp nS rest res z s iz isu sAux hint =>
    lpB (tabB tabF (ys.map RK.toG)) eqs K sig kf R nS rest res z s iz isu sAux hint = true
  | _ => True

def RK.isLp : RK → Bool
  | .lp .. => true
  | _ => false

/-- **`allSuf` from the full table**: `kindB` at `tabF` for every non-loop record, each record's checked terms avoid
the names of itself and the records after it, and each loop group passes at the table before it -/
theorem allSuf_full {tabF : Tab} {R : List (List Ent)} : ∀ (xs : List RK),
    (∀ x ∈ xs, x.isLp = false → kindB tabF eqs K sig kf R x = true) →
    (∀ x ys, x :: ys <:+ xs → AvoidK sig kf (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x) →
    (∀ x ys, x :: ys <:+ xs → LpOk tabF eqs K sig kf R ys x) →
    allSuf tabF eqs K sig kf R xs = true
  | [], _, _, _ => rfl
  | x :: xs, hk, hav, hlp => by
    simp only [allSuf, Bool.and_eq_true]
    refine ⟨?_, allSuf_full xs (fun y hy => hk y (List.mem_cons_of_mem _ hy))
      (fun y ys h => hav y ys (h.trans (List.suffix_cons x xs)))
      (fun y ys h => hlp y ys (h.trans (List.suffix_cons x xs)))⟩
    have hl := hlp x xs (List.suffix_refl _)
    cases x with
    | lp nS rest res z s iz isu sAux hint => exact hl
    | _ =>
      unfold tabB
      rw [kindB_off _ (hav _ xs (List.suffix_refl _))]
      exact hk _ List.mem_cons_self rfl

end

/-! ## the prelude part of `AvoidK`: from `ProgCk`'s `recNames R` being non-prelude names -/

theorem avoidC_mono {L L' : Name → Bool} (h : ∀ n, L n = true → L' n = true) :
    ∀ {e : Expr}, avoidC L' e = true → avoidC L e = true
  | .const n _, he => by
    simp only [avoidC, Bool.not_eq_true'] at he ⊢
    cases hn : L n
    · rfl
    · rw [h n hn] at he; cases he
  | .app f a, he | .lam f a _, he | .forallE f a _, he => by
    simp only [avoidC, Bool.and_eq_true] at he ⊢; exact ⟨avoidC_mono h he.1, avoidC_mono h he.2⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .letE .., _ | .lit _, _ | .proj .., _ => rfl

/-- `L` holds only the program's names (`closeName`: `nanoProg.…`, `m`, `ite_*.p_…`) -/
def NoPre (L : Name → Bool) : Prop := ∀ n, L n = true → closeName n = true

theorem fixS_pre : fixS.all (fun s => !closeName (trName s)) = true := by decide +kernel

theorem fixOff_of {L : Name → Bool} (h : NoPre L) : FixOff L := fun s hs => by
  cases hn : L (trName s)
  · rfl
  · have := List.all_eq_true.mp fixS_pre s hs
    rw [h _ hn] at this; cases this

theorem deq_pre : deqThms.all (fun t => avoidC closeName t.S && avoidC closeName t.lhs &&
    avoidC closeName t.rhs) = true := by decide +kernel

theorem deqOff_of {L : Name → Bool} (h : NoPre L) : DeqOff L := fun t ht => by
  have hm : ∀ n, L n = true → closeName n = true := h
  have := List.all_eq_true.mp deq_pre t ht
  simp only [Bool.and_eq_true] at this
  exact ⟨avoidC_mono hm this.1.1, avoidC_mono hm this.1.2, avoidC_mono hm this.2⟩

theorem recNames_suffix {L R : List (List Ent)} (h : L <:+ R) {n : Name} (hn : n ∈ recNames L) : n ∈ recNames R := by
  rw [recNames_eq] at hn ⊢
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  obtain ⟨g, hg, heg⟩ := List.mem_flatten.mp he
  exact List.mem_map.mpr ⟨e, List.mem_flatten.mpr ⟨g, h.subset hg, heg⟩, rfl⟩

/-- a suffix of `R`'s names holds no prelude name when `R`'s names hold none (`ProgCk`'s first conjunct) -/
theorem noPre_suffix {R L : List (List Ent)} (hR : (recNames R).all closeName = true) (h : L <:+ R) :
    NoPre (fun n => (recNames L).contains n) := fun n hn =>
  List.all_eq_true.mp hR n (recNames_suffix h (List.contains_iff_mem.mp hn))

/-! ## aux heads are position names -/

theorem auxRecs_off {sig : String → Option (List Sh × Sh)} {kf : Nat} {L : Name → Bool} {d : Name}
    (hA : AuxOff L d) : ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ p ∈ auxRecs sig kf d i Γ x, L p.1 = false := by
  have h1 : ∀ j, L (kname d j) = false := fun j => (hA j).1
  have h2 : ∀ j t, L (kbname d j t) = false := fun j => (hA j).2
  intro i Γ x
  induction i, Γ, x using auxRecs.induct sig kf with
  | _ =>
    simp_all [auxRecs, or_imp, forall_and]
    all_goals (repeat' apply And.intro) <;> assumption

/-! ## the program part of the avoidance, and `allSuf` for `ProgCk` -/

/-- the program-specific part of `AvoidK` (the prelude part follows from `NoPre`) -/
def AvoidP (L : Name → Bool) : RK → Prop
  | .aux t _ _ => (∀ T ∈ t.Ts, avoidC L T = true) ∧ avoidC L t.S = true ∧ avoidC L t.rhs = true
  | .cs envTs A B S rhs a0 b0 _ _ _ => (∀ T ∈ envTs ++ [A, B], avoidC L T = true) ∧
      avoidC L a0 = true ∧ avoidC L b0 = true ∧ avoidC L S = true ∧ avoidC L rhs = true
  | .pd _ _ b n _ _ => avoidX L b = true ∧ AuxOff L n
  | .it _ => True
  | .lp .. => True

theorem avoidK_of {sig : String → Option (List Sh × Sh)} {kf : Nat} {L : Name → Bool} (hN : NoPre L) :
    ∀ x : RK, AvoidP L x → AvoidK sig kf L x
  | .aux .., h => ⟨fixOff_of hN, h⟩
  | .cs .., h => ⟨fixOff_of hN, h⟩
  | .pd ps _ b _ _ _, ⟨hb, hA⟩ => ⟨fixOff_of hN, deqOff_of hN, hb, hA, auxRecs_off hA 0 ps.reverse b⟩
  | .it _, _ => ⟨fixOff_of hN, deqOff_of hN⟩
  | .lp .., _ => trivial

/-- **`ProgCk`'s `allSuf` conjunct, from the full table**: given `ProgCk`'s first conjunct (every record name is a
`closeName`), `kindB` at `tabF` for every non-loop record, the program part of the avoidance at every suffix, and the
loop groups' own check (`LpOk`, ALT-B) -/
theorem allSuf_prog {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {xs : List RK} (hR : (recNames (xs.map RK.toG)).all closeName = true)
    (hk : ∀ x ∈ xs, x.isLp = false → kindB tabF eqs K sig kf (xs.map RK.toG) x = true)
    (hav : ∀ x ys, x :: ys <:+ xs → AvoidP (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x)
    (hlp : ∀ x ys, x :: ys <:+ xs → LpOk tabF eqs K sig kf (xs.map RK.toG) ys x) :
    allSuf tabF eqs K sig kf (xs.map RK.toG) xs = true :=
  allSuf_full xs hk (fun x ys h => avoidK_of (noPre_suffix hR (h.map _)) x (hav x ys h)) hlp

end Bridge.Close
