/- Bridge.Close.Every: **the program in EVERY model of the prelude and the program, and that there is one**, said in con-leche's own
terms (`IsModel`, `Expr.eval`).  `close_prog` builds one model from a model of the prelude; here:
* `every_model`: any model of the prelude and the program's defs has the values of the built one, because a def has the value of
  its body, and the body mentions the prelude and earlier defs only (`Order.lean`);
* `some_model`: with the built values, any model of the prelude is one of the prelude and the program's defs. -/
import Bridge.Close.Final
import Bridge.Close.FullLpMain
import Bridge.Close.Order
import Bridge.Gen.MainSig

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 encL)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-! ## the program as declarations -/

/-- a def of the program as con-leche's constant: its name, its type, its stored value -/
def defC (e : String × X × X) : ConstantInfo :=
  .defnInfo ⟨trName e.1, [], tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty⟩ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) (.regular 1)
/-- the program's defs (every name but `m` in `nanoProg`) as con-leche's declarations -/
def progDecls (o : List (String × X × X)) : List Declaration := (renameProg o).map fun e =>
  .defnDecl ⟨trName e.1, [], tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty⟩ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) (.regular 1)

/-! ## what the prelude must have besides `PreOk` -/

/-- no name of the program's kind (`closeName`) occurs -/
def avoids : Expr → Bool
  | .const m _ => !closeName m
  | .app f a => avoids f && avoids a
  | .lam t b | .forallE t b => avoids t && avoids b
  | .letE t v b => avoids t && avoids v && avoids b
  | .proj _ _ e => avoids e
  | .lit (.natVal _) => true
  | .lit _ => false
  | .bvar _ | .fvar .. | .sort _ => true
/-- a constant's own terms have no name of the program's kind -/
def constAvoids (c : ConstantInfo) : Bool := !closeName c.name && avoids c.toConstantVal.type && match c with
  | .defnInfo _ e _ => avoids e
  | .recInfo cv mI rP _ rules => (List.range rules.length).all fun i => match rules[i]? with
    | some rl => match iotaEqOf cv mI rP i rl with
      | some q => q.binders.all avoids && avoids q.lhs && avoids q.rhs
      | none => true
    | none => true
  | _ => true
/-- the constants that a stored value, a type or a byte list may mention -/
def useCs : List Name := preCs ++ fixedN ++ [nm2 "List" "cons", nm2 "List" "nil", nm2 "UInt8" "ofNat", natZeroName, natSuccName]
/-- **the whole check of the prelude** -/
def PreludeOk (pre : Array Declaration) : Bool :=
  PreOk pre && useCs.all (fun n => ((envOf pre).find? n).isSome) && (constantsOf pre.toList).all constAvoids

/-! ## con-leche's `eval` from the relation, for a model that agrees on the names that occur -/

theorem _root_.Bridge.Denotes.eval_of {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} (σ : Nat → V) {M : Name → List Nat → V} {P : Name → Bool}
    (hz : P natZeroName = true) (hs : P natSuccName = true)
    (hM : ∀ n, P n = true → ∀ ci, env.find? n = some ci → ∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
      M n (us.map (Level.eval φ)) = cval n (Level.substFn φ ci.toConstantVal.levelParams us))
    {ρ : BVarIdx → V} {e : Expr} {x : V} (h : Denotes cval env φ ρ e x) : allCE P e = true → Expr.eval M φ σ ρ e = x := by
  induction h with
  | bvar | sort => exact fun _ => rfl
  | const hf hl => exact fun h => hM _ h _ hf _ hl
  | app _ _ ihf iha => intro h; simp only [allCE, Bool.and_eq_true] at h; simp only [Expr.eval, ihf h.1, iha h.2]
  | lam _ _ ihA ihF =>
    intro h; simp only [allCE, Bool.and_eq_true] at h
    simp only [Expr.eval, ihA h.1]; exact lamV_congr fun x hx => ihF x hx h.2
  | pi _ _ ihA ihB =>
    intro h; simp only [allCE, Bool.and_eq_true] at h
    simp only [Expr.eval, ihA h.1]; exact piV_congr fun x hx => ihB x hx h.2
  | letE => intro h; simp [allCE] at h
  | proj _ ih => intro h; simp only [Expr.eval, ih h]
  | @natLit ρ n X _ ih =>
    intro _; rw [← ih (by cases n <;> simp [natLitToConstructor, allCE, hz, hs])]; cases n <;> rfl

/-! ## the environment of the program's records -/

theorem find_extG_lp : ∀ (g : List Ent) (env : Env) {n : Name} {c : ConstantInfo}, (extG env g).find? n = some c →
    c.toConstantVal.levelParams = [] ∨ env.find? n = some c
  | [], _, _, _, h => .inr h
  | e :: es, env, n, c, h => by
    rcases find_extG_lp es _ h with h | h
    · exact .inl h
    · rw [find_ext] at h; split at h
      · cases h; left; cases e <;> rfl
      · exact .inr h
theorem find_extL_lp : ∀ (L : List (List Ent)) (env : Env) {n : Name} {c : ConstantInfo}, (extL env L).find? n = some c →
    c.toConstantVal.levelParams = [] ∨ env.find? n = some c
  | [], _, _, _, h => .inr h
  | g :: gs, env, n, c, h => (find_extL_lp gs _ h).elim .inl fun h => find_extG_lp g env h
theorem mem_extG : ∀ (g : List Ent) (env : Env) {c : ConstantInfo}, (c ∈ env.consts ∨ ∃ e ∈ g, e.ci = c) → c ∈ (extG env g).consts
  | [], _, _, h => h.elim id fun ⟨_, h, _⟩ => by cases h
  | e :: es, env, c, h => mem_extG es _ (by
    rcases h with h | ⟨x, hx, rfl⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl List.mem_cons_self
      · exact .inr ⟨x, hx, rfl⟩)
theorem mem_extL : ∀ (L : List (List Ent)) (env : Env) {c : ConstantInfo}, (c ∈ env.consts ∨ ∃ g ∈ L, ∃ e ∈ g, e.ci = c) → c ∈ (extL env L).consts
  | [], _, _, h => h.elim id fun ⟨_, h, _⟩ => by cases h
  | g :: gs, env, c, h => mem_extL gs _ (by
    rcases h with h | ⟨g', hg, h⟩
    · exact .inl (mem_extG g env (.inl h))
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl (mem_extG _ env (.inr h))
      · exact .inr ⟨g', hg, h⟩)

/-! ## a def's constants -/

theorem tr_noSorry {n : Name} : ∀ x : X, allCE (fun m => m != n) (tr x) = true → (tr x).mentionsAnyConst [n] = false
  | .c m _, h => by
    simp only [tr, allCE, bne_iff_ne, ne_eq] at h
    simpa [tr, Expr.mentionsAnyConst] using h
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [tr, allCE, Bool.and_eq_true] at h
    simp only [tr, Expr.mentionsAnyConst, tr_noSorry _ h.1, tr_noSorry _ h.2, Bool.or_self]
  | .lt _ t v b, h => by
    simp only [tr, allCE, Bool.and_eq_true] at h
    simp only [tr, Expr.mentionsAnyConst, tr_noSorry _ h.1.1, tr_noSorry _ h.1.2, tr_noSorry _ h.2, Bool.or_self]
  | .bv _, _ | .nat _, _ => rfl

section
variable {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat} (hprog : Gen.progOkB kf (renameProg o) = true)
include h hprog

theorem allCE_ty {P : Name → Bool} (hF : ∀ m ∈ fixedN, P m = true) {e : String × X × X} (he : e ∈ renameProg o) :
    allCE P (tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty) = true := by
  have hgt : (Gen.genDef e.1 e.2.1 e.2.2).1.ty = e.2.1 := by simp only [Gen.genDef]; split <;> rfl
  have hsh := List.all_eq_true.mp (Gen.ShapeB.emitXs_shapeB_ren h) _ he
  have hent : Gen.entryOkB (sigOf (renameProg o)) kf e = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1 _ he
  unfold Gen.entryOkB at hent; unfold shapeB at hsh
  cases hs : sigTy e.2.1 with
  | none => rw [hs] at hent; cases hent
  | some p =>
    rw [hs] at hsh; simp only [Bool.and_eq_true, beq_iff_eq] at hsh
    rw [hgt, hsh.1, tr_ty]
    exact allCE_piV (allCE_trS hF _) _ fun T hT => by obtain ⟨s, -, rfl⟩ := List.mem_map.1 hT; exact allCE_trS hF s

/-- the names that a stored value mentions are the prelude's or a def's -/
theorem allCE_val {P : Name → Bool} (hF : ∀ m ∈ preCs, P m = true) (hd : ∀ e ∈ renameProg o, P (trName e.1) = true)
    {e : String × X × X} (he : e ∈ renameProg o) : allCE P (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) = true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  refine allCE_mono (fun m hm => ?_) (genVal_order h hprog hj)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
  rcases hm with hm | ⟨x, hx, rfl⟩
  · exact hF m hm
  · exact hd x (List.mem_of_mem_take hx)

theorem constantsOf_prog (pre : List Declaration) : constantsOf (pre ++ progDecls o) = constantsOf pre ++ (renameProg o).map defC := by
  have hs : closeName sorryAxName = false := by decide +kernel
  have : ∀ L : List (String × X × X), (∀ e ∈ L, e ∈ renameProg o) → constantsOf (L.map fun e =>
      .defnDecl ⟨trName e.1, [], tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty⟩ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) (.regular 1)) = L.map defC := by
    intro L
    induction L with
    | nil => exact fun _ => rfl
    | cons e L ih =>
      intro hL
      have hv := allCE_val h hprog (P := fun m => m != sorryAxName)
        (fun m hm => List.all_eq_true.mp (show preCs.all (fun m => m != sorryAxName) = true by decide +kernel) m hm)
        (fun e he => by
          have := close_def h hprog he
          simp only [bne_iff_ne, ne_eq]; intro e'; rw [e', hs] at this; cases this) (hL e List.mem_cons_self)
      simp only [constantsOf, List.map_cons, List.flatMap_cons, Declaration.constants, usesSorry, tr_noSorry _ hv]
      exact congrArg (defC e :: ·) (ih fun e he => hL e (List.mem_cons_of_mem _ he))
  simp only [constantsOf, List.flatMap_append, progDecls] at this ⊢
  rw [this _ fun _ h => h]
end

/-! ## the built model, and every model -/

theorem prog_ok {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) : ∃ kf, Gen.progOkB kf (renameProg o) = true := by
  obtain ⟨_, kf, hE⟩ := progCkE_emitXs h
  exact ⟨kf, by simp only [ProgCkE, Bool.and_eq_true] at hE; exact hE.1.2⟩

/-- what `close_prog` gives for an accepted source: a model of the prelude and the records with the prelude's values, in which each
def has the value of its body, and main at the input has the value of the output -/
theorem built (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {pre : Array Declaration}
    (hpre : PreludeOk pre = true) {M : Name → List Nat → V} (hM : IsModel V M (· ∈ constantsOf pre.toList)) :
    ∃ kf, Gen.progOkB kf (renameProg o) = true ∧ ∃ M' : Model V (envClose (envOf pre) kf (renameProg o)), CvalParams M' ∧
      (∀ n, closeName n = false → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci → ∀ (φ : LevelParam → Nat) (us : List Level),
        us.length = ci.toConstantVal.levelParams.length → M n (us.map (Level.eval φ)) = M'.cval n (Level.substFn φ ci.toConstantVal.levelParams us)) ∧
      (∀ n, closeName n = true → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci → ci.toConstantVal.levelParams = []) ∧
      (∀ e ∈ renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) (M'.cval (trName e.1) φ)) ∧
      (∀ e ∈ renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        ∃ T, Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty) T ∧ M'.cval (trName e.1) φ ∈ˢ T) ∧
      (∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        ∃ x, Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (encL inp) x ∧
          ∀ Y, Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (encL out) Y →
            Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ (push x ρ) (tr NanoTiny.mainX) Y) ∧
      (∀ (bs : List UInt8) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ Y,
        Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (encL bs) Y) ∧
      ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
        Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (encL b) Y →
        Denotes M'.cval (envClose (envOf pre) kf (renameProg o)) φ ρ (encL b') Y → b = b' := by
  simp only [PreludeOk, Bool.and_eq_true, List.all_eq_true] at hpre
  obtain ⟨⟨hok, -⟩, hav⟩ := hpre
  have henv : envOk (envOf pre) = true := by have := hok; simp only [PreOk, Bool.and_eq_true] at this; exact this.1.2
  obtain ⟨K, kf, hE⟩ := progCkE_emitXs h
  have hck := progCkN_of_emit h hE
  have hprog : Gen.progOkB kf (renameProg o) = true := by simp only [ProgCkE, Bool.and_eq_true] at hE; exact hE.1.2
  have hM : IsModel V M (· ∈ (envOf pre).consts) := hM
  obtain ⟨M', hP, hkeep, hδ, hrun, henc, hsep⟩ := close_prog V o (Model.of hM henv) (Model.of_params hM henv) hok hck
  have hR := List.all_eq_true.mp (recNames_emitXs h kf).1
  have hback : ∀ n, closeName n = false → n ∉ recNames (groupsOf kf (renameProg o)) := fun n hn hm => by rw [hR n hm] at hn; cases hn
  have hpreN : ∀ n ci, (envOf pre).find? n = some ci → closeName n = false := fun n ci hf => by
    have := hav ci (find_mem hf); simp only [constAvoids, Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [← find_name hf]; exact this.1.1
  refine ⟨kf, hprog, M', hP, fun n hn ci hf φ us hl => ?_, fun n hn ci hf => ?_, hδ, fun e he φ ρ => ?_, hrun, henc, hsep⟩
  · have hf0 : (envOf pre).find? n = some ci := by rw [← hf]; exact (find_extL_ne _ _ (hback n hn)).symm
    rw [hkeep n (hback n hn)]
    show _ = cvalOf M (envOf pre) n _
    rw [cvalOf_find hf0, map_substFn φ _ _ (envOk_lp henv _ (find_mem hf0)) hl]
  · exact (find_extL_lp _ _ hf).elim id fun hf0 => by rw [hpreN n ci hf0] at hn; cases hn
  · obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp (orig_rec hprog (Gen.ShapeB.emitXs_shapeB_ren h) e he)
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hge
    cases x with
    | t n s pf => cases hxe
    | d k T v hint =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hxe
      obtain ⟨T', dT, hm⟩ := M'.mem _ (mem_extL _ _ (.inr ⟨g, hg, _, hx, rfl⟩)) φ ρ
      refine ⟨T', ?_, ?_⟩
      · rw [← hxe.1.2]; exact dT
      · rw [← hxe.1.1]; exact hm

theorem useCs_shape : useCs.all (fun m => !closeName m) = true ∧ closeName (nm "m") = true := by decide +kernel
theorem encL_uses {P : Name → Bool} (hF : ∀ m ∈ useCs, P m = true) : ∀ bs : List UInt8, allCE P (encL bs) = true
  | [] => by
    show (P (nm2 "List" "nil") && P (nm "UInt8")) = true
    rw [hF _ (by decide +kernel), hF _ (by decide +kernel)]; rfl
  | b :: bs => by
    show (P (nm2 "List" "cons") && P (nm "UInt8") && (P (nm2 "UInt8" "ofNat") && true) && allCE P (encL bs)) = true
    rw [hF _ (by decide +kernel), hF _ (by decide +kernel), hF _ (by decide +kernel), encL_uses hF bs]; rfl

/-- the emitted main is a def of the program, and keeps its name -/
theorem main_mem {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) : ∃ e ∈ renameProg o, trName e.1 = nm "m" := by
  have hm := Bridge.Gen.MainSig.emitXs_main h
  cases hl : o.lookup "m" with
  | none => simp [sigOf, hl] at hm
  | some p =>
    refine ⟨_, List.mem_map_of_mem (GenCases.lookup_mem (ty := p.1) (body := p.2) hl), ?_⟩
    have : (renDom o).contains "m" = false := by simp [renDom]
    simp only [renN_of_not this]; decide +kernel

/-- **IN EVERY MODEL**: let `src` be accepted with the defs `o`, and `M` ANY con-leche model of the prelude `pre` and the program's defs.
Then (1) for every run of `o` from the input `inp` to the output `out`, `M` gives `m inp` and `out` the same value; and (2) `M` gives
different values to different byte lists (one of them shorter than 2^64). -/
theorem every_model (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {pre : Array Declaration}
    (hpre : PreludeOk pre = true) {M : Name → List Nat → V} (hM : IsModel V M (· ∈ constantsOf (pre.toList ++ progDecls o)))
    (φ : LevelParam → Nat) (σ : Nat → V) (ρ : BVarIdx → V) :
    (∀ inp out : List UInt8, Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
      Expr.eval M φ σ ρ (.app (.const (nm "m") []) (encL inp)) = Expr.eval M φ σ ρ (encL out)) ∧
    ∀ b b' : List UInt8, b.length < 2 ^ 64 → Expr.eval M φ σ ρ (encL b) = Expr.eval M φ σ ρ (encL b') → b = b' := by
  have ⟨_, hprog₀⟩ := prog_ok h
  obtain ⟨kf, hprog, M', hP, hpr, hlp, hδ, -, hrun, henc, hsep⟩ := built V h hpre (M := M) fun c hc => hM c (by
    show c ∈ constantsOf (pre.toList ++ progDecls o)
    rw [constantsOf_prog h hprog₀ pre.toList]; exact List.mem_append_left _ hc)
  have hU : ∀ m ∈ useCs, closeName m = false := fun m hm => by simpa using List.all_eq_true.mp useCs_shape.1 m hm
  have hz := hU natZeroName (by decide +kernel)
  have hs := hU natSuccName (by decide +kernel)
  -- the defs' values agree, one after the other
  let P : Nat → Name → Bool := fun j m => !closeName m || ((renameProg o).take j).any (trName ·.1 == m)
  have hag : ∀ j, ∀ n, P j n = true → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci → ∀ (φ : LevelParam → Nat) (us : List Level),
      us.length = ci.toConstantVal.levelParams.length → M n (us.map (Level.eval φ)) = M'.cval n (Level.substFn φ ci.toConstantVal.levelParams us) := by
    intro j
    induction j with
    | zero => intro n hn; exact hpr n (by simpa [P] using hn)
    | succ j ih =>
      intro n hn ci hf φ us hl
      cases hc : closeName n with
      | false => exact hpr n hc ci hf φ us hl
      | true =>
        simp only [P, hc, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hn
        obtain ⟨e, he, rfl⟩ := hn
        rw [List.take_add_one] at he
        rcases List.mem_append.1 he with he | he
        · exact ih _ (by simp only [P, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]; exact .inr ⟨e, he, rfl⟩) ci hf φ us hl
        · have he : (renameProg o)[j]? = some e := by simpa using he
          have hem := List.mem_of_getElem? he
          have hps := hlp _ hc ci hf
          rw [hps] at hl ⊢
          obtain rfl := List.length_eq_zero_iff.mp hl
          have hv := (hM (defC e) (by
            show defC e ∈ constantsOf (pre.toList ++ progDecls o)
            rw [constantsOf_prog h hprog pre.toList]; exact List.mem_append_right _ (List.mem_map_of_mem hem)) [] rfl).2
          have hd := (hδ e hem (Level.assign [] []) ρ₀).eval_of σ₀ (P := P j) (by simp [P, hz]) (by simp [P, hs])
            (fun n hn ci hf us hl => ih n hn ci hf _ us hl) (allCE_mono (fun m hm => by
              simp only [Bool.or_eq_true, List.contains_iff_mem] at hm
              simp only [P, Bool.or_eq_true, Bool.not_eq_true']
              exact hm.imp (fun hm => hU m (List.mem_append_left _ (List.mem_append_left _ hm))) id) (genVal_order h hprog he))
          rw [hP _ ci hf (Level.substFn φ [] []) (Level.assign [] []) (by rw [hps]; simp), ← hd]
          exact hv
  have hall : ∀ n, P (renameProg o).length n = true → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci → ∀ us : List Level,
      us.length = ci.toConstantVal.levelParams.length → M n (us.map (Level.eval φ)) = M'.cval n (Level.substFn φ ci.toConstantVal.levelParams us) :=
    fun n hn ci hf us hl => hag _ n hn ci hf φ us hl
  have hzP : P (renameProg o).length natZeroName = true := by simp [P, hz]
  have hsP : P (renameProg o).length natSuccName = true := by simp [P, hs]
  have hE : ∀ bs : List UInt8, allCE (P (renameProg o).length) (encL bs) = true := encL_uses fun m hm => by simp [P, hU m hm]
  refine ⟨fun inp out hev => ?_, fun b b' hb e => ?_⟩
  · obtain ⟨x, dx, hY⟩ := hrun inp out hev φ ρ
    obtain ⟨Y, dY⟩ := henc out φ ρ
    have hm : allCE (P (renameProg o).length) (tr NanoTiny.mainX) = true := by
      obtain ⟨e, he, hem⟩ := main_mem h
      show (P (renameProg o).length (trName "m") && true) = true
      simp only [P, List.take_length, Bool.and_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact .inr ⟨e, he, hem⟩
    have h1 := (hY Y dY).eval_of σ hzP hsP hall hm
    have h2 := dx.eval_of σ hzP hsP hall (hE inp)
    have h3 := dY.eval_of σ hzP hsP hall (hE out)
    rw [h3, ← h1]
    show SetTheory.app _ (Expr.eval M φ σ ρ (encL inp)) = SetTheory.app _ x
    rw [h2]; rfl
  · obtain ⟨Y, dY⟩ := henc b φ ρ
    obtain ⟨Y', dY'⟩ := henc b' φ ρ
    have h2 := dY.eval_of σ hzP hsP hall (hE b)
    have h3 := dY'.eval_of σ hzP hsP hall (hE b')
    rw [h2, h3] at e; subst e
    exact hsep b b' hb φ ρ Y dY dY'

/-! ## there is one -/

/-- a def's value does not depend on the level assignment -/
theorem def_const {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat} (hprog : Gen.progOkB kf (renameProg o) = true)
    {pre : Array Declaration} (M' : Model V (envClose (envOf pre) kf (renameProg o))) (hP : CvalParams M')
    (hlp : ∀ n, closeName n = true → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci → ci.toConstantVal.levelParams = [])
    {e : String × X × X} (he : e ∈ renameProg o) (φ φ' : LevelParam → Nat) : M'.cval (trName e.1) φ = M'.cval (trName e.1) φ' := by
  obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp (orig_rec hprog (Gen.ShapeB.emitXs_shapeB_ren h) e he)
  obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hge
  cases x with
  | t n s pf => cases hxe
  | d k T v hint =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hxe
    have hm := mem_extL (groupsOf kf (renameProg o)) (envOf pre) (.inr ⟨g, hg, _, hx, rfl⟩)
    cases hf : (envClose (envOf pre) kf (renameProg o)).find? (trName e.1) with
    | none =>
      unfold Env.find? at hf
      have := List.find?_eq_none.mp hf _ hm
      exact absurd (by rw [← hxe.1.1]; exact beq_self_eq_true _) this
    | some ci => exact hP _ ci hf _ _ (by rw [hlp _ (close_def h hprog he) ci hf]; simp)

section
variable {M M1 : Name → List Nat → V} (hM1 : ∀ n, closeName n = false → M1 n = M n)
include hM1

theorem eval_avoid {φ : LevelParam → Nat} {σ : Nat → V} : ∀ {e : Expr} (ρ : BVarIdx → V), avoids e = true →
    Expr.eval M1 φ σ ρ e = Expr.eval M φ σ ρ e := by
  have hz : M1 natZeroName = M natZeroName := hM1 _ (by decide +kernel)
  have hs : M1 natSuccName = M natSuccName := hM1 _ (by decide +kernel)
  intro e
  induction e with
  | bvar | fvar | sort => intros; rfl
  | const m us => intro ρ h; simp only [avoids, Bool.not_eq_true'] at h; simp only [Expr.eval, hM1 m h]
  | lit l =>
    intro ρ h
    cases l with
    | natVal k =>
      show natLitVal M1 k = natLitVal M k
      clear h
      induction k with
      | zero => exact congrFun hz []
      | succ k ih => simp only [natLitVal, hs, ih]
    | _ => simp [avoids] at h
  | app f a hf ha => intro ρ h; simp only [avoids, Bool.and_eq_true] at h; simp only [Expr.eval, hf ρ h.1, ha ρ h.2]
  | lam t b ht hb | forallE t b ht hb =>
    intro ρ h; simp only [avoids, Bool.and_eq_true] at h
    simp only [Expr.eval, ht ρ h.1]; congr 1; funext x; exact hb _ h.2
  | letE t v b _ hv hb => intro ρ h; simp only [avoids, Bool.and_eq_true] at h; simp only [Expr.eval, hv ρ h.1.2]; exact hb _ h.2
  | proj s i e h => intro ρ h'; simp only [Expr.eval, h ρ h']

theorem binders_avoid {φ : LevelParam → Nat} : ∀ {ds : List Expr} {ρ : BVarIdx → V} {P Q : (BVarIdx → V) → Prop},
    ds.all avoids = true → (∀ ρ, P ρ → Q ρ) → ForallBinders V M φ ds ρ P → ForallBinders V M1 φ ds ρ Q
  | [], _, _, _, _, h, hp => h _ hp
  | d :: ds, ρ, _, _, ha, h, hp => fun x hx => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [eval_avoid hM1 ρ ha.1] at hx; exact binders_avoid ha.2 h (hp x hx)

/-- a constant that has no name of the program's kind keeps its clause when such names get values -/
theorem modelOf_avoid {c : ConstantInfo} (hc : constAvoids c = true) (h : ModelOf M c) : ModelOf M1 c := by
  intro vals hl
  have h := h vals hl
  unfold constAvoids at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hn, ht⟩, hr⟩ := hc
  refine ⟨by rw [hM1 _ hn, eval_avoid hM1 _ ht]; exact h.1, ?_⟩
  cases c with
  | defnInfo cv e hint => simp only at hr h ⊢; rw [hM1 _ hn, eval_avoid hM1 _ hr]; exact h.2
  | recInfo cv mI rP k rules =>
    simp only at hr h ⊢
    intro i rl hi q hq
    have hlt : i < rules.length := (List.getElem?_eq_some_iff.mp hi).1
    have := List.all_eq_true.mp hr i (List.mem_range.mpr hlt)
    rw [hi] at this; simp only [hq, Bool.and_eq_true] at this
    exact binders_avoid hM1 this.1.1 (fun ρ e => by rw [eval_avoid hM1 _ this.1.2, eval_avoid hM1 _ this.2]; exact e) (h.2 i rl hi q hq)
  | _ => trivial
end

open Classical in
/-- **THERE IS ONE**: every model of the prelude becomes a model of the prelude and the program's defs, and keeps its values at every
name outside the program (`closeName`) -/
theorem some_model (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {pre : Array Declaration}
    (hpre : PreludeOk pre = true) {M : Name → List Nat → V} (hM : IsModel V M (· ∈ constantsOf pre.toList)) :
    ∃ M1 : Name → List Nat → V, (∀ n, closeName n = false → M1 n = M n) ∧ IsModel V M1 (· ∈ constantsOf (pre.toList ++ progDecls o)) := by
  obtain ⟨kf, hprog, M', hP, hpr, hlp, hδ, hty, -⟩ := built V h hpre hM
  let M1 : Name → List Nat → V := fun n vals => if closeName n then M'.cval n (fun _ => 0) else M n vals
  have h1 : ∀ n, closeName n = false → M1 n = M n := fun n hn => by funext vals; simp [M1, hn]
  have hag : ∀ (φ : LevelParam → Nat) n, (fun _ => true) n = true → ∀ ci, (envClose (envOf pre) kf (renameProg o)).find? n = some ci →
      ∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
        M1 n (us.map (Level.eval φ)) = M'.cval n (Level.substFn φ ci.toConstantVal.levelParams us) := by
    intro φ n _ ci hf us hl
    cases hc : closeName n with
    | false => rw [h1 n hc]; exact hpr n hc ci hf φ us hl
    | true => simp only [M1, hc, ite_true]; exact hP _ ci hf _ _ (by rw [hlp n hc ci hf]; simp)
  refine ⟨M1, h1, fun c hc => ?_⟩
  have hc : c ∈ constantsOf (pre.toList ++ progDecls o) := hc
  rw [constantsOf_prog h hprog] at hc
  simp only [PreludeOk, Bool.and_eq_true, List.all_eq_true] at hpre
  rcases List.mem_append.1 hc with hc | hc
  · exact modelOf_avoid h1 (hpre.2 c hc) (hM c hc)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    have hce := close_def h hprog he
    intro vals hl
    obtain rfl : vals = [] := List.length_eq_zero_iff.mp hl
    obtain ⟨T, dT, hm⟩ := hty e he (Level.assign [] []) ρ₀
    have ht := dT.eval_of σ₀ (M := M1) (P := fun _ => true) rfl rfl (hag _) (allCE_ty h hprog (fun _ _ => rfl) he)
    have hv := (hδ e he (Level.assign [] []) ρ₀).eval_of σ₀ (M := M1) (P := fun _ => true) rfl rfl (hag _)
      (allCE_val h hprog (fun _ _ => rfl) (fun _ _ => rfl) he)
    have hn : M1 (trName e.1) [] = M'.cval (trName e.1) (Level.assign [] []) := by
      rw [← hv]
      show M1 _ _ = _
      rw [hv]; simp only [M1, hce, ite_true]
      exact def_const h hprog M' hP hlp he _ _
    exact ⟨by show M1 (trName e.1) [] ∈ˢ _; rw [hn]; exact ht ▸ hm, by show M1 (trName e.1) [] = _; rw [hn]; exact hv.symm⟩

end Bridge.Close
