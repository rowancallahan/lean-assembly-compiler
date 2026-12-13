/- Bridge.Gen.Frag: the generator on DENOTES-3's interface (GenNorm), and `GenOkF`, ONE Bool check that discharges
every hypothesis of `GenMain.general_frag` (incl. `sigFlatB`).

Records (`genFrag`): the program defs (ORIGINAL value; fuel loops as the `Nat.rec` translation, `Prog.genDef`), the
aux defs `k := lamV Ts rhs` of every aux equation, then every equation of `fragThms kf o = thmsG2 ++ allEqs kf o` as
`thmDecl ⟨t.n, [], t.stmt⟩ (fun Ts => Eq.refl lhs)` (con-leche checks the δβι(η) step).
`put_cons` (in `thmsG2`) is `rfl`, so `genFrag` writes it too; the rest of `thmsG2` comes from the prelude
stream (`tinyg.ndjson`, the export of TinyG.lean). -/
import Bridge.GenMain
import Bridge.GenPrims
import Bridge.GenTabs
import Bridge.Gen.EqHead
import Bridge.Gen.Check
import Bridge.Gen.Prog
import Bridge.GenNames

namespace Bridge.Gen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2 IndStored headSem_ind)

universe w

/-! ## the buffer heads (the prelude's `Buf` defs) and the buffer encoding -/

def bufC : Expr := .const (nm "Buf") []

/-- a buffer as `bpush (… (bpush bnew w₁) …) wₙ` -/
def encBuf (ws : List UInt64) : Expr :=
  ws.foldl (fun acc w => apps (.const (nm "bpush") []) [acc, NanoLDen.u64ofC (NanoLDen.litC w.toNat)])
    (.const (nm "bnew") [])

/-! ## tables -/

def prodBlockG : (Name × Head) × List (Name × Head) := ((nm "Prod", GenIte.prodHead), [(nm2 "Prod" "mk", GenIte.prodMkHead)])
def fragBlocks : List ((Name × Head) × List (Name × Head)) := NanoLDen.blocksL ++ [prodBlockG]
/-- the heads beyond `NanoLDen.tab` that are definition records (not `Eq`, the basis pin, nor the `Prod` block) -/
def special : List Name := [nm "Eq", nm "Prod", nm2 "Prod" "mk"]
def fragPreDefs : List (Name × Head) := GenTabs.headsX.filter fun p => !special.contains p.1
def fragPre : List (Name × Head) := NanoLDen.tabL ++ GenTabs.headsX
/-- the table's `Eq` entries are con-leche's pinned `Eq` (`EqHead.eqHead`) -/
def eqHeadOk : Bool := GenTabs.headsX.all fun p => p.1 != nm "Eq" || p.2 == eqHead
def fragTabL (ph : List (Name × Head)) : List (Name × Head) := fragPre ++ ph
def fragTab (ph : List (Name × Head)) : Tab := fun n => (fragTabL ph).lookup n

/-- an aux equation's def name (`<aux>.eq` ↦ `<aux>`, for the position names `d.k.<i>`, `d.kbt.<i>`, `d.kbe.<i>`;
`GenNorm.auxNameOf?`) -/
def auxName? (n : Name) : Option Name := auxNameOf? n

theorem kname_aux (d : Name) (i : Nat) : auxName? ((kname d i).str "eq") = some (kname d i) := rfl
theorem kbname_aux (d : Name) (i : Nat) (b : Bool) :
    auxName? ((kbname d i b).str "eq") = some (kbname d i b) := by cases b <;> rfl

/-- the last argument of an application spine -/
def lastArg : Expr → Option Expr
  | .app _ a => some a
  | _ => none

/-- `Prod.mk.{0,0} L R x y` ↦ `(L, R)` -/
def pmkArgs? : Expr → Option (Expr × Expr)
  | .app (.app (.app (.app (.const (.str (.str .anonymous "Prod") "mk") _) A) B) _) _ => some (A, B)
  | _ => none

/-- an aux equation's def: a `Prod.casesOn` aux (`GenNorm.casesThm`, lhs `k env (Prod.mk a b)`) has the telescope
`env, L × R`; any other aux has the equation's telescope -/
def auxHead (t : Thm) : Option (Name × Head) := do
  let k ← auxName? t.n
  match (lastArg t.lhs).bind pmkArgs? with
  | some (A, B) =>
    let env := t.Ts.take (t.Ts.length - 2)
    some (k, ⟨[], env ++ [Engine.apps (.const (nm "Prod") [.zero, .zero]) [A, B]], t.S⟩)
  | none => some (k, ⟨[], t.Ts, t.S⟩)

/-- lift the loose bvars `≥ c` by `d` -/
def liftE (d : Nat) : Nat → Expr → Expr
  | c, .bvar i => .bvar (if i < c then i else i + d)
  | c, .app f a => .app (liftE d c f) (liftE d c a)
  | c, .lam t b m => .lam (liftE d c t) (liftE d (c + 1) b) m
  | c, .forallE t b m => .forallE (liftE d c t) (liftE d (c + 1) b) m
  | _, e => e

/-- the stored value of an aux def: `λ Ts. rhs`, or for a `casesOn` aux `λ env p. Prod.casesOn p (λ a b. rhs)` -/
def auxValue (t : Thm) : Expr :=
  match (lastArg t.lhs).bind pmkArgs? with
  | some (A, B) =>
    let env := t.Ts.take (t.Ts.length - 2)
    let PT := Engine.apps (.const (nm "Prod") [.zero, .zero]) [A, B]
    Gen.lamV (env ++ [PT]) (Engine.apps (.const (nm2 "Prod" "casesOn") [.succ .zero, .zero, .zero])
      [A, B, .lam PT t.S ⟨.never⟩, .bvar 0, .lam A (.lam B (liftE 1 2 t.rhs) ⟨.never⟩) ⟨.never⟩])
  | none => Gen.lamV t.Ts t.rhs

def progHeadsF (kf : Nat) (o : List (String × X × X)) : List (Name × Head) :=
  o.filterMap (fun e => (sigTy e.2.1).map fun (ps, res) => (trName e.1, ⟨[], ps.map trS, trS res⟩)) ++
  (allEqs kf o).filterMap auxHead

def fragThms (kf : Nat) (o : List (String × X × X)) : List Thm := GenTabs.thmsAll ++ allEqs kf o

/-- the type equations: the prelude's (`outParam`) and `List UInt64 ↦ Buf` (from the stored `buf_eq`) -/
def fragEqs : List (Expr × Expr) := GenTabs.eqsG
def bufEqT : Thm := ⟨nm "buf_eq", [], AddOne.L2, .sort AddOne.L1, bufC, GenBuf.LU64C⟩

/-- `GenIte.KbHeads` as a Bool -/
def kbOkB (tab : Tab) (thms : List Thm) : Bool :=
  thms.all fun t => match t.n with
    | .str n "eq" => !GenIte.isKb n || tab n == some ⟨[], t.Ts, t.S⟩
    | _ => true

/-! ## the program checks (Bool) -/

def bodyOkB (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (ps : List Sh) (res : Sh) (b : X) : Bool :=
  (noNC b && xsh sig kf ps.reverse b == some res) ||
  match b with
  | .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) =>
    fi + 1 == ps.length && ps.head? == some .nt && noNC z && noNC s && xsh sig kf ps.reverse z == some res &&
      xsh sig kf (.nt :: ps.reverse) s == some res && sc ps.length (N d (loopZPos ls Mo fi) ps.reverse z) &&
      sc (ps.length + 1) (N d (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s)
  | _ => false

def entryOkB (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) : Bool :=
  match sigTy e.2.1 with
  | some (ps, res) => match strip ps.length e.2.2 with
    | some b => xsh sig kf ps.reverse b == some res && bodyOkB sig kf (trName e.1) ps res b
    | none => false
  | none => false

def progOkB (kf : Nat) (o : List (String × X × X)) : Bool :=
  o.all (entryOkB (sigOf o) kf) && o.all (fun e => primSig e.1 == none) &&
  resNames.all (fun n => (o.lookup n).isNone) &&
  xsh (sigOf o) kf [.ls] NanoTiny.mainX == some .ls

/-! ## the stream checks and `GenOkF` -/

def preOkF (ds : Array Declaration) : Bool :=
  (NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).all (hasDefn ds) &&
  (NanoRDen.opEqT :: bufEqT :: GenTabs.thmsAll).all (hasThm ds) && natPin ds && IndHeads.blocksOk ds fragBlocks &&
  eqPin ds && eqHeadOk

/-- **the generator's check for `general_frag`** -/
def GenOkF (K kf : Nat) (o : List (String × X × X)) (ds : Array Declaration) : Bool :=
  preOkF ds && (progHeadsF kf o).all (fun p => hasDefn ds p && headSc p.2 && p.2.ps.isEmpty) &&
  (allEqs kf o).all (hasThm ds) &&
  (fragThms kf o).all (fun t => t.ok (fragTab (progHeadsF kf o)) fragEqs K) && progOkB kf o &&
  GenMain.sigFlatB o && kbOkB (fragTab (progHeadsF kf o)) (fragThms kf o)

/-! ## the generator -/

def eqProof (t : Thm) : Expr := Gen.lamV t.Ts (apps (.const eqNameE [t.u]) [t.S, t.lhs])

/-- the per-node `ite` equations at a new (pair) shape are instances of the prelude's `*_gen` theorems; the rest
(`cond_*`, `fst_mk`/`snd_mk`, def and aux equations) hold by `rfl` -/
def genOf : Name → Option Name
  | .str (.str .anonymous "ite_lt") _ => some (nm "ite_lt_gen")
  | .str (.str .anonymous "ite_ltN") _ => some (nm "ite_ltN_gen")
  | .str (.str .anonymous "ite_beq") _ => some (nm "ite_beq_gen")
  | .str (.str .anonymous "ite_beqN") _ => some (nm "ite_beqN_gen")
  | _ => none

def thmProof (t : Thm) : Expr :=
  match genOf t.n with
  | some g => Gen.lamV t.Ts (apps (.const g []) [t.S, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
  | none => eqProof t

def dedupT (ts : List Thm) : List Thm :=
  ts.foldl (fun acc t => if acc.any (·.n == t.n) then acc else acc ++ [t]) []

def dedupN (ps : List (Name × Head)) : List (Name × Head) :=
  ps.foldl (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []

/-- the program's records: program defs, aux defs (dependencies first), equations. `pre`: the names the prelude stream already declares (their records are not repeated) -/
def genFrag (pre : List Name) (kf : Nat) (o : List (String × X × X)) : List Declaration :=
  let auxs := dedupN (((allEqs kf o).filterMap auxHead).reverse)
  let auxVal : Name → Option Expr := fun k =>
    ((allEqs kf o).find? fun t => auxName? t.n == some k).map auxValue
  (o.zipIdx.map fun (e, i) => (genDef e.1 e.2.1 e.2.2).1.decl (1000 + i)) ++
  (auxs.zipIdx.map fun ((k, h), i) =>
    .defnDecl ⟨k, [], piV h.Ts h.B⟩ ((auxVal k).getD (.bvar 0)) (.regular (5000 + i))) ++
  (dedupT ((allEqs kf o).filter fun t => !pre.contains t.n)).map fun t =>
    .thmDecl ⟨t.n, [], t.stmt⟩ (thmProof t)

/-! ## soundness of the Bool checks -/

theorem lookup_append_some {n : Name} {h : Head} :
    ∀ {L : List (Name × Head)} (L' : List (Name × Head)), L.lookup n = some h → (L ++ L').lookup n = some h
  | [], _, hl => by simp at hl
  | p :: ps, L', hl => by
    simp only [List.cons_append, List.lookup] at hl ⊢
    split at hl
    · exact hl
    · exact lookup_append_some L' hl

theorem htabE_frag (ph : List (Name × Head)) :
    ∀ n hd, NanoLDen.tab n = some hd → fragTab ph n = some hd := by
  intro n hd h
  simp only [fragTab, fragTabL, fragPre, List.append_assoc]
  exact lookup_append_some _ h

theorem bodyOk_of {sig kf d ps res b} (h : bodyOkB sig kf d ps res b = true) : BodyOk sig kf d ps res b := by
  unfold bodyOkB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact .inl h
  · right
    split at h
    · rename_i _ ls Mo fi z T s _
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
      exact ⟨ls, Mo, fi, z, T, s, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · cases h

theorem progOk_of {kf : Nat} {o : List (String × X × X)} (h : progOkB kf o = true) :
    ProgOk o kf (fragThms kf o) := by
  simp only [progOkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨hent, hprim⟩, hres⟩, -⟩ := h
  have entry : ∀ n ty body, o.lookup n = some (ty, body) →
      ∃ ps res b, sigTy ty = some (ps, res) ∧ strip ps.length body = some b ∧
        xsh (sigOf o) kf ps.reverse b = some res ∧ BodyOk (sigOf o) kf (trName n) ps res b := by
    intro n ty body hl
    have he := hent _ (lookup_mem hl)
    simp only [entryOkB] at he
    split at he
    · rename_i ps res hs
      split at he
      · rename_i b hb
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        exact ⟨ps, res, b, hs, hb, he.1, bodyOk_of he.2⟩
      · cases he
    · cases he
  refine ⟨⟨fun n body hl => ?_, fun n hn => ?_, fun n hn => ?_⟩, fun e he t ht => ?_, fun n ty body hl => ?_⟩
  · obtain ⟨ty, hl'⟩ := lookup_progOf hl
    obtain ⟨ps, res, b, hs, hb, hx, -⟩ := entry n ty body hl'
    refine ⟨ps, res, by simp [sigOf, hl', hs], fun b' hb' => ⟨kf, ?_⟩⟩
    rw [hb] at hb'; cases hb'; exact hx
  · cases hl : o.lookup n with
    | none => exact absurd (by simp [sigOf, hl]) hn
    | some p => obtain ⟨ty, bd⟩ := p; exact hprim _ (lookup_mem hl)
  · have hn' := hres n hn
    refine ⟨?_, by simp [sigOf, hn']⟩
    cases hp : (progOf o).lookup n with
    | none => rfl
    | some b => obtain ⟨ty, hl⟩ := lookup_progOf hp; rw [hn'] at hl; cases hl
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ht⟩)
  · obtain ⟨ps, res, b, hs, hb, -, hbo⟩ := entry n ty body hl
    exact ⟨ps, res, b, hs, hb, hbo⟩

theorem main_of {kf : Nat} {o : List (String × X × X)} (h : progOkB kf o = true) :
    xsh (sigOf o) kf [.ls] NanoTiny.mainX = some .ls := by
  simp only [progOkB, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem genOkF_parts {K kf o} {ds : Array Declaration} (h : GenOkF K kf o ds = true) :
    preOkF ds = true ∧ (progHeadsF kf o).all (fun p => hasDefn ds p && headSc p.2 && p.2.ps.isEmpty) = true ∧
    (allEqs kf o).all (hasThm ds) = true ∧
    (fragThms kf o).all (fun t => t.ok (fragTab (progHeadsF kf o)) fragEqs K) = true ∧ progOkB kf o = true ∧
    GenMain.sigFlatB o = true ∧ kbOkB (fragTab (progHeadsF kf o)) (fragThms kf o) = true := by
  simpa only [GenOkF, Bool.and_eq_true, and_assoc] using h

theorem lookup_append_none {n : Name} :
    ∀ {L : List (Name × Head)} (L' : List (Name × Head)), L.lookup n = none → (L ++ L').lookup n = L'.lookup n
  | [], _, _ => rfl
  | p :: ps, L', hl => by
    simp only [List.cons_append, List.lookup] at hl ⊢
    split at hl
    · cases hl
    · exact lookup_append_none L' hl

theorem htabG_frag (ph : List (Name × Head)) :
    ∀ n hd, GenTabs.tabG n = some hd → fragTab ph n = some hd := by
  intro n hd h
  simp only [GenTabs.tabG] at h
  cases he : NanoLDen.tab n with
  | some h' => rw [he] at h; cases h; exact htabE_frag ph n _ he
  | none =>
    rw [he] at h
    have he' : NanoLDen.tabL.lookup n = none := he
    simp only [fragTab, fragTabL, fragPre, List.append_assoc]
    rw [lookup_append_none _ he']
    exact lookup_append_some _ h

theorem kbHeads_of {tab : Tab} {thms : List Thm} (h : kbOkB tab thms = true) : GenIte.KbHeads tab thms := by
  intro t ht n hn hk
  have := List.all_eq_true.mp h t ht
  rw [hn] at this
  simp only [hk, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

section
variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hnat : natLitSupported env = true)
  (M : Model V env)
include acc hnat

theorem fragPreSem (hpre : preOkF ds = true) : ∀ p ∈ fragPre, HeadSem M p.1 p.2 := by
  simp only [preOkF, Bool.and_eq_true, List.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨hd, -⟩, -⟩, hbl⟩, hep⟩, heh⟩ := hpre
  have hind : IndStored env (IndHeads.blockHeads fragBlocks) :=
    IndHeads.indStored_blocks V acc hbl (by decide +kernel)
  have hindI : ∀ p ∈ IndHeads.blockHeads fragBlocks, HeadSem M p.1 p.2 := fun p hp =>
    headSem_ind M (hind p hp)
      (List.all_eq_true.mp (show (IndHeads.blockHeads fragBlocks).all (fun p => headSc p.2) = true by
        decide +kernel) p hp)
  have hdefs : ∀ p ∈ NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs, HeadSem M p.1 p.2 :=
    fun p hp => headSem_defn (stores_of_accepted V acc) M (of_hasDefn (hd p hp))
      (List.all_eq_true.mp (show (NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).all
        (fun p => headSc p.2) = true by decide +kernel) p hp)
  have hEq : HeadSem M (nm "Eq") eqHead :=
    headSem_ind M (eq_stored V acc hep _ List.mem_cons_self) (by decide +kernel)
  have hprod : ∀ p ∈ GenTabs.headsX, (p.1 = nm "Prod" ∨ p.1 = nm2 "Prod" "mk") →
      p ∈ IndHeads.blockHeads fragBlocks := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := headSem_nat M hnat
  intro p hp
  simp only [fragPre, NanoLDen.tabL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl) | hp) | hp) | hp) | hp
  · exact h1
  · exact h2
  · exact h3
  · exact hdefs p (by simp [hp])
  · exact hdefs p (by simp [hp])
  · exact hindI p (by simp only [fragBlocks, IndHeads.blockHeads, List.flatMap_append, List.mem_append] at hp ⊢; exact .inl hp)
  · by_cases he : p.1 = nm "Eq"
    · have := List.all_eq_true.mp heh p hp
      simp only [he, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      obtain ⟨n, h⟩ := p; simp only at he this; subst he this; exact hEq
    · by_cases hpr : p.1 = nm "Prod" ∨ p.1 = nm2 "Prod" "mk"
      · exact hindI p (hprod p hp hpr)
      · refine hdefs p (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩))
        simp only [special, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
          Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨he, fun h => hpr (.inl h), fun h => hpr (.inr h)⟩

theorem tabOk_frag {K kf o} (h : GenOkF K kf o ds = true) : TabOk M (fragTab (progHeadsF kf o)) := by
  obtain ⟨hpre, hph, -⟩ := genOkF_parts h
  have hs : ∀ p ∈ fragTabL (progHeadsF kf o), HeadSem M p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact fragPreSem acc hnat M hpre p hp
    · have := List.all_eq_true.mp hph p hp
      simp only [Bool.and_eq_true] at this
      exact headSem_defn (stores_of_accepted V acc) M (of_hasDefn this.1.1) this.1.2
  intro n hd hn
  exact lookup_sem hs hn

theorem eqsOk_frag (hP : CvalParams M) {K kf o} (h : GenOkF K kf o ds = true) : EqsOk M fragEqs := by
  have hpre := (genOkF_parts h).1
  have ht : TabOk M (fragTab []) := fun n hd hn =>
    lookup_sem (fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact fragPreSem acc hnat M hpre p hp
      · simp at hp) hn
  have ht0 : TabOk M NanoLDen.tab := fun n hd hn =>
    lookup_sem (fun p hp => fragPreSem acc hnat M hpre p (by simp [fragPre, hp])) hn
  have h0 : EqsOk M ([] : List (Expr × Expr)) := fun _ h => by cases h
  simp only [preOkF, Bool.and_eq_true, List.all_eq_true] at hpre
  intro p hp
  simp only [fragEqs, GenTabs.eqsG, NanoLDen.eqs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨rfl, rfl, fun φ ρ X hX => ?_⟩
    have tyA : HasTy NanoLDen.tab [] [] (.app (.const AddOne.outParamN [AddOne.L2]) (.sort AddOne.L1)) (.sort AddOne.L2) :=
      infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht0 h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyA
    have hrec3 := of_hasThm (hpre.1.1.1.1.2 NanoRDen.opEqT List.mem_cons_self)
    have := etransfer (stores_of_accepted V acc) hP hnat ht0 h0 (Ts := []) hrec3 (by decide) (by decide)
      (infer_sound 40 _ _ (by decide +kernel)) tyA (infer_sound 40 _ _ (by decide +kernel))
      φ ρ .nil dY hX
    rw [← this]; exact dY
  · refine ⟨by decide +kernel, by decide +kernel, fun φ ρ X hX => ?_⟩
    have tyB : HasTy (fragTab []) [] [] bufC (.sort AddOne.L1) := infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyB
    have hrec := of_hasThm (hpre.1.1.1.1.2 bufEqT (List.mem_cons_of_mem _ List.mem_cons_self))
    have := etransfer (stores_of_accepted V acc) hP hnat ht h0 (Ts := []) hrec (by decide) (by decide +kernel)
      (infer_sound 40 _ _ (by decide +kernel)) tyB (infer_sound 40 _ _ (by decide +kernel))
      φ ρ .nil dY hX
    have e : trS .bf = bufC := by decide +kernel
    show Denotes M.cval env φ ρ (trS .bf) X
    rw [e, ← this]; exact dY
  · refine ⟨by decide +kernel, by decide +kernel, fun φ ρ X hX => ?_⟩
    have tyL : HasTy (fragTab []) [] [] GenBuf.LU64C (.sort AddOne.L1) := infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyL
    have hrec := of_hasThm (hpre.1.1.1.1.2 bufEqT (List.mem_cons_of_mem _ List.mem_cons_self))
    have e : trS .bf = bufC := by decide +kernel
    have hX' : Denotes M.cval env φ ρ bufC X := e ▸ hX
    have := etransfer (stores_of_accepted V acc) hP hnat ht h0 (Ts := []) hrec (by decide) (by decide +kernel)
      (infer_sound 40 _ _ (by decide +kernel)) (infer_sound 40 _ _ (by decide +kernel)) tyL
      φ ρ .nil hX' dY
    show Denotes M.cval env φ ρ GenBuf.LU64C X
    rw [this]; exact dY
  · exact GenIte.levEq_ok M
end

theorem thmsOk_frag {ds : Array Declaration} {K kf o} (h : GenOkF K kf o ds = true) :
    ThmsOk ds (fragTab (progHeadsF kf o)) fragEqs (fragThms kf o) := by
  obtain ⟨hpre, -, hpt, hok, -⟩ := genOkF_parts h
  simp only [preOkF, Bool.and_eq_true, List.all_eq_true] at hpre
  intro t ht
  refine ⟨?_, K, List.all_eq_true.mp hok t ht⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact of_hasThm (hpre.1.1.1.1.2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
  · exact of_hasThm (List.all_eq_true.mp hpt t ht)

/-- **generated + accepted + `GenOkF` ⇒ every run of `m` is its con-leche denotation**, for every program in
DENOTES-3's fragment. No other hypothesis. -/
theorem general_gen_frag (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    {K kf : Nat} (hok : GenOkF K kf o ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨hpre, -, -, -, hprog, hsf, hkb⟩ := genOkF_parts hok
  have hpin : natPin ds = true := by simp only [preOkF, Bool.and_eq_true] at hpre; exact hpre.1.1.1.2
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have hnat : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  exact GenMain.general_frag V o accepted hpin
    (fun M hP => ⟨tabOk_frag accepted hnat M hok, eqsOk_frag accepted hnat M hP hok⟩)
    (thmsOk_frag hok) hsf (progOk_of hprog) (htabG_frag _)
    (fun p hp => hp) (fun t ht => List.mem_append_left _ ht) (kbHeads_of hkb) (main_of hprog)

end Bridge.Gen

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)

theorem lastArg_bvarsE (k : Name) : ∀ n, lastArg (Engine.apps (.const k []) (bvarsE n)) = none ∨
    lastArg (Engine.apps (.const k []) (bvarsE n)) = some (.bvar 0)
  | 0 => .inl rfl
  | n + 1 => by
    right
    suffices ∀ (m : Nat) (g : Expr), lastArg (Engine.apps g (bvarsE (m + 1))) = some (.bvar 0) from this n _
    intro m
    induction m with
    | zero => intro g; rfl
    | succ m ih => intro g; exact ih (.app g (.bvar (m + 1)))

end Bridge.Gen.InferN
