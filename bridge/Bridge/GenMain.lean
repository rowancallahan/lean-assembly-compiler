/- Bridge.GenMain: **the general theorem for the proved fragment**, with no per-rule hypotheses left.

For ANY emitted program `o` whose terms stay in the fragment (`GenR.noNC`: variables, `let`, literals, UInt64 `+`/`*`,
`[]`, `put`, `rd`, `len`, calls, fuel loops; `ite`, pairs and the other primitives come next), if con-leche accepts a stream `ds` that stores the
generator's equations, then every run `Ev (progOf o) [.l inp] mainX (.l out)` is the con-leche denotation of `m` at
the input (the statement of `Bridge.nano_input`).  The hypotheses are all about the stream and the program, and all
are decidable checks the generator (DENOTES-4) discharges per program. -/
import Bridge.GenRd
import Bridge.GenLen
import Bridge.Main

namespace Bridge.GenMain
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)

universe w
variable {V : Type w} [SetTheory V]

theorem not_frag {n : String} (hn : n ∈ outside) : ∀ as ls, noNC (ExprSpec.apps (.c n ls) as) = false := by
  intro as ls
  rw [noNC_apps]; simp [noNC, hn]

section
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}

/-- an `outside` head: `R` holds vacuously -/
theorem R_outside {vs : List ExprSpec.V} {n : String} {ls : List Nat} {as : List X} {r : ExprSpec.V}
    (hn : n ∈ outside) (hnc : n ≠ "Nat.casesOn") :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c n ls) as) r :=
  R_spine_intro hnc (fun _ sh h _ _ => by rw [not_frag hn] at h; cases h)
end

/-- the flat values' encodings are typed by the prelude (hence by any table extending it) -/
theorem hty_flat {tab : Tab} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) {encB : List UInt64 → Expr} :
    ∀ v, flatSh (valSh v) = true → HasTy tab NanoLDen.eqs [] (encV encB v) (trS (valSh v))
  | .w _, _ => TabMono.hasTy_mono htabE (NanoLDen.hty_u64of .lit)
  | .n _, _ => TabMono.hasTy_mono htabE .lit
  | .l bs, _ => TabMono.hasTy_mono htabE (NanoLDen.hty_encL bs)
  | .b _, h | .p _ _, h => by simp [valSh, flatSh] at h

/-- the signatures are flat (a Bool check per program) -/
def sigFlatB (o : List (String × X × X)) : Bool :=
  o.all fun e => match sigTy e.2.1 with
    | some (ps, res) => ps.all flatSh && flatSh res
    | none => true

theorem sigFlat_of {o : List (String × X × X)} (h : sigFlatB o = true) : SigFlat (sigOf o) := by
  intro n ps res hs
  simp only [sigOf, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨ty, body⟩, hlo, hty⟩ := hs
  have hm := List.all_eq_true.1 h _ (lookup_mem hlo)
  simp only [hty, Bool.and_eq_true, List.all_eq_true] at hm
  exact hm

theorem hG2 : ∀ t ∈ thmsG2, t ∈ GenRd.thmsG3 := fun t ht => by
  simp only [GenRd.thmsG3, List.mem_cons]; exact Or.inr (Or.inr (Or.inr ht))

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) (heqs : EqsOk M NanoLDen.eqs)
  (hthms : ThmsOk ds tab NanoLDen.eqs thms)
  (hsf : SigFlat (sigOf o))
  (hprog : ProgOk o kf thms)
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (hG : ∀ t ∈ GenRd.thmsG3, t ∈ thms)

omit acc hthms hsf hprog hG in
include hP hnat htab heqs htabE in
theorem encDen : EncDen M φ encB := by
  intro v hv ρ
  have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
  obtain ⟨X, -, dX, -, -⟩ := sound hP hnat htab heqs h0 (hty_flat htabE v hv)
  exact ⟨X, dX⟩

include acc hP hnat htab heqs hthms hsf hprog htabE hG

/-- **all the per-rule lemmas, for the fragment** -/
theorem cases_frag : Cases M φ encB o kf thms where
  bv hi := case_bv (encDen hP hnat htab heqs htabE) hi
  lt hev hv hb := case_lt acc hP hnat htab heqs hthms (hty_flat htabE) hprog.sh hsf hev hv hb
  litU := case_litU acc hP hnat htab heqs hthms (hty_flat htabE) hprog.sh hsf (hG _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  litN := case_litN acc hP hnat htab heqs hthms (hty_flat htabE) hprog.sh hsf (hG _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  bin hb ha hb' := case_bin acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG t (hG2 t (List.mem_cons_of_mem _ ht)))
    hb ha hb'
  iteT _ _ := R_outside (by decide) (by decide)
  iteF _ _ := R_outside (by decide) (by decide)
  pmk _ _ := R_outside (by decide) (by decide)
  cases _ _ _ := R_outside (by decide) (by decide)
  natZ hd hz := case_natZ (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hz
  natS hd hs := case_natS (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hs
  nil := case_nil (encDen hP hnat htab heqs htabE)
  prim {vs n as vs' r} _ hpw hp := by
    by_cases hput : n = "put"
    · subst hput; exact case_put acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG t (hG2 t ht)) hpw hp
    by_cases hrd : n = "rd"
    · subst hrd; exact GenRd.case_rd acc hP hnat htab heqs hthms hprog.sh htabE hG hpw hp
    by_cases hlen : n = "len"
    · subst hlen; exact GenLen.case_len acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG t (hG2 t ht)) hpw hp
    · obtain ⟨ps, res, hps, -, -⟩ := prim_sh hp
      have hn := primSig_names hps
      have key : ∀ m ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"], m ≠ "put" → m ≠ "rd" →
          m ≠ "len" → m ∈ outside ∧ m ≠ "Nat.casesOn" := by decide
      exact R_outside (key n hn hput hrd hlen).1 (key n hn hput hrd hlen).2
  call ha hpw hl hs _ hb := case_call acc hP hnat htab heqs hthms (hty_flat htabE) hprog.sh hsf hprog ha hpw hl hs hb
end sem

/-- **THE GENERAL THEOREM, for the fragment.**  Any emitted program `o`; any stream `ds` that con-leche accepts;
hypotheses about the stream and the program only (tables, stored equations, shape checks: the generator's checks).
Conclusion: every run of `m` is the con-leche denotation of `m` at the input. -/
theorem general_frag (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) (hpin : natPin ds = true)
    {tab : Tab} {thms : List Thm} {kf : Nat}
    (hsem : ∀ M : Model V env, CvalParams M → TabOk M tab ∧ EqsOk M NanoLDen.eqs)
    (hthms : ThmsOk ds tab NanoLDen.eqs thms)
    (hsf : sigFlatB o = true) (hprog : ProgOk o kf thms)
    (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (hG : ∀ t ∈ GenRd.thmsG3, t ∈ thms)
    (hm : xsh (sigOf o) kf [.ls] NanoTiny.mainX = some .ls) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have hnat : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  obtain ⟨htab, heqs⟩ := hsem M hP
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  exact GenR.general M φ (encB := fun _ => NanoDen.nilC) (cases_frag accepted hP hnat htab heqs hthms (sigFlat_of hsf) hprog htabE hG) hm hev ρ

end Bridge.GenMain
