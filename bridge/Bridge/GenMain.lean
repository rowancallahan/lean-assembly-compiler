/- Bridge.GenMain: **the general theorem for the proved fragment**, with no per-rule hypotheses left.

For ANY emitted program `o` whose terms stay in the fragment (`GenR.noNC`: variables, `let`, literals, UInt64 `+`/`*`,
`&&&`, `|||`, `<<<`, `>>>`, `[]`, `put`, `rd`, `len`, `len'`, `ite` on UInt64 and Nat `<`, pairs (`Prod.mk`, `Prod.casesOn`, one level), calls, fuel loops; buffers come next), if con-leche accepts a stream `ds` that stores the
generator's equations, then every run `Ev (progOf o) [.l inp] mainX (.l out)` is the con-leche denotation of `m` at
the input (the statement of `Bridge.nano_input`).  The hypotheses are all about the stream and the program, and all
are decidable checks the generator (DENOTES-4) discharges per program. -/
import Bridge.GenTabs
import Bridge.GenLen
import Bridge.GenLenN
import Bridge.GenBits
import Bridge.Main

namespace Bridge.GenMain
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.GenIte (hty_flat hG2)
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

/-- the buffers' encoding: the `List UInt64` literal -/
def LU64C : Expr := .app (.const (nm "List") [.zero]) u64C
def encBuf : List UInt64 → Expr
  | [] => Engine.apps (.const (nm2 "List" "nil") [.zero]) [u64C]
  | w :: ws => Engine.apps (.const (nm2 "List" "cons") [.zero]) [u64C, NanoLDen.u64ofC (NanoLDen.litC w.toNat), encBuf ws]

theorem hty_encBuf : ∀ ws : List UInt64, HasTy NanoLDen.tab NanoLDen.eqs [] (encBuf ws) LU64C
  | [] => NanoLDen.ty0 (by decide +kernel)
  | w :: ws => HasTy.head (n := nm2 "List" "cons") (us := [.zero])
      (h := ⟨[AddOne.lu], [.sort (.succ AddOne.pu), .bvar 0, .app (.const (nm "List") [AddOne.pu]) (.bvar 1)], .app (.const (nm "List") [AddOne.pu]) (.bvar 2)⟩)
      (as := [u64C, _, encBuf ws]) (by decide +kernel) rfl
      (.cons NanoLDen.hty_u64C (.cons (NanoLDen.hty_u64of .lit) (.cons (hty_encBuf ws) .nil)))

/-- the encodings are typed at `Buf` through the stored type equation `List UInt64 ↦ Buf` (an `eqs` entry) -/
theorem henc_buf {tab : Tab} {eqs : List (Expr × Expr)} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd)
    (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hbuf : (LU64C, trS .bf) ∈ eqs) (ws : List UInt64) :
    HasTy tab eqs [] (encBuf ws) (trS .bf) :=
  .conv (TabMono.hasTy_mono2 htabE heqsE (hty_encBuf ws)) hbuf

theorem hG3 {thms : List Thm} (hGI : ∀ t ∈ GenIte.thmsI, t ∈ thms) : ∀ t ∈ GenRd.thmsG3, t ∈ thms :=
  fun t ht => hGI t (List.mem_append_right _ ht)

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hsf : SigFlat (sigOf o))
  (hprog : ProgOk o kf thms)
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
  (hGI : ∀ t ∈ GenIte.thmsI, t ∈ thms)
  (hK : GenIte.KbHeads tab thms) (htabI : ∀ n hd, GenIte.headsI.lookup n = some hd → tab n = some hd)
  (htabN : ∀ n hd, GenLenN.tabN n = some hd → tab n = some hd) (hGN : ∀ t ∈ GenLenN.thmsN, t ∈ thms)
  (htabB : ∀ n hd, GenBits.tabB n = some hd → tab n = some hd) (hGB : ∀ t ∈ GenBits.thmsB, t ∈ thms)
  (henc : ∀ ws, HasTy tab eqs [] (encB ws) (trS .bf))

omit acc hthms hsf hprog hGI hK htabN hGN htabB hGB in
include hP hnat htab heqs htabE heqsE htabI henc in
theorem encDen : EncDen M φ encB := by
  intro v hv ρ
  have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
  obtain ⟨X, -, dX, -, -⟩ := sound hP hnat htab heqs h0 (hty_flat htabE heqsE htabI henc v hv)
  exact ⟨X, dX⟩

include acc hP hnat htab heqs hthms hsf hprog htabE heqsE hGI hK htabI htabN hGN htabB hGB henc

/-- **all the per-rule lemmas, for the fragment** -/
theorem cases_frag : Cases M φ encB o kf thms where
  bv hi := case_bv (encDen hP hnat htab heqs htabE heqsE htabI henc) hi
  lt hev hv hb := case_lt acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc) hprog.sh hsf hev hv hb
  litU := case_litU acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc) hprog.sh hsf (hG3 hGI _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  litN := case_litN acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc) hprog.sh hsf (hG3 hGI _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  bin {vs n ls t1 t2 t3 i a b x y z} hb ha hb' := by
    have hGo : ∀ t ∈ thmsG, t ∈ thms := fun t ht => hG3 hGI t (hG2 t (List.mem_cons_of_mem _ ht))
    unfold binV at hb
    split at hb
    · cases hb; exact bin_add acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb'
    · cases hb; exact bin_sub acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb'
    · cases hb; exact bin_mul acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb'
    · cases hb; exact GenBits.bin_and acc hP hnat htab heqs hthms hprog.sh htabB hGB heqsE ha hb'
    · cases hb; exact GenBits.bin_or acc hP hnat htab heqs hthms hprog.sh htabB hGB heqsE ha hb'
    · cases hb; exact GenBits.bin_shl acc hP hnat htab heqs hthms hprog.sh htabB hGB heqsE ha hb'
    · cases hb; exact GenBits.bin_shr acc hP hnat htab heqs hthms hprog.sh htabB hGB heqsE ha hb'
    · cases hb
  iteT _ hrb ht := GenIte.case_ite acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc true hrb ht
  iteF _ hrb he := GenIte.case_ite acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc false hrb he
  pmk hea heb hRa hRb := GenIte.case_pmk acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hea heb hRa hRb
  cases hev hRv hRb := GenIte.case_cases acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hsf hev hRv hRb
  natZ hd hz := case_natZ (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hz
  natS hd hs := case_natS (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hs
  nil := case_nil (encDen hP hnat htab heqs htabE heqsE htabI henc)
  prim {vs n as vs' r} _ hpw hp := by
    by_cases hput : n = "put"
    · subst hput; exact case_put acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG3 hGI t (hG2 t ht)) heqsE hpw hp
    by_cases hrd : n = "rd"
    · subst hrd; exact GenRd.case_rd acc hP hnat htab heqs hthms hprog.sh htabE (hG3 hGI) heqsE hpw hp
    by_cases hlen : n = "len"
    · subst hlen; exact GenLen.case_len acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG3 hGI t (hG2 t ht)) heqsE hpw hp
    by_cases hlenN : n = "len'"
    · subst hlenN; exact GenLenN.case_lenN acc hP hnat htab heqs hthms hprog.sh htabN hGN heqsE hpw hp
    · obtain ⟨ps, res, hps, -, -⟩ := prim_sh hp
      have hn := primSig_names hps
      have key : ∀ m ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"], m ≠ "put" → m ≠ "rd" →
          m ≠ "len" → m ≠ "len'" → m ∈ outside ∧ m ≠ "Nat.casesOn" := by decide
      exact R_outside (key n hn hput hrd hlen hlenN).1 (key n hn hput hrd hlen hlenN).2
  call ha hpw hl hs _ hb := case_call acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc) hprog.sh hsf hprog ha hpw hl hs hb
end sem

/-- **THE GENERAL THEOREM, for the fragment.**  Any emitted program `o`; any stream `ds` that con-leche accepts;
hypotheses about the stream and the program only (tables, stored equations, shape checks: the generator's checks).
Conclusion: every run of `m` is the con-leche denotation of `m` at the input. -/
theorem general_frag (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) (hpin : natPin ds = true)
    {tab : Tab} {thms : List Thm} {kf : Nat}
    {eqs : List (Expr × Expr)} (hsem : ∀ M : Model V env, CvalParams M → TabOk M tab ∧ EqsOk M eqs)
    (hthms : ThmsOk ds tab eqs thms)
    (hsf : sigFlatB o = true) (hprog : ProgOk o kf thms)
    (htabG : ∀ n hd, GenTabs.tabG n = some hd → tab n = some hd) (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
    (hGall : ∀ t ∈ GenTabs.thmsAll, t ∈ thms) (hK : GenIte.KbHeads tab thms) (hbuf : (LU64C, trS .bf) ∈ eqs)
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
  exact GenR.general M φ (encB := encBuf) (cases_frag accepted hP hnat htab heqs hthms (sigFlat_of hsf) hprog
    (GenTabs.htabE_of htabG) heqsE (GenTabs.hGI_of hGall) hK (GenTabs.htabI_of htabG) (GenTabs.htabN_of htabG)
    (GenTabs.hGN_of hGall) (GenTabs.htabB_of htabG) (GenTabs.hGB_of hGall)
    (henc_buf (GenTabs.htabE_of htabG) heqsE hbuf)) hm hev ρ

end Bridge.GenMain
