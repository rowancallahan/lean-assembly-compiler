/- Bridge.GenMain: **the general theorem**, with no per-rule hypotheses left.

Every emitted construct has its `Cases` field proved; `GenR.outside` holds only `Nat.casesOn`, which is handled at a
fuel loop's top. Constructs: variables, `let`, literals, all 7 UInt64 operators, `[]`, `put`, `rd`, `len`, `len'`, the
five buffer prims, `ite` on UInt64/Nat `<` and `==` (any result shape), pairs (`Prod.mk`, `Prod.casesOn`, nested), calls and fuel loops.

The shape checker `xsh` fixes the fragment (hypotheses `hm`, `ProgOk`; `Gen/XshProg.progOk_emitXs` proves the Bool form `progOkB` for every `emitXs`-accepted program). Every construct and shape the emitter produces is in the fragment, nested pairs included. Both `ite` conditions are covered: `<` on UInt64/Nat, where the instance is rebuilt on
the condition's operands so the emitter's `dropHead` is accepted, and `==` on UInt64/Nat, where the instance becomes the
stored monomorphic `deq.u64`/`deq.nat`. `GenNorm.decOf` does both.

For ANY emitted program `o` that passes those checks: if con-leche accepts a stream `ds` that stores the generator's
equations, then every run `Ev (progOf o) [.l inp] mainX (.l out)` is the con-leche denotation of `m` at the input
(`general_frag` below). The hypotheses are about the stream and the program only; `Gen/Frag.lean`'s Bool check
`GenOkF` gives them. -/
import Bridge.GenTabs
import Bridge.GenLen
import Bridge.GenLenN
import Bridge.GenBits
import Bridge.Real.NanoDen
import Bridge.Real.NatPin
import Bridge.Real.NatLit
import Bridge.Real.NanoRDen
import Bridge.Real.IndHeads
import Bridge.Real.NanoLDen
import Bridge.Real.NanoADen

namespace Bridge.GenMain
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.GenIte (hty_flat hG2)
open Bridge.GenBuf (LU64C encBuf henc_buf)
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)

universe w
variable {V : Type w} [SetTheory V]

section
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}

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

theorem hG3 {thms : List Thm} (hGI : ∀ t ∈ GenIte.thmsI, t ∈ thms) : ∀ t ∈ GenRd.thmsG3, t ∈ thms :=
  fun t ht => hGI t (List.mem_append_right _ ht)

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hsf : SigFlat (sigOf o))
  (hprog : ProgOk o kf thms)
  (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd) (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
  (hGI : ∀ t ∈ GenIte.thmsI, t ∈ thms)
  (hK : GenIte.KbHeads tab thms) (htabI : ∀ n hd, GenIte.headsI.lookup n = some hd → tab n = some hd)
  (htabN : ∀ n hd, GenLenN.tabN n = some hd → tab n = some hd) (hGN : ∀ t ∈ GenLenN.thmsN, t ∈ thms)
  (htabB : ∀ n hd, GenBits.tabB n = some hd → tab n = some hd) (hGB : ∀ t ∈ GenBits.thmsB, t ∈ thms)
  (henc : ∀ ws, HasTy tab eqs [] (encB ws) (trS .bf)) (hlev : GenIte.levEq ∈ eqs)
  (htabU : ∀ n hd, GenBuf.tabU n = some hd → tab n = some hd) (heqsU : ∀ p ∈ GenBuf.eqsU, p ∈ eqs)
  (hGU : ∀ t ∈ GenBuf.thmsU, t ∈ thms) (hencB : encB = encBuf)

omit acc hthms hsf hprog hGI hK htabN hGN htabB hGB htabU heqsU hGU hencB in
include hP hnat htab heqs htabE heqsE htabI henc hlev in
theorem encDen : EncDen M φ encB := by
  intro v hv ρ
  have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
  obtain ⟨X, -, dX, -, -⟩ := sound hP hnat htab heqs h0 (hty_flat htabE heqsE htabI henc hlev v hv)
  exact ⟨X, dX⟩

include acc hP hnat htab heqs hthms hsf hprog htabE heqsE hGI hK htabI htabN hGN htabB hGB henc hlev htabU heqsU hGU hencB

/-- **all the per-rule lemmas, for the fragment** -/
theorem cases_frag : Cases M φ encB o kf thms where
  bv hi := case_bv (encDen hP hnat htab heqs htabE heqsE htabI henc hlev) hi
  lt hev hv hb := case_lt acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc hlev) hprog.sh hsf hev hv hb
  litU := case_litU acc hP hnat htab heqs hthms (hG3 hGI _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  litN := case_litN acc hP hnat htab heqs hthms (hG3 hGI _ (by simp [GenRd.thmsG3, thmsG2, thmsG, NanoLDen.thmsP]))
  bin {vs n ls t1 t2 t3 i a b x y z} hb hea ha hb' := by
    have hw : ∀ k s, xsh (sigOf o) k (vs.map valSh) a = some s → s = .uw := fun k s h => (ev_sh hprog.sh hea k s h).symm
    have hGo : ∀ t ∈ thmsG, t ∈ thms := fun t ht => hG3 hGI t (hG2 t (List.mem_cons_of_mem _ ht))
    unfold binV at hb
    split at hb
    · cases hb; exact bin_add acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb' hw
    · cases hb; exact bin_sub acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb' hw
    · cases hb; exact bin_mul acc hP hnat htab heqs hthms hprog.sh htabE hGo heqsE ha hb' hw
    · cases hb; exact GenBits.bin_and acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_or acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_shl acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_shr acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_xor acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_div acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_mod acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb
  binN {vs n ls t1 t2 t3 i a b x y z} hb hea ha hb' := by
    have hw : ∀ k s, xsh (sigOf o) k (vs.map valSh) a = some s → s = .nt := fun k s h => (ev_sh hprog.sh hea k s h).symm
    unfold binNV at hb
    split at hb
    · cases hb; exact GenBits.bin_nadd acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_nsub acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_nmul acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_ndiv acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb; exact GenBits.bin_nmod acc hP hnat htab heqs hthms htabB hGB heqsE ha hb' hw
    · cases hb
  iteT _ hrb ht := GenIte.case_ite acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hlev true hrb ht
  iteF _ hrb he := GenIte.case_ite acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hlev false hrb he
  pmk hea heb hRa hRb := GenIte.case_pmk acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hlev hea heb hRa hRb
  cases hev hRv hRb := GenIte.case_cases acc hP hnat htab heqs hthms hprog.sh htabE heqsE hGI hK htabI henc hlev hsf hev hRv hRb
  natZ hd hz := case_natZ (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hz
  natS hd hs := case_natS (hprog.sh.noRes "Nat.casesOn" (by decide)).2 hd hs
  nil := case_nil (encDen hP hnat htab heqs htabE heqsE htabI henc hlev)
  prim {vs n as vs' r} _ hpw hp := by
    by_cases hput : n = "put"
    · subst hput; exact case_put acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG3 hGI t (hG2 t ht)) heqsE hpw hp
    by_cases hrd : n = "rd"
    · subst hrd; exact GenRd.case_rd acc hP hnat htab heqs hthms hprog.sh htabE (hG3 hGI) heqsE hpw hp
    by_cases hlen : n = "len"
    · subst hlen; exact GenLen.case_len acc hP hnat htab heqs hthms hprog.sh htabE (fun t ht => hG3 hGI t (hG2 t ht)) heqsE hpw hp
    by_cases hlenN : n = "len'"
    · subst hlenN; exact GenLenN.case_lenN acc hP hnat htab heqs hthms hprog.sh htabN hGN heqsE hpw hp
    subst hencB
    by_cases h1 : n = "bnew"
    · subst h1; exact GenBuf.case_bnew acc hP hnat htab heqs hthms hprog.sh htabU heqsU hGU hpw hp
    by_cases h2 : n = "bsize"
    · subst h2; exact GenBuf.case_bsize acc hP hnat htab heqs hthms hprog.sh htabU heqsU hGU hpw hp
    by_cases h3 : n = "bget"
    · subst h3; exact GenBuf.case_bget acc hP hnat htab heqs hthms hprog.sh htabU heqsU hGU hpw hp
    by_cases h4 : n = "bset"
    · subst h4; exact GenBuf.case_bset acc hP hnat htab heqs hthms hprog.sh htabU heqsU hGU hpw hp
    by_cases h5 : n = "bpush"
    · subst h5; exact GenBuf.case_bpush acc hP hnat htab heqs hthms hprog.sh htabU heqsU hGU hpw hp
    obtain ⟨ps, res, hps, -, -⟩ := prim_sh hp
    have hn := primSig_names hps
    simp only [primNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  call ha hpw hl hs _ hb := case_call acc hP hnat htab heqs hthms (hty_flat htabE heqsE htabI henc hlev) hprog.sh hsf hprog ha hpw hl hs hb
end sem

/-- **the general theorem in a given model** (no checker run here): `Stores` plus the engine's hypotheses on `M`. -/
theorem general_frag_M {V : Type w} [SetTheory V] (o : List (String × X × X))
    {ds : Array Declaration} {env : Env} (hst : Stores ds env) {M : Model V env} (hP : CvalParams M)
    (hnat : natLitSupported env = true)
    {tab : Tab} {thms : List Thm} {kf : Nat} {eqs : List (Expr × Expr)} (htab : TabOk M tab) (heqs : EqsOk M eqs)
    (hthms : ThmsOk ds tab eqs thms)
    (hsf : sigFlatB o = true) (hprog : ProgOk o kf thms)
    (htabG : ∀ n hd, GenTabs.tabG n = some hd → tab n = some hd) (heqsG : ∀ p ∈ GenTabs.eqsG, p ∈ eqs)
    (hGall : ∀ t ∈ GenTabs.thmsAll, t ∈ thms) (hK : GenIte.KbHeads tab thms)
    (hm : xsh (sigOf o) kf [.ls] NanoTiny.mainX = some .ls) :
    ∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
        Denotes M.cval env φ ρ (encL inp) x ∧
        ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  have heqsE := GenTabs.heqsE_of heqsG
  have hbuf := GenTabs.hbuf_of heqsG
  have hbuf2 := GenTabs.hbuf2_of heqsG
  have hlev := GenTabs.hlev_of heqsG
  intro inp out hev φ ρ
  exact GenR.general M φ (encB := encBuf) (cases_frag hst hP hnat htab heqs hthms (sigFlat_of hsf) hprog
    (GenTabs.htabE_of htabG) heqsE (GenTabs.hGI_of hGall) hK (GenTabs.htabI_of htabG) (GenTabs.htabN_of htabG)
    (GenTabs.hGN_of hGall) (GenTabs.htabB_of htabG) (GenTabs.hGB_of hGall)
    (henc_buf (GenTabs.htabE_of htabG) heqsE hbuf) hlev (GenTabs.htabU_of htabG) (GenBuf.heqsU_of heqsE hbuf hbuf2)
    (GenTabs.hGU_of hGall) rfl) hm hev ρ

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
    (htabG : ∀ n hd, GenTabs.tabG n = some hd → tab n = some hd) (heqsG : ∀ p ∈ GenTabs.eqsG, p ∈ eqs)
    (hGall : ∀ t ∈ GenTabs.thmsAll, t ∈ thms) (hK : GenIte.KbHeads tab thms)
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
  exact ⟨M, hP, general_frag_M o (stores_of_accepted V accepted) hP hnat htab heqs hthms hsf hprog htabG heqsG hGall
    hK hm⟩

end Bridge.GenMain
