/- Nano/Parser/ParRunDef: Layer-2 def level (parser lead), pure.  Expression-family frames never emit output; a plain def
from `.binders` to the next `.defs` is `pDef`'s plain branch (`plainB_spec`). -/
import Nano.Parser.ParRunCtr
import Nano.Parser.ParRunBody
import Nano.Parser.ParRunShape
import Nano.Parser.ParTreeOK
namespace ParRun
open ParSpec

/-- frames that write output -/
def isOutF : Frame → Bool
  | .defEnd | .flat _ | .flatL _ | .defClose => true
  | _ => false

/-- a frame that is neither def-level nor an output frame keeps the output and pushes only such frames -/
theorem stepF_noOut {f : Frame} {st st' : St} {k : List Frame} (hD : isD f = false) (hO : isOutF f = false)
    (h : stepF f st = some (k, st')) : st'.out = st.out ∧ k.all (fun g => !isD g && !isOutF g) = true := by
  cases f <;> simp only [isD, isOutF] at hD hO <;> simp only [stepF] at h <;> (repeat' split at h) <;>
    first
    | (cases hD; done)
    | (cases hO; done)
    | (cases h; done)
    | (cases h; exact ⟨rfl, by decide⟩)
    | (cases h; exact ⟨rfl, by simp [isD, isOutF]⟩)
    | (cases h; exact ⟨by simp [leaf], by simp [isD, isOutF]⟩)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       refine ⟨?_, by simp [isD, isOutF]⟩
       first
       | (rw [mkNode_out h2]; done)
       | (rw [locOf_out h2]; done)
       | (obtain ⟨-, rfl⟩ := bltNode_inv h2; rfl)
       | (obtain ⟨-, v, r, -, -, rfl⟩ := markNode_inv h2; rfl)
       | exact byteNode_ind (P := fun s => s.out = st.out) h2 (fun _ _ _ _ _ _ _ _ hn e => (mkNode_out hn).trans e) rfl
       | exact natNode_ind (P := fun s => s.out = st.out) h2 (fun _ _ _ _ _ _ _ _ hn e => (mkNode_out hn).trans e) rfl
       | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
          rw [mkNode_out h2', mkNode_out h1]; done))

/-- runs of such frames keep the output -/
theorem Star.noOut {c d : List Frame × St} (h : Star c d) (hk : c.1.all (fun g => !isD g && !isOutF g) = true) :
    d.2.out = c.2.out ∧ d.1.all (fun g => !isD g && !isOutF g) = true := by
  induction h with
  | refl => exact ⟨rfl, hk⟩
  | @step c c1 d hs _ ih =>
    obtain ⟨fs, st⟩ := c
    cases fs with
    | nil => simp [stepS] at hs
    | cons f rest =>
      obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
      obtain ⟨⟨hD, hO⟩, hr⟩ := hk
      obtain ⟨e1, e2⟩ := stepF_noOut hD hO h1
      obtain ⟨e3, e4⟩ := ih (by simp [List.all_append, e2, hr])
      exact ⟨e3.trans e1, e4⟩


theorem pBinders_noLs : ∀ (f : Nat) (b : Bool) (ts : List Tok) (g : List (List (List Nat) × TyR)) (r : List Tok),
    pBinders f b ts = some (g, r) → ∀ x ∈ g, x.2 ≠ .sh .ls := by
  intro f
  induction f with
  | zero => intro b ts g r h; simp [pBinders] at h
  | succ f ih =>
    intro b ts g r h x hx
    rw [pBinders.eq_def] at h
    simp only at h
    split at h
    all_goals first
      | (cases h; done)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp at hx; done)
      | (obtain rfl : f = _ := Nat.succ.inj ‹f + 1 = _›
         obtain ⟨⟨ns, r1⟩, _, h2⟩ := Option.bind_eq_some_iff.mp h
         simp only at h2
         split at h2
         · obtain ⟨⟨t, r3⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
           simp only at h4
           split at h4
           all_goals first
             | (cases h4; done)
             | (obtain ⟨⟨g', r5⟩, h5, h6⟩ := Option.map_eq_some_iff.mp h4
                simp only [Prod.mk.injEq] at h6; obtain ⟨rfl, rfl⟩ := h6
                rcases List.mem_cons.mp hx with rfl | hx
                · exact (pTy_noLs f).2 _ _ _ h3
                · exact ih _ _ _ _ h5 x hx)
         · cases h2)

theorem mem_go_kind (p : Ps) : ∀ (s : Nat) (ns : List (List Nat)) (e : List Nat × Nat × Ps), e ∈ (bindSlots.go p s ns).1 → e.2.2 = p := by
  intro s ns e he
  induction ns generalizing s with
  | nil => simp [go_nil] at he
  | cons x l ih =>
    rw [go_cons] at he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih _ he

theorem mem_bindSlots_kind : ∀ (g : List (List (List Nat) × TyR)) (s : Nat) (u : Bool) (e : List Nat × Nat × Ps),
    e ∈ (bindSlots s u g).1 → e.2.2 ∈ (bindSlots s u g).2.1
  | [], s, u, e, he => by simp [bindSlots_nil] at he
  | (ns, t) :: g, s, u, e, he => by
    rw [bindSlots_cons] at he ⊢
    rcases List.mem_append.mp he with he | he
    · apply List.mem_append_left
      rw [mem_go_kind _ _ _ _ he, go_ps]
      cases ns with
      | nil => simp [go_nil] at he
      | cons y l => simp
    · exact List.mem_append_right _ (mem_bindSlots_kind g _ _ e he)


/-! ## tokens are consumed from the front -/
theorem mkNode_toks {st st' : St} {t a b : Nat} {s : Option Sh} {p : Bool} {n : Nat}
    (h : mkNode st t a b s p n = some st') : st'.toks = st.toks ∧ st'.all = st.all := by
  unfold mkNode at h; split at h <;> cases h; exact ⟨rfl, rfl⟩

theorem locOf_toks {st st' : St} {bd : Bd} (h : locOf st bd = some st') : st'.toks = st.toks ∧ st'.all = st.all := by
  unfold locOf at h; cases h; exact ⟨rfl, rfl⟩

/-- every handler keeps `all` and leaves a suffix of the tokens -/
theorem stepF_toks {f : Frame} {st st' : St} {k : List Frame} (h : stepF f st = some (k, st')) :
    st'.all = st.all ∧ st'.toks <:+ st.toks := by
  cases f with
  | mkCallN c d =>
    obtain ⟨rfl, est, pv⟩ := mkCallN_step h
    rw [est]; exact ⟨rfl, List.suffix_refl _⟩
  | afterColon | stateTy | armsStart | zeroDone | armBind s i | armCnt s i =>
    have c := ctr_step rfl h
    exact ⟨by rw [c.eq], c.toks⟩
  | _ =>
   simp only [stepF] at h <;> (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; exact ⟨rfl, List.suffix_refl _⟩)
    | (cases h; refine ⟨rfl, ?_⟩; simp_all [List.suffix_cons_iff]; done)
    | (cases h; refine ⟨rfl, ?_⟩; simp [leaf]; done)
    | (cases h; refine ⟨rfl, ?_⟩; simp_all [leaf, List.suffix_cons_iff]; done)
    | (cases h; refine ⟨rfl, ?_⟩; simp_all; done)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       first
       | (obtain ⟨e1, e2⟩ := mkNode_toks h2; rw [e1, e2]; simp_all [List.suffix_cons_iff]; done)
       | (obtain ⟨e1, e2⟩ := locOf_toks h2; rw [e1, e2]; simp_all; done)
       | (obtain ⟨-, rfl⟩ := bltNode_inv h2; exact ⟨rfl, List.suffix_refl _⟩)
       | (obtain ⟨-, v, r, -, -, rfl⟩ := markNode_inv h2; exact ⟨rfl, List.suffix_refl _⟩)
       | exact byteNode_ind (P := fun s => s.all = st.all ∧ s.toks <:+ st.toks) h2
           (fun _ _ _ _ _ _ _ _ hn e => ⟨(mkNode_toks hn).2.trans e.1, by rw [(mkNode_toks hn).1]; exact e.2⟩) ⟨rfl, List.suffix_refl _⟩
       | exact natNode_ind (P := fun s => s.all = st.all ∧ s.toks <:+ st.toks) h2
           (fun _ _ _ _ _ _ _ _ hn e => ⟨(mkNode_toks hn).2.trans e.1, by rw [(mkNode_toks hn).1]; exact e.2⟩) ⟨rfl, List.suffix_refl _⟩
       | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨e1, e2⟩ := mkNode_toks h1
          obtain ⟨e3, e4⟩ := mkNode_toks h2'
          rw [e3, e4, e1, e2]; simp_all))


theorem Star.toks {c d : List Frame × St} (h : Star c d) : d.2.all = c.2.all ∧ d.2.toks <:+ c.2.toks := by
  induction h with
  | refl => exact ⟨rfl, List.suffix_refl _⟩
  | @step c c1 d hs _ ih =>
    obtain ⟨fs, st⟩ := c
    cases fs with
    | nil => simp [stepS] at hs
    | cons f rest =>
      obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
      obtain ⟨e1, e2⟩ := stepF_toks h1
      exact ⟨ih.1.trans e1, ih.2.trans e2⟩

/-- the state right after `.defs` opened def `x` -/
structure DefStart (st : St) (x : List Nat) (u : Bool) : Prop where
  binds : st.binds = []
  vals : st.vals = []
  arena : st.arena = []
  nx : st.nx = 0
  arm : st.arm = false
  cur : st.cur = DefR.fresh x u

/-- finished rows carry no nested Nat (the `rows` half of B's `CxNN`) -/
def DefsNN (ds : List DefR) : Prop := ∀ d ∈ ds, ShNN d.res ∧ ∀ p ∈ d.params, p.nnt = true

/-- **plain def with binders**: from `.binders` (after `def x`, first token `(`) to the next `.defs` -/
theorem plainB_spec {n : Nat} {ks : List Frame} {st0 fin : St} {x : List Nat} {dis : List DefI} {u : Bool}
    (h : StarN n (.binders :: ks, st0) ([], fin)) (hS : DefStart st0 x u) (hD : DRel st0.defs dis) (hNN : DefsNN st0.defs)
    (hfr : findD st0.defs x = none) (hnl : ∀ f, 4 * st0.toks.length + 4 ≤ f → isLoop f st0.toks = false) :
    ∃ st2 n', n' < n ∧ StarN n' (.defs :: ks, st2) ([], fin) ∧ st2.toks.length < st0.toks.length ∧
      st2.all = st0.all ∧ st2.toks <:+ st0.toks ∧
      (st2.arena.all (nodeOK st2.defs) = true →
        ∃ di da, (∀ f, 4 * st0.toks.length + 4 ≤ f → pDef f dis (.k (if u then 21 else 1) :: .id x :: st0.toks) = some (di, da, st2.toks)) ∧
          st2.out = st0.out ++ da.ser ∧ DRel st2.defs (dis ++ [di]) ∧ DefsNN st2.defs) := by
  obtain ⟨g, r, n1, ty', nni', hn1, hlr, hpB, hps, hFJ, hsB, h1⟩ := binders_spec n true h
  have hu : st0.cur.ni = u := by rw [hS.cur]; rfl
  simp only [hS.binds, hS.nx, hu, List.any_nil, Bool.or_false, List.nil_append] at hps hFJ hsB h1
  have hkind := mem_bindSlots_kind g 0 u
  have hinp := bindSlots_inp g u 0 hFJ (pBinders_noLs _ true _ g _ (hpB _ (Nat.le_refl _)))
  generalize hbs : bindSlots 0 u g = BS at hps hsB h1 hkind hinp
  obtain ⟨E, PS, NPW⟩ := BS
  simp only at hinp
  dsimp only at hps hsB h1
  obtain ⟨resT, r3, n2, hn2, hl3, hpT, hsT, h2, hnnt⟩ := ty_star h1
  dsimp only at hl3 hpT h2
  have hcur0 : st0.cur.params = [] := by rw [hS.cur]; rfl
  have hE : ∀ e ∈ E, e.2.2 ≠ .fuel := fun e he => (hps _ (hkind e he)).1
  obtain ⟨r4, v, st', n3, hn3, ht4, hP, hsBody, h3, hstar, hNNv, _, hV⟩ := body_spec h2 rfl (cxrel_body hD rfl hE hS.arm) hS.arm (by
    refine ⟨fun bd hbd => ?_, fun d hd => ?_⟩
    · simp only [St.withTy, List.mem_map] at hbd
      obtain ⟨e, he, rfl⟩ := hbd
      exact fun s h => by cases h; exact (hps _ (hkind e he)).2
    · simp only [rows, St.withTy, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hNN d hd
      · refine ⟨fun s h => (by cases h; exact hnnt), fun p hp => ?_⟩
        simp only [bodyRow, hcur0, List.nil_append, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact (hps q hq).2)
  simp only [St.withTy, bodyRow] at hP hV hstar ht4
  obtain ⟨z, n4, hn4, hz, hzs, hzi, hcap1, hcap2, hsE, h4⟩ := defEnd_tail h3
  have hsAll := (hsB.trans (hsT.trans (hsBody.trans hsE))).toks
  have hvz : z = v := by rw [hP.vals, hS.vals] at hz; simpa using hz.symm
  subst hvz
  have hl4 : st'.toks.length < st0.toks.length := by
    have := hP.toks; simp only at this; rw [ht4] at hl3; simp at hl3; omega
  refine ⟨_, n4, by omega, h4, hl4, hsAll.1, hsAll.2, fun hval => ?_⟩
  dsimp only at hval
  have inv := Star.inv hstar ⟨by simp [ArenaInv, hS.arena, hS.vals], by simp [CntInv, hS.arena]⟩
  dsimp only at inv
  have hA : ∀ m ∈ nodes z, m ∈ st'.arena := fun m hm => inv.1.mem_iff.mpr (by rw [hP.vals, hS.vals]; simpa using hm)
  have hall : ∀ m ∈ nodes z, cntOK m = true ∧ nodeOK (st'.defs ++ [st'.cur]) m = true := fun m hm =>
    ⟨inv.2 m (hA m hm), List.all_eq_true.mp hval m (hA m hm)⟩
  obtain ⟨ty, hTy, hpt, hpE⟩ := hV (fun u hu => by have := (hall u hu).2; rw [hP.defs, hP.cur] at this; exact this)
  have hwords := words_body hall
  have hfr' : findDef dis x = none := by
    have := hD.2.1 x; rw [hfr] at this; cases h : findDef dis x <;> simp_all
  refine ⟨{ name := x, params := PS, res := trRes resT, resLst := (match resT with | .lst => true | _ => false), npw := NPW },
    { id := dis.length, npw := NPW, nslots := st'.nx, kind := kindOf x, nres := (trRes resT).width, body := z.toNd },
    fun f hf => ?_, ?_, ?_, ?_⟩
  · simp only [pDef, defTok_ok, defTok_eq, Bool.false_or, hfr', hnl f hf, Option.isSome_none, Bool.false_eq_true, ite_false]
    · have hpf := hpE f (by rw [ht4] at hl3; simp at hl3; omega)
      have hok : tyOk (trRes resT) ty = true := tyOk_of hTy ((nobot f).1 _ _ _ _ hpf) hzi (pend_of hpt hpf) (by rw [hP.cur] at hzs; exact hzs)
      rw [hpB f (by omega)]
      simp only [Option.bind_some]
      subst ht4
      simp only [List.length_cons] at hl3
      rw [hpT f (by omega)]
      simp only [Option.bind_some, hbs]
      rw [hpE f (by omega)]
      have hw20 : (trRes resT).width < 2 ^ 20 := by
        have := hcap2; rw [hP.cur] at this; simpa [cw] using this
      simp [hok, hcap1, hw20]
      cases resT <;> rfl
  · have eo := (Star.noOut hstar (by simp [isD, isOutF])).1
    dsimp only at eo
    have hc := hP.cur
    have hd := hP.defs
    dsimp only at hc hd
    have hname : st0.cur.name = x := by rw [hS.cur]; rfl
    simp only [eo, defHdr, hc, hd, hD.1, hname, DefA.ser, hwords, cw, List.append_assoc, Bool.false_eq_true, ite_false]
    rfl
  · have hc := hP.cur
    have hd := hP.defs
    dsimp only at hc hd
    show DRel (st'.defs ++ [st'.cur]) _
    rw [hd, hc]
    have hname : st0.cur.name = x := by rw [hS.cur]; rfl
    refine drel_snoc hD (by simpa [hname] using hfr) (by simp [hname]) (by simp [hcur0]) rfl (fun i h => ?_)
      (.inl ⟨rfl, rfl, fun e => (hps _ (List.mem_of_head? e)).1 rfl⟩)
    · rw [hinp i h]; simp [hcur0, hu]
  · have hc := hP.cur
    have hd := hP.defs
    dsimp only at hc hd
    show DefsNN (st'.defs ++ [st'.cur])
    rw [hd, hc]
    intro d hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact hNN d hd'
    · simp at hd'; subst hd'
      refine ⟨fun s h => (by cases h; exact hnnt), fun p hp => ?_⟩
      simp only [hcur0, List.nil_append, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hps q hq).2


/-- counted runs concatenate along a frame split -/
theorem StarN.cat {n1 n2 : Nat} {k ks : List Frame} {S S' fin : St} (h1 : StarN n1 (k, S) ([], S')) (h2 : StarN n2 (ks, S') ([], fin)) :
    StarN (n1 + n2) (k ++ ks, S) ([], fin) := by
  induction n1 generalizing k S with
  | zero => obtain ⟨rfl, rfl⟩ := h1.zero_nil; simpa using h2

  | succ n ih =>
    match k, h1 with
    | f :: k', h1 =>
      obtain ⟨k2, st2, e1, e2⟩ := h1.head
      have := ih e2
      rw [List.append_assoc] at this
      rw [show n + 1 + n2 = (n + n2) + 1 by omega]
      exact .step (stepS_some.mpr ⟨_, _, e1, rfl⟩) this

/-- on `:=`, `afterColon` behaves as `plainBody` -/
theorem afterColon_k9 {st : St} {r : List Tok} (ht : st.toks = .k 9 :: r) : stepF .afterColon st = stepF .plainBody st := by
  simp only [stepF, ht]

theorem StarN.afterColon_k9 {n : Nat} {ks : List Frame} {st fin : St} {r : List Tok} (ht : st.toks = .k 9 :: r)
    (h : StarN n (.afterColon :: ks, st) ([], fin)) : StarN n (.plainBody :: ks, st) ([], fin) := by
  cases h with
  | step hs h' => exact .step (by rw [stepS_cons, ← ParRun.afterColon_k9 ht, ← stepS_cons]; exact hs) h'


/-- **plain def without binders** (`def x : T := e`): reduces to `plainB_spec` (the binders frame on `:` pushes exactly
`[tyAtom, plainBody]`); otherwise the run is the fuel-loop header (`afterColon` on `→`, B's `loop_spec`) -/
theorem plainC_spec {n : Nat} {ks : List Frame} {S fin : St} {x : List Nat} {dis : List DefI} {u : Bool}
    (h : StarN n (.tyAtom :: .afterColon :: ks, S) ([], fin)) (hS : DefStart S x u) (hD : DRel S.defs dis) (hNN : DefsNN S.defs)
    (hfr : findD S.defs x = none) :
    (∃ st' n', n' ≤ n ∧ Star ([.tyAtom], S) ([], st') ∧ StarN n' (.afterColon :: ks, st') ([], fin) ∧ ∃ r, st'.toks = .k 17 :: r) ∨
    (∃ st2 n', n' ≤ n ∧ StarN n' (.defs :: ks, st2) ([], fin) ∧ st2.toks.length < S.toks.length + 1 ∧
      st2.all = S.all ∧ st2.toks <:+ (.k 8 :: S.toks) ∧
      (st2.arena.all (nodeOK st2.defs) = true →
        ∃ di da, (∀ f, 4 * (S.toks.length + 1) + 4 ≤ f → pDef f dis (.k (if u then 21 else 1) :: .id x :: .k 8 :: S.toks) = some (di, da, st2.toks)) ∧
          st2.out = S.out ++ da.ser ∧ DRel st2.defs (dis ++ [di]) ∧ DefsNN st2.defs)) := by
  obtain ⟨st', n1, n2, hn, e1, e2⟩ := StarN.split (k := [.tyAtom]) (ks := .afterColon :: ks) h
  rcases ht : st'.toks with _ | ⟨tk, r9⟩
  · match n2, e2 with
    | n2 + 1, e2 => obtain ⟨_, _, h1, _⟩ := e2.head; simp [stepF, ht] at h1
  · cases tk with
    | num v => match n2, e2 with
      | n2 + 1, e2 => obtain ⟨_, _, h1, _⟩ := e2.head; simp [stepF, ht] at h1
    | id y => match n2, e2 with
      | n2 + 1, e2 => obtain ⟨_, _, h1, _⟩ := e2.head; simp [stepF, ht] at h1
    | k c =>
      by_cases c17 : c = 17
      · subst c17; exact Or.inl ⟨st', n2, by omega, e1.toStar, e2, r9, ht⟩
      by_cases c9 : c = 9
      · subst c9
        right
        have e2' := StarN.afterColon_k9 ht e2
        have hcat := StarN.cat e1 e2'
        have hB : StarN (n1 + n2 + 1) (.binders :: ks, { S with toks := .k 8 :: S.toks }) ([], fin) :=
          .step (stepS_some.mpr ⟨[.tyAtom, .plainBody], S, by simp [stepF], rfl⟩) hcat
        have hnl : ∀ f, 4 * (Tok.k 8 :: S.toks).length + 4 ≤ f → isLoop f (.k 8 :: S.toks) = false := by
          intro f hf
          obtain ⟨t, r', n', _, _, hpT, e3, _⟩ := (ty_sound n1).1 e1
          obtain ⟨_, he⟩ := StarN.nil_inv e3
          have hst : st'.toks = r' := by have := congrArg (fun c => c.2.toks) he; simpa using this
          rw [ht] at hst; subst hst
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
          simp only [isLoop]
          rw [pArrows, hpT g (by simp at hf; omega)]
          rfl
        obtain ⟨st2, n', hn', h2, hl, ha, hsu, hv⟩ := plainB_spec hB ⟨hS.binds, hS.vals, hS.arena, hS.nx, hS.arm, hS.cur⟩ hD hNN hfr hnl
        exact ⟨st2, n', by omega, h2, by simpa using hl, by simpa using ha, by simpa using hsu, fun hval => by simpa using hv hval⟩
      · match n2, e2 with
        | n2 + 1, e2 => obtain ⟨_, _, h1, _⟩ := e2.head; simp [stepF, ht, c9, c17] at h1


/-! ## the def-level dispatcher -/
/-- B's loop lemma in the shape the dispatcher needs (finished-rows NN, the run prefix) -/
def LoopStep : Prop := ∀ {n : Nat} {ks : List Frame} {st fin : St} {defs : List DefI} {name : List Nat} {u : Bool},
  StarN n (.tyAtom :: .afterColon :: ks, st) ([], fin) → (∃ st1 r, Star ([.tyAtom], st) ([], st1) ∧ st1.toks = .k 17 :: r) → st.cur = DefR.fresh name u →
  st.binds = [] → st.vals = [] → st.arena = [] → st.arm = false → CxRel st { defs := defs, env := [], self := none } → DefsNN st.defs →
  findDef defs name = none →
  ∃ lp st' n', n' < n ∧ Star (.tyAtom :: .afterColon :: ks, st) (.defEnd :: ks, st') ∧ StarN n' (.defEnd :: ks, st') ([], fin) ∧
    st'.vals = [lp] ∧ st'.defs = st.defs ∧ st'.out = st.out ∧ st'.cur.name = name ∧ st'.cur.kd ≠ 0 ∧
    st'.toks.length < st.toks.length ∧
    (VT (rows st') lp → st'.nx < 2 ^ 20 → cw st'.cur.res < 2 ^ 20 →
      ∃ di : DefI, di.name = name ∧ di.params.map psCode = st'.cur.params ∧ st'.cur.res = some di.res ∧ di.npw = st'.cur.npw ∧
        (∀ (i : Nat) (h : i < di.params.length), (di.params[i] = .inp ↔ (st'.cur.ni = false ∧ FirstLs st'.cur.params i))) ∧
        (st'.cur.kd = di.cj + 1 ∧ di.params.head? = some .fuel) ∧ (di.res.nnt = true ∧ ∀ p ∈ st'.cur.params, p.nnt = true) ∧
        ∀ f, 4 * st.toks.length + 8 ≤ f → pDef f defs (.k (if u then 21 else 1) :: .id name :: .k 8 :: st.toks) =
          some (di, { id := defs.length, npw := st'.cur.npw, nslots := st'.nx, kind := 1, nres := di.res.width,
                      body := lp.toNd }, st'.toks))

/-- the `.defs` step validates the arena -/
theorem defs_valid {n : Nat} {ks : List Frame} {st fin : St} (h : StarN n (.defs :: ks, st) ([], fin)) :
    st.arena.all (nodeOK st.defs) = true := by
  match n, h with
  | n + 1, h =>
    obtain ⟨k, st', h1, _⟩ := h.head
    simp only [stepF] at h1
    split at h1
    · cases h1
    · rename_i hc; simpa using hc


theorem pDefs_cons (F G : Nat) (dis : List DefI) (t : Tok) (ts : List Tok) :
    pDefs F (G + 1) dis (t :: ts) = (pDef F dis (t :: ts)).bind fun (di, da, r) =>
      (pDefs F G (dis ++ [di]) r).map fun (ds, as) => (ds, da :: as) := by
  rw [pDefs]; simp

/-- **the def level**: a run from `.defs` to the empty stack is `pDefs` -/
theorem defs_spec (hLS : LoopStep) : ∀ (n : Nat) {st fin : St} {dis : List DefI}, StarN n ([.defs], st) ([], fin) →
    DRel st.defs dis → DefsNN st.defs → (∃ pre, st.all = pre ++ st.toks) →
    ∃ dis' as, (∀ F G, 4 * st.toks.length + 8 ≤ F → st.toks.length + 1 ≤ G → pDefs F G dis st.toks = some (dis', as)) ∧
      fin.out = st.out ++ as.flatMap DefA.ser ∧ DRel fin.defs dis' ∧ fin.acc = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro st fin dis h hD hNN hall
  match n, h with
  | n + 1, h =>
    obtain ⟨k, st1, h1, h2⟩ := h.head
    simp only [stepF] at h1
    split at h1
    · cases h1
    split at h1
    · -- end of input
      rename_i ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases h2 with
      | refl =>
        refine ⟨dis, [], fun F G _ hG => ?_, by simp, hD, rfl⟩
        obtain ⟨G, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
        rw [ht, pDefs]
      | step hs _ => simp [stepS] at hs
    · -- a def
      rename_i d x r ht
      split at h1
      · cases h1
      rename_i hd1
      replace ht : st.toks = .k (if d == 21 then 21 else 1) :: .id x :: r := by
        rw [ht]; by_cases e : d = 21 <;> simp_all
      generalize (d == 21) = u at ht h1
      split at h1
      · cases h1
      rename_i hfr
      obtain ⟨pre, hpre⟩ := hall
      have finish : ∀ (st2 : St) (n' : Nat), n' < n + 1 → StarN n' ([.defs], st2) ([], fin) → st2.toks.length < st.toks.length →
          st2.all = st.all → st2.toks <:+ st.toks →
          (st2.arena.all (nodeOK st2.defs) = true → ∃ di da,
            (∀ F, 4 * st.toks.length + 8 ≤ F → pDef F dis st.toks = some (di, da, st2.toks)) ∧ st2.out = st.out ++ da.ser ∧
            DRel st2.defs (dis ++ [di]) ∧ DefsNN st2.defs) →
          ∃ dis' as, (∀ F G, 4 * st.toks.length + 8 ≤ F → st.toks.length + 1 ≤ G → pDefs F G dis st.toks = some (dis', as)) ∧
            fin.out = st.out ++ as.flatMap DefA.ser ∧ DRel fin.defs dis' ∧ fin.acc = true := by
        intro st2 n' hn' h2' hl ha hsu hv
        obtain ⟨di, da, hpd, hout, hD', hNN'⟩ := hv (defs_valid h2')
        obtain ⟨pre2, hpre2⟩ := hsu
        obtain ⟨dis', as, hp, ho, hD'', hacc⟩ := ih n' hn' h2' hD' hNN' ⟨pre ++ pre2, by rw [ha, hpre, ← hpre2, List.append_assoc]⟩
        refine ⟨dis', da :: as, fun F G hF hG => ?_, by rw [ho, hout]; simp, hD'', hacc⟩
        obtain ⟨G, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
        rw [ht, pDefs_cons, ← ht, hpd F hF]
        simp only [Option.bind_some]
        rw [hp F G (by omega) (by omega)]
        rfl
      split at h1
      · -- `def x : …`: plain without binders, or a fuel loop
        rename_i _ r2
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [List.cons_append, List.nil_append] at h2
        have hrs : (Tok.k 8 :: r2) <:+ st.toks := by rw [ht]; exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        rcases plainC_spec h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hD hNN hfr with
          ⟨st', n1, hn1, e1, e2, r'', ht''⟩ | ⟨st2, n', hn', h2', hl, ha, hsu, hv⟩
        · -- the fuel loop
          have hfr' : findDef dis x = none := by
            have := hD.2.1 x; rw [hfr] at this; cases h : findDef dis x <;> simp_all
          obtain ⟨lp, st'', n'', hn'', hsL, h3, hv, hd, ho, hname, hloop, hlen, hVT⟩ :=
            hLS h2 ⟨st', r'', e1, ht''⟩ rfl rfl rfl rfl rfl (cxrel_body (env := []) hD rfl (by simp) rfl) hNN hfr'
          obtain ⟨z, n4, hn4, hz, hzs, hzi, hcap1, hcap2, hsE, h4⟩ := defEnd_tail h3
          have hzl : z = lp := by rw [hv] at hz; simpa using hz.symm
          subst hzl
          have hsA := (hsL.trans hsE).toks
          dsimp only at hsA hlen
          refine finish _ n4 (by omega) h4 (by rw [ht]; simp at hlen ⊢; omega) hsA.1
            (hsA.2.trans (by rw [ht]; exact (List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)))) (fun hval => ?_)
          dsimp only at hval
          have inv := Star.inv hsL ⟨by simp [ArenaInv], by simp [CntInv]⟩
          dsimp only at inv
          have hA : ∀ m ∈ nodes z, m ∈ st''.arena := fun m hm => inv.1.mem_iff.mpr (by rw [hv]; simpa using hm)
          have hall : ∀ m ∈ nodes z, cntOK m = true ∧ nodeOK (st''.defs ++ [st''.cur]) m = true := fun m hm =>
            ⟨inv.2 m (hA m hm), List.all_eq_true.mp hval m (hA m hm)⟩
          obtain ⟨di, hn, hp, hres, hnpw, hi, hcnt, ⟨hrn, hpn⟩, hpd⟩ := hVT (fun u hu => (hall u hu).2) hcap1 hcap2
          have hwords := words_body hall
          refine ⟨di, { id := dis.length, npw := st''.cur.npw, nslots := st''.nx, kind := 1, nres := di.res.width, body := z.toNd },
            fun F hF => ?_, ?_, ?_, ?_⟩
          · rw [ht]; exact hpd F (by rw [ht] at hF; simp at hF ⊢; omega)
          · simp only [ho, defHdr, hd, hD.1, hloop, hres, DefA.ser, hwords, cw, List.append_assoc, ite_false]
            rfl
          · show DRel (st''.defs ++ [st''.cur]) _
            rw [hd]
            exact drel_snoc hD (by rw [hname]; exact hfr) (by rw [hn, hname]) hp hres hi (.inr hcnt)
          · show DefsNN (st''.defs ++ [st''.cur])
            rw [hd]
            intro d hd'
            rcases List.mem_append.mp hd' with hd' | hd'
            · exact hNN d hd'
            · simp at hd'; subst hd'
              exact ⟨fun s h => (by rw [hres] at h; cases h; exact hrn), hpn⟩
        · refine finish st2 n' (by omega) h2' (by rw [ht]; simp at hl ⊢; omega) ha (hsu.trans hrs) (fun hval => ?_)
          obtain ⟨di, da, hpd, hout, hD', hNN'⟩ := hv hval
          dsimp only at hpd
          exact ⟨di, da, fun F hF => by rw [ht]; exact hpd F (by rw [ht] at hF; simp at hF; omega), hout, hD', hNN'⟩
      · -- `def x (…) : … := …`
        rename_i hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [List.singleton_append] at h2
        obtain ⟨st2, n', hn', h2', hl, ha, hsu, hv⟩ := plainB_spec h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hD hNN hfr
          (fun f _ => by unfold isLoop; split <;> first | rfl | exact absurd rfl (hr _) | exact absurd ‹_› (hr _))
        have hrs : r <:+ st.toks := by rw [ht]; exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
        refine finish st2 n' (by omega) h2' (by rw [ht]; simp at hl ⊢; omega) ha (hsu.trans hrs) (fun hval => ?_)
        obtain ⟨di, da, hpd, hout, hD', hNN'⟩ := hv hval
        dsimp only at hpd hl
        exact ⟨di, da, fun F hF => by rw [ht]; exact hpd F (by rw [ht] at hF; simp at hF; omega), hout, hD', hNN'⟩
    · cases h1

end ParRun
