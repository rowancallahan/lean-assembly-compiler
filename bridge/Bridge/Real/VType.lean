/- Bridge.Real.VType: evaluation respects the emitter's shapes (DENOTES_GENERAL §6 item 2).

`xsh sig k Γ e`: the shape of an emitted term `e` in a context of shapes `Γ` (innermost first), with `sig` the
program's def signatures; fuel `k` as in the engine's `infer`.  `ev_sh`: if `Ev P env e r` and `xsh` gives
`s` at the env's shapes, the value's shape is `s` — so the static types the generator writes into the aux
telescopes (`tr (shTy s)`) are the types of the run-time values' encodings.  The program-level hypotheses
(`ProgSh`) are decidable per program (a Bool check inside `GenOk`). -/
import Bridge.Real.NanoTiny

namespace Bridge.Real.VType
open ExprSpec ParSpec Bridge.Real.NanoTiny

/-- the shape of a value -/
def valSh : V → Sh
  | .w _ => .uw
  | .n _ => .nt
  | .l _ => .ls
  | .b _ => .bf
  | .p a b => .p (valSh a) (valSh b)

/-- the UInt64 binary operators `binV` interprets -/
def binNames : List String :=
  ["HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HAnd.hAnd", "HOr.hOr", "HShiftLeft.hShiftLeft", "HShiftRight.hShiftRight",
   "HXor.hXor", "HDiv.hDiv", "HMod.hMod"]

/-- the instance (`i`, `j`) `binX` emits for each operator the general theorem covers so far -/
def binInst : String → Option (String × String)
  | "HAdd.hAdd" => some ("instHAdd", "instAddUInt64")
  | "HMul.hMul" => some ("instHMul", "instMulUInt64")
  | "HSub.hSub" => some ("instHSub", "instSubUInt64")
  | "HAnd.hAnd" => some ("instHAndOfAndOp", "instAndOpUInt64")
  | "HOr.hOr" => some ("instHOrOfOrOp", "instOrOpUInt64")
  | "HShiftLeft.hShiftLeft" => some ("instHShiftLeftOfShiftLeft", "instShiftLeftUInt64")
  | "HShiftRight.hShiftRight" => some ("instHShiftRightOfShiftRight", "instShiftRightUInt64")
  | "HXor.hXor" => some ("instHXorOfXorOp", "instXorOpUInt64")
  | "HDiv.hDiv" => some ("instHDiv", "instDivUInt64")
  | "HMod.hMod" => some ("instHMod", "instModUInt64")
  | _ => none

theorem binInst_none {n : String} (h : n ∉ binNames) : binInst n = none := by
  unfold binInst; split <;> simp_all [binNames]

/-- the primitives' signatures -/
def primSig : String → Option (List Sh × Sh)
  | "rd" => some ([.ls, .uw], .uw)
  | "len" => some ([.ls], .uw)
  | "len'" => some ([.ls], .nt)
  | "put" => some ([.ls, .uw], .ls)
  | "bnew" => some ([], .bf)
  | "bsize" => some ([.bf], .uw)
  | "bget" => some ([.bf, .uw], .uw)
  | "bset" => some ([.bf, .uw, .uw], .bf)
  | "bpush" => some ([.bf, .uw], .bf)
  | _ => none

/-- the shapes whose values the prelude types (`UInt64`, `Nat`, `List UInt8`, `Buf`) -/
def baseSh : Sh → Bool
  | .uw | .nt | .ls | .bf => true
  | _ => false

/-- the shapes the general theorem's values take: base shapes and (nested) pairs of them -/
def flatSh : Sh → Bool
  | .p a b => flatSh a && flatSh b
  | s => baseSh s

/-- an `ite` condition the general theorem covers: UInt64 or Nat `<`, with an instance of the matching head (its
operands may differ from the condition's by the emitter's dropped `have`s: the normal form rebuilds it) -/
def decHead (d : X) : String :=
  match spine d with
  | (.c n [], [_, _]) => n
  | _ => ""

def iteCond (r : X → Option Sh) (c d : X) : Bool :=
  match spine c with
  | (.c "LT.lt" ls, [T, I, a, b]) =>
    decide ((ls = [0] ∧ T = U ∧ I = .c "instLTUInt64" [] ∧ decHead d = "UInt64.decLt" ∧
      r a = some .uw ∧ r b = some .uw) ∨
      (ls = [0] ∧ T = .c "Nat" [] ∧ I = .c "instLTNat" [] ∧ decHead d = "Nat.decLt" ∧
      r a = some .nt ∧ r b = some .nt))
  | (.c "Eq" ls, [Bo, q, tt]) =>
    match spine q with
    | (.c "BEq.beq" ls', [T, I, a, b]) =>
      decide (ls = [1] ∧ Bo = .c "Bool" [] ∧ tt = .c "Bool.true" [] ∧ ls' = [0] ∧ decHead d = "instDecidableEqBool" ∧
        ((T = U ∧ I = apps (.c "instBEqOfDecidableEq" [0]) [U, .c "instDecidableEqUInt64" []] ∧
          r a = some .uw ∧ r b = some .uw) ∨
         (T = .c "Nat" [] ∧ I = apps (.c "instBEqOfDecidableEq" [0]) [.c "Nat" [], .c "instDecidableEqNat" []] ∧
          r a = some .nt ∧ r b = some .nt)))
    | _ => false
  | _ => false

theorem iteCond_mono {r r' : X → Option Sh} (h : ∀ e s, r e = some s → r' e = some s) {c d : X}
    (hc : iteCond r c d = true) : iteCond r' c d = true := by
  unfold iteCond at hc ⊢
  split at hc
  · simp only [decide_eq_true_eq] at hc ⊢
    rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨h1, h2, h3, h4, h _ _ h5, h _ _ h6⟩
    · exact .inr ⟨h1, h2, h3, h4, h _ _ h5, h _ _ h6⟩
  · split at hc
    · simp only [decide_eq_true_eq] at hc ⊢
      obtain ⟨h1, h2, h3, h4, h5, hc⟩ := hc
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      rcases hc with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
      · exact .inl ⟨g1, g2, h _ _ g3, h _ _ g4⟩
      · exact .inr ⟨g1, g2, h _ _ g3, h _ _ g4⟩
    · cases hc
  · cases hc

/-- application spines: the shape of a constant-headed spine, with `rec` for the subterms -/
def xshApp (sig : String → Option (List Sh × Sh)) (rec : List Sh → X → Option Sh) (Γ : List Sh) (e : X) :
    Option Sh :=
  match spine e with
  | (.c "OfNat.ofNat" ls, [.c "UInt64" [], .nat k, i]) =>
    if ls = [0] ∧ i = .app (.c "UInt64.instOfNat" []) (.nat k) ∧ k < 18446744073709551616 then some .uw else none
  | (.c "OfNat.ofNat" ls, [.c "Nat" [], .nat k, i]) =>
    if ls = [0] ∧ i = .app (.c "instOfNatNat" []) (.nat k) then some .nt else none
  | (.c "ite" ls, [T, c, d, t, f]) => match rec Γ t, rec Γ f with
    | some a, some b =>
      if a = b ∧ ls = [1] ∧ T = shTy a ∧ flatSh a = true ∧ iteCond (rec Γ) c d = true then some a else none
    | _, _ => none
  | (.c "Prod.mk" ls, [A, B, a, b]) => match rec Γ a, rec Γ b with
    | some sa, some sb =>
      if ls = [0, 0] ∧ A = shTy sa ∧ B = shTy sb ∧ flatSh sa = true ∧ flatSh sb = true then some (.p sa sb) else none
    | _, _ => none
  | (.c "Prod.casesOn" _, [A, B, _, v, .lam T1 (.lam T2 body)]) => match rec Γ v with
    | some (.p l r) => if A = shTy l ∧ B = shTy r ∧ T1 = shTy l ∧ T2 = shTy r then rec (r :: l :: Γ) body else none
    | _ => none
  | (.c "Nat.casesOn" _, [_, .bv _, z, .lam _ s]) => match rec Γ z, rec (.nt :: Γ) s with
    | some a, some b => if a = b then some a else none
    | _, _ => none
  | (.c "List.nil" ls, [T]) => if ls = [0] ∧ T = .c "UInt8" [] then some .ls else none
  | (.c n ls, as) =>
    match binInst n with
    | some (i, j) => match as with
      | [t1, t2, t3, inst, a, b] =>
        if ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = apps (.c i [0]) [U, .c j []] ∧
            rec Γ a = some .uw ∧ rec Γ b = some .uw then some .uw else none
      | _ => none
    | none =>
      if ls = [] then
        match sig n with
        | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
        | none => match primSig n with
          | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
          | none => none
      else none
  | _ => none

/-- **the shape checker** -/
def xsh (sig : String → Option (List Sh × Sh)) : Nat → List Sh → X → Option Sh
  | 0, _, _ => none
  | _ + 1, Γ, .bv i => Γ[i]?
  | k + 1, Γ, .lt _ t v b => match xsh sig k Γ v with
    | some s => if t = shTy s then xsh sig k (s :: Γ) b else none
    | none => none
  | k + 1, Γ, .c n ls => xshApp sig (xsh sig k) Γ (.c n ls)
  | k + 1, Γ, .app f a => xshApp sig (xsh sig k) Γ (.app f a)
  | _ + 1, _, .lam _ _ | _ + 1, _, .pi _ _ | _ + 1, _, .nat _ => none

theorem apps_shape : ∀ (g : X) (as : List X), (∃ n ls, g = .c n ls) ∨ (∃ f a, g = .app f a) →
    (∃ n ls, apps g as = .c n ls) ∨ (∃ f a, apps g as = .app f a)
  | g, [], h => h
  | g, a :: as, _ => apps_shape (.app g a) as (.inr ⟨g, a, rfl⟩)

theorem xsh_apps {sig : String → Option (List Sh × Sh)} {k : Nat} {Γ : List Sh} {n : String} {ls : List Nat}
    {as : List X} : xsh sig (k + 1) Γ (apps (.c n ls) as) = xshApp sig (xsh sig k) Γ (apps (.c n ls) as) := by
  rcases apps_shape (.c n ls) as (.inl ⟨n, ls, rfl⟩) with ⟨n', ls', h⟩ | ⟨f, a, h⟩ <;> rw [h] <;> rfl

theorem primSig_names {n : String} {p : List Sh × Sh} (h : primSig n = some p) :
    n ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"] := by
  unfold primSig at h; split at h <;> simp_all

/-- the names the checker dispatches on before reaching a call -/
def resNames : List String :=
  ["OfNat.ofNat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil"] ++ binNames

/-- **program-level hypotheses** (decidable per program) -/
structure ProgSh (P : Prog) (sig : String → Option (List Sh × Sh)) : Prop where
  /-- every def has a signature under which its stripped body checks -/
  defs : ∀ n body, P.lookup n = some body → ∃ ps res, sig n = some (ps, res) ∧
    ∀ b, strip ps.length body = some b → ∃ k, xsh sig k ps.reverse b = some res
  /-- def names are not primitives -/
  noPrim : ∀ n, sig n ≠ none → primSig n = none
  /-- def names are not resNames -/
  noRes : ∀ n ∈ resNames, P.lookup n = none ∧ sig n = none

theorem prim_sh : ∀ {n : String} {vs : List V} {r : V}, prim n vs = some r →
    ∃ ps res, primSig n = some (ps, res) ∧ vs.map valSh = ps ∧ valSh r = res := by
  intro n vs r h
  unfold prim at h
  split at h <;> first
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨_, _, rfl, rfl, rfl⟩)
    | (simp at h)

theorem xshApp_call {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {as : List X} {s : Sh} (hn : n ∉ resNames)
    (hx : xshApp sig rec Γ (apps (.c n []) as) = some s) :
    ∃ ps, as.mapM (rec Γ) = some ps ∧ (sig n = some (ps, s) ∨ (sig n = none ∧ primSig n = some (ps, s))) := by
  simp only [xshApp, spine_c] at hx
  split at hx
  all_goals first
    | (exfalso; simp_all [resNames, binNames]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  have hb : n ∉ binNames := fun h => hn (by simp [resNames, h])
  simp only [binInst_none hb, ite_true] at hx
  split at hx
  · rename_i ps res hs
    split at hx
    · rename_i hm; cases hx; exact ⟨ps, hm, .inl hs⟩
    · cases hx
  · rename_i hs
    split at hx
    · rename_i ps res hp
      split at hx
      · rename_i hm; cases hx; exact ⟨ps, hm, .inr ⟨hs, hp⟩⟩
      · cases hx
    · cases hx

theorem mapM_mono {f g : X → Option Sh} (h : ∀ e s, f e = some s → g e = some s) :
    ∀ {as : List X} {ss : List Sh}, as.mapM f = some ss → as.mapM g = some ss
  | [], ss, hx => hx
  | a :: as, ss, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := hx
    exact ⟨s, h a s hs, ss', mapM_mono h hss, rfl⟩

theorem xshApp_mono {sig : String → Option (List Sh × Sh)} {rec rec' : List Sh → X → Option Sh}
    (h : ∀ Γ e s, rec Γ e = some s → rec' Γ e = some s) {Γ : List Sh} {e : X} {s : Sh}
    (hx : xshApp sig rec Γ e = some s) : xshApp sig rec' Γ e = some s := by
  unfold xshApp at hx ⊢
  generalize spine e = sp at hx ⊢
  split at hx <;> (try dsimp only at hx ⊢)
  all_goals first
    | (exact hx; done)
    | (split at hx
       · rename_i a b ha hb; simp only [h _ _ _ ha, h _ _ _ hb]; exact hx
       · cases hx
       done)
    | (split at hx
       · rename_i a b ha hb; simp only [h _ _ _ ha, h _ _ _ hb]
         split at hx
         · rename_i hc
           rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, iteCond_mono (h Γ) hc.2.2.2.2⟩]; exact hx
         · cases hx
       · cases hx
       done)
    | (split at hx
       · rename_i l r hv; simp only [h _ _ _ hv]; split at hx
         · rename_i hT; simp only [hT, and_self, ite_true]; exact h _ _ _ hx
         · cases hx
       · cases hx
       done)
    | (rename_i _ n ls as _ _ _ _ _ _ _
       cases hbi : binInst n with
       | some q =>
         obtain ⟨i, j⟩ := q
         rw [hbi] at hx; dsimp only at hx ⊢
         rcases as with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨inst, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
           (try (dsimp only at hx; cases hx; done))
         dsimp only at hx ⊢
         by_cases hc : ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = apps (.c i [0]) [U, .c j []] ∧
             rec Γ a = some .uw ∧ rec Γ b = some .uw
         · rw [if_pos hc] at hx
           rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, h _ _ _ hc.2.2.2.2.2.1,
             h _ _ _ hc.2.2.2.2.2.2⟩]
           exact hx
         · rw [if_neg hc] at hx; cases hx
       | none =>
         rw [hbi] at hx; dsimp only at hx ⊢
         by_cases hl : ls = []
         · rw [if_pos hl] at hx ⊢
           cases hs : sig n with
           | some q =>
             obtain ⟨ps, res⟩ := q
             rw [hs] at hx; dsimp only at hx ⊢
             by_cases hm : as.mapM (rec Γ) = some ps
             · rw [if_pos hm] at hx; rw [if_pos (mapM_mono (h Γ) hm)]; exact hx
             · rw [if_neg hm] at hx; cases hx
           | none =>
             rw [hs] at hx; dsimp only at hx ⊢
             cases hp : primSig n with
             | some q =>
               obtain ⟨ps, res⟩ := q
               rw [hp] at hx; dsimp only at hx ⊢
               by_cases hm : as.mapM (rec Γ) = some ps
               · rw [if_pos hm] at hx; rw [if_pos (mapM_mono (h Γ) hm)]; exact hx
               · rw [if_neg hm] at hx; cases hx
             | none => rw [hp] at hx; cases hx
         · rw [if_neg hl] at hx; cases hx
       done)

/-- more fuel never changes a successful check -/
theorem xsh_mono {sig : String → Option (List Sh × Sh)} :
    ∀ {k : Nat} {Γ : List Sh} {e : X} {s : Sh}, xsh sig k Γ e = some s → xsh sig (k + 1) Γ e = some s
  | 0, _, _, _, hx => by simp [xsh] at hx
  | k + 1, Γ, .bv i, s, hx => hx
  | k + 1, Γ, .lt _ t v b, s, hx => by
    simp only [xsh] at hx ⊢
    split at hx
    · rename_i sv hv
      rw [xsh_mono hv]
      split at hx
      · rename_i ht; simp only [ht, ite_true]; exact xsh_mono hx
      · cases hx
    · cases hx
  | k + 1, Γ, .c n ls, s, hx => by
    simp only [xsh] at hx ⊢; exact xshApp_mono (fun _ _ _ h => xsh_mono h) hx
  | k + 1, Γ, .app f a, s, hx => by
    simp only [xsh] at hx ⊢; exact xshApp_mono (fun _ _ _ h => xsh_mono h) hx
  | k + 1, Γ, .lam _ _, s, hx | k + 1, Γ, .pi _ _, s, hx | k + 1, Γ, .nat _, s, hx => by simp [xsh] at hx

theorem natCases_bv {sig : String → Option (List Sh × Sh)} (hs : sig "Nat.casesOn" = none) {rec : List Sh → X → Option Sh}
    {Γ : List Sh} {ls : List Nat} {M d z T s : X} {sh : Sh}
    (hx : xshApp sig rec Γ (apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) = some sh) : ∃ i, d = .bv i := by
  simp only [xshApp, spine_c] at hx
  split at hx
  all_goals first
    | (exfalso; simp_all; done)
    | (rename_i heq; simp only [Prod.mk.injEq, X.c.injEq, List.cons.injEq] at heq; exact ⟨_, heq.2.2.1⟩)
    | skip
  rename_i _ n ls' as _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  simp [binInst, hs, primSig] at hx

section
variable {P : Prog} {sig : String → Option (List Sh × Sh)} (hP : ProgSh P sig)
include hP

theorem not_res {n : String} {body : X} (hl : P.lookup n = some body) : n ∉ resNames := by
  intro hn; rw [(hP.noRes n hn).1] at hl; cases hl

mutual
/-- **evaluation respects shapes** -/
theorem ev_sh : ∀ {env : List V} {e : X} {r : V}, Ev P env e r →
    ∀ k s, xsh sig k (env.map valSh) e = some s → valSh r = s
  | _, _, _, .bv hi, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k => simp only [xsh, List.getElem?_map, hi, Option.map_some, Option.some.injEq] at hx; exact hx
  | env, _, _, .lt (a := a) hv hb, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      simp only [xsh] at hx
      split at hx
      · rename_i s' hs'
        split at hx
        · have e1 := ev_sh hv k s' hs'
          exact ev_sh hb k s (by simpa [List.map_cons, e1] using hx)
        · cases hx
      · cases hx
  | _, _, _, .litU, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k => rw [xsh_apps] at hx; simp [xshApp, spine_c] at hx; simp [valSh, hx]
  | _, _, _, .litN, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k => rw [xsh_apps] at hx; simp [xshApp, spine_c] at hx; simp [valSh, hx]
  | _, _, _, .bin (n := n) hb _ _, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx
      unfold binV at hb
      have r1 := (hP.noRes "HSub.hSub" (by decide)).2
      have r2 := (hP.noRes "HAnd.hAnd" (by decide)).2
      have r3 := (hP.noRes "HOr.hOr" (by decide)).2
      have r4 := (hP.noRes "HShiftLeft.hShiftLeft" (by decide)).2
      have r5 := (hP.noRes "HShiftRight.hShiftRight" (by decide)).2
      have r6 := (hP.noRes "HXor.hXor" (by decide)).2
      have r7 := (hP.noRes "HDiv.hDiv" (by decide)).2
      have r8 := (hP.noRes "HMod.hMod" (by decide)).2
      split at hb <;> (try simp at hb) <;> simp [xshApp, spine_c, binInst, primSig, r1, r2, r3, r4, r5, r6, r7, r8] at hx <;>
        simp [valSh, hx]
  | _, _, _, .iteT _ ht, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx; simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i a b ha hb
        split at hx
        · cases hx; exact ev_sh ht k _ ha
        · cases hx
      · cases hx
  | _, _, _, .iteF _ he, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx; simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i a b ha hb
        split at hx
        · rename_i hab; cases hx; obtain ⟨hab, -⟩ := hab; subst hab; exact ev_sh he k _ hb
        · cases hx
      · cases hx
  | _, _, _, .mk h1 h2, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx; simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i sa sb ha hb
        split at hx
        · cases hx; simp [valSh, ev_sh h1 k sa ha, ev_sh h2 k sb hb]
        · cases hx
      · cases hx
  | _, _, _, .cases hv hb, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx; simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i l r' hs
        split at hx
        · have e1 := ev_sh hv k _ hs
          simp only [valSh, Sh.p.injEq] at e1
          exact ev_sh hb k s (by simpa [List.map_cons, e1.1, e1.2] using hx)
        · cases hx
      · cases hx
  | _, _, _, .natZ _ hz, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx
      obtain ⟨i, rfl⟩ := natCases_bv (hP.noRes "Nat.casesOn" (by decide)).2 hx
      simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i a b ha hb
        split at hx
        · cases hx; exact ev_sh hz k _ ha
        · cases hx
      · cases hx
  | _, _, _, .natS _ hs, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx
      obtain ⟨i, rfl⟩ := natCases_bv (hP.noRes "Nat.casesOn" (by decide)).2 hx
      simp only [xshApp, spine_c] at hx
      split at hx
      · rename_i a b ha hb
        split at hx
        · rename_i hab; cases hx; subst hab; exact ev_sh hs k _ (by simpa [List.map_cons, valSh] using hb)
        · cases hx
      · cases hx
  | _, _, _, .nil, k, s, hx => by
    cases k with
    | zero => simp [xsh] at hx
    | succ k => simp [xsh, xshApp, spine] at hx; simp [valSh, hx]
  | env, _, _, .prim (n := n) (as := as) (vs := vs) ha hp, k, s, hx => by
    obtain ⟨ps, res, hps, hvs, hr⟩ := prim_sh hp
    have key : ∀ m ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"], m ∉ resNames := by
      decide
    have hn := key n (primSig_names hps)
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx
      obtain ⟨ps', -, hsig | ⟨-, hp'⟩⟩ := xshApp_call hn hx
      · exact absurd (hP.noPrim n (by simp [hsig])) (by rw [hps]; simp)
      · rw [hps] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'; obtain ⟨rfl, rfl⟩ := hp'; exact hr
  | env, _, _, .call (n := n) (as := as) (vs := vs) (body := body) (b := b) ha hl hs hb, k, s, hx => by
    have hn := not_res hP hl
    cases k with
    | zero => simp [xsh] at hx
    | succ k =>
      rw [xsh_apps] at hx
      obtain ⟨ps', hm, hsig | ⟨hsig, -⟩⟩ := xshApp_call hn hx
      · obtain ⟨ps, res, hsig', hbody⟩ := hP.defs n body hl
        rw [hsig] at hsig'
        simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
        obtain ⟨rfl, rfl⟩ := hsig'
        have hvs := evL_sh ha k ps' hm
        have hlen : ps'.length = vs.length := by rw [← hvs]; simp
        obtain ⟨k', hk'⟩ := hbody b (by rw [hlen]; exact hs)
        exact ev_sh hb k' s (by rw [List.map_reverse, hvs]; exact hk')
      · obtain ⟨ps, res, hsig', -⟩ := hP.defs n body hl; rw [hsig] at hsig'; cases hsig'
theorem evB_sh : ∀ {env : List V} {c : X} {bb : Bool}, EvB P env c bb → True
  | _, _, _, _ => trivial
theorem evL_sh : ∀ {env : List V} {as : List X} {vs : List V}, EvL P env as vs →
    ∀ k ss, as.mapM (xsh sig k (env.map valSh)) = some ss → vs.map valSh = ss
  | _, _, _, .nil, k, ss, h => by simp at h; simp [h]
  | _, _, _, .cons h1 h2, k, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    simp [ev_sh h1 k s hs, evL_sh h2 k ss' hss]
end
end

end Bridge.Real.VType
