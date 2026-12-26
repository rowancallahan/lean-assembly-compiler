/- Nano/Parser/ParSpecTail: pure ParSpec facts about the tail flag, each an instance of the parser's induction
principle (ParInduct.p_induct): one clause argument per grammar clause, no case analysis of the functions here.
`flip_all` / `tl_same` (G5): when a parse succeeds both with `tl = false` and with `tl = true`, they stop at the same
token and slot counter (they can differ: a self-call is a CALL without the flag, a CONTINUE with it).
`down_all` / `tl_down`: a `tl = true` parse with no CONTINUE on its tail spine is the `tl = false` parse.
`nobot_all` / `nobot`: no `bot` type with the flag off.  `up_all` / `tl_up_ex`: the tail parse exists when the non-tail
one does.  The two-parse facts evaluate the other parse forward, clause by clause (the motives are indexed by the fuel).
Used by the Layer-2 refinement for `pBin`'s re-parse and the tuple re-parse. -/
import Nano.Parser.ParInduct
namespace ParSpec

/-- the operator loop returns its left operand as it is when no operator token follows -/
theorem pLoop_noop {f cx m a ta ts nx res} (hts : ∀ t r', ts = .k t :: r' → opInfo t = none)
    (h : pLoop f cx m a ta ts nx = some res) : res = (a, ta, ts, nx) := by
  have key : HL (fun _ _ _ a ta ts nx e ty r nx' =>
      (∀ t r', ts = .k t :: r' → opInfo t = none) → (e, ty, r, nx') = (a, ta, ts, nx)) f := by
    refine pLoop_induct (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) f
    · intros; rfl
    · intro cx minp a ta t k r' nx op p e ty rr nxr hop _ _ _ _ _ hts; rw [hts t _ rfl] at hop; cases hop
    · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr hop _ _ _ _ _ _ _ _ hts; rw [hts t _ rfl] at hop; cases hop
  exact key _ _ _ _ _ _ _ _ _ _ h hts

/-- … and does so for any left operand (forward: the one place here that unfolds `pLoop`) -/
theorem pLoop_noop_ex {f cx m a ta ts nx res} (hts : ∀ t r', ts = .k t :: r' → opInfo t = none)
    (h : pLoop f cx m a ta ts nx = some res) (a' : Nd) (ta' : Ty) : pLoop f cx m a' ta' ts nx = some (a', ta', ts, nx) := by
  cases f with
  | zero => simp [pLoop] at h
  | succ f =>
    rw [pLoop.eq_def]
    simp only
    split
    · rw [hts _ _ rfl]
    · rfl

/-- `pBin` with the tail flag on, when an operator follows its first operand: the operand is parsed again, flag off -/
theorem pBin_true_op {f cx minp ts nx a ta t r0 nx1} (ha : pApp f cx true ts nx = some (a, ta, .k t :: r0, nx1))
    (hop : (opInfo t).isSome = true) :
    pBin (f + 1) cx true minp ts nx =
      (pApp f cx false ts nx).bind fun (a', ta', r', nx') => pLoop f cx minp a' ta' r' nx' := by
  simp only [pBin, ha, Option.bind_some, hop, ite_true]

/-- … and when none follows: the operator loop on the operand as parsed -/
theorem pBin_true_noop {f cx minp ts nx a ta r1 nx1} (ha : pApp f cx true ts nx = some (a, ta, r1, nx1))
    (hts : ∀ t r', r1 = .k t :: r' → opInfo t = none) : pBin (f + 1) cx true minp ts nx = pLoop f cx minp a ta r1 nx1 := by
  simp only [pBin, ha, Option.bind_some]
  split
  · simp [hts _ _ rfl]
  · rfl

/-- G5: with the tail flag on, a self-call is a CONTINUE; off, a CALL (non-tail self-call).  So the two parses can
differ, but where the tail parse succeeds the non-tail parse fails or stops at the same token and slot counter.
Each clause of the tail parse evaluates the non-tail parse on the same tokens (forward; no second case analysis) -/
theorem flip_all (f : Nat) :
    (HE (fun f cx tl ts nx _ _ r nx' => tl = true →
      (pExpr f cx false ts nx = none) ∨ (∃ e' ty', pExpr f cx false ts nx = some (e', ty', r, nx'))) f) ∧
    (HB (fun f cx tl minp ts nx _ _ r nx' => tl = true →
      (pBin f cx false minp ts nx = none) ∨ (∃ e' ty', pBin f cx false minp ts nx = some (e', ty', r, nx'))) f) ∧
    (HL (fun _ _ _ _ _ _ _ _ _ _ _ => True) f) ∧
    (HA (fun f cx tl ts nx _ _ r nx' => tl = true →
      (pApp f cx false ts nx = none) ∨ (∃ e' ty', pApp f cx false ts nx = some (e', ty', r, nx'))) f) ∧
    (HC (fun _ _ _ _ _ _ _ _ _ => True) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun f cx tl ts nx _ _ r nx' => tl = true →
      (pAtom f cx false ts nx = none) ∨ (∃ e' ty', pAtom f cx false ts nx = some (e', ty', r, nx'))) f) ∧
    (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct (fun _ => { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ }) (fun _ => { op := ?_, one := ?_ })
    (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) (fun _ => { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ })
    (fun _ => { call := ?_ }) (fun _ => { nil := ?_, cons := ?_ })
    (fun _ => { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ })
    (fun _ => { last := ?_, more := ?_ }) f
  -- pExpr
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw hs _ _ nb htl
    simp only [pExpr, hw, Option.bind_some, hs]
    rcases nb htl with h | ⟨b', tb', h⟩ <;> simp [h]
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw hs _ _ nb htl
    simp only [pExpr, hw, Option.bind_some, hs]
    rcases nb htl with h | ⟨b', tb', h⟩ <;> simp [h]
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha hua hc hb hub _ _ _ _ _ nt ne htl
    simp only [pExpr, ha, Option.bind_some, hua, hc, ite_true, hb, hub]
    rcases nt htl with h | ⟨t', tt', h⟩
    · simp [h]
    · simp only [h, Option.bind_some]
      rcases ne htl with h2 | ⟨e', te', h2⟩
      · simp [h2]
      · simp only [h2, Option.bind_some]; cases tt'.join te' <;> simp
  · intro cx tl ts nx e ty r nx' _ hft nb htl; rw [hft]; exact nb htl
  -- pBin
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ ha' hl _ _ _ _
    refine .inr ⟨e, ty, ?_⟩; simp only [pBin, ha', Option.bind_some]; exact hl
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ hno hl na _ htl
    subst htl
    have hts : ∀ t r', r1 = .k t :: r' → opInfo t = none := fun t r' h => by simpa using hno t r' rfl h
    cases pLoop_noop hts hl
    rcases na rfl with h | ⟨a', ta', h⟩
    · exact .inl (by simp [pBin, h])
    · refine .inr ⟨a', ta', ?_⟩; simp only [pBin, h, Option.bind_some]; exact pLoop_noop_ex hts hl a' ta'
  -- pLoop
  · intros; trivial
  · intros; trivial
  · intros; trivial
  -- pApp
  · intro cx tl t r nx pid ps rs as r1 nx1 hp hg _ _
    exact .inr ⟨.prim pid (dropInp ps (as.map (·.1))), .s rs, by simp only [pApp, hp, hg, Option.map_some]⟩
  · intro cx tl ts nx e ty r nx' _ hft nt htl; rw [hft]; exact nt htl
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 hn hself hsn hfn hg _ _ _
    exact .inr ⟨.call cx.defs.length (.loc 0 1 :: dropInp sps (as.map (·.1))), .s cx.sres,
      by simp [pApp, hn, hself, hsn, hfn, hg]⟩
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ h; cases h
  · intro cx tl n r nx e ty r' nx' _ hc hft _ _; rw [hft]; exact .inr ⟨e, ty, hc⟩
  -- pCallDef
  · intros; trivial
  -- pArgs
  · intros; trivial
  · intros; trivial
  -- pAtom
  · intro cx tl k r nx _; exact .inr ⟨.const (UInt64.ofNat k), .lit, by simp only [pAtom]⟩
  · intro cx tl r nx _; exact .inr ⟨.prim 5 [], .s .ls, by simp only [pAtom]⟩
  · intro cx tl r nx _; exact .inr ⟨.prim 5 [], .s .bf, by simp only [pAtom]⟩
  · intro cx tl n r nx slot s hn _; exact .inr ⟨.loc slot s.width, .s s, by simp only [pAtom, hn]⟩
  · intro cx tl n r nx slot hn _; exact .inr ⟨.loc slot 0, .inp, by simp only [pAtom, hn]⟩
  · intro cx tl n r nx id d hn hd hp _; exact .inr ⟨.call id [], .s d.res, by simp [pAtom, hn, hd, hp]⟩
  · intro cx tl r nx e t r2 nx1 _ n1 htl
    rcases n1 htl with h | ⟨e', t', h⟩
    · exact .inl (by simp [pAtom, h])
    · exact .inr ⟨e', t', by simp [pAtom, h]⟩
  · intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ he1 hs hu ne _ _ htl
    rcases ne htl with h | ⟨e', t', h⟩
    · rw [he1] at h; cases h
    · rw [he1] at h; cases h
      exact .inr ⟨.pair [e1, e2], .s (.p s1 st), by simp [pAtom, he1, hs, hu]⟩
  -- pTup
  · intros; trivial
  · intros; trivial

/-- when a parse succeeds both with `tl = false` and with `tl = true`, they stop at the same token and slot counter -/
theorem tl_same {f cx ts nx e ty r nx' e' ty' r' nx''} (h : pExpr f cx false ts nx = some (e, ty, r, nx'))
    (h' : pExpr f cx true ts nx = some (e', ty', r', nx'')) : (r' = r) ∧ (nx'' = nx') := by
  rcases (flip_all f).1 _ _ _ _ _ _ _ _ h' rfl with h0 | ⟨_, _, h0⟩ <;> rw [h] at h0 <;> cases h0
  exact ⟨rfl, rfl⟩

/-- a CONTINUE on the tail spine (if branches, let body) -/
def Nd.tailCont : Nd → Bool
  | .cont _ => true
  | .ite _ _ _ t e => t.tailCont || e.tailCont
  | .letE _ _ _ b => b.tailCont
  | _ => false

/-- a `tl = true` parse with no CONTINUE on its tail spine is the `tl = false` parse, per parse function -/
theorem down_all (f : Nat) :
    (HE (fun f cx tl ts nx e ty r nx' => tl = true → e.tailCont = false →
      pExpr f cx false ts nx = some (e, ty, r, nx')) f) ∧
    (HB (fun f cx tl minp ts nx e ty r nx' => tl = true → e.tailCont = false →
      pBin f cx false minp ts nx = some (e, ty, r, nx')) f) ∧
    (HL (fun _ _ _ _ _ _ _ _ _ _ _ => True) f) ∧
    (HA (fun f cx tl ts nx e ty r nx' => tl = true → e.tailCont = false →
      pApp f cx false ts nx = some (e, ty, r, nx')) f) ∧
    (HC (fun _ _ _ _ _ _ _ _ _ => True) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun f cx tl ts nx e ty r nx' => tl = true → e.tailCont = false →
      pAtom f cx false ts nx = some (e, ty, r, nx')) f) ∧
    (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct (fun _ => { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ }) (fun _ => { op := ?_, one := ?_ })
    (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) (fun _ => { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ })
    (fun _ => { call := ?_ }) (fun _ => { nil := ?_, cons := ?_ })
    (fun _ => { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ })
    (fun _ => { last := ?_, more := ?_ }) f
  -- pExpr
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw hs _ _ nb htl hn
    simp only [Nd.tailCont] at hn
    simp only [pExpr, hw, Option.bind_some, hs, nb htl hn, Option.map_some]
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw hs _ _ nb htl hn
    simp only [Nd.tailCont] at hn
    simp only [pExpr, hw, Option.bind_some, hs, nb htl hn, Option.map_some]
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha hua hc hb hub _ _ hj _ _ nt ne htl hn
    simp only [Nd.tailCont, Bool.or_eq_false_iff] at hn
    simp only [pExpr, ha, Option.bind_some, hua, hc, ite_true, hb, hub, nt htl hn.1, ne htl hn.2, hj, Option.map_some]
  · intro cx tl ts nx e ty r nx' _ hft nb htl hn; rw [hft]; exact nb htl hn
  -- pBin
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ ha' hl _ _ _ _ _
    simp only [pBin, ha', Option.bind_some]; exact hl
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ hno hl na _ htl hn
    subst htl
    have hts : ∀ t r', r1 = .k t :: r' → opInfo t = none := fun t r' h => by simpa using hno t r' rfl h
    cases pLoop_noop hts hl
    simp only [pBin, na rfl hn, Option.bind_some]; exact hl
  -- pLoop
  · intros; trivial
  · intros; trivial
  · intros; trivial
  -- pApp
  · intro cx tl t r nx pid ps rs as r1 nx1 hp hg _ _ _; simp only [pApp, hp, hg, Option.map_some]
  · intro cx tl ts nx e ty r nx' _ hft nt htl hn; rw [hft]; exact nt htl hn
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ _ _ hn; simp [Nd.tailCont] at hn
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ h; cases h
  · intro cx tl n r nx e ty r' nx' _ hc hft _ _ _; rw [hft]; exact hc
  -- pCallDef
  · intros; trivial
  -- pArgs
  · intros; trivial
  · intros; trivial
  -- pAtom
  · intros; simp only [pAtom]
  · intros; simp only [pAtom]
  · intros; simp only [pAtom]
  · intro cx tl n r nx slot s hn _ _; simp only [pAtom, hn]
  · intro cx tl n r nx slot hn _ _; simp only [pAtom, hn]
  · intro cx tl n r nx id d hn hd hp _ _; simp [pAtom, hn, hd, hp]
  · intro cx tl r nx e t r2 nx1 _ n1 htl hn; simp only [pAtom, n1 htl hn, Option.bind_some]
  · -- the tuple: the first component was parsed twice; the two parses stop at the same `,`
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 he he1 hs hu _ _ _ htl _
    subst htl
    obtain ⟨rfl, rfl⟩ := tl_same he1 he
    simp [pAtom, he1, hs, hu]
  -- pTup
  · intros; trivial
  · intros; trivial

theorem tl_down (f : Nat) :
    (∀ cx ts nx r, pExpr f cx true ts nx = some r → r.1.tailCont = false → pExpr f cx false ts nx = some r) ∧
    (∀ cx m ts nx r, pBin f cx true m ts nx = some r → r.1.tailCont = false → pBin f cx false m ts nx = some r) ∧
    (∀ cx ts nx r, pApp f cx true ts nx = some r → r.1.tailCont = false → pApp f cx false ts nx = some r) ∧
    (∀ cx ts nx r, pAtom f cx true ts nx = some r → r.1.tailCont = false → pAtom f cx false ts nx = some r) :=
  have h := down_all f
  ⟨fun _ _ _ _ hr hn => h.1 _ _ _ _ _ _ _ _ hr rfl hn, fun _ _ _ _ _ hr hn => h.2.1 _ _ _ _ _ _ _ _ _ hr rfl hn,
    fun _ _ _ _ hr hn => h.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl hn,
    fun _ _ _ _ hr hn => h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl hn⟩

theorem join_ne_bot {a b c : Ty} (h : a.join b = some c) (ha : a ≠ .bot) : c ≠ .bot := by
  rintro rfl
  cases a <;> cases b <;> simp_all [Ty.join] <;> (try (split at h <;> simp_all))

/-- with the tail flag off, no parse has type `bot` (a CONTINUE needs the flag), per parse function (`pLoop`: when its
left operand has none) -/
theorem nobot_all (f : Nat) :
    (HE (fun _ _ tl _ _ _ ty _ _ => tl = false → ty ≠ .bot) f) ∧ (HB (fun _ _ tl _ _ _ _ ty _ _ => tl = false → ty ≠ .bot) f) ∧
    (HL (fun _ _ _ _ ta _ _ _ ty _ _ => ta ≠ .bot → ty ≠ .bot) f) ∧ (HA (fun _ _ tl _ _ _ ty _ _ => tl = false → ty ≠ .bot) f) ∧
    (HC (fun _ _ _ _ _ _ ty _ _ => ty ≠ .bot) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun _ _ tl _ _ _ ty _ _ => tl = false → ty ≠ .bot) f) ∧ (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct (fun _ => { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ }) (fun _ => { op := ?_, one := ?_ })
    (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) (fun _ => { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ })
    (fun _ => { call := ?_ }) (fun _ => { nil := ?_, cons := ?_ })
    (fun _ => { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ })
    (fun _ => { last := ?_, more := ?_ }) f
  -- pExpr
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ _ nb; exact nb
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ _ nb; exact nb
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ hj _ _ nt _ h
    exact join_ne_bot hj (nt h)
  · intro cx tl ts nx e ty r nx' _ _ nb; exact nb
  -- pBin
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ _ _ h; cases h
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl h; exact nl (na h)
  -- pLoop
  · intro cx minp a ta ts nx h; exact h
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl _; exact nl (by simp)
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ _ nl _; exact nl (by simp)
  -- pApp
  · intros; simp
  · intro cx tl ts nx e ty r nx' _ _ nt; exact nt
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ _ h; cases h
  · intros; simp
  · intro cx tl n r nx e ty r' nx' _ _ _ nc _; exact nc
  -- pCallDef
  · intros; simp
  -- pArgs
  · intros; trivial
  · intros; trivial
  -- pAtom
  iterate 6 (intros; simp)
  · intro cx tl r nx e t r2 nx1 _ n1; exact n1
  · intros; simp
  -- pTup
  · intros; trivial
  · intros; trivial

/-- with the tail flag off, no parse has type `bot` (a CONTINUE needs the flag) -/
theorem nobot (f : Nat) : (∀ cx ts nx r, pExpr f cx false ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → r.2.1 ≠ .bot) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → r.2.1 ≠ .bot) :=
  have h := nobot_all f
  ⟨fun _ _ _ _ hr => h.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ _ hr => h.2.1 _ _ _ _ _ _ _ _ _ hr rfl,
    fun _ _ _ _ hr => h.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl, fun _ _ _ _ hr => h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl⟩


/-! ## G5: the tail parse exists whenever the non-tail parse does (and no tail-spine self-call is empty) -/

/-- `x` is a type a tail parse may give where the non-tail parse gives `y`: a CONTINUE is `bot`; `lit` below `s uw` -/
def Ty.R (x y : Ty) : Prop := x = y ∨ x = .bot ∨ (x = .lit ∧ y = .s .uw)

/-- the left spine of a node (the first operand of an operator, the branches of an `if`, the body of a `let`, the first
element of a tuple) holds no self-call (`dl` = the number of earlier defs) with only the fuel argument: such a self-call
would fail as a CONTINUE (`dropInp = []`) when the node is re-parsed with the tail flag on -/
def Nd.SP (dl : Nat) : Nd → Prop
  | .call i as => ¬ (i = dl ∧ as.length ≤ 1)
  | .bin _ a _ => a.SP dl
  | .ite _ _ _ t e => t.SP dl ∧ e.SP dl
  | .letE _ _ _ b => b.SP dl
  | .pair (a :: _) => a.SP dl
  | _ => True

theorem Ty.R_refl (x : Ty) : Ty.R x x := Or.inl rfl

theorem join_R {x' x y' y z : Ty} (hx : Ty.R x' x) (hy : Ty.R y' y) (h : x.join y = some z) :
    ∃ z', x'.join y' = some z' ∧ Ty.R z' z := by
  unfold Ty.R at *
  rcases x with (_|_|_|_|⟨a,b⟩) | _ | _ | _ <;> rcases y with (_|_|_|_|⟨c,d⟩) | _ | _ | _ <;>
  rcases hx with rfl | rfl | ⟨rfl, h1⟩ <;> rcases hy with rfl | rfl | ⟨rfl, h2⟩ <;>
    simp_all [Ty.join] <;> (try subst_vars) <;> simp_all

/-- the tail parse exists whenever the non-tail parse does and its node has no empty self-call on the left spine; it
stops at the same token and slot counter, with a type below (`pLoop`: the left spine of the result holds the left
operand's).  Each clause of the non-tail parse builds the tail parse on the same tokens -/
theorem up_all (f : Nat) :
    (HE (fun f cx tl ts nx e ty r nx' => tl = false → e.SP cx.defs.length →
      ∃ e' ty', (pExpr f cx true ts nx = some (e', ty', r, nx')) ∧ (Ty.R ty' ty)) f) ∧
    (HB (fun f cx tl minp ts nx e ty r nx' => tl = false → e.SP cx.defs.length →
      ∃ e' ty', (pBin f cx true minp ts nx = some (e', ty', r, nx')) ∧ (Ty.R ty' ty)) f) ∧
    (HL (fun _ cx _ a _ _ _ e _ _ _ => e.SP cx.defs.length → a.SP cx.defs.length) f) ∧
    (HA (fun f cx tl ts nx e ty r nx' => tl = false → e.SP cx.defs.length →
      ∃ e' ty', (pApp f cx true ts nx = some (e', ty', r, nx')) ∧ (Ty.R ty' ty)) f) ∧
    (HC (fun _ _ _ _ _ _ _ _ _ => True) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun f cx tl ts nx e ty r nx' => tl = false → e.SP cx.defs.length →
      ∃ e' ty', (pAtom f cx true ts nx = some (e', ty', r, nx')) ∧ (Ty.R ty' ty)) f) ∧
    (HU (fun _ _ _ _ _ _ _ _ => True) f) := by
  refine p_induct (fun _ => { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ }) (fun _ => { op := ?_, one := ?_ })
    (fun _ => { ret := ?_, shift := ?_, bin := ?_ }) (fun _ => { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ })
    (fun _ => { call := ?_ }) (fun _ => { nil := ?_, cons := ?_ })
    (fun _ => { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ })
    (fun _ => { last := ?_, more := ?_ }) f
  -- pExpr
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw hs _ _ nb htl hsp
    obtain ⟨b', tb', hb', R⟩ := nb htl (by simpa [Nd.SP] using hsp)
    exact ⟨.letE nx1 s.width w b', tb', by simp only [pExpr, hw, Option.bind_some, hs, hb', Option.map_some], R⟩
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw hs _ _ nb htl hsp
    obtain ⟨b', tb', hb', R⟩ := nb htl (by simpa [Nd.SP] using hsp)
    exact ⟨.letE nx1 (l.width + rr.width) w b', tb',
      by simp only [pExpr, hw, Option.bind_some, hs, hb', Option.map_some], R⟩
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha hua hc hb hub _ _ hj _ _ nt ne htl hsp
    simp only [Nd.SP] at hsp
    obtain ⟨t', tt', ht', R5⟩ := nt htl hsp.1
    obtain ⟨e', te', he', R7⟩ := ne htl hsp.2
    obtain ⟨z', hz', Rz⟩ := join_R R5 R7 hj
    exact ⟨.ite (if c = 23 then 1 else 2) a b t' e', z',
      by simp only [pExpr, ha, Option.bind_some, hua, hc, ite_true, hb, hub, ht', he', hz', Option.map_some], Rz⟩
  · intro cx tl ts nx e ty r nx' _ hft nb htl hsp; rw [hft]; exact nb htl hsp
  -- pBin
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ _ _ h; cases h
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr ha _ hl na nl htl hsp
    subst htl
    obtain ⟨a', ta', ha', R1⟩ := na rfl (nl hsp)
    by_cases hop : ∃ t r0, (r1 = .k t :: r0) ∧ ((opInfo t).isSome = true)
    · -- an operator follows: the tail parse parses the operand again with the flag off, as the non-tail parse did
      obtain ⟨t, r0, rfl, hop⟩ := hop
      simp only [pBin_true_op ha' hop, ha, Option.bind_some]; exact ⟨e, ty, hl, Ty.R_refl _⟩
    · have hts : ∀ t r', r1 = .k t :: r' → opInfo t = none := fun t r' h => by
        cases ho : opInfo t with
        | none => rfl
        | some x => exact absurd ⟨t, r', h, by simp [ho]⟩ hop
      cases pLoop_noop hts hl
      rw [pBin_true_noop ha' hts]; exact ⟨a', ta', pLoop_noop_ex hts hl a' ta', R1⟩
  -- pLoop
  · intro cx minp a ta ts nx h; exact h
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl hsp; simpa [Nd.SP] using nl hsp
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ _ nl hsp; simpa [Nd.SP] using nl hsp
  -- pApp
  · intro cx tl t r nx pid ps rs as r1 nx1 hp hg _ _ _
    exact ⟨.prim pid (dropInp ps (as.map (·.1))), .s rs, by simp only [pApp, hp, hg, Option.map_some], Ty.R_refl _⟩
  · intro cx tl ts nx e ty r nx' _ hft nt htl hsp; rw [hft]; exact nt htl hsp
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ _ h; cases h
  · -- the non-tail self-call is a CONTINUE with the flag on: it needs a non-fuel argument, which `SP` gives
    intro cx n fn r1 nx sn sps s0 as r2 nx2 hn hself hsn hfn hg _ _ hsp
    cases hd : dropInp sps (as.map (·.1)) with
    | nil => simp [Nd.SP, hd] at hsp
    | cons c cs =>
      exact ⟨.cont (mkPairFlat (c :: cs)), .bot, by simp [pApp, hn, hself, hsn, hfn, hg, hd], Or.inr (Or.inl rfl)⟩
  · intro cx tl n r nx e ty r' nx' _ hc hft _ _ _; rw [hft]; exact ⟨e, ty, hc, Ty.R_refl _⟩
  -- pCallDef
  · intros; trivial
  -- pArgs
  · intros; trivial
  · intros; trivial
  -- pAtom
  · intro cx tl k r nx _ _; exact ⟨.const (UInt64.ofNat k), .lit, by simp only [pAtom], Ty.R_refl _⟩
  · intro cx tl r nx _ _; exact ⟨.prim 5 [], .s .ls, by simp only [pAtom], Ty.R_refl _⟩
  · intro cx tl r nx _ _; exact ⟨.prim 5 [], .s .bf, by simp only [pAtom], Ty.R_refl _⟩
  · intro cx tl n r nx slot s hn _ _; exact ⟨.loc slot s.width, .s s, by simp only [pAtom, hn], Ty.R_refl _⟩
  · intro cx tl n r nx slot hn _ _; exact ⟨.loc slot 0, .inp, by simp only [pAtom, hn], Ty.R_refl _⟩
  · intro cx tl n r nx id d hn hd hp _ _; exact ⟨.call id [], .s d.res, by simp [pAtom, hn, hd, hp], Ty.R_refl _⟩
  · intro cx tl r nx e t r2 nx1 _ n1 htl hsp
    obtain ⟨e', t', he', R⟩ := n1 htl hsp
    exact ⟨e', t', by simp only [pAtom, he', Option.bind_some], R⟩
  · intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 he he1 hs hu ne _ _ htl hsp
    subst htl
    have hq : (e, t, Tok.k 15 :: r0, nx0) = (e1, t1, r1, nx1) := Option.some.inj (he.symm.trans he1)
    simp only [Prod.mk.injEq] at hq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    obtain ⟨e', t', he', _⟩ := ne rfl (by simpa [Nd.SP] using hsp)
    exact ⟨.pair [e, e2], .s (.p s1 st), by simp [pAtom, he', he, hs, hu], Ty.R_refl _⟩
  -- pTup
  · intros; trivial
  · intros; trivial

theorem tl_up_ex (f : Nat) :
    (∀ cx ts nx r, pExpr f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pExpr f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx m ts nx r, pBin f cx false m ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pBin f cx true m ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx ts nx r, pApp f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pApp f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) ∧
    (∀ cx ts nx r, pAtom f cx false ts nx = some r → r.1.SP cx.defs.length →
      ∃ r', pAtom f cx true ts nx = some r' ∧ r'.2.2 = r.2.2 ∧ r'.2.1.R r.2.1) := by
  have h := up_all f
  refine ⟨fun _ _ _ _ hr hsp => ?_, fun _ _ _ _ _ hr hsp => ?_, fun _ _ _ _ hr hsp => ?_, fun _ _ _ _ hr hsp => ?_⟩
  · obtain ⟨_, _, h1, R⟩ := h.1 _ _ _ _ _ _ _ _ hr rfl hsp; exact ⟨_, h1, rfl, R⟩
  · obtain ⟨_, _, h1, R⟩ := h.2.1 _ _ _ _ _ _ _ _ _ hr rfl hsp; exact ⟨_, h1, rfl, R⟩
  · obtain ⟨_, _, h1, R⟩ := h.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl hsp; exact ⟨_, h1, rfl, R⟩
  · obtain ⟨_, _, h1, R⟩ := h.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ hr rfl hsp; exact ⟨_, h1, rfl, R⟩

end ParSpec
