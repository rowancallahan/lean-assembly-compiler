/- Nano/Parser/ParRunAtom: Layer 2 → ParSpec for the LEAF ATOMS (box G).
`CxRel st cx`: the Layer-2 tables (bindings, finished def rows) are ParSpec's context (`findB` = `findEnv`, `findD` = `findDef`).
`TyRel v ty`: what a ParSpec type says about the arena node.  `atomLeaf_spec`: every `AtomLeaf` step is the corresponding
clause of `ParSpec.pAtom` at EVERY fuel ≥ 1, with result node `v.toNd`. -/
import Nano.Parser.ParRunPrim
namespace ParRun
open ParSpec

/-- the ParSpec kind of a typed binding -/
def bdPs (bd : Bd) : Option Ps :=
  if bd.inp then some .inp else
  match bd.sh with
  | some s => some (.sh s)
  | none => some .fuel

/-- parameter `i` is the first code-`ls` parameter -/
def FirstLs (ws : List Sh) (i : Nat) : Prop := ws[i]? = some .ls ∧ ∀ j, j < i → ws[j]? ≠ some .ls

/-- Layer-2 tables ↔ ParSpec context -/
structure CxRel (st : St) (cx : Cx) : Prop where
  /-- the input binding is a List -/
  inp : ∀ x bd, findB st.binds x = some bd → bd.inp = true → bd.sh = some .ls
  /-- name resolution -/
  env : ∀ x, findEnv cx.env x = (findB st.binds x).bind fun bd => (bdPs bd).map fun p => (bd.slot, p)
  /-- def lookup among the FINISHED defs -/
  defs : ∀ x, (findDef cx.defs x).map (fun e => e.1) = findD st.defs x
  /-- a finished row is its DefI; its input parameter is the row's first List code (fix J) -/
  row : ∀ x j di, findDef cx.defs x = some (j, di) → ∃ d, st.defs[j]? = some d ∧ di.params.map psCode = d.params ∧ d.res = some di.res ∧
    (∀ (i : Nat) (h : i < di.params.length), (di.params[i] = .inp ↔ (d.ni = false ∧ FirstLs d.params i))) ∧
    ((d.kd = 0 ∧ di.cj = 0 ∧ di.params.head? ≠ some .fuel) ∨ (d.kd = di.cj + 1 ∧ di.params.head? = some .fuel))
  /-- the def being parsed (self-call target) is not among the finished defs (ParSpec.pDef rejects duplicates) -/
  selfFresh : ∀ sn sps, cx.self = some (sn, sps) → findDef cx.defs sn = none
  /-- in a step arm (box B, self-calls): the self context is the current row minus its fuel parameter -/
  self : st.arm = true → ∃ sps, cx.self = some (st.cur.name, sps) ∧ sps ≠ [] ∧
    sps.map psCode = st.cur.params.tail ∧
    (∀ (i : Nat) (h : i < sps.length), (sps[i] = .inp ↔ (st.cur.ni = false ∧ FirstLs st.cur.params.tail i))) ∧
    st.cur.res = some cx.sres ∧ st.cur.kd = cx.sj + 1 ∧ cx.sj ≤ sps.length
  /-- G5: a CALL of the def being parsed has id `|defs|` -/
  dlen : cx.defs.length = st.defs.length

/-- node ↔ ParSpec type -/
def TyRel (v : RN) : Ty → Prop
  | .s s => (v.sh = some s ∨ (v.pend = true ∧ numJ (some s) v.sh = true)) ∧ (v.isInp = true → ∃ l r, s = .p l r) ∧ (v.tag = 1 → s = .big ∨ s = .huge)
  -- a plain number; with a CONTINUE in the other branch the node has the def's result shape
  | .lit => v.isInp = false ∧ v.tag ≠ 6 ∧ (v.sh = none ∨ (v.pend = true ∧ numJ none v.sh = true))
  | .inp => v.isInp = true ∧ v.sh = some .ls
  | .bot => v.pend = true

theorem Sh.width_pos (s : Sh) : 0 < s.width := by
  cases s <;> simp [Sh.width]
  rename_i a b; have := Sh.width_pos a; omega

theorem numTy_rel (v : Nat) : TyRel (.mk 1 v 0 (numS v) false []) (numTy v) := by
  unfold numTy numS
  split
  · exact ⟨rfl, by simp [RN.tag], .inl rfl⟩
  by_cases h : v < 2 ^ 32
  · rw [ite_eq_left h, ite_eq_left h]; exact ⟨.inl rfl, by simp [RN.isInp, RN.tag], fun _ => .inl rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨.inl rfl, by simp [RN.isInp, RN.tag], fun _ => .inr rfl⟩

theorem atomLeaf_spec {st st1 : St} {cx : Cx} (hc : CxRel st cx) (h : AtomLeaf st st1) (tl : Bool) (nx : Nat) :
    ∃ v ty r, st1 = { st with toks := r, vals := v :: st.vals, arena := st.arena ++ [v] } ∧ TyRel v ty ∧ v.pend = false ∧
      ∀ f, pAtom (f + 1) cx tl st.toks nx = some (v.toNd, ty, r, nx) := by
  cases h with
  | num ht =>
    refine ⟨_, numTy _, _, rfl, numTy_rel _, rfl, fun f => ?_⟩
    rw [ht]; simp [pAtom, RN.toNd]
  | nil ht =>
    refine ⟨_, .s .ls, _, rfl, ⟨.inl rfl, by simp [RN.isInp, RN.tag], by decide⟩, rfl, fun f => ?_⟩
    rw [ht]; simp [pAtom, RN.toNd, RN.toNdL]
  | bnew ht =>
    refine ⟨_, .s .bf, _, rfl, ⟨.inl rfl, by simp [RN.isInp, RN.tag], by decide⟩, rfl, fun f => ?_⟩
    rw [ht]; simp [pAtom, RN.toNd, RN.toNdL]
  | @loc x r bd _ ht hb hl =>
    unfold locOf at hl
    · simp only [Option.some.injEq] at hl
      subst hl
      have henv := hc.env x
      rw [hb] at henv
      cases hs : bd.sh with
      | none =>   -- a loop's counter
        have hi' : bd.inp = false := by
          cases hi : bd.inp with
          | false => rfl
          | true => rw [hc.inp x bd hb hi] at hs; cases hs
        simp only [Option.bind_some, bdPs, hi', hs, Bool.false_eq_true, ite_false, Option.map_some] at henv
        refine ⟨_, .s .nt, r, rfl, ⟨by simp, by simp [RN.isInp, RN.tag, RN.b, hi', cw], by simp [RN.tag]⟩, rfl, fun f => ?_⟩
        rw [ht]; simp [pAtom, henv, RN.toNd, hi', cw]
      | some s =>
      simp only [← hs]
      by_cases hi : bd.inp = true
      · have hls := hc.inp x bd hb hi
        simp only [Option.bind_some, bdPs, hi, ite_true, Option.map_some] at henv
        refine ⟨_, .inp, r, rfl, ⟨by simp [RN.isInp, RN.tag, RN.b, hi], by simp [hls]⟩, rfl, fun f => ?_⟩
        rw [ht]; simp [pAtom, henv, RN.toNd, hi]
      · have hi' : bd.inp = false := by simpa using hi
        have hps : bdPs bd = some (.sh s) := by
          unfold bdPs; rw [hs]; simp only [hi', Bool.false_eq_true, ite_false]
        simp only [Option.bind_some, hps, Option.map_some] at henv
        have hw := Sh.width_pos s
        have hpi : (RN.mk 2 bd.slot (if bd.inp = true then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false []).isInp = true → ∃ l r, s = .p l r := by
          intro h1; cases s <;> simp_all [RN.isInp, RN.tag, RN.b, cw, Sh.width]
        refine ⟨_, .s s, r, rfl, ⟨by simp [hs], hpi, by simp [RN.tag]⟩, rfl, fun f => ?_⟩
        rw [ht]; simp [pAtom, henv, RN.toNd, hi', hs, cw]
  | @cst x r j d _ ht hb hd hj hp hm =>
    obtain ⟨_, rfl⟩ := mkNode_inv hm
    have henv := hc.env x
    rw [hb] at henv
    have hdf := hc.defs x
    rw [hd] at hdf
    obtain ⟨⟨j', di⟩, hfd, hj'⟩ := Option.map_eq_some_iff.mp hdf
    simp only at hj'; subst hj'
    obtain ⟨d', hd', hpar, hres, _⟩ := hc.row x _ di hfd
    rw [hj] at hd'; cases hd'
    have hemp : di.params = [] := by
      have : (di.params.map psCode).length = 0 := by rw [hpar]; exact hp
      simpa using this
    refine ⟨_, .s di.res, r, rfl, ⟨.inl hres, by simp [RN.isInp, RN.tag], by simp [RN.tag]⟩, rfl, fun f => ?_⟩
    rw [ht]; simp [pAtom, henv, hfd, hemp, RN.toNd, RN.toNdL]

end ParRun
