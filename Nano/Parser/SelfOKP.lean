/- Nano/Parser/SelfOKP (G5, B5): every def the reference parser accepts satisfies `SelfOK` — calls go to earlier defs,
except a loop's step arm, whose self-calls are `call k (LOCAL 0 1 :: _)` (the parser's G5 branch) and whose `let`s
write fresh slots ≥ 1 (slot 0 is the fuel); no loop below a def's top. A fuel induction over the expression parser,
like OwnWF's `NdAr`. -/
import Nano.Parser.MainTyP
import Nano.Ownership.OwnWF
namespace ParSpec
open NanoMain

theorem callsLtL_iff (n : Nat) : ∀ l : List Nd, callsLtL n l = true ↔ ∀ x ∈ l, callsLt n x = true
  | [] => by simp [callsLtL]
  | c :: r => by simp [callsLtL, callsLtL_iff n r]

theorem selfOkSL_iff (k : Nat) : ∀ l : List Nd, selfOkSL k l = true ↔ ∀ x ∈ l, selfOkS k x = true
  | [] => by simp [selfOkSL]
  | c :: r => by simp [selfOkSL, selfOkSL_iff k r]

/-- the call shape of a parse result in context `cx`, started at slot `nx`; never a loop -/
def SM (cx : Cx) (nx : Nat) (e : Nd) : Prop :=
  (cx.self = none → callsLt cx.defs.length e = true) ∧ (cx.self ≠ none → 1 ≤ nx → selfOkS cx.defs.length e = true) ∧
  ∀ z s, e ≠ .loop z s

def SML (cx : Cx) (nx : Nat) (l : List Nd) : Prop := ∀ x ∈ l, SM cx nx x

theorem SM.anti {cx nx nx' e} (h : SM cx nx' e) (hle : nx ≤ nx') : SM cx nx e :=
  ⟨h.1, fun hs h1 => h.2.1 hs (by omega), h.2.2⟩

theorem SML.calls {cx nx l} (h : SML cx nx l) (hs : cx.self = none) : callsLtL cx.defs.length l = true :=
  (callsLtL_iff _ l).2 fun x hx => (h x hx).1 hs

theorem SML.self {cx nx l} (h : SML cx nx l) (hs : cx.self ≠ none) (h1 : 1 ≤ nx) : selfOkSL cx.defs.length l = true :=
  (selfOkSL_iff _ l).2 fun x hx => (h x hx).2.1 hs h1

theorem SM_const (cx nx v) : SM cx nx (.const v) := ⟨fun _ => rfl, fun _ _ => rfl, nofun⟩
theorem SM_loc (cx nx s w) : SM cx nx (.loc s w) := ⟨fun _ => rfl, fun _ _ => rfl, nofun⟩

theorem SM_bin {cx nx o a b} (ha : SM cx nx a) (hb : SM cx nx b) : SM cx nx (.bin o a b) :=
  ⟨fun hs => by simp [callsLt, ha.1 hs, hb.1 hs], fun hs h1 => by simp [selfOkS, ha.2.1 hs h1, hb.2.1 hs h1], nofun⟩

theorem SM_ite {cx nx c a b t e} (ha : SM cx nx a) (hb : SM cx nx b) (ht : SM cx nx t) (he : SM cx nx e) :
    SM cx nx (.ite c a b t e) :=
  ⟨fun hs => by simp [callsLt, ha.1 hs, hb.1 hs, ht.1 hs, he.1 hs],
   fun hs h1 => by simp [selfOkS, ha.2.1 hs h1, hb.2.1 hs h1, ht.2.1 hs h1, he.2.1 hs h1], nofun⟩

theorem SM_let {cx nx s w v b} (hv : SM cx nx v) (hb : SM cx nx b) (hsl : nx ≤ s) : SM cx nx (.letE s w v b) :=
  ⟨fun hs => by simp [callsLt, hv.1 hs, hb.1 hs],
   fun hs h1 => by simp [selfOkS, hv.2.1 hs h1, hb.2.1 hs h1]; omega, nofun⟩

theorem SM_pair {cx nx cs} (h : SML cx nx cs) : SM cx nx (.pair cs) :=
  ⟨fun hs => by simp [callsLt, h.calls hs], fun hs h1 => by simp [selfOkS, h.self hs h1], nofun⟩

theorem SM_prim {cx nx p as} (h : SML cx nx as) : SM cx nx (.prim p as) :=
  ⟨fun hs => by simp [callsLt, h.calls hs], fun hs h1 => by simp [selfOkS, h.self hs h1], nofun⟩

theorem SM_cont {cx nx e} (h : SM cx nx e) : SM cx nx (.cont e) :=
  ⟨fun hs => by simp [callsLt, h.1 hs], fun hs h1 => by simp [selfOkS, h.2.1 hs h1], nofun⟩

/-- a call of an earlier def -/
theorem SM_call {cx nx i as} (hi : i < cx.defs.length) (h : SML cx nx as) : SM cx nx (.call i as) :=
  ⟨fun hs => by simp only [callsLt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, h.calls hs⟩,
   fun hs h1 => by
    unfold selfOkS; rw [ite_eq_right (Nat.ne_of_lt hi)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, h.self hs h1⟩, nofun⟩

/-- the G5 self-call -/
theorem SM_self {cx nx rest} (hs : cx.self ≠ none) (h : SML cx nx rest) :
    SM cx nx (.call cx.defs.length (.loc 0 1 :: rest)) :=
  ⟨fun hs' => absurd hs' hs, fun _ h1 => by simp [selfOkS, h.self hs h1], nofun⟩

theorem SML_dropInp {cx nx ps} {xs : List Nd} (h : ∀ x ∈ xs, SM cx nx x) : SML cx nx (dropInp ps xs) :=
  fun x hx => h x (OwnWF.dropInp_mem ps xs x hx)

theorem SM_mkPairFlat {cx nx cs} (h : SML cx nx cs) : SM cx nx (mkPairFlat cs) := by
  match cs with
  | [c] => simpa [mkPairFlat] using h c (by simp)
  | [] => exact SM_pair h
  | _ :: _ :: _ => exact SM_pair h

theorem SML_map {cx nx} {as : List (Nd × Ty)} (h : ∀ x ∈ as, SM cx nx x.1) : ∀ x ∈ as.map (·.1), SM cx nx x := by
  intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy

/-! ## the parse functions -/
def SE (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pExpr f cx tl ts nx = some (e, ty, r, nx') → SM cx nx e
def SB (f : Nat) : Prop := ∀ cx tl minp ts nx e ty r nx', pBin f cx tl minp ts nx = some (e, ty, r, nx') → SM cx nx e
def SL (f : Nat) : Prop := ∀ cx minp a ta ts nx e ty r nx', pLoop f cx minp a ta ts nx = some (e, ty, r, nx') →
  ∀ n0, n0 ≤ nx → SM cx n0 a → SM cx n0 e
def SA (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pApp f cx tl ts nx = some (e, ty, r, nx') → SM cx nx e
def SC (f : Nat) : Prop := ∀ cx n ts nx e ty r nx', pCallDef f cx n ts nx = some (e, ty, r, nx') → SM cx nx e
def SG (f : Nat) : Prop := ∀ cx ps ts nx as r nx', pArgs f cx ps ts nx = some (as, r, nx') → ∀ x ∈ as, SM cx nx x.1
def ST (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pAtom f cx tl ts nx = some (e, ty, r, nx') → SM cx nx e
def SU (f : Nat) : Prop := ∀ cx ts nx e sh r nx', pTup f cx ts nx = some (e, sh, r, nx') → SM cx nx e

/-- the parse functions only move the next free slot up (MainTyP) -/
theorem mE {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : nx ≤ nx' :=
  ((p_all f).1 _ _ _ _ _ _ _ _ h).1
theorem mB {f cx tl minp ts nx e ty r nx'} (h : pBin f cx tl minp ts nx = some (e, ty, r, nx')) : nx ≤ nx' :=
  ((p_all f).2.1 _ _ _ _ _ _ _ _ _ h).1
theorem mA {f cx tl ts nx e ty r nx'} (h : pApp f cx tl ts nx = some (e, ty, r, nx')) : nx ≤ nx' :=
  ((p_all f).2.2.2.1 _ _ _ _ _ _ _ _ h).1
theorem mG {f cx ps ts nx as r nx'} (h : pArgs f cx ps ts nx = some (as, r, nx')) : nx ≤ nx' :=
  ((p_all f).2.2.2.2.2.1 _ _ _ _ _ _ _ h).1
theorem mT {f cx tl ts nx e ty r nx'} (h : pAtom f cx tl ts nx = some (e, ty, r, nx')) : nx ≤ nx' :=
  ((p_all f).2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ h).1

theorem sE_step (f : Nat) (hB : ∀ g ≤ f, SB g) (hE : ∀ g ≤ f, SE g) : SE (f + 1) := by
  refine pExpr_step { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ } (hB f (Nat.le_refl f)) (hE f (Nat.le_refl f))
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 hw _ _ nw nb
    have m1 := mE hw
    exact SM_let nw (nb.anti (by omega)) m1
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 hw _ _ nw nb
    have m1 := mE hw
    exact SM_let nw (nb.anti (by omega)) m1
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty ha _ _ hb _ ht _ _ na nb nt ne
    have m1 := mB ha; have m2 := mB hb; have m3 := mE ht
    exact SM_ite na (nb.anti m1) (nt.anti (by omega)) (ne.anti (by omega))
  · intro cx tl ts nx e ty r nx' _ nb; exact nb

theorem sB_step (f : Nat) (hA : ∀ g ≤ f, SA g) (hL : ∀ g ≤ f, SL g) : SB (f + 1) := by
  refine pBin_step { op := ?_, one := ?_ } (hA f (Nat.le_refl f)) (hL f (Nat.le_refl f))
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ ha' _ _ na' nl; exact nl nx (mA ha') na'
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr ha _ _ na nl; exact nl nx (mA ha) na

theorem sL_step (f : Nat) (hB : ∀ g ≤ f, SB g) (hL : ∀ g ≤ f, SL g) : SL (f + 1) := by
  refine pLoop_step { ret := ?_, shift := ?_, bin := ?_ } (hB f (Nat.le_refl f)) (hL f (Nat.le_refl f))
  · intro cx minp a ta ts nx n0 _ na; exact na
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl n0 hn0 na
    exact nl n0 hn0 (SM_bin na (SM_const _ _ _))
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ hb _ _ nb nl n0 hn0 na
    have m1 := mB hb
    exact nl n0 (by omega) (SM_bin na (nb.anti hn0))

theorem sC_step (f : Nat) (hG : ∀ g ≤ f, SG g) : SC (f + 1) := by
  refine pCallDef_step { call := ?_ } (hG f (Nat.le_refl f))
  intro cx n r nx id d as r1 nx1 hd _ ng
  have hi : id < cx.defs.length := (List.getElem?_eq_some_iff.1 (findDef_get hd)).1
  exact SM_call hi (SML_dropInp (SML_map ng))

theorem sG_step (f : Nat) (hT : ∀ g ≤ f, ST g) (hG : ∀ g ≤ f, SG g) : SG (f + 1) := by
  refine pArgs_step { nil := ?_, cons := ?_ } (hT f (Nat.le_refl f)) (hG f (Nat.le_refl f))
  · intro cx ts nx; exact fun _ h => by simp at h
  · intro cx p ps ts nx a ta r1 nx1 as r2 nx2 ha _ _ na ng
    have m1 := mT ha
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact na
    · exact (ng x hx).anti m1

theorem sA_step (f : Nat) (hT : ∀ g ≤ f, ST g) (hG : ∀ g ≤ f, SG g) (hC : ∀ g ≤ f, SC g) : SA (f + 1) := by
  refine pApp_step { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ } (hT f (Nat.le_refl f))
    (hG f (Nat.le_refl f)) (hC f (Nat.le_refl f))
  · intro cx tl t r nx pid ps rs as r1 nx1 _ _ ng; exact SM_prim (SML_dropInp (SML_map ng))
  · intro cx tl ts nx e ty r nx' _ nt; exact nt
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    exact SM_cont (SM_mkPairFlat (SML_dropInp (SML_map ng)))
  · -- G5: a non-tail self-call
    intro cx n fn r1 nx sn sps s0 as r2 nx2 _ hself _ _ _ ng
    exact SM_self (by simp [hself]) (SML_dropInp (SML_map ng))
  · intro cx tl n r nx e ty r' nx' _ _ nc; exact nc

theorem sU_step (f : Nat) (hE : ∀ g ≤ f, SE g) (hU : ∀ g ≤ f, SU g) : SU (f + 1) := by
  refine pTup_step { last := ?_, more := ?_ } (hE f (Nat.le_refl f)) (hU f (Nat.le_refl f))
  · intro cx r nx e t r2 nx1 s _ _ n1; exact n1
  · intro cx r nx e t r2 nx1 s e2 sr r3 nx3 he _ _ n1 n2
    have m1 := mE he
    refine SM_pair fun x hx => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact n1
    · exact n2.anti (by omega)

theorem sT_step (f : Nat) (hE : ∀ g ≤ f, SE g) (hU : ∀ g ≤ f, SU g) : ST (f + 1) := by
  refine pAtom_step { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ }
    (hE f (Nat.le_refl f)) (hU f (Nat.le_refl f))
  · intros; exact SM_const _ _ _
  · intros; exact SM_prim (fun _ h => by simp at h)
  · intros; exact SM_prim (fun _ h => by simp at h)
  · intros; exact SM_loc _ _ _ _
  · intros; exact SM_loc _ _ _ _
  · intro cx tl n r nx id d _ hd _
    exact SM_call (List.getElem?_eq_some_iff.1 (findDef_get hd)).1 (fun _ h => by simp at h)
  · intro cx tl r nx e t r2 nx1 _ n1; exact n1
  · intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ he1 _ _ _ n1 n3
    have m2 := mE he1
    refine SM_pair fun x hx => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact n1
    · exact n3.anti (by omega)

theorem s_all : ∀ f, ∀ g ≤ f, SE g ∧ SB g ∧ SL g ∧ SA g ∧ SC g ∧ SG g ∧ ST g ∧ SU g :=
  p_fuel_le sE_step sB_step sL_step sA_step sC_step sG_step sT_step sU_step

theorem pExpr_sm {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : SM cx nx e :=
  (s_all f f (Nat.le_refl _)).1 _ _ _ _ _ _ _ _ h

theorem SM_selfOK_loop {defs : List DefI} {cx0 cx1 : Cx} {n0 n1 : Nat} {z s : Nd} (h0 : cx0.defs = defs)
    (hs0 : cx0.self = none) (h1 : cx1.defs = defs) (hs1 : cx1.self ≠ none) (hn : 1 ≤ n1)
    (hz : SM cx0 n0 z) (hs : SM cx1 n1 s) : callsLt defs.length z && selfOkS defs.length s = true := by
  simp only [Bool.and_eq_true]
  exact ⟨h0 ▸ hz.1 hs0, h1 ▸ hs.2.1 hs1 hn⟩

/-- **B5**: a def the parser accepts, as the `defs.length`-th def, satisfies `SelfOK` -/
theorem pDef_selfOK (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : SelfOK defs.length da = true := by
  unfold pDef at h
  split at h
  · split at h
    · cases h
    · split at h
      · obtain ⟨⟨tys, r1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · split at h
          · cases h
          · split at h
            · obtain ⟨⟨zn, r3⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · obtain ⟨envZ, hZ, h⟩ := Option.bind_eq_some_iff.1 h
                obtain ⟨⟨z, tz, r4, nx1⟩, hpz, h⟩ := Option.bind_eq_some_iff.1 h
                simp only at h
                split at h
                · cases h
                · split at h
                  · obtain ⟨⟨sn, r6⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
                    simp only at h
                    split at h
                    · cases h
                    · obtain ⟨envS, hS, h⟩ := Option.bind_eq_some_iff.1 h
                      obtain ⟨⟨sb, ts', r7, nx2⟩, hps, h⟩ := Option.bind_eq_some_iff.1 h
                      simp only at h
                      split at h
                      · split at h
                        · cases h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨-, rfl, -⟩ := h
                        have m1 := mE hpz
                        unfold SelfOK
                        exact SM_selfOK_loop rfl rfl rfl (by simp) (by omega) (pExpr_sm hpz) (pExpr_sm hps)
                      · cases h
                  · cases h
            · cases h
        · cases h
      · obtain ⟨⟨groups, r1⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · obtain ⟨⟨resT, r3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h
          split at h
          · rcases hbs : bindSlots 0 false groups with ⟨env, ps, npw⟩
            simp only [hbs] at h
            split at h
            · cases h
            · obtain ⟨⟨b, tb, r5, nx⟩, hpe, h⟩ := Option.bind_eq_some_iff.1 h
              simp only at h
              split at h
              · cases h
              · split at h
                · cases h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                have hb := pExpr_sm hpe
                unfold SelfOK
                split
                · rename_i z s heq; exact absurd heq (hb.2.2 z s)
                · exact hb.1 rfl
          · cases h
        · cases h
  · cases h

theorem pDefs_selfOK (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ (i : Nat) (d : DefA), as[i]? = some d → SelfOK (defs.length + i) d = true
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, ts, ds, as, h => by
    unfold pDefs at h
    split at h
    · cases h
    · cases h; intro i d hd; simp at hd
    · rename_i f0 heq _
      obtain rfl : f = f0 := by omega
      obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      intro i d hi
      cases i with
      | zero => simp at hi; subst hi; simpa using pDef_selfOK fuel _ _ di _ r hd
      | succ i =>
        have := pDefs_selfOK fuel f _ _ _ _ hr i d (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- **B5**: every def of a parsed program satisfies `SelfOK` at its own index -/
theorem refParse_selfOK {ts : List UInt64} {p : List DefA} (h : refParse ts = some p) :
    ∀ (i : Nat) (d : DefA), p[i]? = some d → SelfOK i d = true := by
  unfold refParse at h
  obtain ⟨toks, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · cases h; intro i d hi; simpa using pDefs_selfOK _ _ _ _ _ _ hd i d hi
    · cases h
  · cases h

#print axioms refParse_selfOK

end ParSpec
