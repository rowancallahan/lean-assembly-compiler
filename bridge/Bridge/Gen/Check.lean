/- Bridge.Gen.Check: `GenOkC`, the Bool stream check behind the generator, and what it gives the general theorem
(`TabOk`/`EqsOk`/`ThmsOk` of `Bridge.General`), for ANY list of program heads and stored equations.
* the prelude part is the fixed one of the growth steps (`NanoLDen.tabL`, `NanoLDen.thmsP`, `NanoLDen.eqs`);
* the program part: each head's def record is in the stream with its declared Π type and is scoped (`headSc`);
  each equation's theorem record is in the stream with exactly `Thm.stmt` as its type; every equation passes the
  engine's `Thm.ok` at fuel `K`.
`GenOkC` is evaluated by `#eval` on the parsed stream (it is not kernel-reduced: DENOTES_GENERAL §4, risk 1). -/
import Bridge.Real.NanoLetDen
import Bridge.Real.NanoDen
import Bridge.Real.NatPin
import Bridge.Real.NatLit
import Bridge.Real.NanoRDen
import Bridge.Real.IndHeads
import Bridge.Real.NanoLDen
import Bridge.Real.NanoADen
import Bridge.Real.NanoCDen
import Bridge.Real.NanoNDen
import Bridge.Real.NanoFDen
import Bridge.Real.NanoP
import Bridge.Real.LamDemo
import Bridge.Real.NanoSDen

namespace Bridge.Gen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen

universe w
variable {V : Type w} [SetTheory V]

def hasDefn (ds : Array Declaration) (p : Name × Head) : Bool :=
  ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false
def hasThm (ds : Array Declaration) (t : Thm) : Bool :=
  ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false

theorem of_hasDefn {ds : Array Declaration} {p : Name × Head} (h : hasDefn ds p = true) :
    ∃ v hint, Declaration.defnDecl ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ v hint ∈ ds := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hp with
  | .defnDecl cv' v hint, hp => simp only [beq_iff_eq] at hp; subst hp; exact ⟨v, hint, hd⟩

theorem of_hasThm {ds : Array Declaration} {t : Thm} (h : hasThm ds t = true) :
    ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hp with
  | .thmDecl cv' v, hp => simp only [beq_iff_eq] at hp; subst hp; exact ⟨v, hd⟩

/-- the growth steps' test-program names, NOT part of the general prelude -/
def progNames : List Name := [nm "m", nm2 "NanoTest" "f", nm2 "NanoTest" "lp", nm "m_eq", nm2 "NanoTest" "f_eq", nm2 "NanoTest" "lp_zero", nm2 "NanoTest" "lp_succ"]
def pU : Level := .param (nm "u")
def pV : Level := .param (nm "v")
def prodC : Expr := .const (nm "Prod") [pU, pV]
/-- `Prod` (a structure: one-member block) and its projections -/
def prodBlock : (Name × Head) × List (Name × Head) :=
  ((nm "Prod", ⟨[nm "u", nm "v"], [.sort (.succ pU), .sort (.succ pV)], .sort (.max (.succ pU) (.succ pV))⟩),
   [(nm2 "Prod" "mk", ⟨[nm "u", nm "v"], [.sort (.succ pU), .sort (.succ pV), .bvar 1, .bvar 1],
      apps prodC [.bvar 3, .bvar 2]⟩)])
def prodDefs : List (Name × Head) :=
  [(nm2 "Prod" "fst", ⟨[nm "u", nm "v"], [.sort (.succ pU), .sort (.succ pV), apps prodC [.bvar 1, .bvar 0]], .bvar 2⟩),
   (nm2 "Prod" "snd", ⟨[nm "u", nm "v"], [.sort (.succ pU), .sort (.succ pV), apps prodC [.bvar 1, .bvar 0]], .bvar 1⟩)]
def genBlocks : List ((Name × Head) × List (Name × Head)) := NanoLDen.blocksL ++ [prodBlock]

def preDefs : List (Name × Head) :=
  ((NanoDen.defHeads ++ NanoLDen.defHeadsL).filter fun p => !progNames.contains p.1) ++ prodDefs
def preThms : List Thm := NanoLDen.thmsP.filter fun t => !progNames.contains t.n
def preTabL : List (Name × Head) :=
  [(natName, natHead), (natZeroName, zeroHead), (natSuccName, succHead)] ++ preDefs ++
    IndHeads.blockHeads genBlocks

/-- the prelude records (defs, theorems, blocks, the Nat pin) -/
def preOk (ds : Array Declaration) : Bool :=
  preDefs.all (hasDefn ds) &&
  (NanoRDen.opEqT :: preThms).all (hasThm ds) &&
  natPin ds && IndHeads.blocksOk ds genBlocks

def genTabL (ph : List (Name × Head)) : List (Name × Head) := preTabL ++ ph
def genTab (ph : List (Name × Head)) : Tab := fun n => (genTabL ph).lookup n
def genThms (pt : List Thm) : List Thm := preThms ++ pt

/-- **the generator's stream check**: prelude + the program's heads and equations -/
def GenOkC (K : Nat) (ph : List (Name × Head)) (pt : List Thm) (ds : Array Declaration) : Bool :=
  preOk ds && ph.all (fun p => hasDefn ds p && headSc p.2 && p.2.ps.isEmpty) && pt.all (hasThm ds) &&
  (genThms pt).all (fun t => t.ok (genTab ph) NanoLDen.eqs K)

/-- the part about the stream (`#eval` on the parsed export) -/
def GenOkS (ph : List (Name × Head)) (pt : List Thm) (ds : Array Declaration) : Bool :=
  preOk ds && ph.all (hasDefn ds) && pt.all (hasThm ds)

/-- the part about the generated program only (no stream; `decide +kernel` per program) -/
def GenOkP (K : Nat) (ph : List (Name × Head)) (pt : List Thm) : Bool :=
  ph.all (fun p => headSc p.2 && p.2.ps.isEmpty) && (genThms pt).all (fun t => t.ok (genTab ph) NanoLDen.eqs K)

theorem genOkC_of {K ph pt} {ds : Array Declaration} (hs : GenOkS ph pt ds = true) (hp : GenOkP K ph pt = true) :
    GenOkC K ph pt ds = true := by
  simp only [GenOkS, GenOkP, GenOkC, Bool.and_eq_true, List.all_eq_true] at *
  exact ⟨⟨⟨hs.1.1, fun p h => ⟨⟨hs.1.2 p h, (hp.1 p h).1⟩, (hp.1 p h).2⟩⟩, hs.2⟩, hp.2⟩

theorem lookup_sem {P : Name → Head → Prop} {n : Name} {h : Head} :
    ∀ {L : List (Name × Head)}, (∀ p ∈ L, P p.1 p.2) → L.lookup n = some h → P n h
  | [], _, hl => by simp at hl
  | p :: ps, hL, hl => by
    simp only [List.lookup] at hl
    split at hl
    · rename_i hb; cases hl; rw [beq_iff_eq] at hb; rw [hb]; exact hL p List.mem_cons_self
    · exact lookup_sem (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hl

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hnat : natLitSupported env = true)
  (M : Model V env)
include acc hnat

theorem preSem (hpre : preOk ds = true) : ∀ p ∈ preTabL, HeadSem M p.1 p.2 := by
  simp only [preOk, Bool.and_eq_true, List.all_eq_true] at hpre
  obtain ⟨⟨⟨hd, -⟩, -⟩, hbl⟩ := hpre
  have hind : IndStored env (IndHeads.blockHeads genBlocks) :=
    IndHeads.indStored_blocks V acc hbl (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := headSem_nat M hnat
  intro p hp
  simp only [preTabL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl) | hd') | hi
  · exact h1
  · exact h2
  · exact h3
  · exact headSem_defn (stores_of_accepted V acc) M (of_hasDefn (hd p hd'))
      (List.all_eq_true.mp (show preDefs.all (fun p => headSc p.2) = true by decide +kernel) p hd')
  · exact headSem_ind M (hind p hi)
      (List.all_eq_true.mp (show (IndHeads.blockHeads genBlocks).all (fun p => headSc p.2) = true by
        decide +kernel) p hi)

/-- **`TabOk` from the stream check** -/
theorem tabOk_gen {K ph pt} (h : GenOkC K ph pt ds = true) : TabOk M (genTab ph) := by
  simp only [GenOkC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hpre, hph⟩, -⟩, -⟩ := h
  have hs : ∀ p ∈ genTabL ph, HeadSem M p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact preSem acc hnat M hpre p hp
    · have := hph p hp
      simp only [List.isEmpty_iff] at this
      obtain ⟨⟨hd, hsc⟩, hps⟩ := this
      exact headSem_defn (stores_of_accepted V acc) M (of_hasDefn hd) hsc
  intro n hd hn
  exact lookup_sem hs hn

/-- `EqsOk` of the prelude's one type equation (`outParam`), as `NanoLetDen.eqsOk` -/
theorem eqsOk_gen (hP : CvalParams M) (hpre : preOk ds = true) : EqsOk M NanoLDen.eqs := by
  intro p hp
  simp only [NanoLDen.eqs, List.mem_singleton] at hp; subst hp
  refine ⟨rfl, rfl, fun φ ρ X hX => ?_⟩
  have ht : TabOk M (genTab []) := fun n hd hn => lookup_sem (fun p hp => preSem acc hnat M hpre p (by simpa [genTabL] using hp)) hn
  have h0 : EqsOk M ([] : List (Expr × Expr)) := fun _ h => by cases h
  have tyA : HasTy (genTab []) [] [] (.app (.const AddOne.outParamN [AddOne.L2]) (.sort AddOne.L1)) (.sort AddOne.L2) :=
    infer_sound 40 _ _ (by decide +kernel)
  obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyA
  simp only [preOk, Bool.and_eq_true, List.all_eq_true] at hpre
  have hrec3 := of_hasThm (hpre.1.1.2 NanoRDen.opEqT List.mem_cons_self)
  have := etransfer (stores_of_accepted V acc) hP hnat ht h0 (Ts := []) hrec3 (by decide) (by decide)
    (infer_sound 40 _ _ (by decide +kernel)) tyA (infer_sound 40 _ _ (by decide +kernel))
    φ ρ .nil dY hX
  rw [← this]; exact dY
end

/-- **`ThmsOk` from the stream check** -/
theorem thmsOk_gen {ds : Array Declaration} {K ph pt} (h : GenOkC K ph pt ds = true) :
    ThmsOk ds (genTab ph) NanoLDen.eqs (genThms pt) := by
  simp only [GenOkC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hpre, -⟩, hpt⟩, hok⟩ := h
  simp only [preOk, Bool.and_eq_true, List.all_eq_true] at hpre
  intro t ht
  refine ⟨?_, K, hok t ht⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact of_hasThm (hpre.1.1.2 t (List.mem_cons_of_mem _ ht))
  · exact of_hasThm (hpt t ht)

theorem natPin_gen {ds : Array Declaration} {K ph pt} (h : GenOkC K ph pt ds = true) : natPin ds = true := by
  simp only [GenOkC, preOk, Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem preOk_gen {ds : Array Declaration} {K ph pt} (h : GenOkC K ph pt ds = true) : preOk ds = true := by
  simp only [GenOkC, Bool.and_eq_true] at h; exact h.1.1.1

end Bridge.Gen
