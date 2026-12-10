/- Bridge.Gen.Check: stream-check helpers for the generator.
* `hasDefn` / `hasThm`: a head's def record is in the stream with its declared Π type; an equation's theorem record
  is in the stream with exactly `Thm.stmt` as its type. With `of_hasDefn`, `of_hasThm`, `lookup_sem`, these are what
  `Gen/Frag.lean` (`GenOkF`) and `Close/` use from this file.
* `GenOkC` / `GenOkS` / `GenOkP` with `preOk`, `genTab`, `genThms`, `preThms`, `progNames`: a stream check over the
  growth steps' prelude (`NanoLDen.tabL`, `NanoLDen.thmsP`, `NanoLDen.eqs`). Nothing outside this file uses them.
Such checks are evaluated by `#eval` on the parsed stream (not kernel-reduced: DENOTES_GENERAL §4, risk 1). -/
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


end


end Bridge.Gen
