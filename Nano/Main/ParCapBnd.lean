/- The parser's WIDTH CAP gives every parsed def `nslots < 2^20` and `nres < 2^20`.  This proves `BndStage` and
`CapStage` (the premises of codegen's field bounds and of the size-bound stage). -/
import Nano.Main.DBStageE
namespace Templates
open ParSpec NanoMain

theorem pDef_cap (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) : da.nslots < 2 ^ 20 ∧ da.nres < 2 ^ 20 := by
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 => exact ⟨hb1, hb2⟩
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 => exact ⟨hb1, hb2⟩

theorem pDefs_cap (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ d ∈ as, d.nslots < 2 ^ 20 ∧ d.nres < 2 ^ 20
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, h => by
    simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    intro d hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact pDef_cap fuel defs _ di _ r hd
    · exact pDefs_cap fuel f (defs ++ [di]) r ds' as' hr d hm

theorem parsed_cap {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) :
    ∀ d ∈ p, d.nslots < 2 ^ 20 ∧ d.nres < 2 ^ 20 := by
  unfold ParsesProgram refParse at h
  obtain ⟨toks, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · cases h
      exact pDefs_cap _ _ _ _ _ _ hd
    · cases h
  · cases h

/-- the bounds agreed with D: O's `OwnWF.Bnd` and Gen's `DB` for every parsed program -/
theorem parsed_bnd {ts : List UInt64} {p : List DefA} (hp : ParsesProgram ts p) (hts : ts.length < 2 ^ 24) :
    OwnWF.Bnd p ∧ ∀ d ∈ p, DB d := by
  have hser := ParSerLen.ser_lt hp hts
  have hpl := NumP.len_le_ser p
  simp only [serialize, List.length_cons] at hser
  have hc := parsed_cap hp
  refine ⟨⟨by omega, fun d hd => ⟨(hc d hd).1, by have := (hc d hd).2; omega⟩⟩, parsed_DB hp hts fun d hd => ?_⟩
  have := hc d hd; omega

end Templates

namespace NanoMain
open Proven.Top Proven.Top.Alloc

theorem capStage : CapStage := fun _ _ hp _ d hd => by
  have := Templates.parsed_cap hp d hd; omega

theorem bndStage : BndStage := fun _ _ _ hp hts _ => (Templates.parsed_bnd hp hts).1

end NanoMain

