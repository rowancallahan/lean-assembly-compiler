/- Bridge.Gen.MainSig: the main's signature for every program `emitXs` accepts. -/
import Bridge.Gen.XshProg

namespace Bridge.Gen.MainSig
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- `emitXs` checks the last def is `m : List UInt8 → List UInt8` -/
theorem emitXs_main {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    sigOf o "m" = some ([.ls], .ls) := by
  obtain ⟨_t0, _ts, _toks, ds, as, _h1, _h0, _h2, ⟨_, _, hds⟩, _hn, he, hnd, _hr, hlen, dm, hm, hmn, hmp, hmr⟩ := emitXs_inv h
  have hs := sigOf_hdr (hds ▸ WD_words _) he hlen hnd hm
  rw [hmn, hmp, hmr] at hs
  have e : mv dm.cj [Ps.inp] = [Ps.inp] := by simp [mv]
  rw [e] at hs
  simpa [nameS, psSh] using hs

end Bridge.Gen.MainSig
