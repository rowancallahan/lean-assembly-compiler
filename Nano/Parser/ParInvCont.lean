/- Nano/Parser/ParInvCont: the arena effect of `v125`'s G5 branch (`v208` lookahead saw an operator or a comma): push the fuel leaf
`LOCAL 0 1`, build `CALL f` over the `k` states and the leaf (v5, n = k + 1), then relink so the leaf is the FIRST child (node.first := leaf,
leaf.next := old first).  Layer 2's `mkCont`: `RN.mk 8 f (k+1) d.res false (loc :: as)`. -/
import Nano.Parser.ParInvBuild
namespace ParInv
open C BufL ParSpec ParRun

/-- two cells of the arena region changed at different records leave all other records alone -/
theorem fld_set2 (H : Buf) (z l v : UInt64) (x lv : UInt64) (hz : z.toNat < 16384) (hl : l.toNat < 16384) (hv : v.toNat < 16384)
    (hvz : v ≠ z) (hvl : v ≠ l) (kk : UInt64) (hk : kk.toNat < 8) :
    fld (bset (bset H (d5 + 8 * z + 5) lv) (d5 + 8 * l + 7) x) v kk = fld H v kk := by
  simp only [fld]
  have e1 : (d5 + 8 * z + 5).toNat = 16448 + 8 * z.toNat + 5 := by simpa using recK z 5 hz (by decide)
  have e2 : (d5 + 8 * l + 7).toNat = 16448 + 8 * l.toNat + 7 := by simpa using recK l 7 hl (by decide)
  have e3 := recK v kk hv hk
  have n1 : v.toNat ≠ z.toNat := fun e => hvz (UInt64.toNat_inj.mp e)
  have n2 : v.toNat ≠ l.toNat := fun e => hvl (UInt64.toNat_inj.mp e)
  rw [bget_bset' _ _ _ _ (by rw [e2, e3]; omega), bget_bset' _ _ _ _ (by rw [e1, e3]; omega)]



open ParRun in
theorem getElem_app3_lo (A0 : List RN) (a b : RN) (u : Nat) (hu : u < A0.length) (hu' : u < ((A0 ++ [a]) ++ [b]).length) :
    ((A0 ++ [a]) ++ [b])[u] = A0[u] := by
  simp [List.getElem_append_left hu]

open ParRun in
theorem getElem_app3_a (A0 : List RN) (a b : RN) (hu' : A0.length < ((A0 ++ [a]) ++ [b]).length) :
    ((A0 ++ [a]) ++ [b])[A0.length] = a := by
  simp

open ParRun in
theorem getElem_app3_b (A0 : List RN) (a b : RN) (hu' : A0.length + 1 < ((A0 ++ [a]) ++ [b]).length) :
    ((A0 ++ [a]) ++ [b])[A0.length + 1] = b := by
  simp

open ParRun in
theorem getElem_app3_eq (A0 : List RN) (a b : RN) (u : Nat) (hu' : u < ((A0 ++ [a]) ++ [b]).length) (e : u = A0.length + 1) :
    ((A0 ++ [a]) ++ [b])[u] = b := by
  subst e; exact getElem_app3_b _ _ _ _

open ParRun in
theorem getElem_app3_ne (A0 : List RN) (a b b' : RN) (u : Nat) (hne : u ≠ A0.length + 1) (hu : u < ((A0 ++ [a]) ++ [b]).length)
    (hu' : u < ((A0 ++ [a]) ++ [b']).length) : ((A0 ++ [a]) ++ [b])[u] = ((A0 ++ [a]) ++ [b'])[u] := by
  simp only [List.length_append, List.length_singleton] at hu
  by_cases c : u < A0.length
  · rw [getElem_app3_lo _ _ _ _ c, getElem_app3_lo _ _ _ _ c]
  · have : u = A0.length := by omega
    subst this; rw [getElem_app3_a, getElem_app3_a]


theorem bget_bset9 (b : Buf) (v : UInt64) : bget (bset b 9 v) 9 = v ∨ bget (bset b 9 v) 9 = 0 := by
  rw [bget_bset]
  have h9 : (9 : UInt64).toNat = 9 := rfl
  by_cases hc : 9 < b.length
  · left; simp [h9, hc]
  · right; simp [h9, hc, bget, List.getD]

/-- `v5` only ever moves cell 9 (the arena size) up by one (or writes 0 when the heap is too short) -/
theorem v5_c9 (h : Buf) (c a b w t n : UInt64) :
    bget (v5 h c a b w t n) 9 = bget h 9 + 1 ∨ bget (v5 h c a b w t n) 9 = bget h 9 ∨ bget (v5 h c a b w t n) 9 = 0 := by
  unfold v5
  by_cases g1 : bget h 9 < d13
  · by_cases g2 : n < bget h 8 + 1
    · by_cases g3 : bget h 8 - n < d4
      · simp only [g1, g2, g3, ite_true]
        exact Or.elim (bget_bset9 _ _) (fun e => Or.inl e) (fun e => Or.inr (Or.inr e))
      · simp only [g1, g2, g3, ite_true, ite_false]; right; left; rw [bget_bset_other _ _ _ _ (by decide)]
    · simp only [g1, g2, ite_true, ite_false]; right; left; rw [bget_bset_other _ _ _ _ (by decide)]
  · simp only [g1, ite_false]; right; left; rw [bget_bset_other _ _ _ _ (by decide)]

theorem stat0' (b : Buf) : bget (bset b 0 0) 0 = 0 := by
  rw [bget_bset]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  by_cases hc : 0 < b.length
  · simp [h0, hc]
  · simp [h0, hc, bget, List.getD]

theorem fin_idx (c : UInt64) (hc : c.toNat ≤ 16386) :
    (d5 + 8 * (c - 1) + 5).toNat ≠ 0 ∧ (d5 + 8 * (c - 1 - 1) + 7).toNat ≠ 0 := by
  have hd5 : d5.toNat = 16448 := rfl
  refine ⟨?_, ?_⟩ <;> intro e <;>
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, hd5] at e <;> simp at e <;> omega

open ParRun in
theorem arena_cont (h : Buf) (arena vals : List RN) (k f : Nat) (sh : Option Sh) (w : UInt64)
    (hA : ArenaRep h arena vals) (hk1 : 1 ≤ k) (hk : k ≤ vals.length) (hl : 147520 ≤ h.length)
    (hJ : vals.length < 4096) (hw : ShOpt h w sh) (hf : f < 2 ^ 64) (hk64 : k + 1 < 2 ^ 64)
    (hs1 : bget (v5 h 2 0 1 4 0 0) 0 ≠ 0)
    (hs2 : bget (v5 (v5 h 2 0 1 4 0 0) 8 f.toUInt64 (k + 1).toUInt64 w 0 (k + 1).toUInt64) 0 ≠ 0) :
    let loc : RN := RN.mk 2 0 1 (some .nt) false []
    let nd : RN := RN.mk 8 f (k + 1) sh false (loc :: (vals.take k).reverse)
    let h1 := v5 h 2 0 1 4 0 0
    let h2 := v5 h1 8 f.toUInt64 (k + 1).toUInt64 w 0 (k + 1).toUInt64
    let Hf := bset (bset h2 (d5 + 8 * (bget h 9 + 1) + 5) (bget h 9)) (d5 + 8 * bget h 9 + 7) (bget h (d3 + bget h 8 - k.toUInt64))
    Hf.length = h.length ∧ ShTabAgree h Hf ∧ ArenaRep Hf (arena ++ [loc, nd]) (nd :: vals.drop k) ∧
    (∀ i : UInt64, i.toNat < 12352 → i.toNat ≠ 8 → i.toNat ≠ 9 → bget Hf i = bget h i) ∧
    (∀ i : UInt64, 147520 ≤ i.toNat → bget Hf i = bget h i) ∧ Hf.drop 184384 = h.drop 184384 ∧
    bget h2 9 = bget h 9 + 1 + 1 ∧
    (∃ ids, RNRep h2 (bget h 9 + 1) (RN.mk 8 f (k + 1) sh false ((vals.take k).reverse ++ [loc])) ids) ∧
    fld h2 (bget h 9 + 1) 5 = bget h (d3 + bget h 8 - k.toUInt64) := by
  intro loc nd h1 h2 Hf
  obtain ⟨I, hI⟩ := hA.exI
  have hI9 : (bget h 9).toNat = arena.length := hI.nArena
  have g1 := (v5_guards h 2 0 1 4 0 0 (by omega) hs1).1
  have hz0 : arena.length < 16384 := by
    have := UInt64.lt_iff_toNat_lt.mp g1; rw [hI9] at this; simpa [d13] using this
  have w4 : ShOpt h 4 (some .nt) := ShapeCode.nt
  obtain ⟨L1, S1, ⟨I1, A1, I1old, I1new⟩, c1, c1', d1, F51, El1, Eop1, K1⟩ :=
    arena_v5gI h arena vals I 0 2 0 1 (some .nt) false 4 hI (Nat.zero_le _) hl hz0 (by omega) w4 (by decide)
      (by intro _ _; exact ⟨by decide, by decide⟩)
  have A1' : ArenaRepI h1 (arena ++ [loc]) (loc :: vals) I1 := A1
  have L1' : h1.length = h.length := L1
  have A1_9' : (bget h1 9).toNat = arena.length + 1 := by have := A1'.nArena; simpa using this
  have g2 := (v5_guards h1 8 f.toUInt64 (k + 1).toUInt64 w 0 (k + 1).toUInt64 (by omega) hs2).1
  have hz : arena.length + 2 ≤ 16384 := by
    have := UInt64.lt_iff_toNat_lt.mp g2; rw [A1_9'] at this; simp [d13] at this; omega
  have S1' : ShTabAgree h h1 := S1
  have w' : ShOpt h1 w sh := hw.frame S1'
  obtain ⟨L2, S2, ⟨I2, A2, I2old, I2new⟩, c2, c2', d2, F52, El2, Eop2, K2⟩ :=
    arena_v5gI h1 (arena ++ [loc]) (loc :: vals) I1 (k + 1) 8 f (k + 1) sh false w A1' (by simp; omega) (by omega)
      (by simp; omega) (by simp; omega) w' (by decide) (by intro _ _; exact ⟨hf, hk64⟩)
  have S2' : ShTabAgree h1 h2 := S2
  have L2' : h2.length = h1.length := L2
  have c1n : ∀ i : UInt64, i.toNat < 12352 → i.toNat ≠ 8 → i.toNat ≠ 9 → bget h1 i = bget h i := c1
  have c1h : ∀ i : UInt64, 147520 ≤ i.toNat → bget h1 i = bget h i := c1'
  have d1' : h1.drop 184384 = h.drop 184384 := d1
  have c2n : ∀ i : UInt64, i.toNat < 12352 → i.toNat ≠ 8 → i.toNat ≠ 9 → bget h2 i = bget h1 i := c2
  have c2h : ∀ i : UInt64, 147520 ≤ i.toNat → bget h2 i = bget h1 i := c2'
  have d2' : h2.drop 184384 = h1.drop 184384 := d2
  have hl1 : (loc :: vals).length - (k + 1) = vals.length - k := by simp
  have K1' : ∀ q, q < vals.length → opAt h1 q = opAt h q := fun q hq => K1 q (by omega)
  have Eop1' : opAt h1 vals.length = bget h 9 := Eop1
  have F52' : fld h2 (bget h1 9) 5 = opAt h1 (vals.length - k) := by have e := F52; rw [hl1] at e; exact e
  have El2' : ∀ i, i + 1 < k + 1 → fld h2 (opAt h1 (vals.length - k + i)) 7 = opAt h1 (vals.length - k + i + 1) := by
    intro i hi; have e := El2 i hi; rw [hl1] at e; exact e
  have Eop2' : opAt h2 (vals.length - k) = bget h1 9 := by have e := Eop2; rw [hl1] at e; exact e
  have K2' : ∀ q, q < vals.length - k → opAt h2 q = opAt h1 q := fun q hq => K2 q (by simp; omega)
  have hI9 : (bget h 9).toNat = arena.length := hI.nArena
  have hI8 : (bget h 8).toNat = vals.length := hI.nVals
  have hz1 : arena.length + 1 < 16384 := by omega
  have A1_9 : (bget h1 9).toNat = arena.length + 1 := by have := A1'.nArena; simpa using this
  have ez9 : bget h1 9 = bget h 9 + 1 := by
    apply UInt64.toNat_inj.mp; rw [A1_9, UInt64.toNat_add, hI9]; simp; omega
  have zt : (bget h 9 + 1).toNat = arena.length + 1 := by rw [← ez9]; exact A1_9
  have zlt : (bget h 9 + 1).toNat < 16384 := by omega
  have llt : (bget h 9).toNat < 16384 := by omega
  have e1 : (d5 + 8 * (bget h 9 + 1) + 5).toNat = 16448 + 8 * (arena.length + 1) + 5 := by
    have := recK (bget h 9 + 1) 5 zlt (by decide); have h5 : (5 : UInt64).toNat = 5 := rfl; rw [zt] at this; omega
  have e2 : (d5 + 8 * bget h 9 + 7).toNat = 16448 + 8 * arena.length + 7 := by
    have := recK (bget h 9) 7 llt (by decide); have h7 : (7 : UInt64).toNat = 7 := rfl; rw [hI9] at this; omega
  -- Hf differs from h2 at two record cells only
  have hcell : ∀ i : UInt64, i.toNat ≠ 16448 + 8 * (arena.length + 1) + 5 → i.toNat ≠ 16448 + 8 * arena.length + 7 →
      bget Hf i = bget h2 i := by
    intro i a b
    simp only [Hf]
    rw [bget_bset' _ _ _ _ (by rw [e2]; omega), bget_bset' _ _ _ _ (by rw [e1]; omega)]
  have hLf : Hf.length = h.length := by simp only [Hf, length_bset]; rw [L2', L1']
  have hsh : ShTabAgree h Hf := fun i a b => by
    rw [hcell i (by omega) (by omega)]; rw [S2' i a b]; exact S1' i a b
  have hlo : ∀ i : UInt64, i.toNat < 12352 → i.toNat ≠ 8 → i.toNat ≠ 9 → bget Hf i = bget h i := fun i a b c => by
    rw [hcell i (by omega) (by omega), c2n i a b c]; exact c1n i a b c
  have hhi : ∀ i : UInt64, 147520 ≤ i.toNat → bget Hf i = bget h i := fun i a => by
    rw [hcell i (by omega) (by omega), c2h i a]; exact c1h i a
  have hdr : Hf.drop 184384 = h.drop 184384 := by
    simp only [Hf]
    rw [drop_bset0 _ _ _ (by rw [e2]; omega), drop_bset0 _ _ _ (by rw [e1]; omega), d2', d1']
  let nd0 : RN := RN.mk 8 f (k + 1) sh false (((loc :: vals).take (k + 1)).reverse)
  have A2h : ArenaRepI h2 ((arena ++ [loc]) ++ [nd0]) (nd0 :: (loc :: vals).drop (k + 1)) I2 := A2
  have a29 := A2h.nArena; have a2al := A2h.arenaLe; have a28 := A2h.nVals; have a2vl := A2h.valsLe; have a2I := A2h.recs; have a2R := A2h.ops; have a2D := A2h.opsInj; have a2X := A2h.opsSep
  have I2old' : ∀ u, u < arena.length + 1 → I2 u = I1 u := fun u hu => I2old u (by simpa using hu)
  have I2new' : I2 (arena.length + 1) = bget h1 9 :: ((List.range (k + 1)).map fun i =>
      I1 (opAt h1 (vals.length - k + i)).toNat).flatten := by
    have := I2new
    simpa [hl1] using this
  have hIR := hI.ops
  have hIa := hI.recs
  have hIX := hI.opsSep
  have rootAt : ∀ i (hi : i < k), ∃ hr : (opAt h (vals.length - k + i)).toNat < arena.length,
      arena[(opAt h (vals.length - k + i)).toNat]'hr = vals[k - 1 - i]'(by omega) ∧
      ∀ u, u < arena.length → opAt h (vals.length - k + i) ∈ I u → (opAt h (vals.length - k + i)).toNat = u := by
    intro i hi
    have := hIR (k - 1 - i) (by omega)
    rw [show vals.length - 1 - (k - 1 - i) = vals.length - k + i by omega] at this; exact this
  let ids_as := ((List.range k).map fun i => I (opAt h (vals.length - k + i)).toNat).flatten
  have idsB : ∀ v ∈ ids_as, v.toNat < arena.length := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := mem_flat_range hv
    exact (hIa _ (rootAt i hi).1).2.2 v hv
  have idsND : ids_as.Nodup := by
    refine nodup_flat_range _ k (fun i hi => (hIa _ (rootAt i hi).1).2.1) (fun i j hi hj hij v h1 h2 => ?_)
    exact hIX (vals.length - k + i) (vals.length - k + j) (by omega) (by omega) (by omega) v h1 h2
  have I2lo : ∀ u, u < arena.length → I2 u = I u := fun u hu => by rw [I2old' u (by omega), I1old u hu]
  have I2l : I2 arena.length = [bget h 9] := by rw [I2old' _ (by omega), I1new]; simp
  have I2z : I2 (arena.length + 1) = (bget h 9 + 1) :: (ids_as ++ [bget h 9]) := by
    rw [I2new', ez9, List.range_succ, List.map_append, List.flatten_append]
    have e1 : (List.map (fun i => I1 (opAt h1 (vals.length - k + i)).toNat) (List.range k)).flatten = ids_as := by
      simp only [ids_as]; congr 1
      apply List.map_congr_left; intro i hi
      simp only [List.mem_range] at hi
      rw [K1' _ (by omega), I1old _ (rootAt i hi).1]
    have e2 : (List.map (fun i => I1 (opAt h1 (vals.length - k + i)).toNat) [k]).flatten = [bget h 9] := by
      have : opAt h1 (vals.length - k + k) = bget h 9 := by rw [show vals.length - k + k = vals.length by omega]; exact Eop1'
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, this]
      rw [show (bget h 9).toNat = arena.length from hI9, I1new]; simp
    rw [e1, e2]
  have es2 : ShTabAgree h2 Hf := fun i a b => hcell i (by omega) (by omega)
  have hc2 : ∀ v : UInt64, v.toNat < arena.length → ∀ kk : UInt64, kk.toNat < 8 → fld Hf v kk = fld h2 v kk := by
    intro v hv kk hk8
    exact fld_set2 h2 (bget h 9 + 1) (bget h 9) v _ _ zlt llt (by omega)
      (fun e => by rw [e, zt] at hv; omega) (fun e => by rw [e, hI9] at hv; omega) kk hk8
  have hcl : ∀ kk : UInt64, kk.toNat < 7 → fld Hf (bget h 9) kk = fld h2 (bget h 9) kk := by
    intro kk hk7
    have ek : (d5 + 8 * bget h 9 + kk).toNat = 16448 + 8 * arena.length + kk.toNat := by
      have := recK (bget h 9) kk llt (by omega); rw [hI9] at this; exact this
    simp only [fld]
    exact hcell _ (by rw [ek]; omega) (by rw [ek]; omega)
  have hcz : ∀ kk : UInt64, kk.toNat < 8 → kk.toNat ≠ 5 → fld Hf (bget h 9 + 1) kk = fld h2 (bget h 9 + 1) kk := by
    intro kk hk8 hk5
    have ek : (d5 + 8 * (bget h 9 + 1) + kk).toNat = 16448 + 8 * (arena.length + 1) + kk.toNat := by
      have := recK (bget h 9 + 1) kk zlt hk8; rw [zt] at this; exact this
    simp only [fld]
    exact hcell _ (by rw [ek]; omega) (by rw [ek]; omega)
  have hz5 : fld Hf (bget h 9 + 1) 5 = bget h 9 := by
    simp only [fld, Hf]
    rw [bget_bset' _ _ _ _ (by rw [e2, e1]; omega)]
    exact bget_bset_eq _ _ _ _ rfl (by rw [L2', L1', e1]; omega)
  have hl7 : fld Hf (bget h 9) 7 = bget h (d3 + bget h 8 - k.toUInt64) := by
    simp only [fld, Hf]
    exact bget_bset_eq _ _ _ _ rfl (by simp only [length_bset]; rw [L2', L1', e2]; omega)
  have xEq : bget h (d3 + bget h 8 - k.toUInt64) = opAt h (vals.length - k) := by
    have := opCell hI8 (by omega) (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1, show vals.length - 1 - (k - 1) = vals.length - k by omega] at this
  let I3 : Nat → List UInt64 := fun u => if u = arena.length + 1 then (bget h 9 + 1) :: bget h 9 :: ids_as else I2 u
  have I3lo : ∀ u, u < arena.length → I3 u = I u := fun u hu => by
    simp only [I3, show u ≠ arena.length + 1 by omega, ite_false]; exact I2lo u hu
  have I3l : I3 arena.length = [bget h 9] := by
    simp only [I3, show arena.length ≠ arena.length + 1 by omega, ite_false]; exact I2l
  have I3z : I3 (arena.length + 1) = (bget h 9 + 1) :: bget h 9 :: ids_as := by simp [I3]
  have I3sub : ∀ u, ∀ v ∈ I3 u, v ∈ I2 u := by
    intro u v hv
    by_cases c : u = arena.length + 1
    · subst c
      rw [I3z] at hv; rw [I2z]
      rcases List.mem_cons.mp hv with e | e
      · rw [e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (by
          rcases List.mem_cons.mp e with e' | e'
          · rw [e']; exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ e')
    · simp only [I3, c, ite_false] at hv; exact hv
  have hI3_old : ∀ u (hu : u < arena.length), RNRep Hf u.toUInt64 (arena[u]'hu) (I u) := by
    intro u hu
    have r := (a2I u (by simp; omega)).1
    rw [getElem_app3_lo _ _ _ _ hu, I2lo u hu] at r
    refine r.frame (fun kk hk => hc2 _ (by simp; omega) kk (by omega)) (fun v hv kk hk => hc2 v ?_ kk hk) es2
    exact (hIa u hu).2.2 v (List.mem_of_mem_tail hv)
  have eA : arena.length.toUInt64 = bget h 9 := UInt64.toNat_inj.mp (by rw [hI9]; simp; omega)
  have hI3_leaf : RNRep Hf (bget h 9) loc [bget h 9] := by
    have r := (a2I arena.length (by simp)).1
    rw [getElem_app3_a, I2l, eA] at r
    exact r.frame (fun kk hk => hcl kk hk) (by intro v hv; simp at hv) es2
  have kidRep : ∀ i (hi : i < k), RNRep Hf (opAt h (vals.length - k + i)) (((vals.take k).reverse)[i]'(by simp; omega))
      (I (opAt h (vals.length - k + i)).toNat) := by
    intro i hi
    obtain ⟨hr, ea, _⟩ := rootAt i hi
    have := hI3_old _ hr
    simp only [UInt64.ofNat_toNat] at this
    rw [ea] at this
    rw [List.getElem_reverse, List.getElem_take]
    simpa [show k - 1 - i = (vals.take k).length - 1 - i by simp; omega] using this
  have hI3_z : RNRep Hf (bget h 9 + 1) nd ((bget h 9 + 1) :: bget h 9 :: ids_as) := by
    have r0 := (a2I (arena.length + 1) (by simp)).1
    rw [getElem_app3_b, I2z] at r0
    have eZ : (arena.length + 1).toUInt64 = bget h 9 + 1 := UInt64.toNat_inj.mp (by rw [zt]; simp; omega)
    rw [eZ] at r0
    have r : RNRep h2 (bget h 9 + 1) (RN.mk 8 f (k + 1) sh false (((loc :: vals).take (k + 1)).reverse))
        ((bget h 9 + 1) :: (ids_as ++ [bget h 9])) := r0
    cases r with
    | mk a0 a1 a2 a3 a4 a6 ht hab _ =>
      have hlen : (((loc :: vals).take (k + 1)).reverse).length = (loc :: (vals.take k).reverse).length := by
        simp
      have K := kidsR_chain Hf (vals.take k).reverse (fun i => opAt h (vals.length - k + i))
        (fun i => I (opAt h (vals.length - k + i)).toNat)
        (fun i hi => by
          simp at hi
          have := El2' i (by omega)
          rw [K1' _ (by omega), K1' _ (by omega)] at this
          rw [hc2 _ (rootAt i (by omega)).1 7 (by decide)]; exact this)
        (fun i hi => kidRep i (by simp at hi; omega))
      simp only [List.length_reverse, List.length_take, Nat.min_eq_left hk] at K
      refine .mk (by rw [hcz 0 (by decide) (by decide)]; exact a0) (by rw [hcz 1 (by decide) (by decide)]; exact a1)
        (by rw [hcz 2 (by decide) (by decide)]; exact a2) (by rw [hcz 3 (by decide) (by decide)]; exact a3.frame es2)
        (by rw [hcz 4 (by decide) (by decide)]; exact a4) (by rw [hcz 6 (by decide) (by decide), a6, hlen]) ht hab ?_
      rw [hz5]
      exact .cons (i1 := [bget h 9]) hI3_leaf (by rw [hl7, xEq]; exact K)
  have ex1 : bget h2 9 = bget h 9 + 1 + 1 := by
    apply UInt64.toNat_inj.mp
    rw [a29, UInt64.toNat_add, zt]; simp; omega
  have ex3 : fld h2 (bget h 9 + 1) 5 = bget h (d3 + bget h 8 - k.toUInt64) := by
    rw [← ez9, F52', K1' _ (by omega), xEq]
  have ex2 : ∃ ids, RNRep h2 (bget h 9 + 1) (RN.mk 8 f (k + 1) sh false ((vals.take k).reverse ++ [loc])) ids := by
    have r0 := (a2I (arena.length + 1) (by simp)).1
    rw [getElem_app3_b] at r0
    have eZ : (arena.length + 1).toUInt64 = bget h 9 + 1 := UInt64.toNat_inj.mp (by rw [zt]; simp; omega)
    rw [eZ] at r0
    have hk2 : ((loc :: vals).take (k + 1)).reverse = (vals.take k).reverse ++ [loc] := by simp
    exact ⟨_, by rw [← hk2]; exact r0⟩
  have hop : ∀ q, q < 4096 → opAt Hf q = opAt h2 q := by
    intro q hq
    simp only [opAt]
    exact hcell _ (by rw [d3k q hq]; omega) (by rw [d3k q hq]; omega)
  have c8 : bget Hf 8 = bget h2 8 := hcell 8 (by simp; omega) (by simp; omega)
  have c9 : bget Hf 9 = bget h2 9 := hcell 9 (by simp; omega) (by simp; omega)
  have hI3 : ∀ u (hu : u < ((arena ++ [loc]) ++ [nd]).length), RNRep Hf u.toUInt64 (((arena ++ [loc]) ++ [nd])[u]'hu) (I3 u) ∧
      (I3 u).Nodup ∧ ∀ v ∈ I3 u, v.toNat < ((arena ++ [loc]) ++ [nd]).length := by
    intro u hu
    simp only [List.length_append, List.length_singleton] at hu ⊢
    by_cases c1 : u < arena.length
    · rw [getElem_app3_lo _ _ _ _ c1, I3lo u c1]
      exact ⟨hI3_old u c1, (hIa u c1).2.1, fun v hv => by have := (hIa u c1).2.2 v hv; omega⟩
    · by_cases c2 : u = arena.length
      · subst c2
        rw [getElem_app3_a, I3l, eA]
        refine ⟨hI3_leaf, by simp, fun v hv => ?_⟩
        simp at hv; rw [hv, hI9]; omega
      · have c3 : u = arena.length + 1 := by omega
        subst c3
        rw [getElem_app3_b, I3z]
        have eZ : (arena.length + 1).toUInt64 = bget h 9 + 1 := UInt64.toNat_inj.mp (by rw [zt]; simp; omega)
        rw [eZ]
        refine ⟨hI3_z, ?_, fun v hv => ?_⟩
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun hm => by have := idsB _ hm; omega, idsND⟩⟩
          intro hm
          rcases List.mem_cons.mp hm with e | e
          · have := congrArg UInt64.toNat e; omega
          · have := idsB _ e; omega
        · rcases List.mem_cons.mp hv with e | e
          · rw [e, zt]; omega
          · rcases List.mem_cons.mp e with e' | e'
            · rw [e', hI9]; omega
            · have := idsB _ e'; omega
  have e3 : ∀ q, q < vals.length - k + 1 → opAt Hf q = opAt h2 q := fun q hq => hop q (by omega)
  have hlen2 : (nd0 :: (loc :: vals).drop (k + 1)).length = vals.length - k + 1 := by simp
  have lenE : (nd :: (loc :: vals).drop (k + 1)).length = (nd0 :: (loc :: vals).drop (k + 1)).length := rfl
  have A3 : ArenaRepI Hf ((arena ++ [loc]) ++ [nd]) (nd :: (loc :: vals).drop (k + 1)) I3 := by
    refine {
      nArena := by rw [c9, a29]; simp, arenaLe := by simp; omega, nVals := by rw [c8]; exact a28, valsLe := a2vl, recs := hI3,
      ops := ?_, opsInj := ?_, opsSep := ?_ }
    · intro k' hk'
      obtain ⟨hr, ea, hu⟩ := a2R k' hk'
      dsimp only at hr ea hu ⊢
      have hrr : opAt Hf ((nd :: (loc :: vals).drop (k + 1)).length - 1 - k') =
          opAt h2 ((nd0 :: (loc :: vals).drop (k + 1)).length - 1 - k') := hop _ (by omega)
      rw [hrr]
      have rz : opAt h2 ((nd0 :: (loc :: vals).drop (k + 1)).length - 1) = bget h1 9 := by
        rw [show (nd0 :: (loc :: vals).drop (k + 1)).length - 1 = vals.length - k by omega]; exact Eop2'
      refine ⟨by simpa using hr, ?_, fun u hu' hm => hu u (by simpa using hu') (I3sub u _ hm)⟩
      cases k' with
      | zero =>
        exact getElem_app3_eq _ _ _ _ _ (by rw [Nat.sub_zero]; rw [rz]; exact A1_9)
      | succ k'' =>
        have hne : (opAt h2 ((nd0 :: (loc :: vals).drop (k + 1)).length - 1 - (k'' + 1))).toNat ≠ arena.length + 1 := by
          intro e
          have e' : opAt h2 ((nd0 :: (loc :: vals).drop (k + 1)).length - 1 - (k'' + 1)) =
              opAt h2 ((nd0 :: (loc :: vals).drop (k + 1)).length - 1) := by
            rw [rz]; apply UInt64.toNat_inj.mp; rw [e, A1_9]
          have := a2D _ _ (by simp at hk' ⊢; omega) (by simp) e'
          simp at hk'; omega
        rw [getElem_app3_ne _ _ _ nd0 _ hne (by simpa using hr) hr]
        exact ea
    · intro k1 k2 h1' h2' e
      rw [hop k1 (by omega), hop k2 (by omega)] at e
      exact a2D k1 k2 h1' h2' e
    · intro k1 k2 h1' h2' hne v hv1 hv2
      rw [hop k1 (by omega)] at hv1
      rw [hop k2 (by omega)] at hv2
      exact a2X k1 k2 h1' h2' hne v (I3sub _ v hv1) (I3sub _ v hv2)

  have hv3 : (loc :: vals).drop (k + 1) = vals.drop k := rfl
  have e3a : (arena ++ [loc]) ++ [nd] = arena ++ [loc, nd] := by simp
  rw [hv3, e3a] at A3
  exact ⟨hLf, hsh, A3.rep, hlo, hhi, hdr, ex1, ex2, ex3⟩

end ParInv
