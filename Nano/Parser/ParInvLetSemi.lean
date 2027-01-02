/- Nano/Parser/ParInvLetSemi: Layer-3 handler `letSemi x tl` (task 11, v116), box C: `;` after the value, the binder
at slot h[11], the body in the inherited tail mode, the LET end frame with the saved slot and depth. -/
import Nano.Parser.ParInvIte
import Nano.Parser.ParInvGroup
namespace ParInv
open C BufL ParSpec ParRun

/-- the slot counter h[11] (mod 2^64) -/
theorem rep_set11 {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (nx : Nat) :
    Rep (bset h 11 nx.toUInt64) ts { st with nx := nx } fs := by
  have rO := r.out
  have u : (11 : UInt64).toNat = 11 := rfl
  have c : ∀ i : UInt64, i.toNat ≠ 11 → bget (bset h 11 nx.toUInt64) i = bget h i := fun i hi => bget_bset_other _ _ _ _ (by rw [u]; omega)
  exact r.frame (K := fun i => i.toNat ≠ 11) c (drop_bset0 _ _ _ (by decide))
    (nx := .inr (bget_bset_eq _ _ _ _ rfl (by rw [u, rO.1]; omega)))

theorem h_letSemi {h ts : Buf} {st : St} {x : List Nat} {tl : Bool} {fs : List Frame} (r : Rep h ts st (.letSemi x tl :: fs))
    (hv : st.vals ≠ []) (hn20 : st.nx < 2 ^ 20) (hc20 : ∀ v ∈ st.vals, cw v.sh < 2 ^ 20) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF (.letSemi x tl) st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, ⟨ea, eb⟩, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E eb
  subst eb
  have ea1 : NameAt (bset h 5 fs.length.toUInt64) a x := nameAt_ts r.tokens R1.tokens r.tsLen ea
  generalize hh : bset h 5 fs.length.toUInt64 = h1 at E R1 ea1
  have ev : step h = v116 h1 a (b01 tl) := by rw [E]; simp [Frame.code, v96]
  rw [ev] at hs ⊢
  simp only [v116, v9, UInt64.add_zero] at hs ⊢
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  by_cases c13 : bget h1 (d11 + bget h1 3) = 13
  · simp only [c13, beq_self_eq_true, ite_true] at hs ⊢
    obtain ⟨rest, et, R2⟩ := cur_tok R1 13 c13 (by decide) (by decide) (by decide)
    generalize hH2 : bset h1 3 (bget h1 3 + 1) = H2 at hs R2 ⊢
    have rA := R2.arena
    obtain ⟨top, vs, evs⟩ : ∃ top vs, st.vals = top :: vs := by
      match hq : st.vals with
      | [] => exact absurd hq hv
      | top :: vs => exact ⟨top, vs, rfl⟩
    have l0 : 0 < st.vals.length := by rw [evs]; simp
    have o0 := opCell rA.nVals rA.valsLe 0 l0
    simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl] at o0
    obtain ⟨_, rt⟩ := val_rep rA 0 l0
    have ft : ShOpt H2 (bget H2 (d5 + 8 * bget H2 (d3 + bget H2 8 - 1) + 3)) top.sh := by
      have := rt.fields.2.2.2.1; simp only [fld] at this; rw [o0]; simpa [evs] using this
    generalize ew : bget H2 (d5 + 8 * bget H2 (d3 + bget H2 8 - 1) + 3) = w at hs ft ⊢
    · simp only [beq_iff_eq] at hs ⊢
      have ft : ShOpt H2 (if w = 0 ∨ w = 16385 ∨ w = 16387 then 4 else w) (some (ntS top.sh)) := ft.toNt
      have hcw : cw (some (ntS top.sh)) = cw top.sh := by
        cases top.sh with
        | none => rfl
        | some s => cases s <;> rfl
      have e2 : (if w = 0 then (4 : UInt64) else if w = 16385 then 4 else if w = 16387 then 4 else w) = (if w = 0 ∨ w = 16385 ∨ w = 16387 then 4 else w) := by
        by_cases a : w = 0 <;> by_cases b : w = 16385 <;> by_cases d : w = 16387 <;> simp [a, b, d]
      rw [e2] at hs ⊢
      generalize (if w = 0 ∨ w = 16385 ∨ w = 16387 then 4 else w) = w at hs ft ⊢
      have s11 : bget H2 11 = st.nx.toUInt64 := R2.nx
      have j4 : (bget H2 4).toNat = st.binds.length := R2.binds.1
      rw [s11] at hs ⊢
      have hl2 := (rep_bounds R2).2.1
      -- status survives backwards through the tail writes
      have z6 : ∀ g : Buf, bget g 0 = 0 → bget (v6 g a st.nx.toUInt64 w) 0 = 0 := by
        intro g hg; unfold v6; split
        · rename_i hc
          have hcN := UInt64.lt_iff_toNat_lt.mp hc; simp only [show d14.toNat = 1024 from rfl] at hcN
          have rc := fun k (hk : k.toNat < 4) => rowCell (bget g 4).toNat hcN k hk
          rw [bget_bset_other _ _ _ _ (by decide)]
          rw [bget_bset_other _ _ _ _ (by have := rc 3 (by decide); simp at this ⊢; omega),
            bget_bset_other _ _ _ _ (by have := rc 2 (by decide); simp at this ⊢; omega),
            bget_bset_other _ _ _ _ (by have := rc 1 (by decide); simp at this ⊢; omega),
            bget_bset_other _ _ _ _ (by have := rc 0 (by decide); simp at this ⊢; omega)]; exact hg
        · clear hs; rw [bget_bset]; split <;> simp_all
      have zb : ∀ (g : Buf) (k v : UInt64), k.toNat ≠ 0 → bget g 0 = 0 → bget (bset g k v) 0 = 0 :=
        fun g k v hk hg => by rw [bget_bset_other _ _ _ _ (by simpa using hk)]; exact hg
      have st4 : bget (v1 (v1 H2 12 st.nx.toUInt64 (bget H2 4)) 1 0 (b01 tl)) 0 ≠ 0 :=
        fun z => hs (ite0 _ _ _ (bget_bset_zero _) (z6 _ (zb _ 11 _ (by decide) (zb _ 31 _ (by decide) z))))
      have R3 := rep_push (.letEnd st.nx st.binds.length) st.nx.toUInt64 (bget H2 4) R2 (by simp [inDefF, Frame.isDefs])
        ⟨rfl, j4⟩ (pushOK st4)
      have R4 := rep_push (.expr 0 (bm tl)) 0 (b01 tl) R3 (by simp [inDefF, Frame.isDefs]) ⟨rfl, b01_toNat tl⟩ st4
      have o1 := v1_ok _ _ _ _ (pushOK st4)
      have o2 := v1_ok _ _ _ _ st4
      obtain ⟨_, a1, _⟩ := v1_agree H2 12 st.nx.toUInt64 (bget H2 4) o1 (by omega)
      obtain ⟨_, a2, _⟩ := v1_agree (v1 H2 12 st.nx.toUInt64 (bget H2 4)) 1 0 (b01 tl) o2
        (by obtain ⟨L, _⟩ := v1_eff H2 12 st.nx.toUInt64 (bget H2 4) o1 (by omega); rw [L]; omega)
      have sh24 : ShTabAgree H2 (v1 (v1 H2 12 st.nx.toUInt64 (bget H2 4)) 1 0 (b01 tl)) :=
        fun i x y => by rw [a2 i x y, a1 i x y]
      have R4' : Rep (v1 (v1 H2 12 st.nx.toUInt64 (bget H2 4)) 1 0 (b01 tl)) ts { st with toks := rest }
          (.expr 0 (bm tl) :: .letEnd st.nx st.binds.length :: fs) := R4
      clear R4
      generalize hH4 : v1 (v1 H2 12 st.nx.toUInt64 (bget H2 4)) 1 0 (b01 tl) = H4 at hs R4' st4 sh24
      have R4 := R4'
      have l4 := (rep_bounds R4).2.1
      have ft4 : ShOpt H4 w (some (ntS top.sh)) := ft.frame sh24
      have eW := v9_cw ft4
      rw [hcw] at eW
      simp only [eW] at hs ⊢
      rw [bget_bset_eq _ _ _ _ rfl (by rw [show (31 : UInt64).toNat = 31 from rfl]; omega)] at hs ⊢
      have R5 := rep_31 R4 (cw top.sh).toUInt64
      have en : st.nx.toUInt64 + (cw top.sh).toUInt64 = (st.nx + cw top.sh).toUInt64 := by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
      rw [en] at hs ⊢
      by_cases ccap : (1048575 : UInt64) < (st.nx + cw top.sh).toUInt64
      · rw [ite_eq_left ccap] at hs; exact absurd (bget_bset_zero _) hs
      rw [ite_eq_right ccap] at hs ⊢
      have hcapN : ¬ 2 ^ 20 ≤ st.nx + cw top.sh := by
        have ht := hc20 top (by rw [evs]; simp)
        intro hle; apply ccap
        rw [UInt64.lt_iff_toNat_lt, show (1048575 : UInt64).toNat = 1048575 from rfl, Nat.toUInt64, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega)]
        omega
      have R6 := rep_set11 R5 (st.nx + cw top.sh)
      have sh6 : ShTabAgree H4 (bset (bset H4 31 (cw top.sh).toUInt64) 11 (st.nx + cw top.sh).toUInt64) :=
        fun i x y => by rw [bget_bset_other _ _ _ _ (by rw [show (11 : UInt64).toNat = 11 from rfl]; omega),
          bget_bset_other _ _ _ _ (by rw [show (31 : UInt64).toNat = 31 from rfl]; omega)]
      have R7 := rep_v6 R6 a st.nx.toUInt64 w x st.nx (some (ntS top.sh)) (nameAt_ts R1.tokens R6.tokens R1.tsLen ea1) rfl (ft4.frame sh6) hs
      refine ⟨[.expr 0 (bm tl), .letEnd st.nx st.binds.length], _, ?_, R7⟩
      simp [stepF, et, evs, hcapN]
  · have n : (bget h1 (d11 + bget h1 3) == 13) = false := by simpa using c13
    simp only [n] at hs; exact absurd (stat0 _ (by omega)) hs

end ParInv
