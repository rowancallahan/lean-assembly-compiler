/- Nano/Ownership/OwnPNode: every well-formed node simulates `OwnSpec.chk`: CALL / PRIM / CONTINUE / BIN, IF, LET, LOOP.
(parts [OwnP14] … [OwnP21]; each part has its own header comment, marked [OwnPn].) -/
import Nano.Ownership.OwnPFrame
import Nano.Ownership.OwnPLoops

/- [OwnP14] CALL, PRIM, CONTINUE and BIN nodes = `OwnSpec.chk`. -/
namespace OwnP
open C OwnSpec ParSpec

/-- an error in one step -/
theorem reach_err1 {W : WCx} {s f v : Buf} {A : AS} {P : SB → Prop} (hS : RS W s A) (h : bget (stp W (s, f, v)).1 1 = 1) :
    Reach W (s, f, v) P := reach_one hS (.inr h)

theorem o31_call {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) (hT : RT W) {i0 : Nat} {as : List Nd}
    {rest : List UInt64} (hi0 : i0 < 2 ^ 64) (hΦ : PairOK W.ids (.call i0 as) A.Φ)
    (hx : W.x.drop A.i = (Nd.call i0 as).ser ++ rest) :
    o31 W.x s f v W.t = if i0 < W.ps.length then
      (o3 (bset (bset s (u 0) (u (A.i + 3))) (u 11) (u 2)) (u 8) (u as.length) (u 3) (u i0) (u 0), (f, v))
      else if i0 = W.ps.length ∧ 0 < A.Φ.length ∧ bget s (u 16) = u 10 ∧ bget s (u 18) = u 1 then
      (o3 (bset (bset s (u 0) (u (A.i + 3))) (u 11) (u 2)) (u 8) (u as.length) (u 5) (u i0) (u 0), (f, v))
      else (o5 s, (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  have h2 := hdr0 hB hx (k := 2) (by simp [Nd.ser])
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons, List.length_append] at hxl
  have hx40 := hB.2.2.2.1; have hcs := len_le_serL as
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  -- in an argument list the call of an identity def is not walked here
  have htop : idc W.ids (.call i0 as) = true → ∃ g, o1 s (u 0) = u g ∧ g < 2 ^ 60 ∧ (g < 6 ∨ g = 10) := by
    intro hid
    rcases List.eq_nil_or_concat A.Φ with h0 | ⟨Φ0, r, h1⟩
    · refine ⟨0, ?_, by omega, .inl (by omega)⟩
      have r4 := (regs hS).2.2.2.1; have r8 := (regs hS).2.2.2.2.2.2.2.1
      simp only [h0, List.length_nil] at r4
      unfold o1; rw [r4]; exact r8
    · rw [List.concat_eq_append] at h1
      obtain ⟨f0, -, -, -, -, -, -, -, hsm⟩ := frame_facts hS hB h1
      exact ⟨r.g, f0, hsm 0 (by omega), (hΦ Φ0 r h1).2 hid⟩
  have hno : i0 < W.ps.length → ((if (((u as.length ^^^ 1) ||| (bget W.t (u 4096 + u i0) ^^^ 1)) == 0) = true then
      (if o1 s (u 0) < u 6 then u 0 else if (o1 s (u 0) == u 10) = true then u 0 else u 1) else u 0) == u 1) = false := by
    intro hc
    rw [id_test hT hc (by omega)]
    cases hid : idc W.ids (.call i0 as) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, hg60, h⟩ := htop hid
      simp only [ite_true, hg, u_lt' (show g < 2 ^ 64 by omega) (show 6 < 2 ^ 64 by omega),
        u_beq (show g < 2 ^ 64 by omega) (show 10 < 2 ^ 64 by omega)]
      rcases h with h | h
      · simp only [h, ite_true]; rfl
      · subst h; rfl
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  have r13 := (regs hS).2.2.2.2.2.2.2.2.2.2
  have r4 := (regs hS).2.2.2.1
  have hnd := hT.2.1
  have hl4 : A.Φ.length ≤ 2 ^ 30 := hB.2.2.2.2.2.1
  simp only [lit] at r0 r4 r13 h0 h1 h2 ⊢
  rw [u_add, show i0.toUInt64 = u i0 from rfl] at h1
  rw [u_add, show as.length.toUInt64 = u as.length from rfl] at h2
  simp only [r0, h0, u_add, h1, h2, r13]
  simp only [show (u 8 == u 1) = false from rfl, show (u 8 == u 2) = false from rfl, show (u 8 == u 3) = false from rfl,
    show (u 8 == u 4) = false from rfl, show (u 8 == u 5) = false from rfl, show (u 8 == u 6) = false from rfl,
    show (u 8 == u 8) = true from rfl, Bool.false_eq_true, ite_false, ite_true, u_lt' hi0 (show W.ps.length < 2 ^ 64 by omega)]
  simp only [r4, u_lt' (show 0 < 2 ^ 64 by omega) (show A.Φ.length < 2 ^ 64 by omega), u_beq hi0 (show W.ps.length < 2 ^ 64 by omega),
    beq_iff_eq, decide_eq_true_eq]
  by_cases hc : i0 < W.ps.length
  · have t := hno hc; simp only [lit, u_add, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at t; simp only [hc, ite_true]; exact ite_eq_right t
  · simp only [hc, ite_false]
    by_cases a1 : i0 = W.ps.length <;> by_cases a2 : 0 < A.Φ.length <;> by_cases a3 : bget s (u 16) = u 10 <;>
      by_cases a4 : bget s (u 18) = u 1 <;> simp [a1, a2, a3, a4]

theorem getElem?_getD' {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) : l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem sim_call {W : WCx} {i0 : Nat} {as : List Nd} (hsim : ∀ c ∈ flat W.ids as, SimOK W c) {A : AS} {s f v : Buf}
    {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es) (hi0 : i0 < 2 ^ 64) (hΦ : PairOK W.ids (.call i0 as) A.Φ)
    (hx : W.x.drop A.i = (Nd.call i0 as).ser ++ rest) : Reach W (s, f, v) (Done W A (.call i0 as)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2; have hT := hSt.2.2.2.1
  have h31 := o31_call hS hB hT (f := f) (v := v) hi0 hΦ hx
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hx1 : W.x.drop (A.i + 3) = serL as ++ rest :=
    drop_hdr (hdr := [8, i0.toUInt64, as.length.toUInt64]) (by simpa [Nd.ser] using hx) rfl
  have hnd := hT.2.1
  have hrs := hT.1
  have e : A.i + (Nd.call i0 as).ser.length = A.i + 3 + (serL as).length := by simp [Nd.ser]; omega
  by_cases hc : i0 < W.ps.length
  rotate_left
  · by_cases hself : i0 = W.ps.length ∧ 0 < A.Φ.length ∧ bget s (u 16) = u 10 ∧ bget s (u 18) = u 1
    rotate_left
    · apply reach_err1 hS
      rw [stp_eq, o30_ph0 hS hp, h31, ite_eq_right hc, ite_eq_right hself]; exact err_o5 (by have := hS.1; omega)
    obtain ⟨hi, hpos, h16, h18⟩ := hself
    rw [ite_eq_right hc, ite_eq_left ⟨hi, hpos, h16, h18⟩] at h31
    -- the self-call is accepted only in the step arm: frame 0 is the LOOP with its zero arm done
    obtain ⟨r0, Φ1, hΦ'⟩ : ∃ r0 Φ1, A.Φ = r0 :: Φ1 := by
      cases h : A.Φ with
      | nil => simp [h] at hpos
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hsm0 := hB.2.2.2.2.2.2.2.2.2.1 r0 (by rw [hΦ']; simp)
    have f0 : bget s (u 16) = u r0.g := by
      have := hS.2.2.2 0 (by rw [hΦ']; simp) 0 (by omega)
      rw [bget_u s (by omega)]; simpa [hΦ', Fr.fld] using this
    have f2 : bget s (u 18) = u r0.c := by
      have := hS.2.2.2 0 (by rw [hΦ']; simp) 2 (by omega)
      rw [bget_u s (by omega)]; simpa [hΦ', Fr.fld] using this
    have hg0 : r0.g = 10 := by
      have := hsm0 0 (by omega); simp only [Fr.fld] at this
      exact (u_inj (by omega) (by omega)).mp (by rw [← f0, h16])
    have hc0 : r0.c = 1 := by
      have := hsm0 2 (by omega); simp only [Fr.fld] at this
      exact (u_inj (by omega) (by omega)).mp (by rw [← f2, h18])
    obtain ⟨kz, hkz⟩ : ∃ kz, W.sR = some kz := by
      cases hsR : W.sR with
      | some kz => exact ⟨kz, rfl⟩
      | none => rw [hsR] at hSI; exact absurd ⟨hg0, hc0⟩ (hSI r0 (by rw [hΦ']; rfl))
    rw [hkz] at hSI
    subst hi
    apply reach_mono (sim_list hsim hSt hp (by rw [hkz]; exact hSI) (δ := 3) (g := 8) (d := 5) (a := W.ps.length)
      (by omega) (by omega) ⟨by simp, by simp, by simp, by simp⟩ h31 hx1 (by omega) (by omega) (by omega) (by omega)
      (fun _ => kz)
      (fun A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have := fin_call5 h1 h2 h3 h4 h5 h6 h8 h9 h10 hSI; exact this))
    intro σ ⟨F', acc, F2, hl, hfin, hσ⟩
    refine ⟨F2, kz, ?_, ?_⟩
    · have hds : dsOf W ⟨8, as.length, 0, 5, 0, 0, W.ps.length, 0⟩ = some (W.K.take W.npw) := by simp [dsOf]
      rw [hds] at hl hfin
      have hps : W.ps[W.ps.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
      have hrs' : W.rs[W.ps.length]? = none := List.getElem?_eq_none (by omega)
      simp only [chk, WCx.oc, hps, hrs', hkz, beq_self_eq_true]
      have hl' : lstA { ps := W.ps, rs := W.rs, K := W.K, npw := W.npw, selfR := some kz, ids := W.ids } as (some (W.K.take W.npw)) A.F [] = some (F', acc) := by rw [← hkz]; exact hl
      rw [hl']; simp only [Option.bind_some]; rw [hfin]; rfl
    · rw [e]; exact hσ
  rw [ite_eq_left hc] at h31
  apply reach_mono (sim_list hsim hSt hp hSI (δ := 3) (g := 8) (d := 3) (a := i0) (by omega) (by omega)
    ⟨by simp, by simp, fun _ => hc, by simp⟩ h31 hx1 (by omega) (by omega) (by omega) (by omega) (fun _ => W.rs.getD i0 [])
    (fun A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      have := fin_call h1 h2 h3 h4 h5 h6 h8 h9 h10; rw [h7] at this; exact this))
  intro σ ⟨F', acc, F2, hl, hfin, hσ⟩
  refine ⟨F2, W.rs.getD i0 [], ?_, ?_⟩
  · have hds : dsOf W ⟨8, as.length, 0, 3, 0, 0, i0, 0⟩ = some (W.ps.getD i0 []) := by simp [dsOf]
    rw [hds] at hl hfin
    simp only [chk, WCx.oc, getElem?_getD' hc [], getElem?_getD' (show i0 < W.rs.length by omega) []]
    have hl' : lstA { ps := W.ps, rs := W.rs, K := W.K, npw := W.npw, selfR := W.sR, ids := W.ids } as (some (W.ps.getD i0 [])) A.F [] = some (F', acc) := hl
    rw [hl']; simp only [Option.bind_some]; rw [hfin]; rfl
  · rw [e]; exact hσ

theorem o31_prim {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {p : Nat} {as : List Nd}
    {rest : List UInt64} (hp64 : p < 2 ^ 64) (hx : W.x.drop A.i = (Nd.prim p as).ser ++ rest) :
    o31 W.x s f v W.t = if 0 < p ∧ p < 14 then
      (o3 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)) (u 9) (o11 (u p)) (u 2) (u p) (u 0), (f, v))
      else (o5 s, (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 h1 ⊢
  rw [u_add, show p.toUInt64 = u p from rfl] at h1
  simp only [r0, h0, u_add, h1]
  simp only [show (u 9 == u 1) = false from rfl, show (u 9 == u 2) = false from rfl, show (u 9 == u 3) = false from rfl,
    show (u 9 == u 4) = false from rfl, show (u 9 == u 5) = false from rfl, show (u 9 == u 6) = false from rfl,
    show (u 9 == u 8) = false from rfl, show (u 9 == u 9) = true from rfl, Bool.false_eq_true, ite_false, ite_true,
    u_lt' (show 0 < 2 ^ 64 by omega) hp64, u_lt' hp64 (show 14 < 2 ^ 64 by omega)]
  by_cases h1 : 0 < p <;> by_cases h2 : p < 14 <;> simp [h1, h2]

/-- prim nodes have the arity of their prim id -/
def primAr (p : Nat) (as : List Nd) : Prop := 1 ≤ p → p ≤ 13 → as.length = (dsP p).length

theorem sim_prim {W : WCx} {p : Nat} {as : List Nd} (hsim : ∀ c ∈ flat W.ids as, SimOK W c) {A : AS} {s f v : Buf}
    {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es) (hp64 : p < 2 ^ 64) (har : primAr p as)
    (hx : W.x.drop A.i = (Nd.prim p as).ser ++ rest) : Reach W (s, f, v) (Done W A (.prim p as)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have h31 := o31_prim hS hB (f := f) (v := v) hp64 hx
  by_cases hc : 0 < p ∧ p < 14
  rotate_left
  · apply reach_err1 hS
    rw [stp_eq, o30_ph0 hS hp, h31, ite_eq_right hc]; exact err_o5 (by have := hS.1; omega)
  rw [ite_eq_left hc, o11_eq hc.2, ← har (by omega) (by omega)] at h31
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hx1 : W.x.drop (A.i + 2) = serL as ++ rest :=
    drop_hdr (hdr := [9, p.toUInt64]) (by simpa [Nd.ser] using hx) rfl
  apply reach_mono (sim_listQ (fun acc => ¬ (p = 10 ∧ strip acc = [0])) hsim hSt hp hSI (δ := 2) (g := 9) (d := 2) (a := p) (by omega) (by omega)
    ⟨by simp, fun _ => hc.2, by simp, by simp⟩ h31 hx1 (by omega) (by omega) (by omega) (by omega) (fun _ => [rk p])
    (fun A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      have := fin_prim h1 h2 h3 h4 h5 h6 (by rw [h7]; exact hc.2) h8 h9 h10; rw [h7] at this; exact this))
  intro σ ⟨F', acc, F2, hl, hfin, hq, hσ⟩
  refine ⟨F2, [rk p], ?_, ?_⟩
  · have hds : dsOf W ⟨9, as.length, 0, 2, 0, 0, p, 0⟩ = some (dsP p) := by simp [dsOf]
    rw [hds] at hl hfin
    have hl' : lstA { ps := W.ps, rs := W.rs, K := W.K, npw := W.npw, selfR := W.sR, ids := W.ids } as (some (dsP p)) A.F [] = some (F', acc) := hl
    simp only [chk, WCx.oc]; rw [hl']; simp only [Option.bind_some, finP]; rw [ite_eq_right hq, hfin]; rfl
  · have e : A.i + (Nd.prim p as).ser.length = A.i + 2 + (serL as).length := by simp [Nd.ser]; omega
    rw [e]; exact hσ

theorem o31_cont {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {e : Nd}
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.cont e).ser ++ rest) :
    o31 W.x s f v W.t = match e with
      | .pair cs => (o3 (bset (bset s (u 0) (u (A.i + 3))) (u 11) (u 2)) (u 11) (u cs.length) (u 4) (u 0) (u 0), (f, v))
      | _ => (o3 (bset (bset s (u 0) (u (A.i + 1))) (u 11) (u 2)) (u 11) (u 1) (u 4) (u 0) (u 0), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by have := ser_pos e; simp [Nd.ser]; omega)
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 h1 ⊢
  rw [u_add] at h1
  simp only [r0, h0, u_add, h1]
  simp only [show (u 11 == u 1) = false from rfl, show (u 11 == u 2) = false from rfl, show (u 11 == u 3) = false from rfl,
    show (u 11 == u 4) = false from rfl, show (u 11 == u 5) = false from rfl, show (u 11 == u 6) = false from rfl,
    show (u 11 == u 8) = false from rfl, show (u 11 == u 9) = false from rfl, show (u 11 == u 10) = false from rfl,
    show (u 11 == u 11) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  cases e
  case pair cs =>
    have h2 := hdr0 hB hx (k := 2) (by simp [Nd.ser])
    simp only [Nd.ser, List.getD_cons_succ, List.getD_cons_zero] at h2 ⊢
    simp only [lit] at h2 ⊢; rw [u_add, show cs.length.toUInt64 = u cs.length from rfl] at h2
    simp only [show (u 6 == u 6) = true from rfl, ite_true, h2]
  all_goals (simp only [Nd.ser, List.getD_cons_zero, lit]; rw [ite_eq_right (by decide)])

theorem o31_cont_np {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {e : Nd} (h : ∀ cs, e ≠ .pair cs)
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.cont e).ser ++ rest) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 1))) (u 11) (u 2)) (u 11) (u 1) (u 4) (u 0) (u 0), (f, v)) := by
  rw [o31_cont hS hB hx]; cases e <;> first | rfl | exact absurd rfl (h _)

theorem sim_cont {W : WCx} {e : Nd} (hsimE : ∀ c ∈ flat W.ids [e], SimOK W c) {A : AS}
    {s f v : Buf} {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es)
    (hx : W.x.drop A.i = (Nd.cont e).ser ++ rest) : Reach W (s, f, v) (Done W A (.cont e)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have h31 := o31_cont hS hB (f := f) (v := v) hx
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons] at hxl
  have hfin : ∀ (A' : AS) (s f v : Buf) (r' : Fr) (acc : List Nat), St W s f v A' → A'.ph = 2 → A'.Φ = A.Φ ++ [r'] →
      r'.ok W → r'.g = 11 → r'.d = 4 → r'.a = 0 → r'.c = r'.n → A'.es = A.es ++ acc → A.es.length = r'.vb →
      Reach W (s, f, v) (fun σ => ∃ F2, fin (dsOf W r') A'.F acc = some (F2, strip acc) ∧
        Fin W A' A.Φ A.es F2 ((fun _ => []) acc) σ) :=
    fun A' s f v r' acc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => fin_cont h1 h2 h3 h4 h5 h8 h9 h10
  have hds : ∀ n, dsOf W ⟨11, n, 0, 4, 0, 0, 0, 0⟩ = some (stD W.K W.npw) := fun n => by simp [dsOf]
  by_cases hpe : ∃ cs, e = .pair cs
  · obtain ⟨cs, rfl⟩ := hpe
    simp only at h31
    have hx1 : W.x.drop (A.i + 3) = serL cs ++ rest :=
      drop_hdr (hdr := [11, 6, cs.length.toUInt64]) (by simpa [Nd.ser] using hx) rfl
    have hcs := len_le_serL cs
    apply reach_mono (sim_list (fun c hc => hsimE c (by simpa [flat] using hc)) hSt hp hSI (δ := 3) (g := 11) (d := 4) (a := 0) (by omega) (by omega)
      ⟨by simp, by simp, by simp, by simp⟩ h31 hx1 (by simp [Nd.ser] at hxl; omega) (by omega) (by omega) (by omega) (fun _ => []) hfin)
    intro σ ⟨F', acc, F2, hl, hfin2, hσ⟩
    refine ⟨F2, [], ?_, ?_⟩
    · rw [hds] at hl hfin2
      have hl' : lstA W.oc [.pair cs] (some (stD W.oc.K W.oc.npw)) A.F [] = some (F', acc) := by
        rw [lstA_pair]; exact Option.bind_eq_some_iff.2 ⟨_, hl, by simp [lstA]⟩
      rw [chk_cont, hl', Option.bind_some, show fin (some (stD W.oc.K W.oc.npw)) F' acc = _ from hfin2]; rfl
    · have e : A.i + (Nd.cont (.pair cs)).ser.length = A.i + 3 + (serL cs).length := by simp [Nd.ser]; omega
      rw [e]; exact hσ
  · have hnp : ∀ cs, e ≠ .pair cs := fun cs h => hpe ⟨cs, h⟩
    have h31' := o31_cont_np hS hB hnp (f := f) (v := v) hx
    have hx1 : W.x.drop (A.i + 1) = serL [e] ++ rest :=
      drop_hdr (hdr := [11]) (by simpa [Nd.ser, serL_cons, serL] using hx) rfl
    have hel : (serL [e]).length = e.ser.length := by simp [serL]
    apply reach_mono (sim_list (cs := [e]) hsimE hSt hp hSI (δ := 1) (g := 11)
      (d := 4) (a := 0) (by omega) (by omega) ⟨by simp, by simp, by simp, by simp⟩ (by simpa using h31') hx1
      (by rw [hel]; omega) (by omega) (by omega) (by omega) (fun _ => []) hfin)
    intro σ ⟨F', acc, F2, hl, hfin2, hσ⟩
    rw [hds] at hl hfin2
    refine ⟨F2, [], ?_, ?_⟩
    · have hl' : lstA W.oc [e] (some (stD W.oc.K W.oc.npw)) A.F [] = some (F', acc) := hl
      rw [chk_cont, hl', Option.bind_some, show fin (some (stD W.oc.K W.oc.npw)) F' acc = _ from hfin2]; rfl
    · have e1 : A.i + (Nd.cont e).ser.length = A.i + 1 + (serL [e]).length := by rw [hel]; simp [Nd.ser]; omega
      rw [e1]; exact hσ

/- [OwnP15] BIN node = `OwnSpec.chk` (its operands as the argument list `[a, b]`). -/
theorem lstF_two {c : OwnSpec.Cx} {a b : Nd} {ds : Option (List Nat)} {F F' : List Bool} {acc : List Nat}
    (h : lstF c [a, b] ds F [] = some (F', acc)) : ∃ a0 b0, chk c a F = some a0 ∧ chk c b a0.1 = some b0 ∧
      okAll ds a0.1 0 a0.2 = true ∧ okAll ds b0.1 a0.2.length b0.2 = true ∧ F' = b0.1 ∧ acc = a0.2 ++ b0.2 := by
  simp only [lstF, Option.bind_eq_some_iff] at h
  obtain ⟨a0, ha, h2⟩ := h
  split at h2
  · rename_i hoka
    simp only [Option.bind_eq_some_iff] at h2
    obtain ⟨b0, hb, h3⟩ := h2
    split at h3
    · rename_i hokb
      simp at h3; obtain ⟨rfl, rfl⟩ := h3
      exact ⟨a0, b0, ha, hb, hoka, by simpa using hokb, rfl, by simp⟩
    · cases h3
  · cases h2

theorem o31_bin {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {op : Nat} {a b : Nd}
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.bin op a b).ser ++ rest) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)) (u 3) (u [a, b].length) (u 1) (u 0) (u 0), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero] at h0
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 ⊢
  simp only [r0, h0, u_add]
  simp only [show (u 3 == u 1) = false from rfl, show (u 3 == u 2) = false from rfl, show (u 3 == u 3) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  rfl

theorem sim_bin {W : WCx} {op : Nat} {a b : Nd} (ha : SimOK W a) (hb : SimOK W b) {A : AS} {s f v : Buf}
    {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es)
    (hx : W.x.drop A.i = (Nd.bin op a b).ser ++ rest) : Reach W (s, f, v) (Done W A (.bin op a b)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have h31 := o31_bin hS hB (f := f) (v := v) hx
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons, List.length_append] at hxl
  have hx1 : W.x.drop (A.i + 2) = serL [a, b] ++ rest :=
    drop_hdr (hdr := [3, op.toUInt64]) (by simpa [Nd.ser, serL_cons, serL] using hx) rfl
  have hel : (serL [a, b]).length = a.ser.length + b.ser.length := by simp [serL]
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp h31 (by omega) (by omega) (by simp) (by omega) (by omega) (by omega))
  intro σ1 h1
  apply reach_trans (lst_sim W [a, b] (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) _ σ1.1 σ1.2.1
    σ1.2.2 rest A.Φ ⟨3, 2, 0, 1, A.es.length, A.es.length, 0, 0⟩ A.es [] h1 rfl rfl hSI ⟨by simp, by simp, by simp, by simp⟩ (by simp)
    (by simp) (by simp) (by simp) rfl hx1)
  intro σ2 ⟨F', acc, r', hl, haf, hn2, hc2, h2⟩
  have hds := after_ds (W := W) haf
  have hok := after_ok (W := W) haf ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨a1, a4, a5, a6, a7⟩ := haf
  apply reach_mono (fin_bin h2 rfl (Φ0 := A.Φ) (r := r') rfl hok (by rw [a1]) (by rw [hc2, hn2]; rfl) (pre := A.es) (acc := acc)
    rfl (by rw [a5]))
  intro σ ⟨F2, hfin2, hσ⟩
  have hds2 : dsOf W ⟨3, 2, 0, 1, A.es.length, A.es.length, 0, 0⟩ = some [0, 0] := by simp [dsOf]
  rw [hds2] at hl; rw [hds, hds2] at hfin2
  unfold Fin at hσ
  obtain ⟨a0, b0, c1, c2, h3, h4, rfl, rfl⟩ := lstF_two hl
  refine ⟨F2, [0], ?_, ?_⟩
  · have h1' : chk W.oc a A.F = some a0 := c1
    have h2' : chk W.oc b a0.1 = some b0 := c2
    simp only [chk, h1', h2', Option.bind_some, two, h3, h4, Bool.and_self, ite_true, hfin2, Option.map_some]
  · have e1 : A.i + (Nd.bin op a b).ser.length = A.i + 2 + (serL [a, b]).length := by rw [hel]; simp [Nd.ser]; omega
    rw [e1]; exact hσ

/- [OwnP16] the IF / LET / LOOP frame steps that are not argument-list steps: plain finish (pop),
IF condition end + flag snapshot, IF after the then-branch (transfer, swap), after the else-branch (transfer, or, join). -/
/-- finish of IF / LET / LOOP: pop, phase 1 -/
theorem ph2_pop {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 4 ∨ r.g = 5 ∨ r.g = 10) (hc : r.c = r.n) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2 { A with Φ := Φ0, ph := 1 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, -, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have g0 := hsm 0 (by omega); simp only [Fr.fld] at g0
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  simp only [lit] at r4 ⊢
  simp only [ph2_done_pre hS hB hΦ hc, ite_false, f0, r4]
  have e : ∀ k : Nat, k < 20 → (u r.g == u k) = decide (r.g = k) := fun k hk => u_beq (by omega) (by omega)
  simp only [e 3 (by omega), e 6 (by omega), e 8 (by omega), e 9 (by omega), e 11 (by omega)]
  have : ¬ r.g = 3 ∧ ¬ r.g = 6 ∧ ¬ r.g = 8 ∧ ¬ r.g = 9 ∧ ¬ r.g = 11 := by omega
  simp only [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, decide_false, Bool.false_eq_true, ite_false]
  left
  exact ⟨rs_pop hS hB hΦ, hF, hV, hT, bnd_pop hB hΦ⟩

theorem bnd_gen {W : WCx} {A A' : AS} (hB : Bnd W A) (hi : A'.i = A.i) (hΦ : A'.Φ.length ≤ 2 ^ 30)
    (hsn : A'.sn.length ≤ 2 ^ 30) (hes : A'.es.length ≤ 2 ^ 24) (he : ∀ e ∈ A'.es, e < 2 ^ 30) (hr : ∀ r ∈ A'.Φ, r.small)
    (hph : A'.ph < 3) : Bnd W A' := by
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := hB
  exact ⟨b1, b2, b3, b4, by rw [hi]; exact b5, hΦ, hsn, hes, he, hr, hph⟩

/-- IF after its condition operands: `fin [0, 0]`, pop the operand entries, snapshot the flags, then-branch next -/
theorem ph2_if_cond {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hr : r.ok W) (hg : r.g = 4) (hd : r.d = 1) (hc : r.c = 2) (hn : r.n = 4) {pre acc : List Nat}
    (hes : A.es = pre ++ acc) (hpre : pre.length = r.vb) :
    Reach W (s, f, v) (fun σ => ∃ F2, fin (some [0, 0]) A.F acc = some (F2, strip acc) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := F2, es := pre, sn := A.sn ++ [F2], Φ := Φ0 ++ [Fr.set (Fr.set r 5 r.vb) 7 A.sn.length], ph := 0 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, f1, f2, -, f4, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + acc.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hsnb := hB.2.2.2.2.2.2.1
  have hns := hB.1
  have hdrop : A.es.drop r.vb = acc := by rw [hes, ← hpre]; simp
  have hds : dsOf W r = some [0, 0] := by simp [dsOf, hd]
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r4 := (regs hS).2.2.2.1
  have r6 := (regs hS).2.2.2.2.2.1
  simp only [lit] at r4 r6 ⊢
  simp only [f0, f1, f2, hg, hc, hn, r6, show (u 2 < u 4) = True from by rw [u_lt' (by omega) (by omega)]; simp, ite_true,
    show (u 4 == u 4) = true from rfl, show (u 2 == u 2) = true from rfl]
  rcases o29_ok hr hΦ hS hF hV hT hB (by omega) with ⟨F2, f', hfin, ho29, hF2⟩ | herr
  · rw [ho29]; simp only [f4]
    have r10 := (regs hS).2.2.2.2.2.2.2.2.1
    simp only [lit] at r10; rw [r10]
    by_cases hj : A.sn.length < 2 ^ 30
    · simp only [u_lt' (show A.sn.length < 2 ^ 64 by omega) (show 1073741824 < 2 ^ 64 by omega),
        show A.sn.length < 1073741824 by omega, ite_true, u_mul, u_add]
      left
      refine ⟨F2, by rw [hds, hdrop] at hfin; exact hfin, ?_⟩
      have hS1 : RS W (bset s (u 7) (u r.vb)) { A with F := F2, es := pre } := by
        have := rs_es hS pre; rw [hpre] at this; exact rs_congr this rfl rfl rfl rfl rfl
      have hS2 : RS W (bset (bset s (u 7) (u r.vb)) (u 10) (u (A.sn.length + 1)))
          { A with F := F2, es := pre, sn := A.sn ++ [F2] } :=
        rs_set hS1 (r := 10) (by omega) _ (by simp [regL, hpre]) rfl
      have hS3 : RS W (bset (bset (bset s (u 7) (u r.vb)) (u 10) (u (A.sn.length + 1))) (u 11) (u 0))
          { A with F := F2, es := pre, sn := A.sn ++ [F2], ph := 0 } :=
        rs_set hS2 (r := 11) (by omega) _ (by simp [regL, hpre]) rfl
      have hb30 : ({ A with F := F2, es := pre, sn := A.sn ++ [F2], ph := 0 } : AS).Φ.length ≤ 2 ^ 30 := hB.2.2.2.2.2.1
      have hS4 := o2_eq hS3 (Φ0 := Φ0) (r := r) hΦ hb30 (k := 5) (by omega) r.vb
      have hS5 := o2_eq hS4 (Φ0 := Φ0) (r := r.set 5 r.vb) rfl (by simpa [hΦ] using hb30) (k := 7) (by omega) A.sn.length
      have hF3 := rf_snap (A := { A with F := F2 }) hF2 hB
      rw [hN] at hF3
      have hsm5 := small_set hsm (k := 5) (by omega) (show r.vb < 2 ^ 60 by have := hsm 4 (by omega); simpa [Fr.fld] using this)
      have hsm7 := small_set hsm5 (k := 7) (by omega) (show A.sn.length < 2 ^ 60 by omega)
      refine ⟨hS5, hF3, rv_prefix (A := { A with F := F2 }) hV hes, hT, ?_⟩
      have hΦl : A.Φ.length = Φ0.length + 1 := by rw [hΦ]; simp
      have hb6 := hB.2.2.2.2.2.1
      have hesl2 := hB.2.2.2.2.2.2.2.1
      refine bnd_gen hB rfl ?_ ?_ ?_ ?_ ?_ ?_
      · simp; omega
      · simp; omega
      · simp; omega
      · intro e he; exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
        · simp at h; subst h; exact hsm7
      · show 0 < 3; omega
    · simp only [u_lt' (show A.sn.length < 2 ^ 64 by omega) (show 1073741824 < 2 ^ 64 by omega),
        show ¬ A.sn.length < 1073741824 by omega, ite_false]
      right; exact err_o5 (by have := hS.1; omega)
  · right
    have hl := o29_len s f v W.t
    generalize o29 s f v W.t = z at herr hl
    obtain ⟨s1, f1⟩ := z
    simp only at herr hl ⊢
    split
    · exact o2_err (o2_err (err_bset (by decide) (err_bset (by decide) (err_bset (by decide) herr))) (by omega) (by omega) _)
        (by omega) (by omega) _
    · exact err_o5 (by have := hS.1; omega)

theorem trK_len {r : Nat} (r02 : r = 0 ∨ r = 2) : ∀ (F F1 : List Bool) (es ks : List Nat), trK r F es = some (F1, ks) → ks.length = es.length ∧ ∀ k ∈ ks, k ≤ 1 ∨ k = r
  | F, F1, [], ks, h => by simp [trK] at h; obtain ⟨-, rfl⟩ := h; simp
  | F, F1, e :: es, ks, h => by
    simp only [trK] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨F2, ks2⟩, h1, h2⟩ := h; simp at h2; obtain ⟨rfl, rfl⟩ := h2
        have := trK_len r02 F _ es ks2 h1; refine ⟨by simp [this.1], fun k hk => ?_⟩
        simp at hk; rcases hk with rfl | hk
        · omega
        · exact this.2 k hk
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨F2, ks2⟩, h1, h2⟩ := h; simp at h2; obtain ⟨rfl, rfl⟩ := h2
        have := trK_len r02 F _ es ks2 h1; refine ⟨by simp [this.1], fun k hk => ?_⟩
        simp at hk; rcases hk with rfl | hk
        · omega
        · exact this.2 k hk
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨F3, -, ⟨F2, ks2⟩, h1, h2⟩ := h; simp at h2; obtain ⟨rfl, rfl⟩ := h2
          have := trK_len r02 F3 _ es ks2 h1; refine ⟨by simp [this.1], fun k hk => ?_⟩
          simp at hk; rcases hk with rfl | hk
          · omega
          · exact this.2 k hk
        · split at h
          · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨F2, ks2⟩, h1, h2⟩ := h; simp at h2; obtain ⟨rfl, rfl⟩ := h2
            have := trK_len r02 F _ es ks2 h1; refine ⟨by simp [this.1], fun k hk => ?_⟩
            simp at hk; rcases hk with rfl | hk
            · omega
            · exact this.2 k hk
          · cases h

theorem tr_len' (F F1 : List Bool) (es ks : List Nat) (h : tr F es = some (F1, ks)) :
    ks.length = es.length ∧ ∀ k ∈ ks, k ≤ 1 := by
  obtain ⟨a, b⟩ := trK_len (.inl rfl) F F1 es ks h
  exact ⟨a, fun k hk => by have := b k hk; omega⟩

/-- IF after its then-branch: transfer its entries, swap the flags with the snapshot (else-branch from the same flags) -/
theorem ph1_if_then {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 4) (hc : r.c = 2) {sn0 : List (List Bool)} {S : List Bool}
    (hsn : A.sn = sn0 ++ [S]) (hb : r.b = sn0.length) {pre et : List Nat} (hes : A.es = pre ++ et)
    (hpre : pre.length = r.vc) :
    Reach W (s, f, v) (fun σ => ∃ Ft kt, tr A.F et = some (Ft, kt) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := S, es := pre ++ kt, sn := sn0 ++ [Ft], Φ := Φ0 ++ [Fr.set (Fr.set r 6 A.es.length) 2 3], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, -, f5, -, f7, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + et.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hns := hB.1
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r6 := (regs hS).2.2.2.2.2.1
  simp only [lit] at r7 r6 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7, r6, hg, hc,
    show (u 4 == u 4) = true from rfl, ite_true, show (u 2 < u 2) = False from by rw [u_lt' (by omega) (by omega)]; simp,
    ite_false, show (u 2 == u 2) = true from rfl]
  rcases o15_ok (.inl rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨Ft, kt, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only
    have hdrop : A.es.drop r.vc = et := by rw [hes, ← hpre]; simp
    have htake : A.es.take r.vc = pre := by rw [hes, ← hpre]; simp
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := tr_len' _ _ _ _ htr
    rw [f7, hb]
    left
    refine ⟨Ft, kt, htr, ?_⟩
    simp only [u_mul, u_add]
    have hb30 := hB.2.2.2.2.2.1
    have hS0 : RS W s { A with F := Ft, es := pre ++ kt } := rs_congr hS rfl rfl (by simp [hesl, hkl]) rfl rfl
    have hS1 : RS W (bset s (u 11) (u 2)) { A with F := Ft, es := pre ++ kt, ph := 2 } :=
      rs_set hS0 (r := 11) (by omega) _ (by simp [regL]) rfl
    have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hb30 (k := 6) (by omega) A.es.length
    have hS3 := o2_eq hS2 (Φ0 := Φ0) (r := r.set 6 A.es.length) rfl (by simpa [hΦ] using hb30) (k := 2) (by omega) 3
    have hF2 := rf_swap (A := { A with F := Ft }) hF1 hB hsn
    rw [hN] at hF2
    have hsm6 := small_set hsm (k := 6) (by omega) (show A.es.length < 2 ^ 60 by omega)
    have hsm2 := small_set hsm6 (k := 2) (by omega) (show 3 < 2 ^ 60 by omega)
    refine ⟨rs_congr hS3 rfl rfl rfl (by simp [hsn]) rfl, hF2, hV1, hT, ?_⟩
    have hΦl : A.Φ.length = Φ0.length + 1 := by rw [hΦ]; simp
    refine bnd_gen hB rfl ?_ ?_ ?_ ?_ ?_ ?_
    · simp; omega
    · simp; have := hB.2.2.2.2.2.2.1; rw [hsn] at this; simp at this; omega
    · simp; omega
    · intro e he; simp at he; rcases he with he | he
      · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · have := hkv e he; omega
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
      · simp at h; subst h; exact hsm2
    · show 2 < 3; omega
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 0) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    exact o2_err (o2_err (err_bset (by decide) herr) (by omega) (by omega) _) (by omega) (by omega) _

/- [OwnP17] IF after its else-branch (transfer, or the flags with the snapshot, join the values). -/
theorem err_set1' {s : Buf} (h : bget s 1 = 1) : bget (bset s 1 1) 1 = 1 := by
  simp only [bget, bset] at h ⊢; rw [show (1 : UInt64).toNat = 1 from rfl] at h ⊢; rw [BufL.getD_set]; split <;> simp_all

theorem o28_err {s v : Buf} {a m b : UInt64} (h : bget s 1 = 1) : bget (o28 s v a m b).1 1 = 1 := by
  unfold o28; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  split
  · exact h
  · split
    · exact h
    · split
      · exact err_bset (by decide) h
      · split
        · exact err_bset (by decide) (err_set1' h)
        · exact err_bset (by decide) h

theorem ph1_if_else {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 4) (hc : r.c = 3) {sn0 : List (List Bool)} {S : List Bool}
    (hsn : A.sn = sn0 ++ [S]) (hb : r.b = sn0.length) {pre kt ee : List Nat} (hes : A.es = pre ++ kt ++ ee)
    (hvb : pre.length = r.vb) (ha : pre.length + kt.length = r.a) (hvc : pre.length + kt.length = r.vc) :
    Reach W (s, f, v) (fun σ => ∃ Fe ke k, tr A.F ee = some (Fe, ke) ∧ join kt ke = some k ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := List.zipWith (· || ·) Fe S, es := pre ++ k, sn := sn0, Φ := Φ0 ++ [Fr.set r 2 4], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, f4, f5, f6, f7, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + kt.length + ee.length := by rw [hes]; simp; omega
  have hesb := hB.2.2.2.2.2.2.2.1
  have hns := hB.1
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r6 := (regs hS).2.2.2.2.2.1
  simp only [lit] at r7 r6 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7, r6, hg, hc,
    show (u 4 == u 4) = true from rfl, ite_true, show (u 3 < u 2) = False from by rw [u_lt' (by omega) (by omega)]; simp,
    ite_false, show (u 3 == u 2) = false from rfl]
  rcases o15_ok (.inl rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨Fe, ke, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only [f4, f6, f7, hb]
    have hdrop : A.es.drop r.vc = ee := by rw [hes, ← hvc, ← List.length_append, List.drop_left]
    have htake : A.es.take r.vc = pre ++ kt := by rw [hes, ← hvc, ← List.length_append, List.take_left]
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := tr_len' _ _ _ _ htr
    have hS0 : RS W s { A with F := Fe, es := pre ++ kt ++ ke } := rs_congr hS rfl rfl (by simp [hesl, hkl]; omega) rfl rfl
    have hS1 : RS W (bset s (u 10) (u sn0.length)) { A with F := Fe, es := pre ++ kt ++ ke, sn := sn0 } :=
      rs_set hS0 (r := 10) (by omega) _ (by simp [regL]) rfl
    have hB1 : Bnd W { A with F := Fe, es := pre ++ kt ++ ke, sn := sn0 } := by
      refine bnd_gen hB rfl hB.2.2.2.2.2.1 ?_ ?_ ?_ hB.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2
      · have := hB.2.2.2.2.2.2.1; rw [hsn] at this; simp at this; simp; omega
      · simp; omega
      · intro e he; simp at he; rcases he with he | he | he
        · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
        · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
        · have := hkv e he; omega
    have hV1' : RV v' { A with F := Fe, es := pre ++ kt ++ ke, sn := sn0 } := hV1
    have hlen : A.es.length = ({ A with F := Fe, es := pre ++ kt ++ ke, sn := sn0 } : AS).es.length := by
      simp [hesl, hkl]; omega
    simp only [u_mul, u_add, ← ha, ← hvb]
    rw [hlen]
    rcases o28_ok hS1 hV1' hB1 (pre := pre) (t := kt) (e := ke) rfl with ⟨k, s', v'', hj, ho28, hS2, hV2, hB2⟩ | herr
    · rw [ho28]; left; refine ⟨Fe, ke, k, htr, hj, ?_⟩
      have hS3 := rs_set hS2 (A' := { A with F := Fe, es := pre ++ k, sn := sn0, ph := 2 }) (r := 11) (by omega) (u 2)
        (by simp [regL]) rfl
      have hS4 := o2_eq hS3 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 2) (by omega) 4
      have hF2 := rf_or (A := { A with F := Fe }) hF1 hB hsn
      rw [hN] at hF2
      have hsm2 := small_set hsm (k := 2) (by omega) (show 4 < 2 ^ 60 by omega)
      refine ⟨hS4, hF2, hV2, hT, ?_⟩
      refine bnd_gen hB2 rfl ?_ hB2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.2.1 ?_ (show 2 < 3 by omega)
      · have := hB.2.2.2.2.2.1; rw [hΦ] at this; simp at this; simp; omega
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
        · simp at h; subst h; exact hsm2
    · right; exact o2_err (err_bset (by decide) herr) (by omega) (by omega) _
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 0) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    exact o2_err (err_bset (by decide) (o28_err (err_bset (by decide) herr))) (by omega) (by omega) _

/- [OwnP18] IF node = `OwnSpec.chk`. -/
theorem o31_ite {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {c : Nat} {a b t e : Nd}
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.ite c a b t e).ser ++ rest) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 2))) (u 11) (u 2)) (u 4) (u 4) (u 1) (u 0) (u 0), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero] at h0
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 ⊢
  simp only [r0, h0, u_add]
  simp only [show (u 4 == u 1) = false from rfl, show (u 4 == u 2) = false from rfl, show (u 4 == u 3) = false from rfl,
    show (u 4 == u 4) = true from rfl, Bool.false_eq_true, ite_false, ite_true]

theorem orF_comm (a b : List Bool) : orF a b = List.zipWith (· || ·) b a := by
  unfold orF; rw [List.zipWith_comm]; congr; funext x y; exact Bool.or_comm y x

theorem sim_ite {W : WCx} {c : Nat} {a b t e : Nd} (ha : SimOK W a) (hb : SimOK W b) (ht : SimOK W t) (he : SimOK W e)
    {A : AS} {s f v : Buf} {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es)
    (hx : W.x.drop A.i = (Nd.ite c a b t e).ser ++ rest) : Reach W (s, f, v) (Done W A (.ite c a b t e)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons, List.length_append] at hxl
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  -- push
  apply reach_trans (push_step hSt hp (o31_ite hS hB (f := f) (v := v) hx) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega))
  intro σ1 h1
  -- the condition operands
  have hx1 : W.x.drop (A.i + 2) = serL [a, b] ++ (t.ser ++ e.ser ++ rest) :=
    drop_hdr (hdr := [4, c.toUInt64]) (by simpa [Nd.ser, serL_cons, serL] using hx) rfl
  apply reach_trans (lst_sim W [a, b] (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) _ σ1.1 σ1.2.1
    σ1.2.2 _ A.Φ ⟨4, 4, 0, 1, A.es.length, A.es.length, 0, 0⟩ A.es [] h1 rfl rfl hSI ⟨by simp, by simp, by simp, by simp⟩ (by simp)
    (by simp) (by simp) (by simp) rfl hx1)
  intro σ2 ⟨F', acc, r1, hl, ⟨a1, a4, a5, a6, a7⟩, a2, hc1, h2⟩
  simp only at a1 a2 a4 a5 a6 a7 hc1
  -- condition end, snapshot
  apply reach_trans (ph2_if_cond h2 rfl (Φ0 := A.Φ) (r := r1) rfl ⟨by omega, by omega, by omega⟩ a1 a4 (by simpa using hc1)
    a2 (pre := A.es) (acc := acc) rfl (by rw [a5]))
  intro σ3 ⟨F2, hfin, h3⟩
  have hab : (serL [a, b]).length = a.ser.length + b.ser.length := by simp [serL]
  -- then-branch
  have hxt : W.x.drop (A.i + 2 + (serL [a, b]).length) = t.ser ++ (e.ser ++ rest) := by
    rw [← List.drop_drop, hx1, List.drop_left]; simp
  apply reach_trans (ht _ σ3.1 σ3.2.1 σ3.2.2 (e.ser ++ rest) h3 rfl (by simp)
    (pairOK_snoc _ (.inl ⟨by simp [Fr.set, a1], fun h => by simp [Fr.set, a1] at h⟩)) (SI_snoc hSI ⟨_, rfl, by simp [Fr.set, a1]⟩ ⟨[], by simp⟩) hxt)
  intro σ4 ⟨Ft0, et, hct, h4⟩
  apply reach_trans (ph1_if_then h4 rfl (Φ0 := A.Φ) (r := (r1.set 5 r1.vb).set 7 A.sn.length) rfl (by simp [Fr.set, a1])
    (by simp [Fr.set, hc1]) (sn0 := A.sn) (S := F2) rfl (by simp [Fr.set]) (pre := A.es) (et := et) rfl
    (by simp [Fr.set, a5]))
  intro σ5 ⟨Ft, kt, htr, h5⟩
  have hkl := (tr_len' _ _ _ _ htr).1
  -- else-branch
  apply reach_trans (ph2_next h5 rfl (Φ0 := A.Φ) (r := (((r1.set 5 r1.vb).set 7 A.sn.length).set 6
    (A.es ++ et).length).set 2 3) rfl (by simp [Fr.set, a2]) (by simp [Fr.set, a1]) (by simp [Fr.set]))
  intro σ6 h6
  have hxe : W.x.drop (A.i + 2 + (serL [a, b]).length + t.ser.length) = e.ser ++ rest := by
    rw [← List.drop_drop, hxt, List.drop_left]
  apply reach_trans (he _ σ6.1 σ6.2.1 σ6.2.2 rest h6 rfl (by simp)
    (pairOK_snoc _ (.inl ⟨by simp [Fr.set, a1], fun h => by simp [Fr.set, a1] at h⟩)) (SI_snoc hSI ⟨_, rfl, by simp [Fr.set, a1]⟩ ⟨kt, by simp⟩) hxe)
  intro σ7 ⟨Fe0, ee, hce, h7⟩
  apply reach_trans (ph1_if_else h7 rfl (Φ0 := A.Φ) (r := ((((r1.set 5 r1.vb).set 7 A.sn.length).set 6
    (A.es ++ et).length).set 2 3).set 5 (A.es ++ kt).length) rfl (by simp [Fr.set, a1]) (by simp [Fr.set])
    (sn0 := A.sn) (S := Ft) rfl (by simp [Fr.set]) (pre := A.es) (kt := kt) (ee := ee) (by simp) (by simp [Fr.set, a5])
    (by simp [Fr.set]; omega) (by simp [Fr.set]))
  intro σ8 ⟨Fe, ke, k, htre, hj, h8⟩
  apply reach_mono (ph2_pop h8 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set, a1]) (by simp [Fr.set, a2]))
  intro σ9 h9
  refine ⟨orF Ft Fe, k, ?_, ?_⟩
  · have hds : dsOf W ⟨4, 4, 0, 1, A.es.length, A.es.length, 0, 0⟩ = some [0, 0] := by simp [dsOf]
    rw [hds] at hl
    obtain ⟨a0, b0, h1', h2', h3', h4', rfl, rfl⟩ := lstF_two hl
    have hct' : chk W.oc t F2 = some (Ft0, et) := hct
    have hce' : chk W.oc e F2 = some (Fe0, ee) := hce
    have htwo : two a0 b0 = some (F2, strip (a0.2 ++ b0.2)) := by
      simp only [two, h3', h4', Bool.and_self, ite_true]; exact hfin
    simp only [chk, h1', h2', Option.bind_some, htwo, hct', htr, hce', htre, hj, Option.map_some]
  · rw [orF_comm]
    have e1 : A.i + (Nd.ite c a b t e).ser.length = A.i + 2 + (serL [a, b]).length + t.ser.length + e.ser.length := by
      rw [hab]; simp [Nd.ser]; omega
    rw [e1]; exact h9

/- [OwnP19] LET frame steps (after the value: transfer + slot check; after the body: transfer) and the
LOOP arm steps (transfer, join). -/
/-- LET (or LOOP arm 2 / IF analogue) after the body: transfer its entries, done := c + 1, phase 2 -/
theorem ph1_let_body {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 5) (hc : r.c = 1) {pre eb : List Nat} (hes : A.es = pre ++ eb)
    (hpre : pre.length = r.vc) :
    Reach W (s, f, v) (fun σ => ∃ F' kb, tr A.F eb = some (F', kb) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := F', es := pre ++ kb, Φ := Φ0 ++ [Fr.set r 2 2], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, -, f5, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + eb.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  simp only [lit] at r7 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7, hg, hc,
    show (u 5 == u 4) = false from rfl, show (u 5 == u 5) = true from rfl, ite_true, show (u 1 == u 0) = false from rfl]
  rcases o15_ok (.inl rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨F', kb, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only
    have hdrop : A.es.drop r.vc = eb := by rw [hes, ← hpre]; simp
    have htake : A.es.take r.vc = pre := by rw [hes, ← hpre]; simp
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := tr_len' _ _ _ _ htr
    left; refine ⟨F', kb, htr, ?_⟩
    have hS0 : RS W s { A with F := F', es := pre ++ kb } := rs_congr hS rfl rfl (by simp [hesl, hkl]) rfl rfl
    have hS1 : RS W (bset s (u 11) (u 2)) { A with F := F', es := pre ++ kb, ph := 2 } :=
      rs_set hS0 (r := 11) (by omega) _ (by simp [regL]) rfl
    have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 2) (by omega) 2
    have hsm2 := small_set hsm (k := 2) (by omega) (show 2 < 2 ^ 60 by omega)
    refine ⟨hS2, hF1, hV1, hT, ?_⟩
    refine bnd_gen hB rfl ?_ hB.2.2.2.2.2.2.1 ?_ ?_ ?_ (show 2 < 3 by omega)
    · have := hB.2.2.2.2.2.1; rw [hΦ] at this; simp at this; simp; omega
    · simp; omega
    · intro e he; simp at he; rcases he with he | he
      · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · have := hkv e he; omega
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
      · simp at h; subst h; exact hsm2
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 0) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    exact o2_err (err_bset (by decide) herr) (by omega) (by omega) _

theorem err_o5' {s : Buf} (h : bget s 1 = 1) : bget (o5 s) 1 = 1 := err_bset (by decide) (err_set1' h)

theorem o26_err (v : Buf) (x w a : UInt64) : ∀ (n : Nat) (s f : Buf) (j : UInt64), bget s 1 = 1 →
    bget (o26 n s f v x j w a).1 1 = 1 := by
  intro n; induction n with
  | zero => intro s f j h; simp only [o26]; exact err_o5' h
  | succ n ih =>
    intro s f j h; rw [o26]
    split
    · split
      · split
        · exact ih _ _ _ h
        · exact err_set1' h
      · exact err_set1' h
    · exact h

theorem take_drop_eq {K kv : List Nat} {s0 w0 : Nat} (hl : kv.length = w0) (hsw : s0 + w0 ≤ K.length)
    (h : ∀ i, i < w0 → kv.getD i 0 = K.getD (s0 + i) 0) : kv = (K.drop s0).take w0 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < w0
  · have := h i hi
    simp only [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_eq_getElem (by omega)] at this ⊢
    rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at *
    simp at this ⊢; exact this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- LET after its value: transfer, the slots `[s0, s0 + w0)` take the value (kinds = K, slots live), values popped -/
theorem ph1_let_val {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 5) (hc : r.c = 0) {pre ev : List Nat} (hes : A.es = pre ++ ev)
    (hpre : pre.length = r.vc) (hs0 : r.a < 2 ^ 20) (hw0 : r.b < 2 ^ 20) :
    Reach W (s, f, v) (fun σ => ∃ F2 kv, trR A.F ev = some (F2, kv) ∧ W.npw ≤ r.a ∧ r.a + r.b ≤ W.K.length ∧
      kv = (W.K.drop r.a).take r.b ∧ notDeadR F2 r.a r.b = true ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := F2, es := pre, Φ := Φ0 ++ [Fr.set r 2 1], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, -, f5, f6, f7, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + ev.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  have hns := hB.1
  have hnsK : W.ns = W.K.length := rfl
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r6 := (regs hS).2.2.2.2.2.1
  have r2 := (regs hS).2.2.1
  have r8 := (regs hS).2.2.2.2.2.2.2.1
  simp only [lit] at r7 r6 r2 r8 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, f6, f7, r7, r6, r2, r8, hg, hc,
    show (u 5 == u 4) = false from rfl, show (u 5 == u 5) = true from rfl, ite_true, show (u 0 == u 0) = true from rfl,
    show (u 0 == u 1) = false from rfl]
  rcases o15_ok (.inr rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨F2, kv, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only
    have hdrop : A.es.drop r.vc = ev := by rw [hes, ← hpre]; simp
    have htake : A.es.take r.vc = pre := by rw [hes, ← hpre]; simp
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := trK_len (.inr rfl) _ _ _ _ htr
    have hnpw := hB.2.1
    simp only [u_lt' (show r.a < 2 ^ 64 by omega) (show W.npw < 2 ^ 64 by omega), u_add,
      u_lt' (show W.ns < 2 ^ 64 by omega) (show r.a + r.b < 2 ^ 64 by omega), OwnP.u_sub (show r.vc ≤ A.es.length by omega)
      (show A.es.length < 2 ^ 64 by omega), u_beq (show A.es.length - r.vc < 2 ^ 64 by omega) (show r.b < 2 ^ 64 by omega)]
    have e0 : bget (bset s (u 1) (u 1)) 1 = 1 := err_set1 (by have := hS.1; omega)
    have errk : ∀ x y z : UInt64, bget (o2 (bset (bset (bset s (u 1) (u 1)) (u 7) x) (u 11) y) (u 2) z) 1 = 1 := by
      intro x y z
      have e1 : bget (bset (bset (bset s (u 1) (u 1)) (u 7) x) (u 11) y) 1 = 1 :=
        err_bset (by decide) (err_bset (by decide) e0)
      exact o2_err e1 (k := 2) (by omega) (by omega) z
    by_cases c1 : r.a < W.npw
    · simp only [c1, ite_true]
      right; exact errk _ _ _
    by_cases c2 : W.ns < r.a + r.b
    · simp only [c1, c2, ite_true, ite_false]
      right; exact errk _ _ _
    by_cases c3 : A.es.length - r.vc = r.b
    rotate_left
    · simp only [c1, c2, c3, decide_false, ite_false, Bool.false_eq_true]
      right; exact errk _ _ _
    simp only [c1, c2, c3, decide_true, ite_false, ite_true]
    have hkb : kv.length = r.b := by omega
    have hS0 : RS W s { A with F := F2, es := pre ++ kv } := rs_congr hS rfl rfl (by simp [hesl, hkl]) rfl rfl
    have hB0 : Bnd W { A with F := F2, es := pre ++ kv } := by
      refine bnd_gen hB rfl hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.1 (by simp; omega) ?_ hB.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2
      intro e he; simp at he; rcases he with he | he
      · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · have := hkv e he; omega
    have h26 := o26_ok hS0 hF1 hV1 hB0 (pre := pre) (kv := kv) rfl (x := r.a) (by omega) N 0 (by omega)
    rw [← hkb, ← hpre]
    rcases h26 with ⟨h1, h2⟩ | herr
    · rw [h1]; left
      refine ⟨F2, kv, htr, by omega, by omega, take_drop_eq rfl (by omega) (fun i hi => (h2 i (by omega) (by omega)).1),
        (notDeadR_iff F2 r.a kv.length).mpr (fun i hi => (h2 i (by omega) (by omega)).2), ?_⟩
      have hS1 : RS W (bset s (u 7) (u pre.length)) { A with F := F2, es := pre } := by
        have := rs_es hS pre; exact rs_congr this rfl rfl rfl rfl rfl
      have hS2 : RS W (bset (bset s (u 7) (u pre.length)) (u 11) (u 2)) { A with F := F2, es := pre, ph := 2 } :=
        rs_set hS1 (r := 11) (by omega) _ (by simp [regL]) rfl
      have hS3 := o2_eq hS2 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 2) (by omega) 1
      have hsm2 := small_set hsm (k := 2) (by omega) (show 1 < 2 ^ 60 by omega)
      refine ⟨hS3, hF1, rv_prefix (A := { A with F := F2, es := pre ++ kv }) hV1 rfl, hT, ?_⟩
      refine bnd_gen hB rfl ?_ hB.2.2.2.2.2.2.1 ?_ ?_ ?_ (show 2 < 3 by omega)
      · have := hB.2.2.2.2.2.1; rw [hΦ] at this; simp at this; simp; omega
      · simp; omega
      · intro e he; exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
        · simp at h; subst h; exact hsm2
    · right
      revert herr; generalize o26 N s f' v' (u r.a) (u 0) (u kv.length) (u pre.length) = z; obtain ⟨s2, f2⟩ := z
      intro herr; simp only at herr ⊢
      exact o2_err (err_bset (by decide) (err_bset (by decide) herr)) (by omega) (by omega) _
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 2) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    repeat' split
    all_goals (refine o2_err ?_ (k := 2) (by omega) (by omega) _
               refine err_bset (by decide) ?_; refine err_bset (by decide) ?_
               first | exact o26_err _ _ _ _ _ _ _ _ herr | exact err_set1' herr | exact herr)

/- [OwnP20] LET node = `OwnSpec.chk`. -/
theorem o31_let {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) {sl w : Nat} {a b : Nd}
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.letE sl w a b).ser ++ rest) (hs : sl < 2 ^ 20) (hw : w < 2 ^ 20) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 3))) (u 11) (u 2)) (u 5) (u 2) (u 0) (u sl) (u w), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  have h1 := hdr0 hB hx (k := 1) (by simp [Nd.ser])
  have h2 := hdr0 hB hx (k := 2) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 h1 h2 ⊢
  rw [u_add, show sl.toUInt64 = u sl from rfl] at h1
  rw [u_add, show w.toUInt64 = u w from rfl] at h2
  simp only [r0, h0, u_add, h1, h2]
  simp only [show (u 5 == u 1) = false from rfl, show (u 5 == u 2) = false from rfl, show (u 5 == u 3) = false from rfl,
    show (u 5 == u 4) = false from rfl, show (u 5 == u 5) = true from rfl, Bool.false_eq_true, ite_false, ite_true,
    u_lt' (show 1048575 < 2 ^ 64 by omega) (show sl < 2 ^ 64 by omega),
    u_lt' (show 1048575 < 2 ^ 64 by omega) (show w < 2 ^ 64 by omega),
    show ¬ 1048575 < sl by omega, show ¬ 1048575 < w by omega]

theorem sim_let {W : WCx} {sl w : Nat} {a b : Nd} (ha : SimOK W a)
    (ha' : ∀ cs, a = .pair cs → ∀ c ∈ flat W.ids cs, SimOK W c) (hb : SimOK W b) (hs : sl < 2 ^ 20) (hw : w < 2 ^ 20)
    {A : AS} {s f v : Buf} {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hSI : SI W.sR A.Φ A.es)
    (hx : W.x.drop A.i = (Nd.letE sl w a b).ser ++ rest) : Reach W (s, f, v) (Done W A (.letE sl w a b)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons, List.length_append] at hxl
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp (o31_let hS hB (f := f) (v := v) hx hs hw) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega))
  intro σ1 h1
  apply reach_trans (ph2_next h1 rfl (Φ0 := A.Φ) rfl (by simp) (by simp) (by simp))
  intro σ2 h2
  have hxa : W.x.drop (A.i + 3) = a.ser ++ (b.ser ++ rest) :=
    drop_hdr (hdr := [5, sl.toUInt64, w.toUInt64]) (by simpa [Nd.ser] using hx) rfl
  have hval : Reach W σ2 (fun σ => ∃ F' acc F1 ev, chkV W.oc (ro3 ((W.K.drop sl).take w)) a A.F = some (F', acc) ∧
      (∀ F2 kv, trR F1 ev = some (F2, kv) → trR F' acc = some (F2, kv)) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + 3 + a.ser.length, F := F1, es := A.es ++ ev, Φ := A.Φ ++ [Fr.set ⟨5, 2, 0, 0, A.es.length, A.es.length, sl, w⟩ 5 A.es.length], ph := 1 }) := by
    have hSI2 := SI_snoc hSI (es' := A.es) (Φ' := A.Φ ++ [(⟨5, 2, 0, 0, A.es.length, A.es.length, sl, w⟩ : Fr).set 5 A.es.length])
      ⟨_, rfl, by simp [Fr.set]⟩ ⟨[], by simp⟩
    by_cases hap : ∃ cs, a = .pair cs
    · obtain ⟨cs, rfl⟩ := hap
      exact sim_vpair (ha' cs rfl) h2 rfl rfl (by simp [Fr.set]) (by simp [Fr.set]) (by simpa [Fr.set] using hs)
        (by simpa [Fr.set] using hw) hSI2 hxa
    · have hnp : ∀ cs, a ≠ .pair cs := fun cs h => hap ⟨cs, h⟩
      apply reach_mono (ha _ σ2.1 σ2.2.1 σ2.2.2 _ h2 rfl (by simp) (fun Φ0 r e => ⟨fun cs h => absurd h (hnp cs), fun _ => by
        obtain ⟨-, e⟩ := List.append_inj' e rfl; simp at e; subst e; exact .inl (by simp [Fr.set])⟩) hSI2 hxa)
      intro σ3 ⟨F1, ev, hca, h3⟩
      exact ⟨F1, ev, F1, ev, by rw [chkV_np hnp]; exact hca, fun _ _ h => h, h3⟩
  apply reach_trans hval
  intro σ3 ⟨F', acc, F1, ev, hca, htr0, h3⟩
  apply reach_trans (ph1_let_val h3 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]) (pre := A.es) (ev := ev) rfl
    (by simp [Fr.set]) (by simp [Fr.set]; omega) (by simp [Fr.set]; omega))
  intro σ4 ⟨F2, kv, htr, c1, c2, c3, c4, h4⟩
  simp only [Fr.set] at c1 c2 c3 c4
  apply reach_trans (ph2_next h4 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]) (by simp [Fr.set]))
  intro σ5 h5
  have hxb : W.x.drop (A.i + 3 + a.ser.length) = b.ser ++ rest := by rw [← List.drop_drop, hxa, List.drop_left]
  apply reach_trans (hb _ σ5.1 σ5.2.1 σ5.2.2 _ h5 rfl (by simp)
    (pairOK_snoc _ (.inl ⟨by simp [Fr.set], fun _ => by simp [Fr.set]⟩)) (SI_snoc hSI ⟨_, rfl, by simp [Fr.set]⟩ ⟨[], by simp⟩) hxb)
  intro σ6 ⟨Fb, eb, hcb, h6⟩
  apply reach_trans (ph1_let_body h6 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]) (pre := A.es) (eb := eb) rfl
    (by simp [Fr.set]))
  intro σ7 ⟨Fe, kb, htrb, h7⟩
  apply reach_mono (ph2_pop h7 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]))
  intro σ8 h8
  refine ⟨Fe, kb, ?_, ?_⟩
  · have hca' : chkV W.oc (ro3 ((W.oc.K.drop sl).take w)) a A.F = some (F', acc) := hca
    have hcb' : chk W.oc b F2 = some (Fb, eb) := hcb
    rw [chk_let, hca']; simp only [Option.bind_some, htr0 _ _ htr]
    rw [ite_eq_left ⟨c1, c2, c3, c4⟩]; simp only [hcb', Option.bind_some, htrb]
  · have e1 : A.i + (Nd.letE sl w a b).ser.length = A.i + 3 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
    rw [e1]; exact h8

/- [OwnP21] LOOP below a frame is an error; every well-formed node simulates `OwnSpec.chk`. -/
theorem sim_loop_in {W : WCx} {z st : Nd} {A : AS} {s f v : Buf} {rest : List UInt64} (hSt : St W s f v A)
    (hp : A.ph = 0) (hne : A.Φ ≠ []) (hx : W.x.drop A.i = (Nd.loop z st).ser ++ rest) :
    Reach W (s, f, v) (Done W A (.loop z st)) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨Φ0, r, hΦ⟩ := (List.eq_nil_or_concat A.Φ).resolve_left hne
  rw [List.concat_eq_append] at hΦ
  apply reach_one hS; right
  rw [stp_eq, o30_ph0 hS hp]
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero] at h0
  have hn := nfr_ne hS hB hΦ
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 hn ⊢
  simp only [r0, h0, hn]
  simp only [show (u 10 == u 1) = false from rfl, show (u 10 == u 2) = false from rfl, show (u 10 == u 3) = false from rfl,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 6) = false from rfl,
    show (u 10 == u 8) = false from rfl, show (u 10 == u 9) = false from rfl, show (u 10 == u 10) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  exact err_o5 (by have := hS.1; omega)

mutual
/-- well-formed nodes: header numbers in range, primitive arities -/
def WFN : Nd → Prop
  | .const _ => True
  | .loc s w => s < 2 ^ 64 ∧ w < 2 ^ 64
  | .bin _ a b => WFN a ∧ WFN b
  | .ite _ a b t e => WFN a ∧ WFN b ∧ WFN t ∧ WFN e
  | .letE s w v b => s < 2 ^ 20 ∧ w < 2 ^ 20 ∧ WFN v ∧ WFN b
  | .pair cs => WFL cs
  | .call i as => i < 2 ^ 64 ∧ WFL as
  | .prim p as => p < 2 ^ 64 ∧ primAr p as ∧ WFL as
  | .loop _ _ => True
  | .cont e => WFN e
def WFL : List Nd → Prop
  | [] => True
  | n :: r => WFN n ∧ WFL r
end

mutual
theorem sim_all (W : WCx) : (n : Nd) → WFN n → SimOK W n
  | .const c, _ => fun _ _ _ _ _ hSt hp _ _ _ hx => sim_const hSt hp c hx
  | .loc s w, h => fun _ _ _ _ _ hSt hp _ _ _ hx => sim_loc hSt hp h.1 h.2 hx
  | .bin _ a b, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx => sim_bin (sim_all W a h.1) (sim_all W b h.2) hSt hp hSI hx
  | .ite _ a b t e, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx =>
    sim_ite (sim_all W a h.1) (sim_all W b h.2.1) (sim_all W t h.2.2.1) (sim_all W e h.2.2.2) hSt hp hSI hx
  | .letE _ _ a b, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx => sim_let (sim_all W a h.2.2.1)
      (fun cs he => by subst he; exact sim_allL W cs h.2.2.1) (sim_all W b h.2.2.2) h.1 h.2.1 hSt hp hSI hx
  | .pair cs, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx => sim_pair (sim_allL W cs h) hSt hp hΦ hSI hx
  | .call _ as, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx => sim_call (sim_allL W as h.2) hSt hp hSI h.1 hΦ hx
  | .prim _ as, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx => sim_prim (sim_allL W as h.2.2) hSt hp hSI h.1 h.2.1 hx
  | .loop _ _, _ => fun _ _ _ _ _ hSt hp hne _ _ hx => sim_loop_in hSt hp hne hx
  | .cont e, h => fun _ _ _ _ _ hSt hp _ hΦ hSI hx =>
    sim_cont (sim_one W e h) hSt hp hSI hx
theorem sim_allL (W : WCx) : (cs : List Nd) → WFL cs → ∀ c ∈ flat W.ids cs, SimOK W c
  | [], _ => fun _ hc => by simp [flat] at hc
  | n :: r, h => fun c hc => by
    rw [flat_split] at hc
    exact (List.mem_append.1 hc).elim (sim_one W n h.1 c) (sim_allL W r h.2 c)
theorem sim_one (W : WCx) : (n : Nd) → WFN n → ∀ c ∈ flat W.ids [n], SimOK W c
  | n, h => mem_flat (fun d e c hc => by subst e; exact sim_allL W d h c hc) (fun i d e c hc => by subst e; exact sim_allL W d h.2 c hc)
      (sim_all W n h) (fun c hc => by simp [flat] at hc)
end

end OwnP
