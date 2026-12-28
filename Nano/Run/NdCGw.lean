/- Machine bridge (E), part (B) continued: value-mode cases PAIR, CALL, PRIM, LOOP, CONTINUE and operand lists. -/
import Nano.Run.NdCGv
namespace Templates
open CallProbe C GenRef ParSpec PushW
section cg
variable {S : SC} {K : GenRef.Cx}

set_option maxHeartbeats 1000000

theorem cgV_pair (cs : List Nd) (ICS : CGL S K cs) :
    CGV S K (.pair cs) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  simp only [NB] at nb
  obtain ⟨_, hl⟩ := inv_pair hc t0
  rw [t1, toU_lt _ nb.1] at hl
  obtain ⟨e1, m, eE, oL⟩ := ICS d (i + 2) h cs.length c i' E nb.2 rfl sa2 hl hd hh
  simp only [tm, tmL_def]
  exact ⟨by simp only [e1, Nd.ser, List.length_cons]; omega, m, eE, oL⟩

theorem cgV_call (hS : SK S K) (n : Nat) (as : List Nd) (IAS : CGL S K as) :
    CGV S K (.call n as) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨t2, sa3⟩ := sa2.cons
  simp only [NB] at nb
  obtain ⟨nn, nl, na⟩ := nb
  obtain ⟨ca, _, hid, hl, rfl⟩ := inv_call hc t0
  rw [t1] at hid
  rw [t2, toU_lt _ nl] at hl
  simp only [List.length_append, List.length_cons, List.length_nil] at hh
  obtain ⟨e1, m, eE, oL⟩ := IAS (d + 1) (i + 3) h as.length ca i' E na rfl sa3 hl (by omega) (by omega)
  have e0 := eE (by omega); subst e0
  have lA : ca.length = lnL S as := by rw [m.len, tmL_len]
  have eT : bget K.T (tg K.X (i + 1)) = (S.T n).toUInt64 := by
    rw [t1, hS.T n hid]; simp [Nat.toUInt64]
  rw [eT, show (1 : UInt64) = (1 : Nat).toUInt64 from rfl,
    g13_enc 1 (h + ca.length) (S.T n) (by omega) (by rw [hS.T n hid]; exact hS.Tb n hid)]
  refine ⟨by simp only [e1, Nd.ser, List.length_cons]; omega, ?_, fun _ => rfl, oL⟩
  simp only [tm, tmL_def]
  have m2 := Mt.app (m.retarget (h + (ca ++ [encG (J.jal 1 ((S.T n : Int) - ((h + ca.length : Nat) : Int)))]).length))
    (Mt.plain [J.jal 1 ((S.T n : Int) - ((h + ca.length : Nat) : Int))] (h + (tmL S as h).length)
      (h + (ca ++ [encG (J.jal 1 ((S.T n : Int) - ((h + ca.length : Nat) : Int)))]).length))
  simpa [lA, tmL_len] using m2

/-- SCALAR_FREE: Gen's releasing flag (`rf`, Gen `g59`) is the template's `relP` -/
theorem rf_relP {pn i : Nat} {as : List Nd} (npn : pn < 2 ^ 32) (t1 : tg K.X (i + 1) = pn.toUInt64)
    (nl : as.length = (g33 pn.toUInt64).toNat) (sa2 : SerAt K.X (i + 2) (serL as)) :
    rf K.X i = if relP pn as then 1 else 0 := by
  have p6 : pn.toUInt64 = 6 ↔ pn = 6 := by
    constructor <;> intro h
    · have := congrArg UInt64.toNat h; rw [toU_lt pn npn] at this; simpa using this
    · subst h; rfl
  have p7 : pn.toUInt64 = 7 ↔ pn = 7 := by
    constructor <;> intro h
    · have := congrArg UInt64.toNat h; rw [toU_lt pn npn] at this; simpa using this
    · subst h; rfl
  unfold rf relP; rw [t1]
  match as, nl, sa2 with
  | [], nl, _ =>
    have h6 : pn ≠ 6 := fun h => by subst h; simp [g33] at nl
    have h7 : pn ≠ 7 := fun h => by subst h; simp [g33] at nl
    simp [p6, p7, h6, h7, g_0]
  | a :: rest, _, sa2 =>
    simp only [serL] at sa2
    have sa := sa2.app.1
    cases a <;> simp only [Nd.ser] at sa <;> obtain ⟨ta, -⟩ := sa.cons <;> rw [ta] <;>
      by_cases h6 : pn = 6 <;> by_cases h7 : pn = 7 <;> simp [p6, p7, h6, h7, g_0, g_1] <;> omega

theorem cgV_prim (hS : SK S K) (pn : Nat) (as : List Nd) (IAS : CGL S K as) :
    CGV S K (.prim pn as) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  simp only [NB] at nb
  obtain ⟨npn, nl, na⟩ := nb
  obtain ⟨ca, hr, hl, rfl⟩ := inv_prim hc t0
  have hrf := rf_relP npn t1 nl sa2
  rw [t1, ← nl] at hl
  rw [t1] at hr ⊢
  rw [hrf] at hl hh ⊢
  have r19 : 1 ≤ pn ∧ pn ≤ 9 := by
    have q := hr; rw [UInt64.lt_iff_toNat_lt] at q
    by_cases z : pn = 0
    · subst z; exact absurd q (by decide)
    · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toU_lt pn npn]; simp; omega),
        toU_lt pn npn] at q
      simp at q; omega
  have eu : K.u = UInt64.ofNat S.κ := by rw [hS.κ]; simp
  simp only [List.length_append] at hh
  rw [rpre_push _ _ (by omega)] at hl hh ⊢
  rw [eu, em_of (B := 2 ^ 32 - 50) (t := fun q => primT S pn q ++ (if relP pn as then restT else []))
    (fun o ho => g60_prim S pn r19.1 r19.2 (relP pn as) o (by omega)) (by omega)]
  have lP : (if relP pn as then (pushA 1 h 30).map encG else []).length = relO (relP pn as) := by
    cases relP pn as <;> simp [relO, pushA, push]
  rw [lP] at hl hh ⊢
  obtain ⟨e1, m, eE, oL⟩ := IAS (d + 1) (i + 2) (h + relO (relP pn as)) as.length ca i' E na rfl sa2 hl (by omega)
    (by simp at hh; omega)
  have e0 := eE (by omega); subst e0
  have lA : ca.length = lnL S as := by rw [m.len, tmL_len]
  refine ⟨by simp only [e1, Nd.ser, List.length_cons]; omega, ?_, fun _ => rfl, oL⟩
  simp only [tm, tmL_def]
  have mi := Mt.app (m.retarget 0)
    (Mt.plain (primT S pn (h + relO (relP pn as) + lnL S as) ++ (if relP pn as then restT else []))
      (h + relO (relP pn as) + (tmL S as (h + relO (relP pn as))).length) 0)
  cases hb : relP pn as
  · simp only [hb, relO, relT, ite_false, Bool.false_eq_true, List.append_nil, List.nil_append, Nat.add_zero] at mi ⊢
    have m3 := mi.retarget (h + (ca ++ (primT S pn (h + ca.length)).map encG).length)
    simpa [lA, tmL_len] using m3
  · simp only [hb, relO, relT, ite_true] at mi ⊢
    have mp := Mt.app (Mt.plain (pushA 1 h 30) h 0) (mi.at (by simp [pushA, push]) rfl)
    have m3 := mp.retarget (h + ((pushA 1 h 30).map encG ++ ca ++
      (primT S pn (h + 4 + ca.length) ++ restT).map encG).length)
    simpa [lA, tmL_len, List.append_assoc] using m3

theorem cgV_loop (hS : SK S K) (z : Nd) (s' : Nd) (IZ : CGT S K z) (IS2 : CGT S K s') :
    CGV S K (.loop z s') := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨saZ, saS⟩ := sa1.app
  simp only [NB] at nb
  obtain ⟨cz, cs, i1, Ez, Es, rfl, hZ, hS', rfl, rfl⟩ := inv_loop hc t0
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  have p251 : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have lh : (lpHd K.p).length = 2 := by simp [lpHd]
  have ld : (lpDec K.p).length = 2 := by simp [lpDec]
  simp only [List.length_append, List.length_cons, List.length_nil, lh, ld] at hh
  obtain ⟨e1, mZ, oZ⟩ := IZ h 3 (i + 1) (h + 3) cz i1 Ez (h + (3 + lnT S z + 2 + lnT S s')) nb.1 saZ hZ
    (by omega) (by omega) (by omega)
  subst e1
  obtain ⟨e2, mS, oS⟩ := IS2 h 1 _ _ cs i' Es (h + (3 + lnT S z + 2 + lnT S s')) nb.2
    (by simpa [Nat.add_assoc] using saS) hS' (by omega) (by omega) (by omega)
  have lZ : cz.length = lnT S z := by rw [mZ.len, tmT_len]
  have lS : cs.length = lnT S s' := by rw [mS.len, tmT_len]
  obtain ⟨eh, ed⟩ := lp_enc K.p.toNat p251
  rw [← ep] at eh ed
  refine ⟨by simp only [e2, Nd.ser, List.length_cons, List.length_append]; omega, ?_, fun h2 => by omega, ⟨oZ, oS⟩⟩
  rw [eh, ed, jw_enc _ _ (by omega) (by omega)]
  simp only [tm, loopHead, loopDec, hS.p]
  have m1 := Mt.app (Mt.plain [J.ld 5 8 (slotOff K.p.toNat 0), J.beq 5 0 2,
    J.jal 0 (((h + 3 + cz.length : Nat) : Int) - ((h + 2 : Nat) : Int))] h (h + (3 + lnT S z + 2 + lnT S s')))
    (mZ.at (by simp) rfl)
  have m2 := Mt.app m1 (Mt.plain [J.addi 5 5 (-1), J.sd 5 8 (slotOff K.p.toNat 0)] _
    (h + (3 + lnT S z + 2 + lnT S s')))
  have m3 := Mt.app m2 (mS.at (by simp [tmT_len, lZ]; omega) rfl)
  refine Mt.at (h := h) (X := h + (3 + lnT S z + 2 + lnT S s')) ?_ rfl (by simp [lZ, lS]; omega)
  simpa [lZ, lS, List.append_assoc] using m3

theorem cgV_cont (e : Nd)  :
    CGV S K (.cont e) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  exact (inv_cont11 hc (sa.cons.1)).elim

/-! ## operand lists: the group (GenRef `lead`, `grpE`) is the template's (`ldN`, `ldW`, `grpT`), the others follow -/

theorem cgO_nil : CGO S K [] := by
  intro m d i h n c i' E _ hn _ hc _ _
  obtain rfl : n = 0 := by simpa using hn
  obtain ⟨rfl, rfl, rfl⟩ := invS_nil hc
  exact ⟨by simp [serL], by simpa [tmR] using Mt.plain [] h h, fun _ => rfl, by simp [OpL]⟩

theorem cgO_cons (x : Nd) (xs : List Nd) (IX : CGV S K x) (IL : CGO S K xs) :
    CGO S K (x :: xs) := by
  intro m d i h n c i' E nb hn sa hc hd hh
  simp only [NBL] at nb
  rcases m with _ | m
  rotate_left
  · simp only [List.drop_succ_cons, tmR] at sa ⊢
    exact IL m d i h n c i' E nb.2 (by simpa using hn) sa hc hd hh
  obtain rfl : n = xs.length + 1 := by simpa using hn
  simp only [List.drop_zero, serL] at sa ⊢
  obtain ⟨sa1, sa2⟩ := sa.app
  obtain ⟨c1, cs, i1, E1, Es, h1, h2, rfl, rfl⟩ := invS_cons hc
  simp only [List.length_append] at hh
  obtain ⟨e1, m1, eE1, o1⟩ := IX (d + xs.length) i h c1 i1 E1 nb.1 sa1 h1 (by omega) (by omega)
  subst e1
  obtain ⟨e2, m2, eE2, o2⟩ := IL 0 d _ (h + c1.length) xs.length cs i' Es nb.2 rfl sa2 h2 hd (by omega)
  have l1 : c1.length = lnV S x := by rw [m1.len, tm_len]
  refine ⟨by simp only [e2, List.drop_zero, List.length_append]; omega, ?_, fun q => by
    simp [eE1 (by omega), eE2 q], ⟨o1, o2⟩⟩
  simp only [tmR]
  rcases xs with _ | ⟨y, ys⟩
  · obtain ⟨rfl, rfl, rfl⟩ := invS_nil h2
    simpa [tmR] using m1
  · have q := eE1 (by simp; omega); subst q
    have m := Mt.app (m1.retarget (h + (c1 ++ cs).length)) (m2.at (by rw [tm_len, l1]) (by simp; omega))
    simpa [l1] using m

/-- a word's load as emitted -/
theorem pwB_exact {p : Nat} (hp : p < 251) (o : Buf) : ∀ (w : PW), pwOk 251 w → pwB p.toUInt64 w o = o ++ (pwJ p w).map encG
  | .c v, _ => g23_exact o 5 v
  | .s k, h => by simp only [pwOk] at h; simp [pwB, pwJ, g24_off p k hp h, encG, g83, bpush]

theorem grpB_exact {p : Nat} (hp : p < 251) : ∀ (ws : List PW) (o : Buf), (∀ w ∈ ws, pwOk 251 w) → ws.length < 256 →
    grpB p.toUInt64 0 ws o = o ++ (grpJ p ws).map encG
  | [], o, _, _ => by simp [grpB, grpJ]
  | w :: ws, o, ok, hl => by
    simp only [List.length_cons] at hl
    have e : (8 * ws.length).toUInt64 = iu (8 * (ws.length : Int)) := by
      rw [show 8 * (ws.length : Int) = ((8 * ws.length : Nat) : Int) by omega, iu_nat _ (by omega)]
    simp only [grpB, Nat.add_zero]
    rw [grpB_exact hp ws _ (fun x hx => ok x (by simp [hx])) (by omega), pwB_exact hp o w (ok w (by simp)), e]
    simp [grpJ, encG, g83, bpush]

theorem grpE_exact {p : Nat} (hp : p < 251) (ws : List PW) (o : Buf) (ok : ∀ w ∈ ws, pwOk 251 w) (hl : ws.length < 256)
    (ho : o.length + 6 < 2 ^ 32) : grpE p.toUInt64 ws o = o ++ (grpT p ws o.length).map encG := by
  unfold grpE grpT
  by_cases h : ws = []
  · simp [h]
  rw [ite_eq_right h, ite_eq_right h, grpB_exact hp ws _ ok hl]
  have ju := jal_off o.length (by omega)
  have jw : g13 0 (bsize o + 2) 1 = encG (.jal 0 ((1 : Int) - ((o.length : Int) + 2))) := by
    simp only [g13, encG]; rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ← ju]; rfl
  have en : g_0 - (8 * ws.length).toUInt64 = iu (-(8 * (ws.length : Int))) := by
    apply UInt64.toNat.inj; rw [iu_toNat]
    have hsz : UInt64.size = 18446744073709551616 := rfl
    simp [g_0, Nat.toUInt64, hsz]; omega
  have i8 : iu 8 = 8 := by decide
  rw [en, jw]
  simp [encG, g83, bpush, i8]

theorem slotsW_ok {n : Nat} : ∀ (w k : Nat), k + w ≤ n → ∀ x ∈ slotsW k w, pwOk n x
  | 0, _, _, x, hx => by simp [slotsW] at hx
  | w + 1, k, h, x, hx => by
    simp only [slotsW, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [pwOk]; omega
    · exact slotsW_ok w (k + 1) (by omega) x hx

/-- **Gen's scan of the AST words (`lead`) is the template's scan of the nodes (`ldN`, `ldW`)**, when the operands behind the
group are compiled (a leaf outside the frame stops the group, and has no code) -/
theorem lead_ld (hS : SK S K) : ∀ (cs : List Nd) (b i : Nat), NBL S.p cs → SerAt K.X i (serL cs) → b ≤ 240 →
    (∃ d h c i' E, CGs K d (lead K cs.length b i).2.1 h (lead K cs.length b i).2.2 c i' E) →
    ∃ j, lead K cs.length b i = (ldW b cs, (j, cs.length - ldN b cs)) ∧ SerAt K.X j (serL (cs.drop (ldN b cs))) ∧
      i + (serL cs).length = j + (serL (cs.drop (ldN b cs))).length ∧ (∀ w ∈ ldW b cs, pwOk 251 w) ∧ (ldW b cs).length ≤ b ∧
      (OpL (cs.drop (ldN b cs)) → OpL cs)
  | [], b, i, _, sa, _, _ => ⟨i, by simp [lead, ldW, ldN], by simpa [ldN] using sa, by simp [ldN], by simp [ldW], by simp [ldW], fun h => by simpa [ldN] using h⟩
  | x :: xs, b, i, nb, sa, hb, hc => by
    simp only [NBL] at nb
    have sa0 := sa
    simp only [serL] at sa
    obtain ⟨sa1, sa2⟩ := sa.app
    simp only [List.length_cons] at hc ⊢
    -- the leaf's words, read from the AST, unless it is a LOCAL outside the frame
    have key : (leafW K i = leafN x ∧ (leafN x ≠ [] → x.ser.length = 1 + (tg K.X i).toNat ∧ (∀ w ∈ leafN x, pwOk 251 w) ∧ OpV x)) ∨
        (leafW K i = [] ∧ ∀ d h c i' E, ¬ CG K d i h c i' E) := by
      cases x <;> simp only [Nd.ser] at sa1 <;> obtain ⟨t0, sa3⟩ := sa1.cons <;>
        try (left; refine ⟨?_, fun q => absurd rfl q⟩; unfold leafW leafN; rw [t0]; simp; done)
      · obtain ⟨t1, -⟩ := sa3.cons
        left; refine ⟨by simp [leafW, leafN, t0, t1], fun _ => ⟨by rw [t0]; rfl, by simp [leafN, pwOk], trivial⟩⟩
      · rename_i s w
        obtain ⟨t1, sa4⟩ := sa3.cons
        obtain ⟨t2, -⟩ := sa4.cons
        have nb1 := nb.1; simp only [NB] at nb1
        by_cases so : SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2))
        · left
          have t2' : tg K.X (i + 2) = w.toUInt64 := t2
          have e : leafW K i = slotsW s w := by
            unfold leafW; rw [t0, ite_eq_right (by decide), ite_eq_left ⟨rfl, so⟩, t1, t2', toU_lt _ nb1.1, toU_lt _ nb1.2]
          refine ⟨by rw [e]; rfl, fun _ => ⟨by rw [t0]; rfl, slotsW_ok w s ?_, trivial⟩⟩
          rw [t1, t2'] at so
          obtain ⟨w0, s251, w251, nsw⟩ := so
          have hs := u_lt_of s nb1.1 251 s251
          have hw := u_lt_of w nb1.2 251 w251
          have := hS.ns251
          rw [UInt64.lt_iff_toNat_lt] at nsw this
          simp only [UInt64.toNat_add, toU_lt s nb1.1, toU_lt w nb1.2] at nsw
          have : K.ns.toNat < 251 := this; omega
        · right
          exact ⟨by unfold leafW; rw [t0, ite_eq_right (by decide), ite_eq_right (fun q => so q.2)], fun d h c i' E q => so (inv_local q t0).1⟩
    unfold lead ldW ldN at *
    rcases key with ⟨e, k⟩ | ⟨e, k⟩
    rotate_left
    · exfalso
      rw [e] at hc
      simp only [ne_eq, not_true_eq_false, false_and, ite_false] at hc
      obtain ⟨d, h, c, i', E, q⟩ := hc
      obtain ⟨c1, _, i1, E1, _, h1, -⟩ := invS_cons q
      exact k _ _ _ _ _ h1
    rw [e] at hc ⊢
    by_cases h : leafN x ≠ [] ∧ (leafN x).length ≤ b
    · obtain ⟨k1, k2, k3⟩ := k h.1
      rw [ite_eq_left h] at hc
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      rw [show i + 1 + (tg K.X i).toNat = i + x.ser.length by omega] at hc ⊢
      obtain ⟨j, a1, a2, a3, a4, a5, a6⟩ := lead_ld hS xs (b - (leafN x).length) (i + x.ser.length) nb.2 sa2 (by omega) hc
      refine ⟨j, ?_, by simpa using a2, ?_, fun w hw => ?_, by simp; omega, fun q => ?_⟩
      · rw [a1]; simp
      · simp only [serL, List.length_append, List.drop_succ_cons]; omega
      · exact (List.mem_append.1 hw).elim (k2 w) (a4 w)
      · exact ⟨k3, a6 (by simpa using q)⟩
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      exact ⟨i, rfl, by simpa using sa0, rfl, by simp, by simp, fun q => by simpa using q⟩

theorem cgL_of (hS : SK S K) (cs : List Nd) (IR : CGO S K cs) : CGL S K cs := by
  intro d i h n c i' E nb hn sa hc hd hh
  subst hn
  obtain ⟨c2, hs, rfl⟩ := inv_o hc
  obtain ⟨j, e, sj, el, ok, hl, op⟩ := lead_ld hS cs cap i nb sa (Nat.le_refl _) ⟨_, _, _, _, _, hs⟩
  have hp : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  simp only [List.length_append] at hh
  have hE : ldC K i cs.length h = (grpT S.p (ldW cap cs) h).map encG := by
    unfold ldC; rw [e, hS.p, show grpE K.p = grpE K.p.toNat.toUInt64 by rw [← ep]]
    exact em_of (h := h) (B := 2 ^ 32 - 6) (t := fun q => grpT K.p.toNat (ldW cap cs) q)
      (fun (o : Buf) (ho : o.length < 2 ^ 32 - 6) => grpE_exact hp (ldW cap cs) o ok (by unfold cap at hl ⊢; omega) (by omega)) (by omega)
  have lE : (ldC K i cs.length h).length = grpL (ldW cap cs) := by rw [hE, List.length_map, grpT_len]
  rw [e] at hs
  obtain ⟨e2, m2, eE2, o2⟩ := IR (ldN cap cs) d j _ _ c2 i' E nb rfl sj hs hd (by omega)
  refine ⟨by rw [e2]; exact el.symm, ?_, eE2, op o2⟩
  rw [hE, lE] at *
  have := Mt.app (Mt.plain (grpT S.p (ldW cap cs) h) h (h + ((grpT S.p (ldW cap cs) h).map encG ++ c2).length))
    (m2.at (by rw [grpT_len]) (by simp [grpT_len]; omega))
  simpa [tmL] using this

end cg
end Templates
