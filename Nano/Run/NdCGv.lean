/- Machine bridge (E), part (B) continued: value-mode cases (CONST, LOCAL, BIN, IF, LET) of the matching theorem,
each as a lemma taking the induction hypotheses. -/
import Nano.Run.NdCG
namespace Templates
open CallProbe C GenRef ParSpec
section cg
variable {S : SC} {K : GenRef.Cx}

def CGV (S : SC) (K : GenRef.Cx) (e : Nd) : Prop := ∀ (d i h : Nat) (c : List UInt64) (i' : Nat) (E : List Nat),
    NB S.p e → SerAt K.X i e.ser → CG K d i h c i' E → 1 ≤ d → h + c.length < 2 ^ 24 →
    i' = i + e.ser.length ∧ Mt c (tm S e h) h E (h + c.length) ∧ (2 ≤ d → E = []) ∧ OpV e
def CGL (S : SC) (K : GenRef.Cx) (cs : List Nd) : Prop := ∀ (d i h n : Nat) (c : List UInt64) (i' : Nat) (E : List Nat),
    NBL S.p cs → n = cs.length → SerAt K.X i (serL cs) → CGo K d i h n c i' E → 1 ≤ d → h + c.length < 2 ^ 24 →
    i' = i + (serL cs).length ∧ Mt c (tmL S cs h) h E (h + c.length) ∧ (2 ≤ d → E = []) ∧ OpL cs
/-- the operands behind the first m (the group's), one after the other -/
def CGO (S : SC) (K : GenRef.Cx) (cs : List Nd) : Prop := ∀ (m d i h n : Nat) (c : List UInt64) (i' : Nat) (E : List Nat),
    NBL S.p cs → n = cs.length - m → SerAt K.X i (serL (cs.drop m)) → CGs K d i h n c i' E → 1 ≤ d → h + c.length < 2 ^ 24 →
    i' = i + (serL (cs.drop m)).length ∧ Mt c (tmR S cs m h) h E (h + c.length) ∧ (2 ≤ d → E = []) ∧ OpL (cs.drop m)
def CGT (S : SC) (K : GenRef.Cx) (e : Nd) : Prop := ∀ (hd d i h : Nat) (c : List UInt64) (i' : Nat) (E : List Nat) (X : Nat),
    NB S.p e → SerAt K.X i e.ser → CT K hd d i h c i' E → 1 ≤ d → h + c.length < 2 ^ 24 → hd < 2 ^ 24 →
    i' = i + e.ser.length ∧ Mt c (tmT S e h X hd) h E X ∧ OpV e

theorem u_lt_of (n : Nat) (hn : n < 2 ^ 32) (b : UInt64) (h : n.toUInt64 < b) : n < b.toNat := by
  rw [UInt64.lt_iff_toNat_lt, toU_lt n hn] at h; exact h

theorem cgV_const (v : UInt64)  :
    CGV S K (.const v) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, -⟩ := sa1.cons
  obtain ⟨rfl, rfl, rfl⟩ := inv_const hc t0
  rw [t1, em_of (B := 2 ^ 32 - 21) (t := fun q => constT 1 q v) (fun o ho => const_exact o v (by omega)) (by omega)]
  simp only [Nd.ser, tm]
  exact ⟨by simp, Mt.plain _ _ _, by simp, by simp [OpV]⟩

theorem cgV_loc (hS : SK S K) (s : Nat) (w : Nat)  :
    CGV S K (.loc s w) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨t2, -⟩ := sa2.cons
  obtain ⟨so, rfl, rfl, rfl⟩ := inv_local hc t0
  simp only [NB] at nb
  rw [t1, t2] at so ⊢
  obtain ⟨w0, s251, w251, nsw⟩ := so
  have hs := u_lt_of s nb.1 251 s251
  have hw := u_lt_of w nb.2 251 w251
  have hsw : s + w < 251 := by
    have := hS.ns251
    rw [UInt64.lt_iff_toNat_lt] at nsw this
    simp only [UInt64.toNat_add, toU_lt s nb.1, toU_lt w nb.2] at nsw
    have : K.ns.toNat < 251 := this; omega
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  rw [ep, em_of (B := 2 ^ 32 - 5 * w - 4) (t := fun q => localT 1 K.p.toNat s q w)
    (fun o ho => local_exact _ s w o (by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this) hw hsw
      (by omega)) (by omega)]
  simp only [Nd.ser, tm, hS.p]
  exact ⟨by simp, Mt.plain _ _ _, by simp, by simp [OpV]⟩

/-- A2': a one-word LOCAL load (the signed IF's operands): Gen's words are `localT`'s -/
theorem loc1_code (hS : SK S K) {sl : Nat} (hsl : sl < 2 ^ 32) (so : SlotOk K sl.toUInt64 1) {h : Nat} (hh : h < 2 ^ 24) :
    em (g25 256 K.p sl.toUInt64 1) h = (localT 1 S.p sl h 1).map encG := by
  obtain ⟨-, s251, -, nsw⟩ := so
  have hs := u_lt_of sl hsl 251 s251
  have hsw : sl + 1 < 251 := by
    have := hS.ns251
    rw [UInt64.lt_iff_toNat_lt] at nsw this
    simp only [UInt64.toNat_add, toU_lt sl hsl] at nsw
    have : K.ns.toNat < 251 := this; simp at nsw; omega
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  rw [ep]
  show em (fun o => g25 256 K.p.toNat.toUInt64 sl.toUInt64 (Nat.toUInt64 1) o) h = _
  rw [em_of (B := 2 ^ 32 - 5 * 1 - 4) (t := fun q => localT 1 K.p.toNat sl q 1)
    (fun o ho => local_exact _ sl 1 o (by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this) (by decide) hsw
      (by omega)) (by omega), hS.p]

/-- **the right operand** (Gen's item 13): a leaf's load to t1, or the node's own code and the two pops -/
theorem cgR (hS : SK S K) {b : Nd} (IB : CGV S K b) {d i h z : Nat} {c : List UInt64} {i' : Nat} {E : List Nat}
    (hz : z = 8 ∨ z = 16) (nb : NB S.p b) (sa : SerAt K.X i b.ser) (hc : CR K d i h z.toUInt64 c i' E) (hd : 1 ≤ d) (hh : h + c.length < 2 ^ 24)
    (X : Nat) : i' = i + b.ser.length ∧ Mt c (rightT S.p b z (tm S b h)) h [] X ∧ E = [] ∧ OpV b := by
  have p251 : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  have i8 : iu 8 = 8 := by decide
  have ez : ∀ o : Buf, (if z.toUInt64 == 16 then g83 o (g10 31 31 8) else o) = o ++ (if z = 16 then [J.addi 31 31 8] else []).map encG := by
    intro o; rcases hz with rfl | rfl <;> simp [g83, bpush, encG, i8]
  cases hc with
  | leaf hl =>
    have ht := ser_hd sa
    rcases hl with t1 | ⟨t2, tw, so⟩
    · obtain ⟨u, rfl⟩ := ser_const (by rw [← ht, t1])
      simp only [Nd.ser] at sa
      have tu := (sa.cons.2.cons).1
      have e : em (leafC K i z.toUInt64) h = (rightT S.p (.const u) z (tm S (.const u) h)).map encG := by
        refine em_of (B := h + 1) (t := fun _ => rightT S.p (.const u) z (tm S (.const u) h)) (fun o _ => ?_) (by omega)
        have g := g23_exact o 6 u
        rw [show (6 : Nat).toUInt64 = 6 from rfl] at g
        unfold leafC; simp only [t1, tu, beq_self_eq_true, ite_true]
        rw [ez, g]; simp [rightT, leafJ]
      rw [e]; exact ⟨by simp [leafLen, t1, Nd.ser], Mt.plain _ _ _, rfl, by simp [OpV]⟩
    · obtain ⟨s, w, rfl⟩ := ser_loc (by rw [← ht, t2])
      simp only [Nd.ser] at sa
      have ts := (sa.cons.2.cons).1
      have tw' := (sa.cons.2.cons.2.cons).1
      have ew : w = 1 := toU32_inj nb.2 (by decide) (by rw [← tw', show i + 1 + 1 = i + 2 by omega, tw]; rfl)
      subst ew
      rw [ts] at so
      have hs := u_lt_of s nb.1 251 so.2.1
      have go := g24_off K.p.toNat s p251 hs
      rw [← ep] at go
      have e : em (leafC K i z.toUInt64) h = (rightT S.p (.loc s 1) z (tm S (.loc s 1) h)).map encG := by
        refine em_of (B := h + 1) (t := fun _ => rightT S.p (.loc s 1) z (tm S (.loc s 1) h)) (fun o _ => ?_) (by omega)
        unfold leafC; simp only [t2, ts, show ((2 : UInt64) == 1) = false by decide, Bool.false_eq_true, ite_false]
        rw [ez, go]; simp [rightT, leafJ, encG, g83, bpush, hS.p]
      rw [e]; exact ⟨by simp [leafLen, t2, Nd.ser], Mt.plain _ _ _, rfl, by simp [OpV]⟩
  | @push _ _ _ _ c0 _ _ hn hB =>
    have hl : leafJ S.p b = none := by
      unfold leafJ
      split
      · exact absurd (.inl (by rw [ser_hd sa]; rfl)) hn
      · rename_i s
        simp only [Nd.ser] at sa
        obtain ⟨t0, sa1⟩ := sa.cons
        obtain ⟨t1, sa2⟩ := sa1.cons
        obtain ⟨t2, -⟩ := sa2.cons
        have so := (inv_local hB t0).1
        rw [show i + 1 + 1 = i + 2 by omega] at t2
        have t2' : tg K.X (i + 2) = 1 := t2
        rw [t2'] at so
        exact absurd (.inr ⟨t0, t2', so⟩) hn
      · rfl
    simp only [List.length_append] at hh
    obtain ⟨e1, mB, eB, oB⟩ := IB (d + 1) i h c0 i' E nb sa hB (by omega) (by omega)
    have q := eB (by omega); subst q
    have e : em (fun o => g30 o z.toUInt64) (h + c0.length) = (popT z).map encG :=
      em_of (B := h + c0.length + 1) (t := fun _ => popT z) (fun o _ => by
        rcases hz with rfl | rfl
        · exact (g30_exact o).1
        · exact (g30_exact o).2) (by omega)
    rw [e]
    refine ⟨e1, ?_, rfl, oB⟩
    simp only [rightT, hl]
    simpa using Mt.app (mB.retarget X) (Mt.plain (popT z) _ X)

/-- the signed IF's second operand is `rightT` of a one-word local -/
theorem sB_code (hS : SK S K) {sl : Nat} (hsl : sl < 2 ^ 32) (so : SlotOk K sl.toUInt64 1) (h : Nat) (l : List J) :
    em (sB K.p sl.toUInt64) h = (rightT S.p (.loc sl 1) 16 l).map encG := by
  have p251 : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  have i8 : iu 8 = 8 := by decide
  have go := g24_off K.p.toNat sl p251 (u_lt_of sl hsl 251 so.2.1)
  rw [← ep] at go
  refine em_of (B := h + 1) (t := fun _ => rightT S.p (.loc sl 1) 16 l) (fun o _ => ?_) (by omega)
  unfold sB; rw [go]; simp [rightT, leafJ, encG, g83, bpush, hS.p, i8]

theorem cgV_bin (hS : SK S K) (op : Nat) (a : Nd) (b : Nd) (IA : CGV S K a) (IB : CGV S K b) :
    CGV S K (.bin op a b) := by
  intro d i h c i' E nb sa hc hd hh
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨saA, saB⟩ := sa2.app
  obtain ⟨ca, cb, i1, Ea, Eb, hop, hA, hB, rfl, rfl⟩ := inv_bin hc t0
  simp only [NB] at nb
  obtain ⟨nop, na, nb'⟩ := nb
  simp only [List.length_append] at hh
  obtain ⟨ei1, mA, eA, oA⟩ := IA (d + 2) (i + 2) h ca i1 Ea na saA hA (by omega) (by omega)
  subst ei1
  obtain ⟨ei', mB, eb, oB⟩ := cgR hS IB (.inl rfl) nb' saB hB (by omega) (by omega)
    (h + (ca ++ cb ++ (binO op).map encG).length)
  have ea := eA (by omega); subst ea eb
  rw [t1] at hop ⊢
  have h1 : 1 ≤ op ∧ op ≤ 10 := by
    have q := hop; rw [UInt64.lt_iff_toNat_lt] at q
    by_cases z : op = 0
    · subst z; exact absurd q (by decide)
    · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toU_lt op nop]; simp; omega), toU_lt op nop] at q
      simp at q; omega
  rw [em_of (B := 2 ^ 32) (t := fun _ => binO op) (fun o _ => g31_exact o op h1.1 h1.2) (by omega)]
  have lA : ca.length = lnV S a := by rw [mA.len, tm_len]
  have lB : cb.length = rightL b 8 (lnV S b) := by rw [mB.len, rightT_len, tm_len]
  refine ⟨by simp only [ei', Nd.ser, List.length_cons, List.length_append]; omega, ?_, fun _ => rfl, ⟨h1, oA, oB⟩⟩
  simp only [tm, List.nil_append]
  have q := Mt.app (Mt.app (mA.retarget _)
    (mB.at (by rw [tm_len, lA]) rfl)) (Mt.plain (binO op) _ _)
  simpa [tm_len, lA, lB, Nat.add_assoc] using q

/-- A2': the signed IF (value mode): two one-word loads, `blt`, the arms -/
theorem cgV_site (hS : SK S K) {cm : Nat} {a b t e : Nd} (IT : CGV S K t) (IE : CGV S K e) {d i h : Nat} {c : List UInt64}
    {i' : Nat} {E : List Nat} (nb : NB S.p (.ite cm a b t e)) (sa : SerAt K.X i (Nd.ite cm a b t e).ser)
    (hc : CG K d i h c i' E) (hd : 1 ≤ d) (hh : h + c.length < 2 ^ 24) (hsp : SPat K.X i) :
    i' = i + (Nd.ite cm a b t e).ser.length ∧ Mt c (tm S (.ite cm a b t e) h) h E (h + c.length) ∧ (2 ≤ d → E = []) ∧
      OpV (.ite cm a b t e) := by
  obtain ⟨s, s', hs⟩ := spat_sig sa nb hsp
  obtain ⟨-, h5, h12, saTE⟩ := sig_spat sa hs
  have t0 := sa.cons.1
  obtain ⟨ca, cb, ct, ce, i3, Et, Ee, so5, so12, rfl, rfl, hT, hE, rfl, rfl⟩ := inv_site hc t0 hsp
  obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hs
  simp only [NB] at nb
  obtain ⟨-, ⟨-, ⟨ns, -⟩, -⟩, ⟨-, ⟨ns', -⟩, -⟩, nt, ne⟩ := nb
  rw [h5] at so5; rw [h12] at so12
  simp only [h5, h12] at hT hE hh ⊢
  simp only [List.length_append, List.length_cons, List.length_nil, ifHdS, ifHdM_length] at hh
  have eA := loc1_code hS ns so5 (h := h) (by omega)
  have hlA : (List.map encG (localT 1 S.p s h 1)).length = 5 := by simp [localT_len]
  rw [eA, hlA] at hT hE hh ⊢
  have eB := sB_code hS ns' so12 (h + 5) (localT 1 S.p s' (h + 5) 1)
  have hlB : (List.map encG (rightT S.p (.loc s' 1) 16 (localT 1 S.p s' (h + 5) 1))).length = 2 := by simp [rightT, leafJ]
  rw [eB, hlB] at hT hE hh ⊢
  obtain ⟨saT, saE⟩ := saTE.app
  obtain ⟨e3, mT, eT, oT⟩ := IT (d + 3) (i + 16) _ ct i3 Et nt saT hT (by omega) (by omega)
  subst e3
  obtain ⟨e4, mE, eE, oE⟩ := IE (d + 1) _ _ ce i' Ee ne saE hE (by omega) (by omega)
  have q3 := eT (by omega); have q4 := eE (by omega)
  subst q3 q4
  have lT : ct.length = lnV S t := by rw [mT.len, tm_len]
  have lE : ce.length = lnV S e := by rw [mE.len, tm_len]
  rw [show h + 5 + 2 + 2 + ct.length + 1 = h + 5 + 2 + 3 + ct.length by omega] at mE
  refine ⟨by simp only [e4, Nd.ser, List.length_cons, List.length_append, List.length_nil]; omega, ?_, fun _ => by simp,
    by simp [OpV, oT, oE]⟩
  rw [ifHdS_enc]
  simp only [tm, sigS, brHd, List.nil_append, ite_true, and_self]
  have m1 := Mt.app (Mt.plain (localT 1 S.p s h 1) h 0)
    ((Mt.plain (rightT S.p (.loc s' 1) 16 (localT 1 S.p s' (h + 5) 1)) (h + 5) 0).at (by simp [localT_len]) rfl)
  have m2 := Mt.app m1 (Mt.plain ([cmpJ 3]) _ 0)
  have m3 := Mt.app m2 (Mt.jal1 (h + 5 + 2 + 1) (h + 5 + 2 + 2 + ct.length + 1) ((lnV S t : Int) + 2) (by omega)
    (by omega) (by omega) _ 0)
  have m4 := Mt.app m3 ((mT.retarget 0).at (by simp [localT_len, rightT_len]) rfl)
  have m5 := Mt.app m4 (Mt.jal1 (h + 5 + 2 + 2 + ct.length) (h + 5 + 2 + 2 + ct.length + 1 + ce.length)
    ((lnV S e : Int) + 1) (by omega) (by omega) (by omega) _ 0)
  have m6 := Mt.app m5 ((mE.retarget 0).at (by simp [localT_len, rightT_len, tm_len]; omega) rfl)
  simp only [List.append_nil] at m6
  have m7 := m6.retarget (h + (List.map encG (localT 1 S.p s h 1) ++ List.map encG (rightT S.p (.loc s' 1) 16 (localT 1 S.p s' (h + 5) 1)) ++
      List.map encG ([cmpJ 3]) ++ [jw 0 (h + 5 + 2 + 1) (h + 5 + 2 + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (h + 5 + 2 + 2 + ct.length) (h + 5 + 2 + 2 + ct.length + 1 + ce.length)] ++ ce).length)
  rw [show h + 7 + 2 = h + 5 + 2 + 2 by omega, show h + 7 + 3 + lnV S t = h + 5 + 2 + 3 + ct.length by omega]
  simp only [lT, lE] at m7 ⊢
  simpa [List.append_assoc] using m7

theorem cgV_ite (hS : SK S K) (cm : Nat) (a : Nd) (b : Nd) (t : Nd) (e : Nd) (IA : CGV S K a) (IB : CGV S K b) (IT : CGV S K t) (IE : CGV S K e) :
    CGV S K (.ite cm a b t e) := by
  intro d i h c i' E nb sa hc hd hh
  by_cases hsp : SPat K.X i
  · exact cgV_site hS IT IE nb sa hc hd hh hsp
  have hnone : sigS cm a b = none := by
    cases hs : sigS cm a b with
    | none => rfl
    | some r => obtain ⟨r1, r2⟩ := r; exact absurd (sig_spat sa hs).1 hsp
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨sa3, saE⟩ := sa2.app
  obtain ⟨sa4, saT⟩ := sa3.app
  obtain ⟨saA, saB⟩ := sa4.app
  obtain ⟨ca, cb, ct, ce, i1, i2, i3, Ea, Eb, Et, Ee, hcm, hA, hB, hT, hE, rfl, rfl⟩ := inv_ite hc t0 hsp
  simp only [NB] at nb
  obtain ⟨ncm, na, nb', nt, ne⟩ := nb
  have l4 : (ifHd (tg K.X (i + 1))).length = 1 := by simp [ifHd]
  simp only [List.length_append, List.length_cons, List.length_nil, l4] at hh
  obtain ⟨e1, mA, eA, oA⟩ := IA (d + 6) (i + 2) h ca i1 Ea na saA hA (by omega) (by omega)
  subst e1
  obtain ⟨e2, mB, q2, oB⟩ := cgR hS IB (.inr rfl) nb' (by simpa [Nat.add_assoc] using saB) hB (by omega) (by omega) 0
  subst e2
  obtain ⟨e3, mT, eT, oT⟩ := IT (d + 3) _ _ ct i3 Et nt (by simpa [Nat.add_assoc] using saT) hT (by omega) (by omega)
  subst e3
  obtain ⟨e4, mE, eE, oE⟩ := IE (d + 1) _ _ ce i' Ee ne (by simpa [Nat.add_assoc] using saE) hE (by omega) (by omega)
  have q1 := eA (by omega); have q3 := eT (by omega); have q4 := eE (by omega)
  subst q1 q2 q3 q4
  have lA : ca.length = lnV S a := by rw [mA.len, tm_len]
  have lB : cb.length = rightL b 16 (lnV S b) := by rw [mB.len, rightT_len, tm_len]
  have lT : ct.length = lnV S t := by rw [mT.len, tm_len]
  have lE : ce.length = lnV S e := by rw [mE.len, tm_len]
  rw [show h + ca.length + cb.length + 2 + ct.length + 1 = h + ca.length + cb.length + 3 + ct.length by omega] at mE
  refine ⟨by simp only [e4, Nd.ser, List.length_cons, List.length_append]; omega, ?_, fun _ => by simp, ⟨oA, oB, oT, oE⟩⟩
  rw [t1, ifHd_enc cm ncm]
  simp only [tm, hnone, brHd, List.nil_append]
  have m1 := Mt.app (mA.retarget 0) (mB.at (by rw [tm_len, lA]) rfl)
  have m2 := Mt.app m1 (Mt.plain [cmpJ cm] _ 0)
  have m3 := Mt.app m2 (Mt.jal1 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)
    ((lnV S t : Int) + 2) (by omega) (by omega) (by omega) _ 0)
  have m4 := Mt.app m3 ((mT.retarget 0).at (by simp [tm_len, rightT_len, lA, lB]; omega) rfl)
  have m5 := Mt.app m4 (Mt.jal1 (h + ca.length + cb.length + 2 + ct.length)
    (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)
    ((lnV S e : Int) + 1) (by omega) (by omega) (by omega) _ 0)
  have m6 := Mt.app m5 ((mE.retarget 0).at (by simp [tm_len, rightT_len, lA, lB, lT]; omega) rfl)
  simp only [List.append_nil] at m6
  have m7 := m6.retarget (h + (ca ++ cb ++ [cmpJ cm].map encG ++
      [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
      [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++
      ce).length)
  simp only [lA, lB, lT, lE] at m7 ⊢
  simpa [List.append_assoc] using m7

/-- Gen's three words of `free` are the template's -/
theorem frC_enc (hS : SK S K) {j s : Nat} (nj : j < 2 ^ 32) (ns : s < 2 ^ 32) (hj : SlotOk K j.toUInt64 1) (hs : SlotOk K s.toUInt64 1)
    {h : Nat} (hh : h < 2 ^ 24) (l : List J) : frC K.p j.toUInt64 s.toUInt64 h = (letC S.p s h (some j) l).map encG := by
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  have p251 : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have g1 := g24_off K.p.toNat j p251 (u_lt_of j nj 251 hj.2.1)
  have g2 := g24_off K.p.toNat s p251 (u_lt_of s ns 251 hs.2.1)
  rw [← ep] at g1 g2
  have e : ∀ k, slotOff K.p.toNat k = offOf K.p.toNat k := fun k => by unfold slotOff offOf; split <;> omega
  have jl : _ = encG (.jal 1 ((11 : Int) - ((h + 1 : Nat) : Int))) := g13_enc 1 (h + 1) 11 (by omega) (by decide)
  simp only [frC, letC, List.map_cons, List.map_nil, hS.p, e]
  rw [← jl]; simp only [encG, g1, g2]
  congr 3
  simp [Nat.toUInt64]

theorem cgV_letE (hS : SK S K) (s : Nat) (w : Nat) (v : Nd) (b : Nd) (IV : CGV S K v) (IB : CGV S K b) :
    CGV S K (.letE s w v b) := by
  intro d i h c i' E nb sa hc hd hh
  by_cases hp : FPat K.X i
  · obtain ⟨j, hf⟩ := fpat_free sa nb hp
    obtain ⟨-, t6, sB⟩ := free_fpat sa hf
    have t0 := sa.cons.1; have t1 := sa.cons.2.cons.1
    obtain ⟨cb, so1, so2, hB, rfl⟩ := inv_free hc t0 hp
    simp only [NB] at nb
    obtain ⟨ns, -, nv, nb'⟩ := nb
    have nj : j < 2 ^ 32 := by obtain ⟨-, rfl⟩ := frV_some hf; simp only [NB, NBL] at nv; exact nv.2.2.1.1
    rw [t1] at so1 hh ⊢; rw [t6] at so2 hh ⊢
    rw [frC_enc hS nj ns so2 so1 (by omega) (tm S v h ++ popN S.p s w)] at hh ⊢
    simp only [List.length_append, List.length_map, letC_len, letL] at hh
    obtain ⟨e2, mB, eB, oB⟩ := IB d (i + 8) (h + 3) cb i' E nb' sB hB hd (by omega)
    have lv : v.ser.length = 5 := by obtain ⟨-, rfl⟩ := frV_some hf; rfl
    refine ⟨by simp only [e2, Nd.ser, List.length_cons, List.length_append, lv]; omega, ?_, eB, ⟨fun q => (by rw [hf] at q; cases q), oB⟩⟩
    simp only [tm, hf, letL]
    simpa [letC_len, letL] using Mt.app (Mt.plain (letC S.p s h (some j) (tm S v h ++ popN S.p s w)) h (h + ((letC S.p s h (some j) (tm S v h ++ popN S.p s w)).map encG ++ cb).length))
      (mB.at (by simp [letC_len, letL]) (by simp [letC_len, letL]; omega))
  have hf : frV w v = none := by
    cases hf : frV w v with
    | none => rfl
    | some j => exact absurd (free_fpat sa hf).1 hp
  simp only [Nd.ser] at sa
  obtain ⟨t0, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨t2, sa3⟩ := sa2.cons
  obtain ⟨saV, saB⟩ := sa3.app
  obtain ⟨cv, cb, i1, Ev, Eb, so, hV, hB, rfl, rfl⟩ := inv_lett hc t0 hp
  simp only [NB] at nb
  obtain ⟨ns, nw, nv, nb'⟩ := nb
  rw [t1, t2] at so hB hh ⊢
  obtain ⟨w0, s251, w251, nsw⟩ := so
  have hs := u_lt_of s ns 251 s251
  have hw := u_lt_of w nw 251 w251
  have hsw : s + w < 251 := by
    have := hS.ns251
    rw [UInt64.lt_iff_toNat_lt] at nsw this
    simp only [UInt64.toNat_add, toU_lt s ns, toU_lt w nw] at nsw
    have : K.ns.toNat < 251 := this; omega
  have ep : K.p = (K.p.toNat).toUInt64 := by simp [Nat.toUInt64]
  have p251 : K.p.toNat < 251 := by have := hS.p251; rw [UInt64.lt_iff_toNat_lt] at this; exact this
  have eg : em (g26 256 K.p s.toUInt64 w.toUInt64 8) (h + cv.length) = (popN K.p.toNat s w).map encG := by
    have q := em_of (F := g26 256 K.p.toNat.toUInt64 s.toUInt64 w.toUInt64 8) (B := h + cv.length + 1)
      (t := fun _ => popN K.p.toNat s w) (h := h + cv.length)
      (fun o _ => g26_exact _ p251 256 w s o (by omega) hsw) (by omega)
    rwa [← ep] at q
  rw [eg] at hB hh ⊢
  simp only [List.length_append, List.length_map, popN_len] at hh hB
  obtain ⟨e1, mV, eV, oV⟩ := IV (d + 2) (i + 3) h cv i1 Ev nv (by simpa [Nat.add_assoc] using saV) hV (by omega)
    (by omega)
  subst e1
  obtain ⟨e2, mB, eB, oB⟩ := IB d _ _ cb i' Eb nb' (by simpa [Nat.add_assoc] using saB) hB hd (by omega)
  have q1 := eV (by omega); subst q1
  have lV : cv.length = lnV S v := by rw [mV.len, tm_len]
  refine ⟨by simp only [e2, Nd.ser, List.length_cons, List.length_append]; omega, ?_, fun h2 => by simp [eB h2], ⟨fun _ => oV, oB⟩⟩
  simp only [tm, hf, letC, letL, List.nil_append, hS.p]
  have m1 := Mt.app (mV.retarget (h + (cv ++ (popN K.p.toNat s w).map encG ++ cb).length))
    (Mt.plain (popN K.p.toNat s w) _ (h + (cv ++ (popN K.p.toNat s w).map encG ++ cb).length))
  have m2 := Mt.app m1 (mB.at (by simp [tm_len, popN_len, lV]; omega) (by simp [popN_len]; omega))
  simpa [lV, popN_len, List.append_assoc, Nat.add_assoc] using m2

end cg
end Templates
