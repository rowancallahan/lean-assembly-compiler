/- Nano/SelfHost/Bridge/DropTop: **the program that the ownership stage writes**: it is linear and typed (`GenP`), its numbers are small enough for Gen (`DB`), and without
frees it gives the value of the parser's program: `stage_ok`.  Nothing is assumed of the stage's output but that there is one. -/
import Nano.SelfHost.Bridge.DropP
import Nano.SelfHost.Bridge.KdOwn
import Nano.SelfHost.Bridge.GenP
import Nano.SelfHost.Bridge.EraseOwn
import Nano.Run.NdProgW
theorem Templates.len_flatMap_mem {d : ParSpec.DefA} : ∀ {p : List ParSpec.DefA}, d ∈ p → d.ser.length ≤ (p.flatMap ParSpec.DefA.ser).length
  | _ :: _, .head _ => by simp
  | _ :: _, .tail _ h => by have := Templates.len_flatMap_mem h; simp only [List.flatMap_cons, List.length_append]; omega
namespace NanoMain
open ParSpec OwnSpec Templates
open NumP (kids)

/-- the lists of the defs before agree with their signatures D -/
structure Lens (D : List Sig) (ids : List Bool) (ps rs : List (List Nat)) : Prop where
  p : ps.length = D.length
  r : rs.length = D.length
  i : ids.length = D.length
  eq : ∀ (i : Nat) P R sg, ps[i]? = some P → rs[i]? = some R → D[i]? = some sg → P.length = sg.1.length ∧ R.length = sg.2.length
  id : ∀ (i : Nat) sg, ids.getD i false = true → D[i]? = some sg → sg.1.length = sg.2.length

theorem get_snoc {α : Type} {l : List α} {a x : α} {i : Nat} (h : (l ++ [a])[i]? = some x) : (i < l.length ∧ l[i]? = some x) ∨ (i = l.length ∧ x = a) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_append_left hi] at h; exact .inl ⟨hi, h⟩
  · have : i = l.length := by have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
    subst this; rw [List.getElem?_concat_length] at h; cases h; exact .inr ⟨rfl, rfl⟩
theorem Lens.idOK {D ids ps rs sg} (h : Lens D ids ps rs) : IdOK (D ++ [sg]) ids := fun i a c hi hd => by
  have hl : i < ids.length := Decidable.byContradiction fun hc => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi; cases hi
  rw [List.getElem?_append_left (by rw [← h.i]; exact hl)] at hd; exact h.id i (a, c) hi hd
theorem Lens.cxD {D ids ps rs sg} (h : Lens D ids ps rs) {K : List Nat} {npw : Nat} {sR : Option (List Nat)} (hs : ∀ R, sR = some R → sg.2.length = R.length) :
    CxD { ps, rs, K, npw, selfR := sR, ids } (D ++ [sg]) := by
  have hp := h.p; have hr := h.r; have hi := h.i
  refine ⟨fun i P R h1 h2 => ?_, fun R h1 => ⟨sg, by simp only; rw [h.p, List.getElem?_concat_length], hs R h1⟩, fun i P R h0 h1 h2 => ?_, ?_⟩
  · have hl : i < D.length := by rw [← h.p]; exact (List.getElem?_eq_some_iff.1 h1).1
    exact ⟨D[i], by rw [List.getElem?_append_left hl, List.getElem?_eq_getElem hl], (h.eq i P R _ h1 h2 (List.getElem?_eq_getElem hl)).2.symm⟩
  · have hl : i < D.length := by rw [← h.p]; exact (List.getElem?_eq_some_iff.1 h1).1
    have a := h.eq i P R _ h1 h2 (List.getElem?_eq_getElem hl); have b := h.id i _ h0 (List.getElem?_eq_getElem hl); omega
  · simp only; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- a def that the ownership rules accept has its slots in range -/
theorem rgB_ok {D ids ps rs sg} (h : Lens D ids ps rs) {K : List Nat} {d : DefA} {R : List Nat} (hd : defOk ids ps rs K d = some R) (hr : d.nres = sg.2.length) (b : Nat) :
    RgB (D ++ [sg]) ids b d.nslots d.body := by
  obtain ⟨hKl, hpn, hRl, -⟩ := defOk_res hd
  unfold defOk at hd; rw [ite_eq_left ⟨hKl, hpn⟩] at hd
  obtain ⟨k, h1, hk⟩ := Option.bind_eq_some_iff.1 hd
  have hk : k.length = d.nres := by split at hk; assumption; cases hk
  simp only at h1
  generalize d.body = B at h1 ⊢
  by_cases hl : ∃ z s, B = .loop z s
  · obtain ⟨z, s, rfl⟩ := hl
    simp only at h1
    obtain ⟨z0, a1, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨z1, a2, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨s0, a3, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨s1, a4, h1⟩ := Option.bind_eq_some_iff.1 h1
    have e : z1.2 = k := by split at h1; exact Option.some.inj h1; cases h1
    have b1 := (chk_rg (h.cxD (sg := sg) fun _ h => by cases h) b z a1).1
    have b2 := (chk_rg (h.cxD (sg := sg) (sR := some z1.2) fun R h => by cases h; rw [e]; omega) b s a3).1
    rw [← hKl]; exact ⟨b1, b2⟩
  · have h1 : ((chk { ps, rs, K, npw := d.npw, ids } B (List.replicate d.nslots false)).bind fun x => (tr x.1 x.2).map fun y => y.2) = some k := by
      cases B <;> first | exact h1 | exact absurd ⟨_, _, rfl⟩ hl
    obtain ⟨x, a1, -⟩ := Option.bind_eq_some_iff.1 h1
    have b1 := (chk_rg (h.cxD (sg := sg) fun _ h => by cases h) b B a1).1
    rw [← hKl]; exact rgB_of b1

theorem id_len {D : List Sig} {G : Nat → Prop} {g : Prop} {d : DefA} {sg : Sig} (h : TyGDef D G g d sg) (hi : isId d = true) : sg.1.length = sg.2.length := by
  obtain ⟨t1, -, -, t4⟩ := h
  have hb : d.body = .loc 0 d.npw := by
    unfold isId at hi; split at hi
    · rename_i w hw; rw [hw, beq_iff_eq.1 hi]
    · cases hi
  rw [hb] at t4
  cases t4 with
  | plain t => cases t with | loc hk => rw [(known_iff.1 hk).2.1, t1]

/-- **the program**: the defs pairwise, from the first on -/
theorem chk_prog : ∀ (p' p : List DefA) (Ks : List (List Nat)) {D sl : List Sig} {ids : List Bool} {ps rs : List (List Nat)}, Lens D ids ps rs → progI ids ps rs Ks p' = true → ErasL D.length p' p →
    sl.length = p.length → (∀ (i : Nat) d sg, p[i]? = some d → sl[i]? = some sg → TyDef (D ++ sl.take (i + 1)) d sg) → (∀ (i : Nat) d, p[i]? = some d → SelfOK (D.length + i) d = true) →
    ChkP D p' p ∧ (∀ (i : Nat) d sg, p'[i]? = some d → sl[i]? = some sg → ∃ G0 g0, TyGDef (D ++ sl.take (i + 1)) G0 g0 d sg) ∧ ∀ (i : Nat) d, p'[i]? = some d → SelfOK (D.length + i) d = true
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _ => ⟨.nil, fun i d sg h => by simp at h, fun i d h => by simp at h⟩
  | d' :: p', d :: p, Ks, D, sl, ids, ps, rs, hL, hO, .cons he hE, hl, hT, hS => by
    match sl, hl with
    | sg :: sl, hl =>
    match Ks, hO with
    | [], hO => cases hO
    | K :: Ks, hO =>
    simp only [progI] at hO
    split at hO
    · rename_i R hd
      have t0 : TyDef (D ++ [sg]) d sg := by simpa using hT 0 d sg rfl rfl
      have s0 : SelfOK D.length d = true := by simpa using hS 0 d rfl
      have hI := hL.idOK (sg := sg)
      obtain ⟨hKl, hpn, hRl, -⟩ := defOk_res hd
      have key : (d' = d ∨ ∃ I, IdOK (D ++ [sg]) I ∧ Chkd (D ++ [sg]) I d' d) ∧ (∃ G0 g0, TyGDef (D ++ [sg]) G0 g0 d' sg) ∧ SelfOK D.length d' = true := by
        rcases he with rfl | ⟨-, -, -, e4, e5, -, -, e7, e8⟩
        · exact ⟨.inl rfl, ⟨_, _, t0.g.1⟩, s0⟩
        · have hc := e8 (rgB_ok hL (sg := sg) hd (by rw [e4]; exact t0.2.2.1.symm) d.nslots)
          have w := wk_def hI t0 hc (by omega) e7 s0
          exact ⟨.inr ⟨_, hI, hc⟩, ⟨_, _, w.1⟩, w.2⟩
      obtain ⟨k1, ⟨G0, g0, k2⟩, k3⟩ := key
      have hL' : Lens (D ++ [sg]) (ids ++ [isId d']) (ps ++ [K.take d'.npw]) (rs ++ [R]) := by
        have hp := hL.p; have hr := hL.r; have hi := hL.i
        refine ⟨by simp [hp], by simp [hr], by simp [hi], fun i P R' sg' h1 h2 h3 => ?_, fun i sg' h1 h2 => ?_⟩
        · rcases get_snoc h1 with ⟨q1, h1⟩ | ⟨q1, rfl⟩ <;> rcases get_snoc h2 with ⟨q2, h2⟩ | ⟨q2, rfl⟩ <;> rcases get_snoc h3 with ⟨q3, h3⟩ | ⟨q3, rfl⟩ <;> try omega
          · exact hL.eq i P R' sg' h1 h2 h3
          · have := k2.1; have := k2.2.2.1; simp; omega
        · rcases get_snoc h2 with ⟨q2, h2⟩ | ⟨q2, rfl⟩
          · refine hL.id i sg' ?_ h2
            rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at h1
          · rw [q2, ← hi, List.getD_eq_getElem?_getD, List.getElem?_concat_length] at h1; exact id_len k2 h1
      have ih := chk_prog p' p Ks (D := D ++ [sg]) (sl := sl) hL' hO (by simpa using hE) (by simpa using hl) (fun i d sg' h1 h2 => by simpa using hT (i + 1) d sg' h1 h2)
        (fun i d h => by have := hS (i + 1) d h; rwa [show (D ++ [sg]).length + i = D.length + (i + 1) by simp; omega])
      refine ⟨.cons t0 k1 ih.1, fun i d sg' h1 h2 => ?_, fun i d h => ?_⟩
      · cases i with
        | zero => cases h1; cases h2; exact ⟨G0, g0, by simpa using k2⟩
        | succ i => simpa using ih.2.1 i d sg' h1 h2
      · cases i with
        | zero => cases h; exact k3
        | succ i => have := ih.2.2 i d h; rwa [show (D ++ [sg]).length + i = D.length + (i + 1) by simp; omega] at this
    · cases hO

/-! ## the numbers -/
theorem ar_g33 {p : Nat} (h1 : 1 ≤ p) (h : p ≤ 10) : (C.o11 (OwnP.u p)).toNat = (C.g33 p.toUInt64).toNat := by
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
mutual
theorem nb_g {D : List Sig} {G : Nat → Prop} {g : Prop} (np : Nat) (hD : D.length < 2 ^ 32) : ∀ {Γ S e ks}, TyG D G g Γ S e ks → Γ.length < 2 ^ 32 → (S ≠ none → 1 ≤ np) → WA e → NB np e
  | _, _, _, _, .const, _, _, _ => trivial
  | _, _, _, _, .loc hk, hl, _, _ => ⟨by have := hk.1; omega, by have := hk.1; omega⟩
  | _, _, _, _, .bin o a b, hl, _, w =>
    ⟨by have := o.2; omega, nb_g np hD a hl (fun h => absurd rfl h) (w.kid _ (by simp [kids])), nb_g np hD b hl (fun h => absurd rfl h) (w.kid _ (by simp [kids]))⟩
  | _, _, _, _, .ite o a b t e, hl, hs, w =>
    ⟨by rcases o with h | h | h <;> omega, nb_g np hD a hl (fun h => absurd rfl h) (w.kid _ (by simp [kids])), nb_g np hD b hl (fun h => absurd rfl h) (w.kid _ (by simp [kids])),
      nb_g np hD t hl hs (w.kid _ (by simp [kids])), nb_g np hD e hl hs (w.kid _ (by simp [kids]))⟩
  | _, _, _, _, .letE (v := v) hv hw hsl _ hb, hl, hs, w => by
    have wv := w.kid v (by simp [kids])
    refine ⟨by omega, by omega, ?_, nb_g np hD hb (by rw [setK_length (by omega)]; exact hl) hs (w.kid _ (by simp [kids]))⟩
    cases hv with
    | val hv => exact nb_g np hD hv hl (fun h => absurd rfl h) wv
    | free hk _ =>
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨by omega, (by decide : 1 = (C.g33 (Nat.toUInt64 10)).toNat), ⟨by omega, by omega⟩, trivial⟩
  | _, _, _, _, .pair hc, hl, _, w => ⟨w.hd, nbL_g np hD hc hl fun c hc => w.kid c hc⟩
  | _, _, _, _, .call hc hd _, hl, _, w => ⟨by have := (List.getElem?_eq_some_iff.1 hd).1; omega, w.hd.2, nbL_g np hD hc hl fun c hc => w.kid c hc⟩
  | _, _, _, _, .prim hc hp _, hl, _, w => by
    have h9 := OwnWF.primK_le hp
    exact ⟨by omega, by rw [w.hd.2, ar_g33 (by rcases kinds_cases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> omega) (by omega)], nbL_g np hD hc hl fun c hc => w.kid c hc⟩
  | _, _, _, _, .cont he, hl, hs, w => ⟨hs (by simp), nb_g np hD he hl (fun h => absurd rfl h) (w.kid _ (by simp [kids]))⟩
theorem nbL_g {D : List Sig} {G : Nat → Prop} {g : Prop} (np : Nat) (hD : D.length < 2 ^ 32) : ∀ {Γ cs ks}, TyGL D G g Γ cs ks → Γ.length < 2 ^ 32 → (∀ c ∈ cs, WA c) → NBL np cs
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons hn hr _, hl, w => ⟨nb_g np hD hn hl (fun h => absurd rfl h) (w _ (by simp)), nbL_g np hD hr hl fun c hc => w c (by simp [hc])⟩
end
theorem nb_def {D : List Sig} {G : Nat → Prop} {g : Prop} {d : DefA} {sg : Sig} (hD : D.length < 2 ^ 32) (h : TyGDef D G g d sg) (hn : d.nslots < 2 ^ 32) (w : WA d.body) : NB d.npw d.body := by
  obtain ⟨t1, t2, -, t4⟩ := h
  have l : (sg.1.map some ++ List.replicate (d.nslots - d.npw) none).length < 2 ^ 32 := by simp; omega
  generalize hΓ : sg.1.map some ++ List.replicate (d.nslots - d.npw) none = Γ at t4 l
  generalize d.body = B at t4 w ⊢
  cases t4 with
  | plain t => exact nb_g _ hD t l (fun h => absurd rfl h) w
  | loop hg tz ts =>
    have e := pre_uniq (hΓ.trans hg : _ = List.map some (.w :: _) ++ _)
    have : 1 ≤ d.npw := by rw [t1, e]; simp
    exact ⟨nb_g _ hD tz l (fun h => absurd rfl h) (w.kid _ (by simp [kids])), nb_g _ hD ts l (fun _ => this) (w.kid _ (by simp [kids]))⟩

theorem erasL_get : ∀ {k : Nat} {p' p : List DefA}, ErasL k p' p → p'.length = p.length ∧ ∀ (i : Nat) d' d, p'[i]? = some d' → p[i]? = some d → Eras (k + i) d' d
  | _, _, _, .nil => ⟨rfl, fun i d' d h => by simp at h⟩
  | k, _, _, .cons h hr => by
    obtain ⟨a, b⟩ := erasL_get hr
    refine ⟨by simp [a], fun i d' d h1 h2 => ?_⟩
    cases i with
    | zero => cases h1; cases h2; exact h
    | succ i => have := b i d' d h1 h2; rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem defs_le : ∀ p : List DefA, p.length ≤ (p.flatMap DefA.ser).length
  | [] => Nat.le_refl _
  | d :: p => by have := defs_le p; have := defSer_len d; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- **what the stage makes of the parser's program p**: a program p' that Gen's proof is about, with the value of p -/
structure StageOut (p p' : List DefA) : Prop where
  lin : ∃ Ks, progOk [] [] Ks p' = true ∧ ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2
  gen : GenP p'
  db : ∀ d ∈ p', DB d
  wa : ∀ d ∈ p', WA d.body
  len : (serialize p').length < 2 ^ 31
  sem : ∀ (κ : Nat) (inp out : List UInt8), SemF κ p' inp = .ok out ↔ Sem κ p inp = .ok out
  /-- def by def -/
  defs : ∀ (inp : List UInt8) (κ : Nat), MsS (meansF inp κ [] p') (means inp κ [] p)
  ty : ∀ sigs, TyProg p sigs → ∃ G, TyGProg p' sigs G
theorem StageOut.cap {p p' : List DefA} (h : StageOut p p') {κ : Nat} {inp : List UInt8} (hc : Sem κ p inp = .error .cap) : SemF κ p' inp = .error .cap := by
  have ns := h.gen.not_stuck κ inp
  rcases hs : SemF κ p' inp with e | y
  · cases e with
    | cap => rfl
    | stuck => exact absurd hs ns
  · rw [(h.sem κ inp y).1 hs] at hc; cases hc

/-- the words of the parser's programs are those of trees -/
theorem parsed_wa {ts : List UInt64} {p : List DefA} (hp : ParsesProgram ts p) (hb : OwnWF.Bnd p) (hl : (serialize p).length < 2 ^ 31) : ∀ d ∈ p, WA d.body := by
  obtain ⟨sigs, hsl, hty, hlast⟩ := refParse_ty hp
  have har := OwnWF.refParse_ar hp
  have hpl := defs_le p
  have hl' : (p.flatMap DefA.ser).length < 2 ^ 31 := by simp only [serialize, List.length_cons] at hl; omega
  intro d hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  have hi' : i < sigs.length := by rw [hsl]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨n1, n2, n3, hB⟩ := hty i d sigs[i] hi (List.getElem?_eq_getElem hi')
  have hs : d.ser.length ≤ (p.flatMap DefA.ser).length := len_flatMap_mem hm
  simp only [serialize, List.length_cons] at hl
  rw [defSer_len] at hs
  have hn := (hb.2 d hm).1
  have hD : (sigs.take (i + 1)).length < 2 ^ 64 := by simp; have := hb.1; omega
  have hΓ : (sigs[i].1.map some ++ List.replicate (d.nslots - d.npw) none).length < 2 ^ 20 := by simp; omega
  have na := har d hm
  generalize d.body = B at hB hs na ⊢
  cases hB with
  | plain t => exact wa_of hD t hΓ na (by omega)
  | loop _ tz ts =>
    simp only [Nd.ser, List.length_cons, List.length_append] at hs
    have w1 := wa_of hD tz hΓ na.1 (by omega); have w2 := wa_of hD ts hΓ na.2 (by omega)
    exact .mk trivial (by simp only [kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨w1, w2⟩)

/-- **the ownership stage**, for the parser's program: its output, if there is one, is a program as `StageOut` says -/
theorem stage_ok {ts : List UInt64} {p : List DefA} (hp : ParsesProgram ts p) (hb : OwnWF.Bnd p) (hDB : ∀ d ∈ p, DB d) (hl : (serialize p).length < 2 ^ 31)
    (h : C.o41 (serialize p) ≠ []) : ∃ p', C.o41 (serialize p) = serialize p' ∧ StageOut p p' := by
  obtain ⟨sigs, hsl, hty, hlast⟩ := refParse_ty hp
  have hsf := refParse_selfOK hp
  have wf := OwnWF.parsed_wfp hp hb
  have hpl := defs_le p
  have hl' : (p.flatMap DefA.ser).length < 2 ^ 31 := by simp only [serialize, List.length_cons] at hl; omega
  have wa := parsed_wa hp hb hl
  obtain ⟨p', Ks, e1, e2, e3, e4, e5⟩ := o41_ok (fun d hd => ⟨wf d hd, wa d hd⟩) (by omega) h
  obtain ⟨c1, c2, c3⟩ := chk_prog p' p Ks (D := []) (sl := sigs) (ids := []) (ps := []) (rs := []) ⟨rfl, rfl, rfl, fun i P R sg h => by simp at h, fun i sg h => by simp at h⟩
    e2 e4 hsl (by simpa using hty) (by simpa using hsf)
  obtain ⟨q1, q2⟩ := erasL_get e4
  have hW : ∀ (i : Nat) d sg, p'[i]? = some d → sigs[i]? = some sg → ∃ G0 g0, TyGDef (sigs.take (i + 1)) G0 g0 d sg := by simpa using c2
  have hN : ∀ d ∈ p', DB d ∧ WA d.body := fun d' hm => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hd : p[i]? = some p[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := hDB p[i] (List.getElem_mem _)
    rcases q2 i d' p[i] hi hd with rfl | ⟨r1, r2, r3, r0, r4, -, r6, -, r8⟩
    · exact ⟨hDB _ (List.getElem_mem _), wa _ (List.getElem_mem _)⟩
    · obtain ⟨G0, g0, t⟩ := hW i d' sigs[i] hi (List.getElem?_eq_getElem (by omega))
      obtain ⟨-, -, n3, -⟩ := hty i _ sigs[i] hd (List.getElem?_eq_getElem (by omega))
      have nr := t.2.2.1
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, nb_def (by simp; omega) t (by omega) r6⟩, r6⟩
  refine ⟨p', e1, ⟨Ks, e2, e3⟩, ⟨⟨sigs, _, kb_prog (by omega) hW hlast e2 e3⟩, by simpa using c3⟩, fun d' hm => (hN d' hm).1, fun d' hm => (hN d' hm).2, ?_, erased_same c1, fun inp κ => means_same (erP_of c1 (ms := []) (fun i f sg h _ => by simp at h) rfl) ⟨rfl, fun i f' f h1 _ => by simp at h1⟩, fun sigs' ⟨hsl', hty', hlast'⟩ => by
      obtain ⟨-, c2', -⟩ := chk_prog p' p Ks (D := []) (sl := sigs') (ids := []) (ps := []) (rs := []) ⟨rfl, rfl, rfl, fun i P R sg h => by simp at h, fun i sg h => by simp at h⟩
        e2 e4 hsl' (by simpa using hty') (by simpa using hsf)
      exact ⟨_, kb_prog (by omega) (by simpa using c2') hlast' e2 e3⟩⟩
  rcases e5 with rfl | e5
  · exact hl
  · omega

/-- the words of a program are those of no other -/
theorem serialize_inj {p p' : List DefA} (h1 : ∀ d ∈ p, DB d ∧ WA d.body) (h2 : ∀ d ∈ p', DB d ∧ WA d.body) (h : serialize p = serialize p') : p = p' := by
  replace h : p.flatMap DefA.ser = p'.flatMap DefA.ser := (List.cons.inj h).2
  induction p generalizing p' with
  | nil => cases p' with
    | nil => rfl
    | cons d p' => simp [DefA.ser] at h
  | cons d p ih => cases p' with
    | nil => simp [DefA.ser] at h
    | cons d' p' =>
      obtain ⟨⟨a1, a2, a3, a4, a5, -⟩, wd⟩ := h1 d (by simp)
      obtain ⟨⟨b1, b2, b3, b4, b5, -⟩, wd'⟩ := h2 d' (by simp)
      simp only [List.flatMap_cons, DefA.ser, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨e1, e2, e3, e4, e5, h⟩ := h
      have inj : ∀ {m n : Nat}, m < 2 ^ 32 → n < 2 ^ 32 → m.toUInt64 = n.toUInt64 → m = n := fun h1 h2 h => (OwnP.u_inj (Nat.lt_trans h1 (by decide)) (Nat.lt_trans h2 (by decide))).1 h
      have eb : [d.body] = [d'.body] := ser_inj _ [d.body] [d'.body] 0 (Nat.le_refl _) rfl (by simpa using wd) (by simpa using wd')
        (at_drop (x := d.body.ser ++ ([21] ++ p.flatMap DefA.ser)) (rest := [21] ++ p.flatMap DefA.ser) (by simp [serL]))
        (at_drop (rest := [21] ++ p'.flatMap DefA.ser) (by rw [List.drop_zero]; simpa [serL, DefA.ser] using h))
      have eb : d.body = d'.body := (List.cons.inj eb).1
      rw [eb] at h
      have h := (List.append_cancel_left h : [21] ++ p.flatMap DefA.ser = [21] ++ p'.flatMap DefA.ser)
      have hr := ih (fun d hd => h1 d (by simp [hd])) (fun d hd => h2 d (by simp [hd])) (List.append_cancel_left h)
      rw [hr]; congr 1
      cases d; cases d'; simp only at *
      rw [inj a1 b1 e1, inj a2 b2 e2, inj a3 b3 e3, inj a4 b4 e4, inj a5 b5 e5, eb]
/-- what the stage writes is known by its words -/
theorem stage_eq {ts : List UInt64} {p p' : List DefA} (hp : ParsesProgram ts p) (hb : OwnWF.Bnd p) (hDB : ∀ d ∈ p, DB d) (hl : (serialize p).length < 2 ^ 31)
    (h : C.o41 (serialize p) = serialize p') (h' : ∀ d ∈ p', DB d ∧ WA d.body) : StageOut p p' := by
  obtain ⟨q, e, hq⟩ := stage_ok hp hb hDB hl (by rw [h]; simp [serialize])
  rwa [serialize_inj (fun d hd => ⟨hq.db d hd, hq.wa d hd⟩) h' (e.symm.trans h)] at hq
end NanoMain
