/- Nano/Ownership/OwnWF: well-formedness of parser outputs for the ownership-stage proof.
(1) `NdAr`: every PRIM node has its arity (`OwnP.primAr`) — a context-free fuel induction over ParSpec's expression parser
    (`Nd.ser` has no argument count for PRIM, so this is what makes the serialization readable).
(2) `TyN → WFN`: the slot / width / call-id bounds of `OwnP.WFN` follow from D's kinding (`MainTy.TyN`, every slot read or
    written lies below Γ.length = nslots) once `nslots < 2^20` and the def count is < 2^64.  These bounds are the
    hypothesis `Bnd`; `Bnd` is proved from the parser width cap in Nano/Main/ParCapBnd.lean (`parsed_bnd`).
(3) `parsed_wfp : ParsesProgram ts p → Bnd p → WFP p`. -/
import Nano.Ownership.OwnPRoot
import Nano.Parser.MainTyP
namespace OwnWF
open ParSpec OwnP OwnSpec NanoMain

mutual
/-- every PRIM node has the arity of its primitive -/
def NdAr : Nd → Prop
  | .const _ => True
  | .loc _ _ => True
  | .bin _ a b => NdAr a ∧ NdAr b
  | .ite _ a b t e => NdAr a ∧ NdAr b ∧ NdAr t ∧ NdAr e
  | .letE _ _ v b => NdAr v ∧ NdAr b
  | .pair cs => NdArL cs
  | .call _ as => NdArL as
  | .prim p as => primAr p as ∧ NdArL as
  | .loop z s => NdAr z ∧ NdAr s
  | .cont e => NdAr e
def NdArL : List Nd → Prop
  | [] => True
  | n :: r => NdAr n ∧ NdArL r
end

theorem ndArL_iff : ∀ cs : List Nd, NdArL cs ↔ ∀ c ∈ cs, NdAr c
  | [] => by simp [NdArL]
  | c :: r => by simp [NdArL, ndArL_iff r]

def notInp : Ps → Bool | .inp => false | _ => true

theorem dropInp_len : ∀ (ps : List Ps) (xs : List Nd), xs.length = ps.length → (dropInp ps xs).length = (ps.filter notInp).length
  | [], [], _ => rfl
  | p :: ps, x :: xs, h => by
    have ih := dropInp_len ps xs (by simpa using h)
    simp only [dropInp, List.zip_cons_cons, List.filterMap_cons] at ih ⊢
    cases p <;> simp [ih] <;> rfl

/-- the prim table: the non-input arguments are exactly `dsP pid` many -/
theorem prim_arity {t pid : Nat} {ps : List Ps} {rs : Sh} (h : primSig t = some (pid, ps, rs)) (xs : List Nd)
    (hl : xs.length = ps.length) : primAr pid (dropInp ps xs) := by
  intro _ _
  rw [dropInp_len ps xs hl]
  unfold primSig at h
  split at h <;> (try cases h) <;> rfl

/-! ## (1) the parser emits `NdAr` nodes -/
theorem ndAr_cl : NdCl NdAr where
  const _ := trivial
  loc _ _ := trivial
  bin _ _ _ na nb := ⟨na, nb⟩
  nat op a b c h na nb := by
    rcases natNd_cases h with ⟨q, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨?_, (ndArL_iff _).2 (by simpa using ⟨na, nb⟩)⟩
      clear h; rcases q with rfl | rfl | rfl <;> intro _ _ <;> rfl
    · exact (ndArL_iff _).2 (by intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨na, nb⟩)
  ite _ _ _ _ _ na nb nt ne := ⟨na, nb, nt, ne⟩
  letE _ _ _ _ nw nb := ⟨nw, nb⟩
  pair _ _ h := (ndArL_iff _).2 h
  call _ _ h := (ndArL_iff _).2 h
  prim _ _ ps _ xs hp hl h := ⟨prim_arity hp xs hl, (ndArL_iff _).2 (fun x hx => h x (dropInp_mem ps xs x hx))⟩
  blt _ _ _ _ _ hp ht hl h := blt_of (fun _ he => (ndArL_iff _).2 (by simpa using he)) (fun _ _ na nb => ⟨na, nb⟩) trivial
    (fun _ _ ps _ xs hp hl h => ⟨prim_arity hp xs hl, (ndArL_iff _).2 (fun x hx => h x (dropInp_mem ps xs x hx))⟩) hp ht hl h
  hid _ h := ⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩
  one _ _ _ h := ⟨h, trivial⟩
  nil := ⟨fun _ _ => rfl, trivial⟩
  cont _ h := h

theorem pExpr_ar {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : NdAr e :=
  pExpr_nd ndAr_cl h

theorem pDef_ar {fuel defs ts di da r} (h : pDef fuel defs ts = some (di, da, r)) : NdAr da.body := by
  obtain ⟨_, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 => exact ⟨pExpr_ar hz, pExpr_ar hs⟩
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 => exact pExpr_ar hb

theorem pDefs_ar (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∀ a ∈ as, NdAr a.body
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, ts, ds, as, h => by
    unfold pDefs at h
    split at h
    · cases h
    · cases h; intro a ha; simp at ha
    · rename_i f0 heq _
      obtain rfl : f = f0 := by omega
      obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact pDef_ar hd
      · exact pDefs_ar fuel f _ _ _ _ hr a ha

theorem refParse_ar {ts : List UInt64} {p : List DefA} (h : refParse ts = some p) : ∀ d ∈ p, NdAr d.body := by
  unfold refParse at h
  obtain ⟨toks, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · split at h
    · cases h; exact pDefs_ar _ _ _ _ _ _ hd
    · cases h
  · cases h

/-! ## (2) kinding bounds every slot by nslots and every call id by the def count -/
theorem primK_le {p : Nat} {ps rs : List Kd} (h : primK p ps = some rs) : p ≤ 13 := by
  unfold primK at h; split at h <;> first | omega | cases h

mutual
theorem wfn_of {D : List Sig} (hD : D.length < 2 ^ 64) : ∀ {Γ S e ks}, TyN D Γ S e ks → Γ.length < 2 ^ 20 → NdAr e → WFN e
  | _, _, _, _, .const, _, _ => trivial
  | _, _, _, _, .loc hk, hl, _ => by have := hk.1; exact ⟨by omega, by omega⟩
  | _, _, _, _, .bin _ ha hb, hl, na => ⟨wfn_of hD ha hl na.1, wfn_of hD hb hl na.2⟩
  | _, _, _, _, .ite _ ha hb ht he, hl, na =>
    ⟨wfn_of hD ha hl na.1, wfn_of hD hb hl na.2.1, wfn_of hD ht hl na.2.2.1, wfn_of hD he hl na.2.2.2⟩
  | _, _, _, _, .letE (vs := vs) hv hw hs _ hb, hl, na => by
    have hvs : _ + vs.length ≤ _ := hw ▸ hs
    refine ⟨by omega, by omega, wfn_of hD hv hl na.1, wfn_of hD hb (by rw [setK_length hvs]; exact hl) na.2⟩
  | _, _, _, _, .pair hc, hl, na => wfl_of hD hc hl na
  | _, _, _, _, .call hc hd, hl, na => by
    have := (List.getElem?_eq_some_iff.1 hd).1
    exact ⟨by omega, wfl_of hD hc hl na⟩
  | _, _, _, _, .prim hc hp _, hl, na => ⟨by have := primK_le hp; omega, na.1, wfl_of hD hc hl na.2⟩
  | _, _, _, _, .cont he, hl, na => by simp only [WFN, NdAr] at na ⊢; exact wfn_of hD he hl na
theorem wfl_of {D : List Sig} (hD : D.length < 2 ^ 64) : ∀ {Γ cs ks}, TyL D Γ cs ks → Γ.length < 2 ^ 20 → NdArL cs → WFL cs
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons hn hr _, hl, na => ⟨wfn_of hD hn hl na.1, wfl_of hD hr hl na.2⟩
end

theorem tyN_notLoop {D : List Sig} {Γ S e ks} (h : TyN D Γ S e ks) : ∀ z s, e ≠ .loop z s := by
  intro z s e; subst e; cases h

theorem wfb_of {D : List Sig} (hD : D.length < 2 ^ 64) {Γ b ks} (h : TyB D Γ b ks) (hl : Γ.length < 2 ^ 20) (na : NdAr b) : WFB b := by
  cases h with
  | plain he =>
    have := tyN_notLoop he
    unfold WFB; split
    · rename_i z s; exact absurd rfl (this z s)
    · exact wfn_of hD he hl na
  | loop _ hz hs => exact ⟨wfn_of hD hz hl na.1, wfn_of hD hs hl na.2⟩

/-! ## (3) parser outputs -/
/-- the well-formedness the ownership-stage proof needs (header numbers, node bounds, arities) -/
def WFP (p : List DefA) : Prop := ∀ d ∈ p, d.npw < 2 ^ 64 ∧ d.nslots < 2 ^ 64 ∧ d.nres < 2 ^ 64 ∧ WFB d.body

/-- the size bounds, a hypothesis here; proved from the parser width cap in Nano/Main/ParCapBnd.lean (`parsed_bnd`) -/
def Bnd (p : List DefA) : Prop := p.length < 2 ^ 64 ∧ ∀ d ∈ p, d.nslots < 2 ^ 20 ∧ d.nres < 2 ^ 64

theorem parsed_wfp {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) (hb : Bnd p) : WFP p := by
  obtain ⟨sigs, hl, hd, _⟩ := refParse_ty h
  have har := refParse_ar h
  intro d hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  have hi' : i < sigs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨n1, n2, n3, hB⟩ := hd i d sigs[i] hi (List.getElem?_eq_getElem hi')
  obtain ⟨hs, hr⟩ := hb.2 d hm
  have hΓ : (sigs[i].1.map some ++ List.replicate (d.nslots - d.npw) none).length < 2 ^ 20 := by
    simp; omega
  have hp := hb.1
  refine ⟨by omega, by omega, hr, wfb_of (by simp; omega) hB hΓ (har d hm)⟩

end OwnWF
