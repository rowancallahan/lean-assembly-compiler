/- Nano/Ownership/OwnWF: well-formedness of parser outputs for the ownership-stage proof (box C, for O).
(1) `NdAr`: every PRIM node has its arity (`OwnP.primAr`) — a context-free fuel induction over ParSpec's expression parser
    (`Nd.ser` has no argument count for PRIM, so this is what makes the serialization readable).
(2) `TyN → WFN`: the slot / width / call-id bounds of `OwnP.WFN` follow from D's kinding (`MainTy.TyN`, every slot read or
    written lies below Γ.length = nslots) once `nslots < 2^20` and the def count is < 2^64.  The parser does NOT bound nslots
    (nested pair lets double widths), so `nslots < 2^20` is a hypothesis (Gen gives nslots < 251).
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

theorem dropInp_mem (ps : List Ps) (xs : List Nd) (x : Nd) (h : x ∈ dropInp ps xs) : x ∈ xs := by
  simp only [dropInp, List.mem_filterMap] at h
  obtain ⟨⟨p, a⟩, hm, he⟩ := h
  have := (List.of_mem_zip hm).2
  cases p <;> simp at he <;> subst he <;> exact this

def notInp : Ps → Bool | .inp => false | _ => true

theorem dropInp_len : ∀ (ps : List Ps) (xs : List Nd), xs.length = ps.length → (dropInp ps xs).length = (ps.filter notInp).length
  | [], [], _ => rfl
  | p :: ps, x :: xs, h => by
    have ih := dropInp_len ps xs (by simpa using h)
    simp only [dropInp, List.zip_cons_cons, List.filterMap_cons] at ih ⊢
    cases p <;> simp [ih] <;> rfl

theorem ar_dropInp {xs : List Nd} (h : ∀ x ∈ xs, NdAr x) (ps : List Ps) : NdArL (dropInp ps xs) :=
  (ndArL_iff _).2 fun x hx => h x (dropInp_mem ps xs x hx)

theorem ar_mkPairFlat {cs : List Nd} (h : NdArL cs) : NdAr (mkPairFlat cs) := by
  unfold mkPairFlat; split
  · simpa [NdArL] using h
  · simpa [NdAr] using h

/-- the prim table: the non-input arguments are exactly `dsP pid` many -/
theorem prim_arity {t pid : Nat} {ps : List Ps} {rs : Sh} (h : primSig t = some (pid, ps, rs)) (xs : List Nd)
    (hl : xs.length = ps.length) : primAr pid (dropInp ps xs) := by
  intro _ _
  rw [dropInp_len ps xs hl]
  unfold primSig at h
  split at h <;> (try cases h) <;> rfl

/-! ## (1) the parser emits `NdAr` nodes -/
def QE (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pExpr f cx tl ts nx = some (e, ty, r, nx') → NdAr e
def QB (f : Nat) : Prop := ∀ cx tl minp ts nx e ty r nx', pBin f cx tl minp ts nx = some (e, ty, r, nx') → NdAr e
def QL (f : Nat) : Prop := ∀ cx minp a ta ts nx e ty r nx', pLoop f cx minp a ta ts nx = some (e, ty, r, nx') → NdAr a → NdAr e
def QA (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pApp f cx tl ts nx = some (e, ty, r, nx') → NdAr e
def QC (f : Nat) : Prop := ∀ cx n ts nx e ty r nx', pCallDef f cx n ts nx = some (e, ty, r, nx') → NdAr e
def QG (f : Nat) : Prop := ∀ cx ps ts nx as r nx', pArgs f cx ps ts nx = some (as, r, nx') →
  as.length = ps.length ∧ ∀ x ∈ as, NdAr x.1
def QT (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pAtom f cx tl ts nx = some (e, ty, r, nx') → NdAr e
def QU (f : Nat) : Prop := ∀ cx ts nx e sh r nx', pTup f cx ts nx = some (e, sh, r, nx') → NdAr e

theorem qE_step (f : Nat) (hB : ∀ g ≤ f, QB g) (hE : ∀ g ≤ f, QE g) : QE (f + 1) := by
  refine pExpr_step { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ } (hB f (Nat.le_refl f)) (hE f (Nat.le_refl f))
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ nw nb; exact ⟨nw, nb⟩
  · intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ _ _ nw nb; exact ⟨nw, nb⟩
  · intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ na nb nt ne
    exact ⟨na, nb, nt, ne⟩
  · intro cx tl ts nx e ty r nx' _ nb; exact nb

theorem qB_step (f : Nat) (hA : ∀ g ≤ f, QA g) (hL : ∀ g ≤ f, QL g) : QB (f + 1) := by
  refine pBin_step { op := ?_, one := ?_ } (hA f (Nat.le_refl f)) (hL f (Nat.le_refl f))
  · intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ na nl; exact nl na
  · intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl; exact nl na

theorem qL_step (f : Nat) (hB : ∀ g ≤ f, QB g) (hL : ∀ g ≤ f, QL g) : QL (f + 1) := by
  refine pLoop_step { ret := ?_, shift := ?_, bin := ?_ } (hB f (Nat.le_refl f)) (hL f (Nat.le_refl f))
  · intro cx minp a ta ts nx na; exact na
  · intro cx minp a ta t k r' nx op p e ty rr nxr _ _ _ _ _ nl na; exact nl ⟨na, trivial⟩
  · intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nb nl na; exact nl ⟨na, nb⟩

theorem qC_step (f : Nat) (hG : ∀ g ≤ f, QG g) : QC (f + 1) := by
  refine pCallDef_step { call := ?_ } (hG f (Nat.le_refl f))
  intro cx n r nx id d as r1 nx1 _ _ ng
  exact ar_dropInp (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy) _

theorem qG_step (f : Nat) (hT : ∀ g ≤ f, QT g) (hG : ∀ g ≤ f, QG g) : QG (f + 1) := by
  refine pArgs_step { nil := ?_, cons := ?_ } (hT f (Nat.le_refl f)) (hG f (Nat.le_refl f))
  · intro cx ts nx; exact ⟨rfl, fun _ h => by simp at h⟩
  · intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ _ _ na ng
    refine ⟨by simp [ng.1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact na
    · exact ng.2 x hx

theorem qA_step (f : Nat) (hT : ∀ g ≤ f, QT g) (hG : ∀ g ≤ f, QG g) (hC : ∀ g ≤ f, QC g) : QA (f + 1) := by
  refine pApp_step { prim := ?_, atom := ?_, cont := ?_, self := ?_, call := ?_ } (hT f (Nat.le_refl f))
    (hG f (Nat.le_refl f)) (hC f (Nat.le_refl f))
  · intro cx tl t r nx pid ps rs as r1 nx1 hps _ ng
    exact ⟨prim_arity hps _ (by simp [ng.1]), ar_dropInp (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy) _⟩
  · intro cx tl ts nx e ty r nx' _ nt; exact nt
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ _ ng
    exact ar_mkPairFlat (ar_dropInp (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy) _)
  · intro cx n fn r1 nx sn sps s0 as r2 nx2 _ _ _ _ _ ng
    exact ⟨trivial, ar_dropInp (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ng.2 y hy) _⟩
  · intro cx tl n r nx e ty r' nx' _ _ nc; exact nc

theorem qU_step (f : Nat) (hE : ∀ g ≤ f, QE g) (hU : ∀ g ≤ f, QU g) : QU (f + 1) := by
  refine pTup_step { last := ?_, more := ?_ } (hE f (Nat.le_refl f)) (hU f (Nat.le_refl f))
  · intro cx r nx e t r2 nx1 s _ _ n1; exact n1
  · intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ _ _ n1 n2; exact ⟨n1, n2, trivial⟩

theorem qT_step (f : Nat) (hE : ∀ g ≤ f, QE g) (hU : ∀ g ≤ f, QU g) : QT (f + 1) := by
  refine pAtom_step { num := ?_, lnil := ?_, bnew := ?_, var := ?_, inp := ?_, const := ?_, paren := ?_, tup := ?_ }
    (hE f (Nat.le_refl f)) (hU f (Nat.le_refl f))
  · intros; trivial
  · intros; exact ⟨fun _ _ => rfl, trivial⟩
  · intros; exact ⟨fun _ _ => rfl, trivial⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro cx tl r nx e t r2 nx1 _ n1; exact n1
  · intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ _ _ _ n1 n3; exact ⟨n1, n3, trivial⟩

theorem q_all : ∀ f, ∀ g ≤ f, QE g ∧ QB g ∧ QL g ∧ QA g ∧ QC g ∧ QG g ∧ QT g ∧ QU g :=
  p_fuel_le qE_step qB_step qL_step qA_step qC_step qG_step qT_step qU_step

theorem pExpr_ar {f cx tl ts nx e ty r nx'} (h : pExpr f cx tl ts nx = some (e, ty, r, nx')) : NdAr e :=
  (q_all f f (Nat.le_refl _)).1 _ _ _ _ _ _ _ _ h

theorem pDef_ar {fuel defs ts di da r} (h : pDef fuel defs ts = some (di, da, r)) : NdAr da.body := by
  unfold pDef at h
  repeat' (first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
       first
       | exact ⟨pExpr_ar (by assumption), pExpr_ar (by assumption)⟩
       | exact pExpr_ar (by assumption))
    | split at h
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
       repeat (obtain ⟨_, h⟩ := h)))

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
theorem primK_le {p : Nat} {ps rs : List Kd} (h : primK p ps = some rs) : p ≤ 9 := by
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
  | _, _, _, .cons hn hr, hl, na => ⟨wfn_of hD hn hl na.1, wfl_of hD hr hl na.2⟩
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

/-- the size bounds the parser cannot give (Gen: nslots, nres < 251; the def count is below the token count) -/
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
