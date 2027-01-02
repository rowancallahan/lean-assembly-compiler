/- Nano/Parser/MainTyP: ParSpec's parser only produces WELL-KINDED programs (`NanoMain.TyProg`), hence (with
`MainTy.sem_ok`) `ParsesProgram ts p → Sem κ p inp ≠ .error .stuck`. -/
import Nano.SelfHost.Bridge.MainTy
import Nano.Parser.ParInduct

namespace NanoMain
open ParSpec

def _root_.ParSpec.Sh.kinds : Sh → List Kd
  | .uw => [.w] | .bf => [.b] | .ls => [.b] | .nt => [.w] | .b8 => [.w] | .big => [.w] | .w32 => [.w] | .huge => [.w] | .any => [.w] | .p a b => a.kinds ++ b.kinds
def _root_.ParSpec.Ps.kinds : Ps → List Kd | .inp => [] | .fuel => [.w] | .sh s => s.kinds
/-- `ty` describes values of kinds `ks` (`bot`: a CONTINUE, any) -/
def _root_.ParSpec.Ty.fits : Ty → List Kd → Prop
  | .s sh, ks => ks = sh.kinds | .lit, ks => ks = [.w] | .inp, ks => ks = [] | .bot, _ => True
def sigOf (d : DefI) : Sig := (d.params.flatMap Ps.kinds, d.res.kinds)
def selfK (cx : Cx) : Option (List Kd) := cx.self.map fun (_, sps) => sps.flatMap Ps.kinds
/-- the CONTINUE kinds `S` are right for a parse with tail flag `tl` -/
def SOK (cx : Cx) (tl : Bool) (S : Option (List Kd)) : Prop := tl = false ∨ cx.self = none ∨ S = selfK cx

/-- every binding of the parse environment lies below the slot counter and is known in `Γ` -/
def EnvT (env : List (List Nat × Nat × Ps)) (Γ : List (Option Kd)) (nx : Nat) : Prop :=
  (∀ e ∈ env, e.2.1 + e.2.2.width ≤ nx ∧ e.2.1 + e.2.2.width ≤ Γ.length ∧
    ∀ s, e.2.2 = .sh s → known Γ e.2.1 s.width s.kinds) ∧
  (∀ k, nx ≤ k → k < Γ.length → Γ[k]? = some none) ∧
  -- G5: the fuel binding is slot 0, a word (a non-tail self-call passes `loc 0 1`)
  (∀ e ∈ env, e.2.2 = .fuel → e.2.1 = 0 ∧ known Γ 0 1 [.w])

/-- the signatures a parse may call (G5): the earlier defs, and in a loop's step arm the def itself -/
def DT (cx : Cx) : List Sig :=
  cx.defs.map sigOf ++ (match cx.self with | some (_, sps) => [(Kd.w :: sps.flatMap Ps.kinds, cx.sres.kinds)] | none => [])

theorem _root_.ParSpec.Sh.kinds_length : ∀ s : Sh, s.kinds.length = s.width
  | .uw => rfl | .bf => rfl | .ls => rfl | .nt => rfl | .b8 => rfl | .big => rfl | .w32 => rfl | .huge => rfl | .any => rfl
  | .p a b => by simp [Sh.kinds, Sh.width, a.kinds_length, b.kinds_length]

theorem _root_.ParSpec.Ps.kinds_length : ∀ p : Ps, p.kinds.length = p.width
  | .inp => rfl | .fuel => rfl | .sh s => s.kinds_length

theorem tyMatch_fits (p : Ps) (t : Ty) (h : tyMatch p t = true) : t.fits p.kinds := by
  unfold tyMatch at h
  split at h <;> first | (subst_vars; rfl) | rfl | (simp at h; done) | (simp at h; subst h; rfl)

theorem primSig_ok : ∀ t pid ps rs, primSig t = some (pid, ps, rs) → primK pid (ps.flatMap Ps.kinds) = some rs.kinds := by
  intro t pid ps rs h
  unfold primSig at h
  split at h <;> cases h <;> rfl

theorem primSig_noarg {t pid ps rs} (h : primSig t = some (pid, ps, rs)) (h0 : pid = 1 ∨ pid = 3 ∨ pid = 5)
    (as : List Nd) : dropInp ps as = [] := by
  unfold primSig at h
  split at h <;> cases h <;> simp at h0 <;>
    (match as with | [] => rfl | a :: _ => simp [dropInp, List.zip])

theorem findEnv_mem {env n slot p} (h : findEnv env n = some (slot, p)) : (n, slot, p) ∈ env := by
  unfold findEnv at h
  cases hf : env.find? (fun e => e.1 == n) with
  | none => simp [hf] at h
  | some e =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp at he
    obtain ⟨a, b, c⟩ := e; simp at h he; subst he; obtain ⟨rfl, rfl⟩ := h; exact hm

theorem findDef_get {defs : List DefI} {n i d} (h : findDef defs n = some (i, d)) : defs[i]? = some d := by
  unfold findDef at h
  cases hf : defs.zipIdx.find? (fun e => e.1.name == n) with
  | none => simp [hf] at h
  | some e =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨a, b⟩ := e; simp at h; obtain ⟨rfl, rfl⟩ := h
    rw [List.mem_zipIdx_iff_getElem?] at hm; simpa using hm

theorem setK_length {Γ : List (Option Kd)} {s : Nat} {ks : List Kd} (h : s + ks.length ≤ Γ.length) :
    (setK Γ s ks).length = Γ.length := by
  simp [setK]; omega

theorem known_setK_below {Γ : List (Option Kd)} {a w s : Nat} {ks ks' : List Kd} (hk : known Γ a w ks) (has : a + w ≤ s)
    (hs : s + ks'.length ≤ Γ.length) : known (setK Γ s ks') a w ks := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨by rw [setK_length hs]; exact h1, ?_⟩
  rw [← h2]; unfold setK
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  rw [List.drop_take, List.take_take]; congr 1; omega

theorem known_setK_at {Γ : List (Option Kd)} {s : Nat} {ks : List Kd} (hs : s + ks.length ≤ Γ.length) :
    known (setK Γ s ks) s ks.length ks := by
  refine ⟨by rw [setK_length hs]; exact hs, ?_⟩
  unfold setK
  have : (List.take s Γ).length = s := by simp; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

theorem EnvT.mono {env Γ nx nx'} (h : EnvT env Γ nx) (hle : nx ≤ nx') : EnvT env Γ nx' :=
  ⟨fun e he => let ⟨a, b, c⟩ := h.1 e he; ⟨by omega, b, c⟩, fun k hk hl => h.2.1 k (by omega) hl, h.2.2⟩

theorem setK_get_above {Γ : List (Option Kd)} {s : Nat} {ks : List Kd} (h : s + ks.length ≤ Γ.length) (k : Nat)
    (hk : s + ks.length ≤ k) : (setK Γ s ks)[k]? = Γ[k]? := by
  unfold setK
  have h1 : (List.take s Γ ++ ks.map some).length = s + ks.length := by simp; omega
  rw [List.getElem?_append_right (by omega), h1, List.getElem?_drop]; congr 1; omega

theorem EnvT.push {env Γ nx s} (x : List Nat) (sh : Sh) (h : EnvT env Γ nx) (hs : nx ≤ s) (hΓ : s + sh.width ≤ Γ.length) :
    EnvT ((x, s, .sh sh) :: env) (setK Γ s sh.kinds) (s + sh.width) := by
  have hΓ' : s + sh.kinds.length ≤ Γ.length := by rw [Sh.kinds_length]; exact hΓ
  refine ⟨fun e he => ?_, fun k hk hl => ?_, fun e he hf => ?_⟩
  rotate_left
  · rw [setK_get_above hΓ' k (by rw [Sh.kinds_length]; exact hk)]
    exact h.2.1 k (by omega) (by rw [setK_length hΓ'] at hl; exact hl)
  · rcases List.mem_cons.1 he with rfl | he
    · cases hf
    · obtain ⟨h0, hk⟩ := h.2.2 e he hf
      obtain ⟨a, -, -⟩ := h.1 e he
      rw [hf, h0] at a; simp [Ps.width] at a
      exact ⟨h0, known_setK_below hk (by omega) hΓ'⟩
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Nat.le_refl _, by rw [setK_length hΓ']; exact hΓ, fun s' e' => ?_⟩
    cases e'; have := known_setK_at hΓ'; rwa [Sh.kinds_length] at this
  · obtain ⟨a, b, c⟩ := h.1 e he
    exact ⟨by omega, by rw [setK_length hΓ']; exact b, fun s' e' => known_setK_below (c s' e') (by rw [e'] at a; simp [Ps.width] at a; omega) hΓ'⟩

theorem _root_.ParSpec.Sh.kinds_ne (s : Sh) : s.kinds ≠ [] := by
  induction s <;> simp_all [Sh.kinds]

/-- the non-input arguments, kinds of the parameters -/
theorem dropInp_ty {D : List Sig} {Γ} : ∀ (ps : List Ps) (as : List (Nd × Ty)), as.length = ps.length →
    (∀ i (h1 : i < ps.length) (h2 : i < as.length), as[i].2.fits ps[i].kinds ∧ ∀ ks, as[i].2.fits ks → TyN D Γ none as[i].1 ks) →
    TyL D Γ (dropInp ps (as.map (·.1))) (ps.flatMap Ps.kinds)
  | [], [], _, _ => by simp [dropInp]; exact .nil
  | p :: ps, a :: as, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    have ih := dropInp_ty (D := D) (Γ := Γ) ps as (by simpa using hl) (fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
    simp only [List.getElem_cons_zero] at h0
    have hd : dropInp (p :: ps) ((a :: as).map (·.1)) = (match p with | .inp => [] | _ => [a.1]) ++ dropInp ps (as.map (·.1)) := by
      cases p <;> simp [dropInp, List.zip]
    rw [hd, List.flatMap_cons]
    cases p with
    | inp => have : Ps.kinds .inp = [] := rfl; simpa [this] using ih
    | fuel => exact .cons (h0.2 _ h0.1) ih (by simp [Ps.kinds])
    | sh s => exact .cons (h0.2 _ h0.1) ih s.kinds_ne
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- `dropInp_ty` for the arguments of a self-call, read before and after the counter -/
theorem dropInp_ty2 {D : List Sig} {Γ} (j : Nat) (ps : List Ps) (a0 as : List (Nd × Ty)) (h0 : a0.length = (ps.take j).length) (h1 : as.length = (ps.drop j).length)
    (t0 : ∀ i (h1 : i < (ps.take j).length) (h2 : i < a0.length), a0[i].2.fits (ps.take j)[i].kinds ∧ ∀ ks, a0[i].2.fits ks → TyN D Γ none a0[i].1 ks)
    (t1 : ∀ i (h1 : i < (ps.drop j).length) (h2 : i < as.length), as[i].2.fits (ps.drop j)[i].kinds ∧ ∀ ks, as[i].2.fits ks → TyN D Γ none as[i].1 ks) :
    TyL D Γ (dropInp ps ((a0 ++ as).map (·.1))) (ps.flatMap Ps.kinds) := by
  have hl : (a0 ++ as).length = ps.length := by
    rw [List.length_append, h0, h1, ← List.length_append, List.take_append_drop]
  refine dropInp_ty ps _ hl ((zip_idx (G := fun p a => a.2.fits p.kinds ∧ ∀ ks, a.2.fits ks → TyN D Γ none a.1 ks) hl).2 fun x hx => ?_)
  rw [show ps = ps.take j ++ ps.drop j by rw [List.take_append_drop], List.zip_append h0.symm] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (zip_idx (G := fun p a => a.2.fits p.kinds ∧ ∀ ks, a.2.fits ks → TyN D Γ none a.1 ks) h0).1 t0 x hx
  · exact (zip_idx (G := fun p a => a.2.fits p.kinds ∧ ∀ ks, a.2.fits ks → TyN D Γ none a.1 ks) h1).1 t1 x hx

/-- `dropInp_ty` for a call: the arguments stand in the order of the source -/
theorem dropInp_tyF {D : List Sig} {Γ} (j : Nat) (ps : List Ps) (as : List (Nd × Ty)) (hl : as.length = (mv j ps).length)
    (h : ∀ i (h1 : i < (mv j ps).length) (h2 : i < as.length), as[i].2.fits (mv j ps)[i].kinds ∧ ∀ ks, as[i].2.fits ks → TyN D Γ none as[i].1 ks) :
    TyL D Γ (dropInp ps (fr j (as.map (·.1)))) (ps.flatMap Ps.kinds) := by
  have hl' : (fr j as).length = ps.length := by rw [fr_length, hl, mv_length]
  rw [fr_map]
  refine dropInp_ty ps _ hl' ((zip_idx (G := fun p a => a.2.fits p.kinds ∧ ∀ ks, a.2.fits ks → TyN D Γ none a.1 ks) hl').2 fun x hx => ?_)
  exact (zip_idx (G := fun p a => a.2.fits p.kinds ∧ ∀ ks, a.2.fits ks → TyN D Γ none a.1 ks) hl).1 h x ((zip_fr j hl x).1 hx)

theorem mkPairFlat_ty {D : List Sig} {Γ} {cs : List Nd} {ks : List Kd} (h : TyL D Γ cs ks) (hn : cs ≠ []) :
    TyN D Γ none (mkPairFlat cs) ks := by
  match cs, h with
  | [c], .cons h1 .nil _ => simpa [mkPairFlat] using h1
  | c :: d :: r, h => exact .pair h

theorem setK_append (Γ : List (Option Kd)) (s : Nat) (a b : List Kd) (h : s + a.length + b.length ≤ Γ.length) :
    setK Γ s (a ++ b) = setK (setK Γ s a) (s + a.length) b := by
  unfold setK
  have h1 : (List.take s Γ ++ a.map some).length = s + a.length := by simp; omega
  have e1 : List.take (s + a.length) (List.take s Γ ++ a.map some ++ List.drop (s + a.length) Γ) = List.take s Γ ++ a.map some :=
    List.take_left' h1
  have e2 : List.drop (s + a.length + b.length) (List.take s Γ ++ a.map some ++ List.drop (s + a.length) Γ) =
      List.drop (s + a.length + b.length) Γ := by
    rw [show s + a.length + b.length = (List.take s Γ ++ a.map some).length + b.length by rw [h1],
      List.drop_append, List.drop_drop, h1]; congr 1; simp; omega
  rw [e1, e2]; simp only [List.length_append, List.map_append, List.append_assoc, Nat.add_assoc]

theorem tyShape_fits {t : Ty} {s : Sh} (h : tyShape t = some s) : t.fits s.kinds := by
  unfold tyShape at h; split at h <;> cases h <;> rfl

theorem tyLet_fits {t : Ty} {s : Sh} (h : tyLet t = some s) : t.fits s.kinds := by
  unfold tyLet at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · exact tyShape_fits h

theorem isNum_fits {t : Ty} (h : isNum t = true) : t.fits [.w] := by
  cases t with
  | s s' => cases s' <;> simp [isNum, isU] at h <;> rfl
  | lit => rfl
  | inp => simp [isNum, isU] at h
  | bot => simp [isNum, isU] at h

theorem isU_fits {t : Ty} (h : isU t = true) : t.fits [.w] := by
  cases t with
  | s s' => cases s' <;> simp [isU] at h <;> rfl
  | lit => rfl
  | inp => simp [isU] at h
  | bot => simp [isU] at h

theorem join_fits {a b t : Ty} {ks : List Kd} (h : a.join b = some t) (hk : t.fits ks) : a.fits ks ∧ b.fits ks := by
  unfold Ty.join at h
  split at h
  · cases h
  · cases h
  · cases h; exact ⟨trivial, hk⟩
  · cases h; exact ⟨hk, trivial⟩
  iterate 24 (· cases h; simp [Ty.fits] at hk ⊢; simp [hk, Sh.kinds])
  · split at h
    · cases h; subst_vars; exact ⟨hk, hk⟩
    · cases h

theorem DT_get {cx : Cx} {n id d} (hd : findDef cx.defs n = some (id, d)) : (DT cx)[id]? = some (sigOf d) := by
  have h := findDef_get hd
  have hl : id < (cx.defs.map sigOf).length := by
    simp only [List.length_map]; exact (List.getElem?_eq_some_iff.1 h).1
  rw [DT, List.getElem?_append_left hl, List.getElem?_map, h]; rfl

/-- the statements, by parser function (`D` = signatures of the defs in scope) -/
def PE (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pExpr f cx tl ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S ks, SOK cx tl S → ty.fits ks → TyN (DT cx) Γ S e ks
def PB (f : Nat) : Prop := ∀ cx tl minp ts nx e ty r nx', pBin f cx tl minp ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S ks, SOK cx tl S → ty.fits ks → TyN (DT cx) Γ S e ks
def Opf (ts : List Tok) : Prop := ∃ t r', ts = .k t :: r' ∧ (opInfo t).isSome = true
def PL (f : Nat) : Prop := ∀ cx minp a ta ts nx e ty r nx', pLoop f cx minp a ta ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ (Q : Option (List Kd) → Prop), EnvT cx.env Γ nx → nx' ≤ Γ.length →
    (∀ S ks, Q S → ta.fits ks → TyN (DT cx) Γ S a ks) →
    (Opf ts → ∀ ks, ta.fits ks → TyN (DT cx) Γ none a ks) →
    ∀ S ks, Q S → ty.fits ks → TyN (DT cx) Γ S e ks
def PA (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pApp f cx tl ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S ks, SOK cx tl S → ty.fits ks → TyN (DT cx) Γ S e ks
def PC (f : Nat) : Prop := ∀ cx n ts nx e ty r nx', pCallDef f cx n ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S ks, ty.fits ks → TyN (DT cx) Γ S e ks
def PG (f : Nat) : Prop := ∀ cx ps ts nx as r nx', pArgs f cx ps ts nx = some (as, r, nx') → nx ≤ nx' ∧ as.length = ps.length ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ i (h1 : i < ps.length) (h2 : i < as.length),
    as[i].2.fits ps[i].kinds ∧ ∀ ks, as[i].2.fits ks → TyN (DT cx) Γ none as[i].1 ks
def PT (f : Nat) : Prop := ∀ cx tl ts nx e ty r nx', pAtom f cx tl ts nx = some (e, ty, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S ks, SOK cx tl S → ty.fits ks → TyN (DT cx) Γ S e ks
def PU (f : Nat) : Prop := ∀ cx ts nx e sh r nx', pTup f cx ts nx = some (e, sh, r, nx') → nx ≤ nx' ∧
  ∀ Γ, EnvT cx.env Γ nx → nx' ≤ Γ.length → ∀ S, TyN (DT cx) Γ S e sh.kinds

theorem sok_false (cx : Cx) (S : Option (List Kd)) : SOK cx false S := .inl rfl

theorem opInfo_rng {t op p : Nat} (h : opInfo t = some (op, p)) : OpTab.OpOk op := by
  unfold opInfo at h; split at h <;> cases h <;> decide

/-- the parser's operator tokens are the table's (`tag`, `prec` columns): a row without its token fails here -/
theorem opInfo_tab {op : Nat} (h : OpTab.OpOk op) : opInfo (OpTab.row op).tag = some (op, (OpTab.row op).prec) := by
  op_cases h <;> rfl

theorem dropInp_blt {t : Nat} {xs : List Nd} (hl : xs.length = (bltSig t).length) : dropInp (bltSig t) xs = xs := by
  by_cases h : t = 40
  · subst h; match xs, hl with | [a, b], _ => rfl
  · have e : bltSig t = [.sh .ls] := by simp [bltSig, h]
    rw [e] at hl ⊢; match xs, hl with | [a], _ => rfl

theorem p_all : ∀ (f : Nat), (PE f) ∧ (PB f) ∧ (PL f) ∧ (PA f) ∧ (PC f) ∧ (PG f) ∧ (PT f) ∧ (PU f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U <;> intro f <;> constructor
  -- by default: the clause returns a sub-result as it is (fall-throughs, parentheses), so its motive is the goal
  all_goals try (intros; first | assumption | (rename_i n h; exact n h))
  case E.let_ =>
    intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ hs _ _ ⟨m1, t1⟩ ⟨m2, t2⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    have hw : nx1 + s.width ≤ Γ.length := by omega
    refine TyN.letE (vs := s.kinds) (t1 Γ hΓ (by omega) none _ (.inl rfl) (tyLet_fits hs)) (Sh.kinds_length s) hw
      (fun k h1 h2 => hΓ.2.1 k (by omega) (by omega)) ?_
    exact t2 _ (EnvT.push x s (hΓ.mono m1) (Nat.le_refl _) hw) (by rw [setK_length (by rw [Sh.kinds_length]; exact hw)]; omega) S ks hS hk
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ hs _ _ ⟨m1, t1⟩ ⟨m2, t2⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    have hw : nx1 + l.width + rr.width ≤ Γ.length := by omega
    have hl1 : nx1 + l.kinds.length + rr.kinds.length ≤ Γ.length := by rw [Sh.kinds_length, Sh.kinds_length]; exact hw
    refine TyN.letE (vs := l.kinds ++ rr.kinds) (t1 Γ hΓ (by omega) none _ (.inl rfl) (tyShape_fits hs))
      (by simp [Sh.kinds_length]) (by omega) (fun k h1 h2 => hΓ.2.1 k (by omega) (by omega)) ?_
    rw [setK_append _ _ _ _ hl1, Sh.kinds_length]
    have hL1 : (setK Γ nx1 l.kinds).length = Γ.length := setK_length (by rw [Sh.kinds_length]; omega)
    have e1 := EnvT.push x l (hΓ.mono m1) (Nat.le_refl _) (by omega)
    have e2 := EnvT.push y rr e1 (Nat.le_refl _) (by rw [hL1]; omega)
    refine t2 _ e2 ?_ S ks hS hk
    rw [setK_length (by rw [hL1, Sh.kinds_length]; omega), hL1]; omega
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ hua _ _ hub _ _ _ hj ⟨m1, t1⟩ ⟨m2, t2⟩
      ⟨m3, t3⟩ ⟨m4, t4⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    obtain ⟨k1, k2⟩ := join_fits hj hk
    refine TyN.ite (by repeat' split
                       all_goals simp) (t1 Γ hΓ (by omega) none _ (.inl rfl) (isNum_fits hua))
      (t2 Γ (hΓ.mono m1) (by omega) none _ (.inl rfl) (isNum_fits hub))
      (t3 Γ (hΓ.mono (by omega)) (by omega) S ks hS k1) (t4 Γ (hΓ.mono (by omega)) hl S ks hS k2)
  case B.op =>
    intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ ⟨m1, t1⟩ ⟨m2, t2⟩ ⟨m3, t3⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    exact t3 Γ (SOK cx true) (hΓ.mono m2) hl (fun S ks _ hk => t2 Γ hΓ (by omega) S ks (sok_false _ _) hk)
      (fun _ ks hk => t2 Γ hΓ (by omega) none ks (sok_false _ _) hk) S ks hS hk
  case B.one =>
    intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ hno _ ⟨m1, t1⟩ ⟨m3, t3⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    refine t3 Γ (SOK cx tl) (hΓ.mono m1) hl (fun S ks hS hk => t1 Γ hΓ (by omega) S ks hS hk) ?_ S ks hS hk
    rintro ⟨t, r', rfl, ho⟩ ks hk
    cases tl
    · exact t1 Γ hΓ (by omega) none ks (sok_false _ _) hk
    · rw [hno t r' rfl rfl] at ho; cases ho
  case L.ret =>
    intro cx minp a ta ts nx; exact ⟨Nat.le_refl _, fun Γ Q _ _ ha _ => ha⟩
  case L.bin =>
    intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr hop _ hu _ hub _ ⟨m2, t2⟩ ⟨m3, t3⟩
    have hrng := opInfo_rng hop
    have hO : Opf (Tok.k t :: r) := ⟨t, r, rfl, by simp [hop]⟩
    refine ⟨by omega, fun Γ Q hΓ hl ha ha0 S ks hS hk => ?_⟩
    have hbin : ∀ S, TyN (DT cx) Γ S (.bin op a b) [.w] :=
      fun S => .bin hrng (ha0 hO _ (isU_fits hu)) (t2 Γ hΓ (by omega) none _ (sok_false _ _) (isU_fits hub))
    exact t3 Γ Q (hΓ.mono m2) hl (fun S ks _ hk => by cases hk; exact hbin S) (fun _ ks hk => by cases hk; exact hbin none) S ks hS hk
  case L.nat =>
    intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr hop hp hu hb hub hj hc hl ⟨m2, t2⟩ ⟨m3, t3⟩
    have hO : Opf (Tok.k t :: r) := ⟨t, r, rfl, by simp [hop]⟩
    refine ⟨by omega, fun Γ Q hΓ hl ha ha0 S ks hS hk => ?_⟩
    have hA := ha0 hO _ (isNum_fits hu)
    have hB := t2 Γ hΓ (by omega) none _ (sok_false _ _) (isNum_fits hub)
    have hbin : ∀ S, TyN (DT cx) Γ S c [.w] := by
      intro S
      rcases natNd_cases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · refine .prim (ps := [.w, .w]) (.cons hA (.cons hB .nil (by simp)) (by simp)) ?_ (by omega)
        rcases h with rfl | rfl | rfl <;> rfl
      · exact .pair (.cons (k := [.w]) (.bin (by rcases h with rfl | rfl <;> decide) hA hB) .nil (by simp))
    exact t3 Γ Q (hΓ.mono m2) hl (fun S ks _ hk => by cases hk; exact hbin S) (fun _ ks hk => by cases hk; exact hbin none) S ks hS hk
  case L.bin8 =>
    intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr hop _ hj _ _ ⟨m2, t2⟩ ⟨m3, t3⟩
    have hrng := opInfo_rng hop
    have kw : w.kinds = [.w] := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hO : Opf (Tok.k t :: r) := ⟨t, r, rfl, by simp [hop]⟩
    refine ⟨by omega, fun Γ Q hΓ hl ha ha0 S ks hS hk => ?_⟩
    obtain ⟨fa, fb⟩ := join_fits (ks := [.w]) hj kw.symm
    have hbin : ∀ S, TyN (DT cx) Γ S (byteOp m k op a b) [.w] := by
      intro S
      have a0 := ha0 hO _ fa
      have b0 : TyN (DT cx) Γ none (if op = 6 ∨ op = 7 then .bin 4 b (.const m) else b) [.w] := by
        have b1 := t2 Γ hΓ (by omega) none _ (sok_false _ _) fb
        split
        · exact .bin (by decide) b1 .const
        · exact b1
      unfold byteOp; simp only
      split
      · exact .bin (by decide) (.bin hrng a0 b0) .const
      · exact .bin hrng a0 b0
    exact t3 Γ Q (hΓ.mono m2) hl (fun S ks _ hk => by rw [hk, kw]; exact hbin S) (fun _ ks hk => by rw [hk, kw]; exact hbin none) S ks hS hk
  case A.mark =>
    intro cx tl t r nx a ta r1 nx1 e ty _ _ hm ⟨m1, t1⟩
    refine ⟨m1, fun Γ hΓ hl S ks hS hk => ?_⟩
    have h1 : ∀ {S e}, TyN (DT cx) Γ none e [.w] → TyN (DT cx) Γ S (.pair [e]) [.w] := fun x => .pair (.cons x .nil (by simp))
    have hh : ta.fits [.w] → ∀ S, TyN (DT cx) Γ S (hide a) [.w] := fun f S => h1 (h1 (h1 (t1 Γ hΓ hl none _ (sok_false _ _) f)))
    unfold mark at hm
    have cut : ta.fits [.w] → ∀ S k, TyN (DT cx) Γ S (.pair [.bin 4 a (.const k)]) [.w] := fun f S k => h1 (.bin (by decide) (t1 Γ hΓ hl none _ (sok_false _ _) f) .const)
    split at hm
    · rename_i c; cases hm; cases hk; exact hh (by rw [c.2]; rfl) S
    split at hm
    · rename_i c; cases hm; cases hk; exact cut (by rcases c.2 with e | e <;> rw [e] <;> rfl) _ _
    split at hm
    · rename_i c; cases hm; cases hk; exact hh (by rcases c with c | c; rw [c.2]; rfl; rcases c.2 with e | e <;> rw [e] <;> rfl) S
    split at hm
    · rename_i c; cases hm; cases hk; exact cut (by rw [c.2]; rfl) _ _
    split at hm
    · rename_i c; cases hm; cases hk; exact hh (by rw [c.2]; rfl) S
    · cases hm
  case A.pte =>
    intro cx tl r nx as r1 nx1 _ _ ⟨m1, hl1, t1⟩
    refine ⟨m1, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    exact .prim (dropInp_ty _ _ hl1 (t1 Γ hΓ hl)) rfl (by simp)
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ⟨m1, hl1, t1⟩
    refine ⟨m1, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    exact .prim (dropInp_ty _ _ hl1 (t1 Γ hΓ hl)) (primSig_ok _ _ _ _ hp) (fun h0 => primSig_noarg hp h0 _)
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ ht _ ⟨m1, hl1, t1⟩
    refine ⟨m1, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    have h := dropInp_ty _ _ hl1 (t1 Γ hΓ hl)
    rw [dropInp_blt (by simpa using hl1)] at h
    have h1 : ∀ {S e}, TyN (DT cx) Γ none e [.w] → TyN (DT cx) Γ S (.pair [e]) [.w] := fun x => .pair (.cons x .nil (by simp))
    rcases bltSig_split hp ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h1 (h1 (.prim h rfl (by simp)))
    · exact .bin (by decide) (.prim h rfl (by simp)) (h1 .const)
    · exact h1 (.prim h rfl (by simp))
  case A.cont =>
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ _ _ hne ⟨m0, hl0, t0⟩ ⟨m1, hl1, t1⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    rcases hS with hS | hS | hS
    · cases hS
    · rw [hself] at hS; cases hS
    · have hS' : S = some (sps.flatMap Ps.kinds) := by simp [hS, selfK, hself]
      subst hS'
      have := dropInp_ty2 (D := DT cx) (Γ := Γ) cx.sj sps _ _ hl0 hl1 (t0 Γ hΓ (by omega)) (t1 Γ (hΓ.mono m0) hl)
      exact .cont (mkPairFlat_ty this hne)
  case A.self =>
    -- G5: non-tail self-call
    intro cx n fn r r1 nx sn sps s0 as0 nx0 as r2 nx2 _ hself _ _ hfs _ ⟨m0, hl0, t0⟩ ⟨m1, hl1, t1⟩
    refine ⟨by omega, fun Γ hΓ hl S ks _ hk => ?_⟩
    have hk' : ks = cx.sres.kinds := by simpa [Ty.fits] using hk
    subst hk'
    have h0 := hΓ.2.2 _ (findEnv_mem hfs) rfl
    refine .call (ps := Kd.w :: sps.flatMap Ps.kinds) ?_ ?_
    · exact .cons (k := [.w]) (.loc h0.2) (dropInp_ty2 cx.sj sps _ _ hl0 hl1 (t0 Γ hΓ (by omega)) (t1 Γ (hΓ.mono m0) hl)) (by decide)
    · simp [DT, hself]
  case A.call =>
    intro cx tl n r nx e ty r' nx' _ _ _ nc
    exact nc.imp id fun h Γ hΓ hl S ks _ hk => h Γ hΓ hl S ks hk
  case C =>
    intro cx n r nx id d as r1 nx1 hd _ _ ⟨m1, hl1, t1⟩
    refine ⟨m1, fun Γ hΓ hl S ks hk => ?_⟩
    cases hk
    exact .call (ps := (sigOf d).1) (dropInp_tyF d.cj d.params _ hl1 (t1 Γ hΓ hl)) (DT_get hd)
  case G.nil =>
    intro cx ts nx; exact ⟨Nat.le_refl _, rfl, fun _ _ _ i h1 => by simp at h1⟩
  case G.cons =>
    intro cx p ps ts nx a ta r1 nx1 as r2 nx2 _ hm _ ⟨m1, t1⟩ ⟨m2, hl2, t2⟩
    refine ⟨by omega, by simp [hl2], fun Γ hΓ hl i h1 h2 => ?_⟩
    cases i with
    | zero => exact ⟨tyMatch_fits _ _ hm, fun ks hk => t1 Γ hΓ (by omega) none ks (.inl rfl) hk⟩
    | succ i => exact t2 Γ (hΓ.mono m1) hl i (by simpa using h1) (by simpa using h2)
  case T.num =>
    intro cx tl k r nx; exact ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => by unfold numTy at hk; (split at hk <;> try split at hk) <;> cases hk <;> exact .const⟩
  case T.lnil =>
    intro cx tl r nx; exact ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => by cases hk; exact .prim .nil rfl (fun _ => rfl)⟩
  case T.bnew =>
    intro cx tl r nx; exact ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => by cases hk; exact .prim .nil rfl (fun _ => rfl)⟩
  case T.var =>
    intro cx tl n r nx slot s hf
    refine ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    exact .loc ((hΓ.1 _ (findEnv_mem hf)).2.2 s rfl)
  case T.inp =>
    intro cx tl n r nx slot hf
    refine ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    have := (hΓ.1 _ (findEnv_mem hf)).2.1
    exact .loc ⟨by simpa [Ps.width] using this, by simp⟩
  case T.ctr =>
    intro cx tl n r nx slot hf
    refine ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    obtain ⟨rfl, h⟩ := hΓ.2.2 _ (findEnv_mem hf) rfl
    exact .loc h
  case T.const =>
    intro cx tl n r nx id d _ hd hp
    refine ⟨Nat.le_refl _, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    have hp' : d.params = [] := by simpa using hp
    exact .call (ps := []) .nil (by rw [DT_get hd]; simp [sigOf, hp'])
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ hs _ ⟨m1, k1⟩ ⟨m2, k2⟩ ⟨m3, k3⟩
    refine ⟨by omega, fun Γ hΓ hl S ks hS hk => ?_⟩
    cases hk
    have := TyL.cons (k2 Γ hΓ (by omega) none _ (.inl rfl) (tyShape_fits hs)) (TyL.cons (k3 Γ (hΓ.mono m2) hl none) .nil (Sh.kinds_ne _)) (Sh.kinds_ne _)
    simp only [List.append_nil] at this
    exact .pair this
  case U.last =>
    intro cx r nx e t r2 nx1 s _ hs ⟨m1, k1⟩
    exact ⟨m1, fun Γ hΓ hl S => k1 Γ hΓ hl S _ (.inl rfl) (tyShape_fits hs)⟩
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ hs _ ⟨m1, k1⟩ ⟨m2, k2⟩
    refine ⟨by omega, fun Γ hΓ hl S => ?_⟩
    have := TyL.cons (k1 Γ hΓ (by omega) none _ (.inl rfl) (tyShape_fits hs)) (TyL.cons (k2 Γ (hΓ.mono m1) hl none) .nil (Sh.kinds_ne _)) (Sh.kinds_ne _)
    simp only [List.append_nil] at this
    exact .pair this

/-- every binding names a parameter `ps[i]` at its packed slot -/
def Lay (ps : List Ps) (start : Nat) (env : List (List Nat × Nat × Ps)) : Prop :=
  ∀ e ∈ env, ∃ i, ∃ h : i < ps.length, ps[i] = e.2.2 ∧ e.2.1 = start + ((ps.take i).flatMap Ps.kinds).length

theorem Lay.nil (ps start) : Lay ps start [] := fun _ h => by simp at h

theorem Lay.cons_ps {ps : List Ps} {start env} (p : Ps) (h : Lay ps (start + p.width) env) : Lay (p :: ps) start env := by
  intro e he
  obtain ⟨i, hi, h1, h2⟩ := h e he
  refine ⟨i + 1, by simp; omega, by simpa using h1, ?_⟩
  simp [h2, Ps.kinds_length]; omega

theorem Lay.append_ps {ps : List Ps} {start env} (qs : List Ps) (h : Lay ps start env) : Lay (ps ++ qs) start env := by
  intro e he
  obtain ⟨i, hi, h1, h2⟩ := h e he
  refine ⟨i, by simp; omega, by rw [List.getElem_append_left hi]; exact h1, ?_⟩
  rw [List.take_append_of_le_length (by omega)]; exact h2

theorem Lay.prepend_ps {ps : List Ps} {start env} (qs : List Ps) (h : Lay ps (start + (qs.flatMap Ps.kinds).length) env) :
    Lay (qs ++ ps) start env := by
  induction qs generalizing start with
  | nil => simpa using h
  | cons q qs ih =>
    have := ih (start := start + q.width) (by simp [Ps.kinds_length] at h ⊢; rw [Nat.add_assoc]; exact h)
    exact Lay.cons_ps q this

theorem mkEnv_lay : ∀ (start : Nat) (ps : List Ps) (ns : List (List Nat)) env, mkEnv start ps ns = some env → Lay ps start env
  | _, [], [], env, h => by simp [mkEnv] at h; subst h; exact Lay.nil _ _
  | start, p :: ps, n :: ns, env, h => by
    simp only [mkEnv, Option.map_eq_some_iff] at h
    obtain ⟨env', h1, rfl⟩ := h
    have ih := Lay.cons_ps p (mkEnv_lay (start + p.width) ps ns env' h1)
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, by simp, rfl, by simp⟩
    · exact ih e he
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [mkEnv] at h

theorem go_lay (p : Ps) : ∀ (ns : List (List Nat)) (s : Nat) e ps s', bindSlots.go p s ns = (e, ps, s') →
    Lay ps s e ∧ s' = s + (ps.flatMap Ps.kinds).length
  | [], s, e, ps, s', h => by simp [bindSlots.go] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Lay.nil _ _, by simp⟩
  | n :: l, s, e, ps, s', h => by
    rcases hgo : bindSlots.go p (s + p.width) l with ⟨e1, ps1, s1⟩
    obtain ⟨ih1, ih2⟩ := go_lay p l (s + p.width) e1 ps1 s1 hgo
    simp only [bindSlots.go, hgo] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, by rw [ih2, List.flatMap_cons, List.length_append, Ps.kinds_length]; omega⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, by simp, rfl, by simp⟩
    · exact Lay.cons_ps p ih1 e he

theorem bindSlots_lay : ∀ (groups : List (List (List Nat) × TyR)) (start : Nat) (used : Bool) e ps s',
    bindSlots start used groups = (e, ps, s') → Lay ps start e ∧ s' = start + (ps.flatMap Ps.kinds).length
  | [], start, used, e, ps, s', h => by
    simp [bindSlots] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Lay.nil _ _, by simp⟩
  | (ns, t) :: g, start, used, e, ps, s', h => by
    unfold bindSlots at h
    rcases hp : pickPs used (ns.length == 1) t with ⟨p, used'⟩
    rcases hgo : bindSlots.go p start ns with ⟨e1, ps1, s1⟩
    obtain ⟨g1, g2⟩ := go_lay p ns start e1 ps1 s1 hgo
    rcases hb : bindSlots s1 used' g with ⟨e2, ps2, s2⟩
    obtain ⟨b1, b2⟩ := bindSlots_lay g s1 used' e2 ps2 s2 hb
    simp only [hp, hgo, hb] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact Lay.append_ps _ g1 e he
      · rw [g2] at b1; exact Lay.prepend_ps _ b1 e he
    · rw [b2, g2]; simp; omega

theorem flatMap_split (ps : List Ps) (i : Nat) (hi : i < ps.length) :
    ps.flatMap Ps.kinds = (ps.take i).flatMap Ps.kinds ++ ps[i].kinds ++ (ps.drop (i + 1)).flatMap Ps.kinds := by
  conv => lhs; rw [← List.take_append_drop i ps]
  rw [List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem pickPs_nf (u s t) : (pickPs u s t).1 ≠ .fuel := by
  cases t <;> simp only [pickPs] <;> (try split) <;> simp

theorem stateKinds_nf : ∀ u ts, Ps.fuel ∉ stateKinds u ts
  | _, [] => by simp [stateKinds]
  | u, t :: ts => by
    have := pickPs_nf u true t
    have := stateKinds_nf (pickPs u true t).2 ts
    simp only [stateKinds, List.mem_cons, not_or]; exact ⟨fun h => by simp_all, this⟩

theorem go_nf (p : Ps) (hp : p ≠ .fuel) : ∀ (ns : List (List Nat)) s, Ps.fuel ∉ (bindSlots.go p s ns).2.1
  | [], _ => by simp [bindSlots.go]
  | n :: l, s => by
    have := go_nf p hp l (s + p.width)
    simp only [bindSlots.go, List.mem_cons, not_or]; exact ⟨fun h => hp h.symm, this⟩

theorem bindSlots_nf : ∀ g s u, Ps.fuel ∉ (bindSlots s u g).2.1
  | [], _, _ => by simp [bindSlots]
  | (ns, t) :: g, s, u => by
    have h1 := go_nf _ (pickPs_nf u (ns.length == 1) t) ns s
    have h2 := bindSlots_nf g (bindSlots.go (pickPs u (ns.length == 1) t).1 s ns).2.2 (pickPs u (ns.length == 1) t).2
    simp only [bindSlots, List.mem_append, not_or]; exact ⟨h1, h2⟩

theorem lay_envT {ps : List Ps} {start env} (hL : Lay ps start env) (pre : List (Option Kd)) (n : Nat) (hpre : pre.length = start)
    (hF : Ps.fuel ∉ ps) :
    EnvT env.reverse (pre ++ (ps.flatMap Ps.kinds).map some ++ List.replicate n none) (start + (ps.flatMap Ps.kinds).length) := by
  refine ⟨fun e he => ?_, fun k hk hl => ?_, fun e he hfe => ?_⟩
  rotate_left
  · have h1 : (pre ++ (ps.flatMap Ps.kinds).map some).length = start + (ps.flatMap Ps.kinds).length := by simp [hpre]
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp only [List.length_append, List.length_replicate, List.length_map] at hl h1
    rw [ite_eq_left (by simp only [List.length_append, List.length_map]; omega)]
  · rw [List.mem_reverse] at he
    obtain ⟨i, hi, h1, -⟩ := hL e he
    have hm := List.getElem_mem hi; rw [h1, hfe] at hm; exact (hF hm).elim
  generalize hpost : List.replicate n (none : Option Kd) = post
  rw [List.mem_reverse] at he
  obtain ⟨i, hi, h1, h2⟩ := hL e he
  have hs := flatMap_split ps i hi
  generalize (ps.take i).flatMap Ps.kinds = A at hs h2
  generalize (ps.drop (i + 1)).flatMap Ps.kinds = B at hs
  generalize hK : ps[i].kinds = K at hs
  have hw : e.2.2.width = K.length := by rw [← hK, Ps.kinds_length, h1]
  rw [hs]
  have hl : (pre ++ (A ++ K ++ B).map some ++ post).length = start + A.length + K.length + B.length + post.length := by
    simp only [List.length_append, List.length_map]; omega
  refine ⟨?_, ?_, fun s hsh => ⟨?_, ?_⟩⟩
  · simp only [List.length_append]; omega
  · rw [hl]; omega
  · rw [hl]; rw [hsh] at hw; simp only [Ps.width] at hw; omega
  have hk : s.kinds = K := by rw [← hK, h1, hsh]; rfl
  have hΓ : pre ++ (A ++ K ++ B).map some ++ post = (pre ++ A.map some) ++ (K.map some ++ (B.map some ++ post)) := by
    simp only [List.map_append, List.append_assoc]
  rw [h2, hΓ, List.drop_left' (by simp; omega), ← Sh.kinds_length, hk, List.take_left' (by simp)]

mutual
theorem TyN.weak {D E : List Sig} : ∀ {Γ S e ks}, TyN D Γ S e ks → TyN (D ++ E) Γ S e ks
  | _, _, _, _, .const => .const
  | _, _, _, _, .loc h => .loc h
  | _, _, _, _, .bin h1 a b => .bin h1 a.weak b.weak
  | _, _, _, _, .ite hc a b t e => .ite hc a.weak b.weak t.weak e.weak
  | _, _, _, _, .letE v hl hs hn b => .letE v.weak hl hs hn b.weak
  | _, _, _, _, .pair cs => .pair cs.weak
  | _, _, _, _, .call as hi => .call as.weak (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi])
  | _, _, _, _, .prim as hp h0 => .prim as.weak hp h0
  | _, _, _, _, .cont e => .cont e.weak
theorem TyL.weak {D E : List Sig} : ∀ {Γ cs ks}, TyL D Γ cs ks → TyL (D ++ E) Γ cs ks
  | _, _, _, .nil => .nil
  | _, _, _, .cons a r h => .cons a.weak r.weak h
end

theorem tyOk_fits {res : Sh} {t : Ty} (h : tyOk res t = true) : t.fits res.kinds := by
  exact tyMatch_fits (.sh res) t h

theorem foldl_add (l : List Nat) (a : Nat) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]; omega

theorem width_sum (ps : List Ps) : (ps.map Ps.width).foldl (· + ·) 0 = (ps.flatMap Ps.kinds).length := by
  rw [foldl_add]; induction ps with
  | nil => rfl
  | cons p ps ih => simp [Ps.kinds_length] at ih ⊢

theorem pDef_ok (fuel : Nat) (defs : List DefI) (ts : List Tok) (di : DefI) (da : DefA) (r : List Tok)
    (h : pDef fuel defs ts = some (di, da, r)) :
    TyDef (defs.map sigOf ++ [sigOf di]) da (sigOf di) ∧ da.id = defs.length ∧ (di.resLst = true → di.res = .ls) := by
  obtain ⟨hE, -⟩ := p_all fuel
  obtain ⟨hpd_u, hpd⟩ := pDef_inv h; cases hpd with
  | loop name r tys r1 resT revSt j ps res npw z0 r2 z1 r3 envZ z tz r4 nx1 s0 nb r5 s1 r6 envS s ts' r7 nx2 sh hfr hlp hty hrev hj hjl hps hres hnpw hz0 hz1 hzn heZ hz htz hs0 hs1 hsn heS hs hts hb1 hb2 =>
    have hF := stateKinds_nf hpd_u (revSt.reverse.eraseIdx j)
    rw [← hps] at hF
    obtain ⟨hx, hts⟩ := hts; subst hx
    rw [width_sum] at hnpw
    subst hnpw
    generalize hL : ps.flatMap Ps.kinds = L at *
    obtain ⟨mz, tzz⟩ := hE _ _ _ _ _ _ _ _ hz
    obtain ⟨ms, tss⟩ := hE _ _ _ _ _ _ _ _ hs
    refine ⟨⟨by simp [sigOf, Ps.kinds, hL]; omega, by show 1 + L.length ≤ nx2; omega,
      by simp [sigOf, Sh.kinds_length], ?_⟩, rfl, by simp⟩
    simp only [sigOf, List.flatMap_cons, Ps.kinds, hL]
    have hΓ : ([Kd.w] ++ L).map some ++ List.replicate (nx2 - (1 + L.length)) none =
        [some Kd.w] ++ L.map some ++ List.replicate (nx2 - (1 + L.length)) none := by simp
    rw [hΓ]
    have eZ := lay_envT (mkEnv_lay 1 ps _ envZ heZ) [some Kd.w] (nx2 - (1 + L.length)) rfl hF
    have eS := lay_envT (mkEnv_lay 1 ps _ envS heS) [some Kd.w] (nx2 - (1 + L.length)) rfl hF
    rw [hL] at eZ eS
    have hlen : ([some Kd.w] ++ L.map some ++ List.replicate (nx2 - (1 + L.length)) none).length = nx2 := by
      simp only [List.length_append, List.length_map, List.length_replicate, List.length_singleton]; omega
    refine TyB.loop (sk := L) (n := nx2 - (1 + L.length)) (by simp) ?_ ?_
    · have hz := tzz _ eZ (by omega) none _ (.inl rfl) (tyOk_fits htz)
      simp only [DT, List.append_nil] at hz; exact hz.weak
    · have hs := tss ([some Kd.w] ++ L.map some ++ List.replicate (nx2 - (1 + L.length)) none) ?_ (by omega)
        (some L) _ (.inr (.inr (by simp [selfK, hL]))) (join_fits hts rfl).1
      · simpa [DT, hL] using hs
      refine ⟨fun e he => ?_, (eS.mono (by omega)).2.1, fun e he hf => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨by simp [Ps.width]; omega, by rw [hlen]; simp [Ps.width]; omega, fun s hs => by cases hs⟩
        · exact (eS.mono (by omega)).1 e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨rfl, by rw [hlen]; omega, by simp⟩
        · exact (eS.mono (by omega)).2.2 e he hf
  | plain name ts groups r2 resT r4 env ps npw b tb r5 nx hfr hlp hbi hty hsl hb htb hb1 hb2 =>
    obtain ⟨hlay, hnpw⟩ := bindSlots_lay groups 0 _ env ps npw hsl
    have hF : Ps.fuel ∉ ps := by have := bindSlots_nf groups 0 hpd_u; rw [hsl] at this; exact this
    obtain ⟨m, t⟩ := hE _ _ _ _ _ _ _ _ hb
    refine ⟨⟨by simp [sigOf, hnpw], m, by simp [sigOf, Sh.kinds_length], ?_⟩, rfl, fun hr => ?_⟩
    · have he := lay_envT hlay [] (nx - npw) rfl hF
      rw [← hnpw] at he
      simp only [List.nil_append] at he
      have hb := t _ he (by simp only [List.length_append, List.length_map, List.length_replicate]; omega) none _ (.inl rfl) (tyOk_fits htb)
      simp only [DT, List.append_nil] at hb
      exact .plain hb.weak
    · cases resT <;> simp_all [trRes]

theorem pDefs_ok (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA),
    pDefs fuel f defs ts = some (ds, as) → ∃ nw : List DefI, ds = defs ++ nw ∧ nw.length = as.length ∧
      (∀ (i : Nat) d di, as[i]? = some d → nw[i]? = some di → TyDef ((defs ++ nw.take (i + 1)).map sigOf) d (sigOf di)) ∧
      (∀ di ∈ nw, di.resLst = true → di.res = .ls)
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, h => by
    simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], by simp, rfl, by simp, by simp⟩
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨t1, -, t3⟩ := pDef_ok fuel defs _ di da r hd
    obtain ⟨nw, rfl, hl, ht, hm⟩ := pDefs_ok fuel f (defs ++ [di]) r ds' as' hr
    refine ⟨di :: nw, by simp, by simp [hl], fun i d di' h1 h2 => ?_, fun d' hd' => ?_⟩
    rotate_left
    · rcases List.mem_cons.1 hd' with rfl | hd'
      · exact t3
      · exact hm d' hd'
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; simpa using t1
    | succ i =>
      have := ht i d di' (by simpa using h1) (by simpa using h2)
      simpa [List.take_succ_cons] using this

/-- the types of the defs of a program, as the parser finds them -/
def sigsOf (ts : List UInt64) : List Sig :=
  (((tokens ts).bind fun toks => pDefs (8 * toks.length + 8) (toks.length + 1) [] toks).map fun (ds, _) => ds.map sigOf).getD []
theorem refParse_sigs {ts : List UInt64} {p : List DefA} (h : refParse ts = some p) : TyProg p (sigsOf ts) := by
  unfold refParse at h
  obtain ⟨toks, htk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ds, as⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  have hsg : sigsOf ts = ds.map sigOf := by simp only [sigsOf, htk, Option.bind_some, hd, Option.map_some, Option.getD_some]
  rw [hsg]
  simp only at h
  split at h
  · rename_i d hl
    split at h
    · rename_i hm
      cases h
      obtain ⟨nw, rfl, hlen, ht, hm'⟩ := pDefs_ok _ _ _ _ _ _ hd
      refine ⟨by simp [hlen], fun i d' sg h1 h2 => ?_, ?_⟩
      · rw [List.getElem?_map] at h2
        cases h3 : ds[i]? with
        | none => simp [h3] at h2
        | some di =>
          simp [h3] at h2; subst h2
          have := ht i d' di h1 h3
          simpa [List.map_take] using this
      · rw [List.getLast?_map, hl]
        simp [isMain] at hm
        obtain ⟨⟨-, hp⟩, hr⟩ := hm
        have := hm' d (List.mem_of_getLast? hl) hr
        simp [sigOf, hp, Ps.kinds, this, Sh.kinds]
    · cases h
  · cases h

theorem refParse_ty {ts : List UInt64} {p : List DefA} (h : refParse ts = some p) : ∃ sigs, TyProg p sigs := ⟨_, refParse_sigs h⟩

theorem parsed_not_stuck {ts : List UInt64} {p : List DefA} (h : ParsesProgram ts p) (κ : Nat) (inp : List UInt8) :
    Sem κ p inp ≠ .error .stuck := by
  obtain ⟨sigs, hs⟩ := refParse_ty h
  exact sem_ok κ p sigs hs inp

end NanoMain
