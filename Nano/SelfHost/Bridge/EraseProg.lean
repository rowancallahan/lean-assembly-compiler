/- Nano/SelfHost/Bridge/EraseProg: **from the checks to the programs**: if every def of the new program passed the eraser's conditions and is, without its names and
frees, the def of a typed program, then both programs mean the same (`erased_same`). -/
import Nano.SelfHost.Bridge.EraseWalk
import Nano.SelfHost.Bridge.EraseOwn
namespace NanoMain
open ParSpec Templates

/-- the earlier defs give as many words as their signatures say -/
def WidD (cx : Ctx) (D : List Sig) : Prop := ∀ (i : Nat) f sg, cx.defs[i]? = some f → D[i]? = some sg → ∀ xs v, f xs = .ok v → v.length = sg.2.length

theorem bind_ok {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {r : β} (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem prim_len {cx : Ctx} {p : Nat} {as v : List W} (h : prim cx p as = .ok v) : v.length = 1 := by
  unfold prim at h
  split at h <;> first
    | (cases h; rfl)
    | (unfold push at h; split at h <;> cases h; rfl)
    | (split at h <;> cases h; rfl)
    | cases h

mutual
/-- a typed node gives as many words as its type says, in every environment -/
theorem ty_len {cx : Ctx} {D : List Sig} (hD : WidD cx D) : ∀ {Γ S o ks}, TyN D Γ S o ks → ∀ env r, ev cx o env = .ok r →
    (∀ v, r = .inl v → v.length = ks.length) ∧ ∀ st, r = .inr st → ∃ sk, S = some sk ∧ st.length = sk.length
  | _, _, _, _, .const, env, r, h => by simp only [ev] at h; cases h; exact ⟨fun v e => by cases e; rfl, fun _ e => (by cases e)⟩
  | _, _, _, _, .loc hk, env, r, h => by
    simp only [ev] at h; split at h
    · rename_i hl; cases h
      have := congrArg List.length hk.2; have h1 := hk.1; simp at this
      exact ⟨fun v e => by cases e; simp; omega, fun _ e => (by cases e)⟩
    · cases h
  | _, _, _, _, .bin _ _ _, env, r, h => by
    simp only [ev] at h
    obtain ⟨a, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    split at h
    · obtain ⟨d, -, h⟩ := bind_ok h; cases h; exact ⟨fun v e => by cases e; rfl, fun _ e => (by cases e)⟩
    · cases h
  | _, _, _, _, .ite (c := c0) _ _ _ t1 t2, env, r, h => by
    simp only [ev] at h
    obtain ⟨a, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    split at h
    · by_cases hc : CmpTab.CmpOk c0
      · rw [ite_eq_left hc] at h
        split at h
        · exact ty_len hD t1 env r h
        · exact ty_len hD t2 env r h
      · rw [ite_eq_right hc] at h; cases h
    · cases h
  | _, _, _, _, .letE _ _ _ _ tb, env, r, h => by
    simp only [ev] at h
    obtain ⟨a, -, h⟩ := bind_ok h
    split at h
    · obtain ⟨e2, -, h⟩ := bind_ok h; exact ty_len hD tb e2 r h
    · cases h
  | _, _, _, _, .pair tl, env, r, h => by
    simp only [ev] at h
    obtain ⟨a, h1, h⟩ := bind_ok h
    cases h; exact ⟨fun v e => by cases e; exact tyL_len hD tl env _ h1, fun _ e => (by cases e)⟩
  | _, _, _, _, .call (i := i) _ hi, env, r, h => by
    simp only [ev] at h
    obtain ⟨xs, -, h⟩ := bind_ok h
    split at h
    · rename_i f hf
      obtain ⟨v, h1, h⟩ := bind_ok h
      cases h; exact ⟨fun v e => by cases e; exact hD i f _ hf hi xs _ h1, fun _ e => (by cases e)⟩
    · cases h
  | _, _, _, _, .prim _ hp _, env, r, h => by
    simp only [ev] at h
    obtain ⟨xs, -, h⟩ := bind_ok h
    obtain ⟨v, h1, h⟩ := bind_ok h
    cases h
    refine ⟨fun v e => ?_, fun _ e => (by cases e)⟩
    cases e; rw [prim_len h1]
    rcases kinds_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (cases hp; rfl)
  | _, _, _, _, .cont (sk := sk) t, env, r, h => by
    simp only [ev] at h
    obtain ⟨v, h1, h⟩ := bind_ok h
    cases h
    refine ⟨fun _ e => (by cases e), fun st e => ?_⟩
    cases e
    cases hx : ev cx _ env with
    | error e => rw [hx] at h1; cases h1
    | ok y =>
      rw [hx] at h1
      cases y with
      | inl w => cases h1; exact ⟨sk, rfl, (ty_len hD t env _ hx).1 _ rfl⟩
      | inr w => cases h1
theorem tyL_len {cx : Ctx} {D : List Sig} (hD : WidD cx D) : ∀ {Γ l ks}, TyL D Γ l ks → ∀ env v, evL cx l env = .ok v → v.length = ks.length
  | _, _, _, .nil, env, v, h => by simp only [evL] at h; cases h; rfl
  | _, _, _, .cons t1 t2 _, env, v, h => by
    simp only [evL] at h
    obtain ⟨a, h1, h⟩ := bind_ok h
    obtain ⟨c, h2, h⟩ := bind_ok h
    cases h
    cases hx : ev cx _ env with
    | error e => rw [hx] at h1; cases h1
    | ok y =>
      rw [hx] at h1
      cases y with
      | inl w => cases h1; rw [List.length_append, List.length_append, (ty_len hD t1 env _ hx).1 _ rfl, tyL_len hD t2 env _ h2]
      | inr w => cases h1
end

theorem gives_ty {cx : Ctx} {D : List Sig} (hD : WidD cx D) {o w} (h : GTy D o w) : Gives cx o w := by
  obtain ⟨Γ, ks, t, rfl⟩ := h
  intro env r hr
  have a := ty_len hD t env r hr
  cases r with
  | inl v => exact ⟨v, rfl, a.1 v rfl⟩
  | inr st => obtain ⟨sk, h, -⟩ := a.2 st rfl; cases h

mutual
theorem er_mono {G G' : Nd → Nat → Prop} {b n : Nat} (hG : ∀ o w, G o w → G' o w) : ∀ {σ e o}, Er G b n σ e o → Er G' b n σ e o
  | _, _, _, .const => .const
  | _, _, _, .loc h => .loc h
  | _, _, _, .use h => .use h
  | _, _, _, .name h1 h2 h3 h4 h5 h6 h7 => .name h1 h2 h3 (er_mono hG h4) (hG _ _ h5) h6 (er_mono hG h7)
  | _, _, _, .free h1 h2 h3 h4 h5 => .free h1 h2 h3 h4 (er_mono hG h5)
  | _, _, _, .one h1 h2 => .one (er_mono hG h1) (hG _ _ h2)
  | _, _, _, .bin h1 h2 => .bin (er_mono hG h1) (er_mono hG h2)
  | _, _, _, .ite h1 h2 h3 h4 => .ite (er_mono hG h1) (er_mono hG h2) (er_mono hG h3) (er_mono hG h4)
  | _, _, _, .letE h1 h2 h3 h4 => .letE h1 h2 (er_mono hG h3) (er_mono hG h4)
  | _, _, _, .pair h => .pair (erL_mono hG h)
  | _, _, _, .call h => .call (erL_mono hG h)
  | _, _, _, .prim h1 h => .prim h1 (erL_mono hG h)
  | _, _, _, .cont h => .cont (er_mono hG h)
theorem erL_mono {G G' : Nd → Nat → Prop} {b n : Nat} (hG : ∀ o w, G o w → G' o w) : ∀ {σ e o}, ErL G b n σ e o → ErL G' b n σ e o
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (er_mono hG h1) (erL_mono hG h2)
end

/-- the checks on one def: the new def d', without its names and frees, is d; the conditions of the eraser, and those of the ownership check -/
structure Chkd (D : List Sig) (I : List Bool) (d' d : DefA) : Prop where
  npw : d'.npw = d.npw
  nres : d'.nres = d.nres
  le : d.nslots ≤ d'.nslots
  era : era d.nslots d'.body (fun _ => .const 0) = d.body
  ok : ∃ y, Ok d.nslots d'.body [] true y
  rg : RgB D I d.nslots d'.nslots d'.body

/-- what a loop's step arm has to be: its CONTINUE fits -/
def CTy (D : List Sig) (b : Nat) (s : Nd) : Prop := ∃ Γ sk ks, TyN D Γ (some sk) s ks ∧ 1 + sk.length ≤ b

theorem erD_of {D : List Sig} {I : List Bool} {d' d : DefA} {sg : Sig} (hI : IdOK D I) (ht : TyDef D d sg) (h : Chkd D I d' d) : ErD (GTy D) (CTy D d.nslots) d' d := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  obtain ⟨h1, h2, h3, h4, ⟨y, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, t2, ?_⟩
  generalize hΓ : sg.1.map some ++ List.replicate (d.nslots - d.npw) none = Γ at t4
  have lΓ : Γ.length = d.nslots := by rw [← hΓ]; simp; omega
  have s0 : Sco D I d.nslots [] (fun _ => .const 0) := fun x hx => by cases hx
  have k0 : KnE Γ [] (fun _ => .const 0) := fun x hx => by cases hx
  generalize d'.body = N at h4 h5 h6 ⊢
  generalize d.body = B at h4 t4 ⊢
  subst h4
  by_cases hl : ∃ z s, N = .loop z s
  · obtain ⟨z, s, rfl⟩ := hl
    simp only [era] at t4 ⊢; simp only [Ok] at h5; simp only [RgB] at h6
    cases t4 with
    | plain t => cases t
    | loop hg tz ts =>
      have l1 := congrArg List.length hg; simp at l1
      exact .loop (by omega) (ok_er hI z h5.1 h6.1 tz lΓ s0 k0) (ok_er hI s h5.2 h6.2 ts lΓ s0 k0) ⟨_, _, _, ts, by omega⟩
  · have hr : Rg D I d.nslots d'.nslots N := by
      cases N <;> first | exact h6 | exact absurd ⟨_, _, rfl⟩ hl
    have nl := era_nl N h5 hr (ρ := fun _ => .const 0) (fun x hx => by cases hx)
    have er := fun S ks t => ok_er (S := S) (ks := ks) (ρ := fun _ => .const 0) hI N h5 hr t lΓ s0 k0
    generalize era d.nslots N (fun _ => .const 0) = B at t4 nl er ⊢
    cases t4 with
    | plain t => exact .body (fun z s e => hl ⟨z, s, e⟩) nl (er _ _ t)
    | loop => exact absurd rfl (nl _ _)

mutual
/-- a typed node is related to itself -/
theorem er_refl {D : List Sig} {G : Nd → Nat → Prop} {b n : Nat} : ∀ {Γ S o ks}, TyN D Γ S o ks → Γ.length = b → Er G b n [] o o
  | _, _, _, _, .const, _ => .const
  | _, _, _, _, .loc h, l => .loc (l ▸ h.1)
  | _, _, _, _, .bin _ a c, l => .bin (er_refl a l) (er_refl c l)
  | _, _, _, _, .ite _ a c t e, l => .ite (er_refl a l) (er_refl c l) (er_refl t l) (er_refl e l)
  | _, _, _, _, .letE v h1 h2 _ h, l => .letE (l ▸ h2) (fun _ h => by cases h) (er_refl v l) (er_refl h (by rw [setK_length (by omega)]; exact l))
  | _, _, _, _, .pair h, l => .pair (erL_refl h l)
  | _, _, _, _, .call h _, l => .call (erL_refl h l)
  | _, _, _, _, .prim h hp _, l => .prim (by rintro rfl; rcases kinds_cases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> exact absurd h.1 (by decide)) (erL_refl h l)
  | _, _, _, _, .cont h, l => .cont (er_refl h l)
theorem erL_refl {D : List Sig} {G : Nd → Nat → Prop} {b n : Nat} : ∀ {Γ o ks}, TyL D Γ o ks → Γ.length = b → ErL G b n [] o o
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h l _, e => .cons (er_refl h e) (erL_refl l e)
end
theorem erD_refl {D : List Sig} {d : DefA} {sg : Sig} (ht : TyDef D d sg) : ErD (GTy D) (CTy D d.nslots) d d := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  refine ⟨rfl, rfl, Nat.le_refl _, t2, ?_⟩
  generalize hΓ : sg.1.map some ++ List.replicate (d.nslots - d.npw) none = Γ at t4
  have lΓ : Γ.length = d.nslots := by rw [← hΓ]; simp; omega
  generalize d.body = B at t4 ⊢
  cases t4 with
  | plain t => exact .body (fun z s e => by subst e; cases t) (fun z s e => by subst e; cases t) (er_refl t lΓ)
  | loop hg tz ts =>
    have l1 := congrArg List.length hg; simp at l1
    exact .loop (by omega) (er_refl tz lΓ) (er_refl ts lΓ) ⟨_, _, _, ts, by omega⟩

theorem erD_mono {G G' : Nd → Nat → Prop} {C C' : Nd → Prop} {d' d : DefA} (hG : ∀ o w, G o w → G' o w) (hC : ∀ o, C o → C' o) (h : ErD G C d' d) : ErD G' C' d' d := by
  refine ⟨h.npw, h.nres, h.le, h.par, ?_⟩
  have hb := h.body
  generalize d'.body = N at hb ⊢
  generalize d.body = B at hb ⊢
  cases hb with
  | loop h1 h2 h3 h4 => exact .loop h1 (er_mono hG h2) (er_mono hG h3) (hC _ h4)
  | body h1 h2 h3 => exact .body h1 h2 (er_mono hG h3)

theorem defMean_len {inp κ ms d xs v} (h : defMean inp κ ms d xs = .ok v) : v.length = d.nres := by
  unfold defMean at h; split at h
  · obtain ⟨a, -, h⟩ := bind_ok h
    split at h
    · cases h; assumption
    · cases h
  · cases h
theorem widD_snoc {inp κ ms} {D : List Sig} {sg : Sig} {f : List W → Except Stop (List W)} (h : WidD ⟨inp, κ, ms⟩ D) (hl : ms.length = D.length)
    (hf : ∀ xs v, f xs = .ok v → v.length = sg.2.length) : WidD ⟨inp, κ, ms ++ [f]⟩ (D ++ [sg]) := by
  intro i g sg' h1 h2
  simp only at h1
  by_cases hi : i < ms.length
  · rw [List.getElem?_append_left hi] at h1; rw [List.getElem?_append_left (by omega)] at h2; exact h i g sg' h1 h2
  · have : i = ms.length := by have := (List.getElem?_eq_some_iff.1 h1).1; simp at this; omega
    subst this
    rw [List.getElem?_concat_length] at h1; rw [hl, List.getElem?_concat_length] at h2
    cases h1; cases h2; exact hf

/-- the defs pairwise; `D` = the signatures before them -/
inductive ChkP : List Sig → List DefA → List DefA → Prop
  | nil {D} : ChkP D [] []
  | cons {D sg d' d r' r} : TyDef (D ++ [sg]) d sg → (d' = d ∨ ∃ I, IdOK (D ++ [sg]) I ∧ Chkd (D ++ [sg]) I d' d) → ChkP (D ++ [sg]) r' r → ChkP D (d' :: r') (d :: r)

theorem erP_of {inp : List UInt8} {κ : Nat} {D : List Sig} {p' p : List DefA} (h : ChkP D p' p) : ∀ {ms}, WidD ⟨inp, κ, ms⟩ D → ms.length = D.length →
    ErP inp κ ms p' p := by
  induction h with
  | nil => exact fun _ _ => .nil
  | @cons D sg d' d r' r h2 h3 _ ih =>
    intro ms hw hl
    have hR : ∀ j xs v, defMeanR inp κ ms d j xs = .ok v → v.length = sg.2.length := fun j xs v h => by
      cases j <;> (rw [defMeanR] at h; rw [h2.2.2.1]; exact defMean_len h)
    have hin : ∀ cx, InCx inp κ ms d cx → WidD cx (D ++ [sg]) := fun cx hc => by
      rcases hc with rfl | ⟨j, rfl⟩
      · exact widD_snoc hw hl fun _ _ h => by cases h
      · exact widD_snoc hw hl (hR j)
    refine .cons (erD_mono (fun o w ho cx hc => gives_ty (hin cx hc) ho) (fun o ho cx hc env st hs => ?_) (h3.elim (fun h => by rw [h]; exact erD_refl h2) fun ⟨_, h1, h3⟩ => erD_of h1 h2 h3)) (ih (widD_snoc hw hl fun xs v h => hR _ xs v h) (by simp [hl]))
    obtain ⟨Γ, sk, ks, t, hk⟩ := ho
    obtain ⟨sk', e, h⟩ := (ty_len (hin cx hc) t env _ hs).2 st rfl
    cases e; omega

/-- **a program that passed the checks gives a value exactly when the original gives that value** -/
theorem erased_same {p' p : List DefA} (h : ChkP [] p' p) (κ : Nat) (inp out : List UInt8) : SemF κ p' inp = .ok out ↔ Sem κ p inp = .ok out :=
  sem_ok_iff (erP_of h (ms := []) (fun i f sg h _ => by simp at h) rfl) out

/-! ## from the words to `Chkd` -/
section
open NumP (kids hdr ser_hdr serL_append hdr_pos ser_len_kids)
open OwnP (u u_toNat u_inj)

theorem hdr_kids {a b : Nd} (ha : Hd a) (hb : Hd b) (h : hdr a = hdr b) : (kids a).length = (kids b).length ∧ (kids a = kids b → a = b) := by
  have ui : ∀ {m n : Nat}, m < 2 ^ 64 → n < 2 ^ 64 → u m = u n → m = n := fun h1 h2 h => (u_inj h1 h2).1 h
  cases a <;> cases b <;> simp only [hdr, List.cons.injEq, and_true, reduceCtorEq, and_false, false_and] at h <;> simp only [Hd] at ha hb <;>
    first
      | exact absurd h (by decide)
      | exact absurd h.1 (by decide)
      | skip
  · exact ⟨rfl, fun _ => by rw [h.2]⟩
  · exact ⟨rfl, fun _ => by rw [ui ha.1 hb.1 h.2.1, ui ha.2 hb.2 h.2.2]⟩
  · refine ⟨rfl, fun e => ?_⟩; simp only [kids, List.cons.injEq, and_true] at e; rw [ui ha hb h.2, e.1, e.2]
  · refine ⟨rfl, fun e => ?_⟩; simp only [kids, List.cons.injEq, and_true] at e; rw [ui ha hb h.2, e.1, e.2.1, e.2.2.1, e.2.2.2]
  · refine ⟨rfl, fun e => ?_⟩; simp only [kids, List.cons.injEq, and_true] at e; rw [ui (Nat.lt_trans ha.1 (by decide)) (Nat.lt_trans hb.1 (by decide)) h.2.1, ui (Nat.lt_trans ha.2 (by decide)) (Nat.lt_trans hb.2 (by decide)) h.2.2, e.1, e.2]
  · exact ⟨ui (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) h.2, fun e => by simp only [kids] at e; rw [e]⟩
  · exact ⟨ui (Nat.lt_trans ha.2 (by decide)) (Nat.lt_trans hb.2 (by decide)) h.2.2, fun e => by simp only [kids] at e; rw [e, ui ha.1 hb.1 h.2.1]⟩
  · have := ui ha.1 hb.1 h.2; subst this
    exact ⟨ha.2.trans hb.2.symm, fun e => by simp only [kids] at e; rw [e]⟩
  · refine ⟨rfl, fun e => ?_⟩; simp only [kids, List.cons.injEq, and_true] at e; rw [e.1, e.2]
  · refine ⟨rfl, fun e => ?_⟩; simp only [kids, List.cons.injEq, and_true] at e; rw [e]

/-- words are the words of one list of trees -/
theorem ser_inj {x : Buf} : ∀ (n : Nat) (l l' : List Nd) (i : Nat), (serL l).length ≤ n → l.length = l'.length → (∀ c ∈ l, WA c) → (∀ c ∈ l', WA c) →
    SerAt x i (serL l) → SerAt x i (serL l') → l = l'
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | 0, a :: l, _, _, hn, _, _, _, _, _ => by have := ser_pos' a; simp only [serL, List.length_append] at hn; omega
  | n + 1, a :: l, b :: l', i, hn, hl, h1, h2, s1, s2 => by
    have wa := h1 a (by simp); have wb := h2 b (by simp)
    have p1 := at_node s1; have p2 := at_node s2
    have eh : hdr a = hdr b := by
      have g : ∀ {e : Nd}, SerAt x i (hdr e) → ∀ j, j < (hdr e).length → (hdr e).getD j 0 = x.getD (i + j) 0 := fun h j hj => (h j hj).symm
      have t : (hdr a).getD 0 0 = (hdr b).getD 0 0 := by rw [g p1.1 0 (hdr_pos a), g p2.1 0 (hdr_pos b)]
      have lh : (hdr a).length = (hdr b).length := by
        cases a <;> cases b <;> simp only [hdr, List.getD_cons_zero] at t <;> first | rfl | exact absurd t (by decide)
      refine List.ext_getElem lh fun j h1 h2 => ?_
      have := (g p1.1 j h1).trans (g p2.1 j h2).symm
      simpa [List.getD_eq_getElem?_getD, h1, h2] using this
    obtain ⟨k1, k2⟩ := hdr_kids wa.hd wb.hd eh
    have := ser_inj n (kids a ++ l) (kids b ++ l') (i + (hdr a).length)
      (by have := hdr_pos a; simp only [serL, ser_hdr a, List.length_append] at hn; rw [serL_append]; simp only [List.length_append]; omega) (by simp at hl ⊢; omega)
      (fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact wa.kid c hc; exact h1 c (by simp [hc]))
      (fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact wb.kid c hc; exact h2 c (by simp [hc])) p1.2 (eh ▸ p2.2)
    obtain ⟨e1, e2⟩ := List.append_inj this k1
    rw [k2 e1, e2]

theorem wa_un1 {v o : Nd} (h : WA o) : WA (un1 v o) := by
  unfold un1; split
  · exact h.kid _ (by simp [kids])
  · exact h
mutual
theorem wa_era {b : Nat} : ∀ (e : Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd}, WA e → Ok b e γ c y → (∀ x ∈ γ, WA (ρ x.1)) → WA (era b e ρ)
  | .const _, _, _, _, _, h, _, _ => by simpa [era] using h
  | .loc s w, _, _, _, _, h, ho, hs => by
    simp only [era]; split
    · exact h
    · exact hs _ (ho (by omega))
  | .bin op x z, _, _, _, _, h, ho, hs => by
    simp only [Ok] at ho
    exact .mk h.hd (by simp only [era, kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                       exact ⟨wa_era x (h.kid _ (by simp [kids])) ho.1 hs, wa_era z (h.kid _ (by simp [kids])) ho.2 hs⟩)
  | .ite c x z t e, _, _, _, _, h, ho, hs => by
    simp only [Ok] at ho
    exact .mk h.hd (by simp only [era, kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                       exact ⟨wa_era x (h.kid _ (by simp [kids])) ho.1 hs, wa_era z (h.kid _ (by simp [kids])) ho.2.1 hs,
                         wa_era t (h.kid _ (by simp [kids])) ho.2.2.1 hs, wa_era e (h.kid _ (by simp [kids])) ho.2.2.2 hs⟩)
  | .letE s w v bd, _, _, _, _, h, ho, hs => by
    simp only [Ok] at ho; simp only [era]
    have hv := h.kid v (by simp [kids]); have hbd := h.kid bd (by simp [kids])
    by_cases hb : s < b
    · rw [ite_eq_left hb] at ho ⊢
      exact .mk h.hd (by simp only [era, kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨wa_era v hv ho.1 hs, wa_era bd hbd ho.2 hs⟩)
    · rw [ite_eq_right hb] at ho ⊢
      by_cases hF : isF v = true
      · rw [ite_eq_left hF] at ho ⊢; exact wa_era bd hbd ho.2.2.2 hs
      · rw [ite_eq_right hF] at ho ⊢
        refine wa_era bd hbd ho.2.2.2.2 fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only [ite_true]; exact wa_un1 (wa_era v hv ho.2.2.2.1 hs)
        · split
          · exact wa_un1 (wa_era v hv ho.2.2.2.1 hs)
          · exact hs x hx
  | .pair cs, _, _, _, _, h, ho, hs => by
    simp only [era]
    exact .mk (by have := h.hd; simp only [Hd, eraL_length] at this ⊢; exact this) (waL_era cs (fun c hc => h.kid c hc) ho hs)
  | .call i as, _, _, _, _, h, ho, hs => by
    simp only [era]
    exact .mk (by have := h.hd; simp only [Hd, eraL_length] at this ⊢; exact this) (waL_era as (fun c hc => h.kid c hc) ho hs)
  | .prim p as, _, _, _, _, h, ho, hs => by
    simp only [era]
    exact .mk (by have := h.hd; simp only [Hd, eraL_length] at this ⊢; exact this) (waL_era as (fun c hc => h.kid c hc) ho hs)
  | .loop z s, _, _, _, _, h, ho, hs => by
    simp only [Ok] at ho
    exact .mk trivial (by simp only [era, kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                          exact ⟨wa_era z (h.kid _ (by simp [kids])) ho.1 hs, wa_era s (h.kid _ (by simp [kids])) ho.2 hs⟩)
  | .cont e, _, _, _, _, h, ho, hs => by
    simp only [Ok] at ho
    exact .mk trivial (by simp only [era, kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact wa_era e (h.kid _ (by simp [kids])) ho.2 hs)
theorem waL_era {b : Nat} : ∀ (l : List Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd}, (∀ c ∈ l, WA c) → OkEL b l γ c y → (∀ x ∈ γ, WA (ρ x.1)) → ∀ c ∈ eraL b l ρ, WA c
  | [], _, _, _, _, _, _, _ => fun _ h => by cases h
  | x :: l, _, _, _, _, h, ho, hs => fun c hc => by
    simp only [OkEL] at ho; simp only [eraL] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact wa_era x (h x (by simp)) ho.1 hs
    · exact waL_era l (fun c hc => h c (by simp [hc])) ho.2 hs c hc
end

/-- **one def, from the compiler's words**: x holds the old body at word i; `w3` and `w24` accept z at word y.  Then z holds a body N, and if the ownership check accepts
that (`RgB`, by `chk_rg`), the def with the body N passed the checks -/
theorem chkd_of {x z : Buf} {i y n : Nat} {d : DefA} (hx : SerAt x i d.body.ser) (hw : WA d.body) (hbn : d.nslots ≤ n) (hn : n ≤ 2 ^ 21)
    (hy : 0 < y) (hy2 : y < 2 ^ 39) (hi : i < 2 ^ 41) (h3 : C.w3 16777216 z (u y) 1 ≠ 0) (h : C.w24 16777216 x z (u d.nslots) (u i) (u y) 1 0 bnew = 1) :
    ∃ N, WA N ∧ SerAt z y N.ser ∧ N.ser.length ≤ 3 * 16777216 ∧ ∀ {D : List Sig} {I : List Bool}, (RgB D I d.nslots n N → Chkd D I { d with nslots := n, body := N } d) := by
  obtain ⟨N, a1, a2, a4, a3⟩ := erase_ok hbn hn hy hy2 hi h3 h
  refine ⟨N, a1, a2, a4, fun {D I} hr => ?_⟩
  obtain ⟨b1, b2⟩ := a3 hr
  have w := wa_era N (ρ := fun _ => .const 0) a1 b2 fun _ h => by cases h
  have e := ser_inj _ [era d.nslots N fun _ => .const 0] [d.body] i (Nat.le_refl _) rfl (by simpa using w) (by simpa using hw) (by simpa [serL] using b1) (by simpa [serL] using hx)
  exact ⟨rfl, rfl, hbn, by simpa using e, ⟨y, b2⟩, hr⟩
end

/-! ## the assumptions can be met -/
theorem ex_chkP : ChkP [] [exNew] [exOld] := by
  have t5 : ∀ {D ks}, TyL D [] [] ks → ks = [] → TyN D [] none (.prim 5 []) [.b] := fun h e => .prim (e ▸ h) rfl fun _ => rfl
  refine .cons (sg := ([], [.b])) ⟨rfl, by decide, rfl, .plain ?_⟩ (.inr ⟨[], fun i _ _ h => by simp at h, rfl, rfl, by decide, rfl, ⟨6, ex_ok.2.1⟩, ?_⟩) .nil
  · refine .prim (ps := [.b, .w]) (.cons (k := [.b]) (ks := [.w]) (t5 .nil rfl) (.cons (k := [.w]) (ks := []) ?_ .nil (by simp)) (by simp)) rfl (by simp)
    exact .prim (ps := [.b]) (.cons (k := [.b]) (ks := []) (t5 .nil rfl) .nil (by simp)) rfl (by simp)
  · simp [exNew, exOld, RgB, Rg, RgL, isF, ar]
/-- the program that frees a list gives a value exactly when the one without frees does -/
theorem ex_same (κ : Nat) (inp out : List UInt8) : SemF κ [exNew] inp = .ok out ↔ Sem κ [exOld] inp = .ok out := erased_same ex_chkP κ inp out
end NanoMain
