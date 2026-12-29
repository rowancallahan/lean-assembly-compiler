/- Nano/Ownership/MainKeep: static facts of O's walk — it kills only owned (kind 1) slots, and its tagged entries name
their slot's kind.  Used for the read-only slots' liveness (`R2`) and for the IF branch not taken. -/
import Nano.SelfHost.Bridge.MainBridge
import Nano.SelfHost.Bridge.MainOk

namespace NanoMain
open Templates

/-- flags `F'` kill no slot of kind ≠ 1 that `F` had live -/
def Keep (Kk : List Nat) (F F' : List Bool) : Prop :=
  ∀ s, Kk.getD s 0 ≠ 1 → OwnSpec.dead F' s = true → OwnSpec.dead F s = true

/-- tagged entries carry their slot's kind -/
def TagsOK (Kk : List Nat) (es : List Nat) : Prop := ∀ x ∈ es, 4 ≤ x → x % 4 = Kk.getD (x / 4 - 1) 0

/-- O's def result kinds are plain -/
def RsW (oc : OwnSpec.Cx) : Prop := oc.selfR = none ∧ ∀ R ∈ oc.rs, ∀ x ∈ R, x ≤ 1

/-- every read-only slot is live -/
def R2 (Kk : List Nat) (F : List Bool) : Prop := ∀ s, Kk.getD s 0 = 2 → OwnSpec.dead F s = false

theorem Keep.refl (Kk : List Nat) (F : List Bool) : Keep Kk F F := fun _ _ h => h
theorem Keep.trans {Kk : List Nat} {F F1 F2 : List Bool} (h1 : Keep Kk F F1) (h2 : Keep Kk F1 F2) : Keep Kk F F2 :=
  fun s k h => h1 s k (h2 s k h)
theorem R2.keep {Kk : List Nat} {F F1 : List Bool} (h : R2 Kk F) (k : Keep Kk F F1) : R2 Kk F1 := fun s hs => by
  cases hd : OwnSpec.dead F1 s
  · rfl
  · have := k s (by omega) hd; rw [h s hs] at this; cases this

theorem tags_plain {Kk : List Nat} {es : List Nat} (h : ∀ x ∈ es, x < 4) : TagsOK Kk es := fun x hx h4 => by
  have := h x hx; omega
theorem tags_append {Kk : List Nat} {a b : List Nat} (ha : TagsOK Kk a) (hb : TagsOK Kk b) : TagsOK Kk (a ++ b) :=
  fun x hx => by rcases List.mem_append.1 hx with h | h; exact ha x h; exact hb x h

theorem dead_orF (a b : List Bool) (s : Nat) :
    OwnSpec.dead (OwnSpec.orF a b) s = (OwnSpec.dead a s || OwnSpec.dead b s) := by
  simp only [OwnSpec.dead, OwnSpec.orF, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  cases ha : a[s]? <;> cases hb : b[s]? <;> simp

theorem keep_orF {Kk : List Nat} {F a b : List Bool} (ha : Keep Kk F a) (hb : Keep Kk F b) : Keep Kk F (OwnSpec.orF a b) :=
  fun s k h => by
    rw [dead_orF] at h
    cases h1 : OwnSpec.dead a s
    · rw [h1] at h; exact hb s k (by simpa using h)
    · exact ha s k h1

theorem consume_keep {Kk : List Nat} {F F1 : List Bool} {k : Nat} (h : OwnSpec.consume1 F k = some F1)
    (hk : Kk.getD k 0 = 1) : Keep Kk F F1 := fun s ks hd => by
  obtain ⟨-, -, -, e⟩ := consume_spec h
  have : s ≠ k := fun q => by subst q; exact ks hk
  rw [e s this] at hd; exact hd

theorem tr_keep {Kk : List Nat} {r : Nat} : ∀ (F F1 : List Bool) (es es1 : List Nat), TagsOK Kk es →
    OwnSpec.trK r F es = some (F1, es1) → Keep Kk F F1 ∧ ∀ x ∈ es1, x < 4
  | F, F1, [], es1, _, h => by
    simp only [OwnSpec.trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Keep.refl _ _, by simp⟩
  | F, F1, e :: es, es1, ht, h => by
    have ht' : TagsOK Kk es := fun x hx => ht x (by simp [hx])
    simp only [OwnSpec.trK] at h
    split at h
    · split at h
      · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨k, l⟩ := tr_keep _ _ _ _ ht' h2
        exact ⟨k, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact l x hx⟩
      · cases h
    · split at h
      · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨k, l⟩ := tr_keep _ _ _ _ ht' h2
        exact ⟨k, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact l x hx⟩
      · split at h
        · rename_i h4 _ h1
          obtain ⟨Fh, hc, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨k, l⟩ := tr_keep _ _ _ _ ht' h2
          have := ht e (by simp) (by omega)
          exact ⟨(consume_keep hc (by omega)).trans k,
            fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact l x hx⟩
        · split at h
          · obtain ⟨⟨F2, es2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨k, l⟩ := tr_keep _ _ _ _ ht' h2
            exact ⟨k, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact l x hx⟩
          · cases h

theorem finC_keep {Kk : List Nat} {ds : Option (List Nat)} : ∀ (F F2 : List Bool) (o : Nat) (es : List Nat), TagsOK Kk es →
    OwnSpec.finC ds F o es = some F2 → Keep Kk F F2
  | F, F2, _, [], _, h => by simp only [OwnSpec.finC, Option.some.injEq] at h; subst h; exact Keep.refl _ _
  | F, F2, o, e :: es, ht, h => by
    have ht' : TagsOK Kk es := fun x hx => ht x (by simp [hx])
    simp only [OwnSpec.finC] at h
    split at h
    · rename_i hc
      simp only [OwnSpec.own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨F1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have := ht e (by simp) hc.1.1
      exact (consume_keep h1 (by omega)).trans (finC_keep _ _ _ _ ht' h)
    · exact finC_keep _ _ _ _ ht' h

theorem fin_keep {Kk : List Nat} {ds : Option (List Nat)} {F F2 : List Bool} {es es2 : List Nat} (ht : TagsOK Kk es)
    (h : OwnSpec.fin ds F es = some (F2, es2)) : Keep Kk F F2 ∧ ∀ x ∈ es2, x < 4 := by
  have key : ∀ F3, OwnSpec.finC ds F 0 es = some F3 →
      (if OwnSpec.finB ds F3 0 es = true then some (F3, OwnSpec.strip es) else none) = some (F2, es2) →
      Keep Kk F F2 ∧ ∀ x ∈ es2, x < 4 := by
    intro F3 h3 h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨finC_keep _ _ _ _ ht h3, fun x hx => ?_⟩
      simp only [OwnSpec.strip, List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx
      split <;> omega
    · simp at h
  cases ds with
  | none =>
    simp only [OwnSpec.fin, ite_true, Option.bind_eq_some_iff] at h
    obtain ⟨F3, h3, h⟩ := h; exact key F3 h3 h
  | some l =>
    simp only [OwnSpec.fin] at h
    split at h
    · obtain ⟨F3, h3, h⟩ := Option.bind_eq_some_iff.1 h; exact key F3 h3 h
    · simp at h

theorem two_keep {Kk : List Nat} {a0 b0 y : List Bool × List Nat} (ha : TagsOK Kk a0.2) (hb : TagsOK Kk b0.2)
    (h : OwnSpec.two a0 b0 = some y) : Keep Kk b0.1 y.1 := by
  unfold OwnSpec.two at h
  split at h
  · exact (fin_keep (tags_append ha hb) h).1
  · cases h

theorem zip_max_lt : ∀ (a b : List Nat), (∀ x ∈ a, x < 4) → (∀ x ∈ b, x < 4) → ∀ x ∈ List.zipWith max a b, x < 4
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | x :: a, y :: b, ha, hb => by
    intro z hz
    simp only [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · have := ha x (by simp); have := hb y (by simp); omega
    · exact zip_max_lt a b (fun z h => ha z (by simp [h])) (fun z h => hb z (by simp [h])) z hz

theorem join_plain {a b k : List Nat} (ha : ∀ x ∈ a, x < 4) (hb : ∀ x ∈ b, x < 4) (h : OwnSpec.join a b = some k) :
    ∀ x ∈ k, x < 4 := by
  unfold OwnSpec.join at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hb
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact ha
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact zip_max_lt a b ha hb
      · cases h

theorem locE_tags {Kk : List Nat} (hK2 : ∀ s, Kk.getD s 0 ≤ 2) (s w : Nat) : TagsOK Kk (OwnSpec.locE Kk s w) := by
  intro x hx _
  simp only [OwnSpec.locE, List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx
  have := hK2 (s + j)
  rw [show (Kk.getD (s + j) 0 + 4 * (s + j + 1)) / 4 - 1 = s + j by omega]; omega

/-- a `let`, given the claim for its value and its body -/
theorem let_keep {oc : OwnSpec.Cx} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) {s w v b} {F F' : List Bool} {es : List Nat}
    (hv : ∀ ds F F' es, OwnSpec.chkV oc ds v F = some (F', es) → Keep oc.K F F' ∧ TagsOK oc.K es)
    (hb : ∀ F F' es, OwnSpec.chk oc b F = some (F', es) → Keep oc.K F F' ∧ TagsOK oc.K es)
    (h : OwnSpec.chk oc (.letE s w v b) F = some (F', es)) : Keep oc.K F F' ∧ TagsOK oc.K es := by
  rw [OwnSpec.chk_let] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨v0, hv0, v1, hv1, h⟩ := h
  split at h
  · obtain ⟨b0, hb0, hb1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨kv, tv⟩ := hv _ _ _ _ hv0
    obtain ⟨kb, tb⟩ := hb _ _ _ hb0
    obtain ⟨kb1, lb1⟩ := tr_keep _ _ _ _ tb hb1
    exact ⟨((kv.trans (tr_keep _ _ _ _ tv hv1).1).trans kb).trans kb1, tags_plain lb1⟩
  · cases h

mutual
/-- in value mode and in tail mode -/
theorem chk_keepS {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) :
    ∀ {Γ S e ks}, TyN D Γ S e ks → ∀ F F' es, OwnSpec.chk oc e F = some (F', es) →
      Keep oc.K F F' ∧ TagsOK oc.K es
  | _, _, _, _, .const, F, F', es, h => by
    simp only [OwnSpec.chk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Keep.refl _ _, tags_plain (by simp)⟩
  | _, _, _, _, .loc _, F, F', es, h => by
    simp only [OwnSpec.chk] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨Keep.refl _ _, locE_tags hK2 _ _⟩
    · cases h
  | _, _, _, _, .bin _ ta tb, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a0, ha, b0, hb, y, hy, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ka, ta'⟩ := chk_keepS hK2 hW ta _ _ _ ha
    obtain ⟨kb, tb'⟩ := chk_keepS hK2 hW tb _ _ _ hb
    exact ⟨(ka.trans kb).trans (two_keep ta' tb' hy), tags_plain (by simp)⟩
  | _, _, _, _, .ite _ ta tb tt te, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a0, ha, b0, hb, y, hy, t0, h1, t1, h2, e0, h3, e1, h4, k, hj, hk⟩ := h
    simp only [Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨ka, ta'⟩ := chk_keepS hK2 hW ta _ _ _ ha
    obtain ⟨kb, tb'⟩ := chk_keepS hK2 hW tb _ _ _ hb
    have ky := (ka.trans kb).trans (two_keep ta' tb' hy)
    obtain ⟨kt, tt'⟩ := chk_keepS hK2 hW tt _ _ _ h1
    obtain ⟨ke, te'⟩ := chk_keepS hK2 hW te _ _ _ h3
    obtain ⟨kt1, lt1⟩ := tr_keep _ _ _ _ tt' h2
    obtain ⟨ke1, le1⟩ := tr_keep _ _ _ _ te' h4
    exact ⟨keep_orF (ky.trans (kt.trans kt1)) (ky.trans (ke.trans ke1)), tags_plain (join_plain lt1 le1 hj)⟩
  | _, _, _, _, .letE (v := v) tv _ _ _ tb, F, F', es, h => by
    by_cases hp : ∃ cs, v = ParSpec.Nd.pair cs
    · obtain ⟨cs, rfl⟩ := hp
      cases tv with
      | pair hl =>
        exact let_keep (v := .pair cs) hK2 (fun ds F _ _ hv => lstA_keep hK2 hW hl (some ds) F [] _ _ hv (fun _ h => by simp at h)) (chk_keepS hK2 hW tb) h
    · exact let_keep hK2 (fun _ _ _ _ hv => chk_keepS hK2 hW tv _ _ _
        (by rwa [OwnSpec.chkV_np fun cs h => hp ⟨cs, h⟩] at hv)) (chk_keepS hK2 hW tb) h
  | _, _, _, _, .pair hl, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x1, x2⟩, hx, hf⟩ := h
    obtain ⟨k1, t1⟩ := lstA_keep hK2 hW hl _ _ _ _ _ hx (fun _ h => by simp at h)
    obtain ⟨k2, l2⟩ := fin_keep t1 hf
    exact ⟨k1.trans k2, tags_plain l2⟩
  | _, _, _, _, .call hl _, F, F', es, h => by
    simp only [OwnSpec.chk] at h
    split at h
    · rename_i P R hP hRr
      obtain ⟨⟨x1, x2⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨k1, t1⟩ := lstA_keep hK2 hW hl _ _ _ _ _ hx (fun _ h => by simp at h)
      exact ⟨k1.trans (fin_keep t1 hy).1, tags_plain fun x hx => by
        have := hW.2 R (List.mem_of_getElem? hRr) x hx; omega⟩
    · split at h
      · rename_i hsR; rw [hW.1] at hsR; cases hsR
      · cases h
  | _, _, _, _, .prim hl _ _, F, F', es, h => by
    simp only [OwnSpec.chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨x1, x2⟩, hx, y, hy, he⟩ := h; simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨k1, t1⟩ := lstA_keep hK2 hW hl _ _ _ _ _ hx (fun _ h => by simp at h)
    refine ⟨k1.trans (fin_keep t1 hy).1, tags_plain ?_⟩
    simp only [List.mem_singleton]; intro x hx; subst hx; unfold OwnSpec.rk; split <;> omega
  | _, _, _, _, .cont (e := e) te, F, F', es, h => by
    cases e with
    | pair cs =>
      cases te with
      | pair hl =>
        rw [OwnSpec.chk] at h
        obtain ⟨⟨x1, x2⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨k1, t1⟩ := lstA_keep hK2 hW hl _ _ _ _ _ hx (fun _ h => by simp at h)
        exact ⟨k1.trans (fin_keep t1 hy).1, tags_plain (by simp)⟩
    | _ =>
      rw [OwnSpec.chk] at h
      · obtain ⟨⟨x1, x2⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨k1, t1⟩ := chk_keepS hK2 hW te _ _ _ hx
          exact ⟨k1.trans (fin_keep t1 hy).1, tags_plain (by simp)⟩
        · cases h
      · intro cs hc; cases hc
theorem lstA_keep {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) :
    ∀ {Γ cs ks}, TyL D Γ cs ks → ∀ ds F es0 F' es', OwnSpec.lstA oc cs ds F es0 = some (F', es') → TagsOK oc.K es0 →
      Keep oc.K F F' ∧ TagsOK oc.K es'
  | _, _, _, .nil, ds, F, es0, F', es', h, h0 => by
    simp only [OwnSpec.lstA, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Keep.refl _ _, h0⟩
  | _, _, _, .cons (n := n) hn hr, ds, F, es0, F', es', h, h0 => by
    by_cases hp : ∃ cs, n = ParSpec.Nd.pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [OwnSpec.lstA_pair] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      cases hn with
      | pair hl =>
        obtain ⟨k1, t1⟩ := lstA_keep hK2 hW hl _ _ _ _ _ hx h0
        obtain ⟨k2, t2⟩ := lstA_keep hK2 hW hr _ _ _ _ _ h t1
        exact ⟨k1.trans k2, t2⟩
    · rw [OwnSpec.lstA_cons _ fun cs h => hp ⟨cs, h⟩] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · obtain ⟨k1, t1⟩ := chk_keepS hK2 hW hn _ _ _ hx
        obtain ⟨k2, t2⟩ := lstA_keep hK2 hW hr _ _ _ _ _ h (tags_append h0 t1)
        exact ⟨k1.trans k2, t2⟩
      · cases h
end

theorem chk_keep {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) {Γ S e ks}
    (h : TyN D Γ S e ks) (_ : S = none) (F F' : List Bool) (es : List Nat) (hc : OwnSpec.chk oc e F = some (F', es)) :
    Keep oc.K F F' ∧ TagsOK oc.K es := chk_keepS hK2 hW h F F' es hc

theorem chkV_keep {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) {Γ v ks ds}
    (h : TyN D Γ none v ks) (F F' : List Bool) (es : List Nat) (hc : OwnSpec.chkV oc ds v F = some (F', es)) :
    Keep oc.K F F' ∧ TagsOK oc.K es := by
  cases v with
  | pair cs => cases h with | pair hl => exact lstA_keep hK2 hW hl _ _ _ _ _ hc (fun _ h => by simp at h)
  | _ => exact chk_keepS hK2 hW h F F' es hc

/-- a `let`'s body kills no read-only slot -/
theorem body_r2 {oc : OwnSpec.Cx} {D : List Sig} (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) (hW : RsW oc) {Γ S e ks}
    (h : TyN D Γ S e ks) {F : List Bool} {b0 : List Bool × List Nat} {F' : List Bool} {es : List Nat} (hr : R2 oc.K F)
    (hc : OwnSpec.chk oc e F = some b0) (ht : OwnSpec.tr b0.1 b0.2 = some (F', es)) : R2 oc.K F' := by
  obtain ⟨k, t⟩ := chk_keepS hK2 hW h _ _ _ hc
  exact hr.keep (k.trans (tr_keep _ _ _ _ t ht).1)

/-! ## an argument list with its pairs written out -/

export OwnSpec (flat flat_cons mem_flat lstF lstF_append lstA_flat)

theorem TyL.append {D : List Sig} {Γ : List (Option Kd)} : ∀ {a b : List ParSpec.Nd} {k ks : List Kd}, TyL D Γ a k →
    TyL D Γ b ks → TyL D Γ (a ++ b) (k ++ ks)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, hb => by rw [List.append_assoc]; exact .cons h (t.append hb)

theorem TyL.flat {D : List Sig} {Γ : List (Option Kd)} : ∀ {cs : List ParSpec.Nd} {ks : List Kd}, TyL D Γ cs ks →
    TyL D Γ (flat cs) ks
  | [], _, h => by rw [OwnSpec.flat]; exact h
  | n :: r, _, .cons hn hr => by
    cases n with
    | pair cs =>
      rw [OwnSpec.flat]
      cases hn with
      | pair hl => exact (TyL.flat hl).append (TyL.flat hr)
    | _ => rw [flat_cons (by simp)]; exact .cons hn (TyL.flat hr)

theorem evL_append (cx : Ctx) (env : List W) : ∀ a b : List ParSpec.Nd,
    evL cx (a ++ b) env = (evL cx a env).bind fun x => (evL cx b env).map fun y => x ++ y
  | [], b => by simp only [List.nil_append, evL, Except.bind]; cases evL cx b env <;> rfl
  | n :: a, b => by
    simp only [List.cons_append, evL, evL_append cx env a b, bind, Except.bind, pure, Except.pure]
    cases val (ev cx n env) <;> simp only []
    cases evL cx a env <;> simp only []
    cases evL cx b env <;> simp [Except.map]

theorem evL_flat (cx : Ctx) (env : List W) : ∀ cs : List ParSpec.Nd, evL cx cs env = evL cx (flat cs) env
  | [] => by rw [flat]
  | n :: r => by
    cases n with
    | pair cs =>
      rw [flat, evL_append, evL, ev, evL_flat cx env cs, evL_flat cx env r]
      cases evL cx (flat cs) env <;> cases evL cx (flat r) env <;>
        simp [val, bind, Except.bind, pure, Except.pure, Except.map]
    | _ => rw [flat_cons (by simp), evL, evL, evL_flat cx env r]

theorem svL_append (K : SC) (ew : Env) : ∀ (a b : List ParSpec.Nd) (sp : Nat) (H : Hp),
    svL K (a ++ b) ew sp H = pairS (wdL K a) (svL K a) (svL K b) ew sp H
  | [], b, sp, H => by simp only [List.nil_append, svL, pairS, nilS, wdL, Option.bind_some]; cases svL K b ew sp H <;> rfl
  | n :: a, b, sp, H => by
    simp only [List.cons_append, svL, pairS, wdL]
    cases sv K n ew sp H with
    | none => rfl
    | some r1 =>
      simp only [Option.bind_some, svL_append K ew a b, pairS]
      cases svL K a ew (sp - 8 * wd K n) r1.2 with
      | none => rfl
      | some r2 =>
        simp only [Option.bind_some, show sp - 8 * wd K n - 8 * wdL K a = sp - 8 * (wd K n + wdL K a) by omega]
        cases svL K b ew (sp - 8 * (wd K n + wdL K a)) r2.2 <;> simp

theorem wdL_append (K : SC) : ∀ a b : List ParSpec.Nd, wdL K (a ++ b) = wdL K a + wdL K b
  | [], b => by simp [wdL]
  | n :: a, b => by simp only [List.cons_append, wdL, wdL_append K a b]; omega
theorem wdL_flat (K : SC) : ∀ cs : List ParSpec.Nd, wdL K cs = wdL K (flat cs)
  | [] => by rw [flat]
  | n :: r => by
    cases n with
    | pair cs => rw [flat, wdL_append, ← wdL_flat K cs, ← wdL_flat K r, wdL, wd]
    | _ => rw [flat_cons (by simp), wdL, wdL, wdL_flat K r]

theorem svL_flat (K : SC) : ∀ cs : List ParSpec.Nd, svL K cs = svL K (flat cs)
  | [] => by rw [flat]
  | n :: r => by
    cases n with
    | pair cs =>
      funext ew sp H
      have w : wdL K (flat cs) = wdL K cs := (wdL_flat K cs).symm
      rw [flat, svL_append, w, ← svL_flat K cs, ← svL_flat K r]; simp only [svL, sv, wd]
    | _ => rw [flat_cons (by simp), svL, svL, svL_flat K r]

end NanoMain
