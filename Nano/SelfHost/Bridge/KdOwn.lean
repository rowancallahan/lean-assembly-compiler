/- Nano/SelfHost/Bridge/KdOwn: **ownership kinds and types agree**.  The ownership check knows no types: that a slot has the kind 1 (a list that this def owns) is a claim.
Where it is true of the parameters (`Cl`) it is true of every slot, of every entry and of every result; so a `free`, which takes an entry of kind 1 only, gets a list; and
it is true again of the parameters of every def that is called, since a word never reaches a place of kind 1 (`OwnSpec.wOk`).  So `kb_node` takes a weak typing, which
lets `free` take any known slot, to the one that the proof about the machine code needs. -/
import Nano.SelfHost.Bridge.MainBridgeProg
namespace NanoMain
open ParSpec OwnSpec OwnP Templates

/-- what is claimed: where the ownership kind is 1, there is a list -/
def Cl (P : List Nat) (ks : List Kd) : Prop := ∀ q : Nat, P[q]? = some 1 → ks[q]? = some .b
/-- the same for the slots -/
def KB (K : List Nat) (Γ : List (Option Kd)) : Prop := ∀ q, K.getD q 0 = 1 → ∀ k, Γ[q]? = some (some k) → k = .b
/-- the same for the entries of the walk -/
def EK (es : List Nat) (ks : List Kd) : Prop := ∀ (t e : Nat), es[t]? = some e → e % 4 = 1 → ks[t]? = some .b

/-- the defs before: a true claim about the parameters makes the def good (`G`) and the claim about its results true; an identity def is good -/
structure DefsC (oc : OwnSpec.Cx) (D : List Sig) (G : Nat → Prop) : Prop where
  r : RsOK oc D
  le : ∀ (i : Nat) R, oc.rs[i]? = some R → ∀ x ∈ R, x ≤ 1
  id : ∀ i, oc.ids.getD i false = true → G i
  par : ∀ (i : Nat) P R sg, oc.ps[i]? = some P → oc.rs[i]? = some R → D[i]? = some sg → Cl P sg.1 → G i ∧ Cl R sg.2

theorem EK.nil {ks} : EK [] ks := fun t e h => by simp at h
theorem EK.app {a b : List Nat} {x y : List Kd} (h1 : EK a x) (h2 : EK b y) (hl : a.length = x.length) : EK (a ++ b) (x ++ y) := by
  intro t e h he
  rcases Nat.lt_or_ge t a.length with ht | ht
  · rw [List.getElem?_append_left ht] at h; rw [List.getElem?_append_left (by omega)]; exact h1 t e h he
  · rw [List.getElem?_append_right ht] at h; rw [List.getElem?_append_right (by omega), ← hl]; exact h2 _ e h he
theorem ek_tail {a : Nat} {es : List Nat} {ks : List Kd} (h : EK (a :: es) ks) : EK es (ks.drop 1) := fun t e he h1 => by
  have := h (t + 1) e (by simpa using he) h1; rwa [List.getElem?_drop, Nat.add_comm]
theorem ek_cons {a : Nat} {es : List Nat} {ks : List Kd} (h0 : a % 4 = 1 → ks[0]? = some .b) (h : EK es (ks.drop 1)) : EK (a :: es) ks := fun t e he h1 => by
  cases t with
  | zero => simp at he; subst he; exact h0 h1
  | succ t => have := h t e (by simpa using he) h1; rwa [List.getElem?_drop, Nat.add_comm] at this
/-- a transfer keeps the claims, and leaves plain entries -/
theorem trK_ek {r : Nat} : ∀ {F F1 : List Bool} {es es1 : List Nat} {ks : List Kd}, trK r F es = some (F1, es1) → EK es ks → EK es1 ks
  | F, F1, [], es1, ks, h, _ => by simp only [trK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact .nil
  | F, F1, e :: es, es1, ks, h, he => by
    have go : ∀ {F2 : List Bool} {a : Nat}, (trK r F2 es).map (fun x => (x.1, a :: x.2)) = some (F1, es1) → (a % 4 = 1 → e % 4 = 1) → EK es1 ks := fun h ha => by
      obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
      exact ek_cons (fun h => he 0 e rfl (ha h)) (trK_ek h1 (ek_tail he))
    simp only [trK] at h
    split at h
    · split at h
      · exact go h id
      · cases h
    · split at h
      · exact go h (by simp)
      · split at h
        · obtain ⟨F2, -, h⟩ := Option.bind_eq_some_iff.1 h; exact go h fun _ => by assumption
        · split at h
          · exact go h (by simp)
          · cases h
theorem join_ek {a b k : List Nat} {ks : List Kd} (h : join a b = some k) (ha : EK a ks) (hb : EK b ks) (la : ∀ x ∈ a, x ≤ 1) (lb : ∀ x ∈ b, x ≤ 1) : EK k ks := by
  unfold join at h; split at h
  · cases h; exact hb
  · split at h
    · cases h; exact ha
    · split at h
      · cases h
        intro t e he h1
        rw [List.getElem?_zipWith] at he
        split at he
        · rename_i x y hx hy; cases he
          have := la x (List.mem_of_getElem? hx); have := lb y (List.mem_of_getElem? hy)
          rcases (by omega : x % 4 = 1 ∨ y % 4 = 1) with q | q
          · exact ha t x hx q
          · exact hb t y hy q
        · cases he
      · cases h

/-- the claims of a new slot come from its value -/
theorem KB.set {K : List Nat} {Γ : List (Option Kd)} {s w : Nat} {vs : List Kd} {es : List Nat} (h : KB K Γ) (hw : vs.length = w) (hs : s + w ≤ Γ.length)
    (hK : es = (K.drop s).take w) (he : EK es vs) : KB K (setK Γ s vs) := by
  intro q hq k hk
  by_cases hq2 : s ≤ q ∧ q < s + w
  · have : es[q - s]? = some 1 := by
      rw [hK, List.getElem?_take_of_lt (by omega), List.getElem?_drop, show s + (q - s) = q by omega]
      rw [List.getD_eq_getElem?_getD] at hq; cases h1 : K[q]? with
      | none => rw [h1] at hq; simp at hq
      | some x => rw [h1] at hq; simp at hq; rw [hq]
    have := he _ _ this rfl
    unfold setK at hk
    rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)] at hk
    simp only [List.length_take, show min s Γ.length = s by omega, List.getElem?_map, this, Option.map_some, Option.some.injEq] at hk
    exact hk.symm
  · rw [setK_get_out (by omega) q (by omega)] at hk; exact h q hq k hk

variable {oc : OwnSpec.Cx} {D : List Sig} {G G0 : Nat → Prop} {g g0 : Prop}
mutual
/-- **a weakly typed node that the ownership check accepts is well typed**, and its entries' claims are true -/
theorem kb_node (hD : DefsC oc D G) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) : ∀ {Γ S e ks}, TyG D G0 g0 Γ S e ks → (g → KB oc.K Γ) → ∀ {F F' es}, chk oc e F = some (F', es) →
    TyG D G g Γ S e ks ∧ (g → EK es ks)
  | _, _, _, _, .const, _, F, F', es, h => by
    simp only [chk, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact ⟨.const, fun _ t e he h1 => by cases t <;> simp at he; omega⟩
  | Γ, _, _, ks, .loc (s := s) (w := w) hk, kb, F, F', es, h => by
    refine ⟨.loc hk, fun hg t e he h1 => ?_⟩
    simp only [chk] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      simp only [locE, List.getElem?_map] at he
      obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨ht, rfl⟩ : t < w ∧ t = j := by
        have := (List.getElem?_eq_some_iff.1 hj); obtain ⟨h1, h2⟩ := this; simp at h1 h2; exact ⟨h1, h2⟩
      have := hK2 (s + t)
      obtain ⟨k, hk'⟩ : ∃ k, ks[t]? = some k := by
        have l1 := congrArg List.length hk.2; have := hk.1; simp at l1
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hg2 : Γ[s + t]? = some (some k) := by
        have := congrArg (·[t]?) hk.2
        simp only [List.getElem?_take_of_lt ht, List.getElem?_drop, List.getElem?_map, hk', Option.map_some] at this; exact this
      rw [hk', kb hg (s + t) (by omega) k hg2]
    · cases h
  | _, _, _, _, .bin o a b, kb, F, F', es, h => by
    simp only [chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _, _, he⟩ := h; simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact ⟨.bin o (kb_node hD hK2 a kb h1).1 (kb_node hD hK2 b kb h2).1, fun _ t e he h1 => by cases t <;> simp at he; omega⟩
  | _, _, _, _, .ite o a b t e, kb, F, F', es, h => by
    simp only [chk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a0, h1, b0, h2, y, -, t0, h3, t1, h4, e0, h5, e1, h6, k, hj, hk⟩ := h
    simp only [Prod.mk.injEq] at hk; obtain ⟨-, rfl⟩ := hk
    have a3 := kb_node hD hK2 t kb h3; have a5 := kb_node hD hK2 e kb h5
    exact ⟨.ite o (kb_node hD hK2 a kb h1).1 (kb_node hD hK2 b kb h2).1 a3.1 a5.1,
      fun hg => join_ek hj (trK_ek h4 (a3.2 hg)) (trK_ek h6 (a5.2 hg)) (tr_len' _ _ _ _ h4).2 (tr_len' _ _ _ _ h6).2⟩
  | Γ, _, _, _, .letE (s := s) (w := w) (v := v) (vs := vs) hv hw hs hf hb, kb, F, F', es, h => by
    rw [chk_let] at h
    obtain ⟨v0, hv0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v1, hv1, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hr
      obtain ⟨b0, hb0, hb1⟩ := Option.bind_eq_some_iff.1 h
      have a : TyGH D G g Γ v vs ∧ (g → EK v0.2 vs) := by
        cases hv with
        | val hv =>
          by_cases hp : ∃ cs, v = .pair cs
          · obtain ⟨cs, rfl⟩ := hp
            cases hv with
            | pair hl =>
              have a := kb_lst hD hK2 hl kb hv0
              exact ⟨.val (.pair a.1), fun hg => by obtain ⟨es, e1, e2⟩ := a.2 hg; simp only [List.nil_append] at e1; rw [e1]; exact e2⟩
          · rw [chkV_np (fun cs e => hp ⟨cs, e⟩)] at hv0
            have a := kb_node hD hK2 hv kb hv0; exact ⟨.val a.1, a.2⟩
        | @free _ j k hj _ =>
          rw [chkV_np (by simp)] at hv0
          simp only [chk] at hv0
          obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 hv0
          obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 hy
          refine ⟨.free hj fun hg => kb hg j ?_ k hj, fun _ => by
            have := congrArg Prod.snd he; simp only at this; rw [← this]
            intro t e he h1; cases t <;> simp [rk] at he
            subst he; cases h1⟩
          rw [lstA_cons oc (by simp) rfl] at hx
          simp only [chk] at hx
          have := hK2 j
          split at hx
          · simp only [Option.bind_some, locE_succ, lstA] at hx
            split at hx
            · rename_i hok; cases hx
              simp only [locE, List.range_zero, List.map_nil, List.nil_append] at hy hok
              rcases (by omega : oc.K.getD j 0 = 0 ∨ oc.K.getD j 0 = 1 ∨ oc.K.getD j 0 = 2) with q | q | q
              · unfold finP at hy; rw [ite_eq_left ⟨rfl, by simp only [strip, List.map_cons, List.map_nil]; rw [ite_eq_right (by omega), show (oc.K.getD j 0 + 4 * (j + 1)) % 4 = 0 by omega]; rfl⟩] at hy; cases hy
              · exact q
              · simp only [okAll, ok1, dest, dsP] at hok
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at hok; simp at hok
            · cases hx
          · cases hx
      have d := kb_node hD hK2 hb (fun hg => (kb hg).set hw hs hr.2.2.1 (trK_ek hv1 (a.2 hg))) hb0
      exact ⟨.letE a.1 hw hs hf d.1, fun hg => trK_ek hb1 (d.2 hg)⟩
    · cases h
  | _, _, _, _, .pair hl, kb, F, F', es, h => by
    simp only [chk] at h
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 h
    have a := kb_lst hD hK2 hl kb hx
    refine ⟨.pair a.1, fun hg => ?_⟩
    obtain ⟨es1, e1, e2⟩ := a.2 hg; simp only [List.nil_append] at e1
    have ok := lstA_ok1 hx (fun _ _ h => by simp at h)
    have hs : es = strip x.2 := by
      simp only [fin, ite_true] at hy
      obtain ⟨F2, -, hy⟩ := Option.bind_eq_some_iff.1 hy
      split at hy
      · cases hy; rfl
      · cases hy
    intro t e he h1
    rw [hs, strip, List.getElem?_map] at he
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨F3, ho⟩ := ok t e0 he0
    have := ok1_one (G := F3) (by simpa [dest] using ho)
    refine e2 t e0 (e1 ▸ he0) ?_
    split at he <;> omega
  | _, _, _, _, .call (i := i) hl hd _, kb, F, F', es, h => by
    simp only [chk] at h
    split at h
    · rename_i P R hP hR
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      have a := kb_lst hD hK2 hl kb hx
      have c : g → G i ∧ Cl R _ := fun hg => by
        refine hD.par i P R _ hP hR hd fun q hq => ?_
        obtain ⟨es1, e1, e2⟩ := a.2 hg; simp only [List.nil_append] at e1
        have hl' : x.2.length = P.length := (fin_some hy).1
        obtain ⟨e, he⟩ : ∃ e, x.2[q]? = some e := ⟨_, List.getElem?_eq_getElem (by rw [hl']; exact (List.getElem?_eq_some_iff.1 hq).1)⟩
        have hw := lstA_wOk hx q e he
        obtain ⟨F3, ho⟩ := lstA_ok1 hx (fun _ _ h => by simp at h) q e he
        have hd1 : dest (some P) q = 1 := by simp [dest, List.getD_eq_getElem?_getD, hq]
        rw [hd1] at ho; have := ok1_one ho
        simp only [wOk, hd1] at hw; simp at hw
        exact e2 q e (e1 ▸ he) (by omega)
      exact ⟨.call a.1 hd fun hg => (c hg).1, fun hg t e he h1 => (c hg).2 t (by
        have := hD.le i R hR e (List.mem_of_getElem? he); obtain rfl : e = 1 := by omega
        exact he)⟩
    · split at h
      · rename_i hsR; rw [hD.r.1] at hsR; cases hsR
      · cases h
  | _, _, _, _, .prim hl hp hn, kb, F, F', es, h => by
    simp only [chk] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    refine ⟨.prim (kb_lst hD hK2 hl kb hx).1 hp hn, fun _ t e he h1 => ?_⟩
    cases t with
    | succ t => simp at he
    | zero =>
      simp at he; subst he
      rcases kinds_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | (exact absurd h1 (by decide)) | (cases hp; rfl)
  | _, _, _, _, .cont he, kb, F, F', es, h => by
    rw [chk_cont] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, he'⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he'; obtain ⟨-, rfl⟩ := he'
    refine ⟨.cont ?_, fun _ => .nil⟩
    rename_i e _
    by_cases hp : ∃ cs, e = .pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [lstA_pair] at hx; obtain ⟨x1, hx1, -⟩ := Option.bind_eq_some_iff.1 hx
      cases he with | pair hl => exact .pair (kb_lst hD hK2 hl kb hx1).1
    cases hi : idc oc.ids e with
    | true =>
      cases he with
      | call hl hd _ =>
        rw [lstA_id _ hi] at hx; obtain ⟨x1, hx1, -⟩ := Option.bind_eq_some_iff.1 hx
        exact .call (kb_lst hD hK2 hl kb hx1).1 hd fun _ => hD.id _ (by simp only [idc, Bool.and_eq_true] at hi; exact hi.2)
      | _ => simp [idc] at hi
    | false =>
      rw [lstA_cons _ (fun cs h => hp ⟨cs, h⟩) hi] at hx
      obtain ⟨x1, hx1, -⟩ := Option.bind_eq_some_iff.1 hx
      exact (kb_node hD hK2 he kb hx1).1
theorem kb_lst (hD : DefsC oc D G) (hK2 : ∀ s, oc.K.getD s 0 ≤ 2) : ∀ {Γ cs ks}, TyGL D G0 g0 Γ cs ks → (g → KB oc.K Γ) → ∀ {ds F es0 x}, lstA oc cs ds F es0 = some x →
    TyGL D G g Γ cs ks ∧ (g → ∃ esN, x.2 = es0 ++ esN ∧ EK esN ks)
  | _, _, _, .nil, _, ds, F, es0, x, h => by simp only [lstA, Option.some.injEq] at h; subst h; exact ⟨.nil, fun _ => ⟨[], by simp, .nil⟩⟩
  | _, _, _, .cons (n := n) hn hr hk, kb, ds, F, es0, x, h => by
    have glue : ∀ {a : List Nat} {es1 y : List Nat} {ka kr : List Kd}, a.length = ka.length → EK a ka → (∃ esN, y = (es1 ++ a) ++ esN ∧ EK esN kr) →
        ∃ esN, y = es1 ++ esN ∧ EK esN (ka ++ kr) := fun ha h1 ⟨r, h2, h3⟩ => ⟨_ ++ r, by rw [h2, List.append_assoc], h1.app h3 ha⟩
    by_cases hp : ∃ cs, n = .pair cs
    · obtain ⟨cs, rfl⟩ := hp
      rw [lstA_pair] at h; obtain ⟨x1, hx1, h⟩ := Option.bind_eq_some_iff.1 h
      cases hn with
      | pair hl =>
        have a := kb_lst hD hK2 hl kb hx1; have b := kb_lst hD hK2 hr kb h
        refine ⟨.cons (.pair a.1) b.1 hk, fun hg => ?_⟩
        obtain ⟨e1, h1, h2⟩ := a.2 hg
        have := lstA_len hD.r hl _ _ _ _ _ hx1; rw [h1] at this; simp at this
        exact glue this h2 (h1 ▸ b.2 hg)
    cases hi : idc oc.ids n with
    | true =>
      cases hn with
      | @call _ _ i _ _ _ hl hd _ =>
        rw [lstA_id _ hi] at h; obtain ⟨x1, hx1, h⟩ := Option.bind_eq_some_iff.1 h
        have hid : oc.ids.getD i false = true := by simp only [idc, Bool.and_eq_true] at hi; exact hi.2
        have e := hD.r.2.1 _ _ hid hd; simp only at e; subst e
        have a := kb_lst hD hK2 hl kb hx1; have b := kb_lst hD hK2 hr kb h
        refine ⟨.cons (.call a.1 hd fun _ => hD.id _ hid) b.1 hk, fun hg => ?_⟩
        obtain ⟨e1, h1, h2⟩ := a.2 hg
        have := lstA_len hD.r hl _ _ _ _ _ hx1; rw [h1] at this; simp at this
        exact glue this h2 (h1 ▸ b.2 hg)
      | _ => simp [idc] at hi
    | false =>
      rw [lstA_cons _ (fun cs h => hp ⟨cs, h⟩) hi] at h
      obtain ⟨x1, hx1, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · have a := kb_node hD hK2 hn kb hx1; have b := kb_lst hD hK2 hr kb h
        exact ⟨.cons a.1 b.1 hk, fun hg => glue (chk_len hD.r hn rfl _ _ _ hx1) (a.2 hg) (b.2 hg)⟩
      · cases h
end

/-- the start: the parameters' claims are those of the slots -/
theorem KB.start {K : List Nat} {p n : Nat} {ks : List Kd} (h : Cl (K.take p) ks) (hp : p = ks.length) : KB K (ks.map some ++ List.replicate n none) := by
  intro q hq k hk
  rcases Nat.lt_or_ge q p with hl | hl
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map] at hk
    have := h q (by
      rw [List.getElem?_take_of_lt hl]; rw [List.getD_eq_getElem?_getD] at hq; cases h1 : K[q]? with
      | none => rw [h1] at hq; simp at hq
      | some x => rw [h1] at hq; simp at hq; rw [hq])
    rw [this] at hk; cases hk; rfl
  · rw [List.getElem?_append_right (by simp; omega)] at hk; simp [List.getElem?_replicate] at hk

/-- **one def**: checked by `defOk` with the defs before (`ps`, `rs`) and, for its self-calls, itself -/
theorem kb_def {ids : List Bool} {ps rs : List (List Nat)} {K : List Nat} {d : DefA} {sg : Sig} {R : List Nat} (hpl : ps.length = rs.length)
    (hsn : D[ps.length]? = some sg)
    (hD : DefsC { ps, rs, K, npw := d.npw, ids } D G) (hK2 : ∀ s, K.getD s 0 ≤ 2) (hT : TyGDef D G0 g0 d sg) (hdo : defOk ids ps rs K d = some R)
    (hG : Cl (K.take d.npw) sg.1 → G ps.length) :
    TyGDef D G (Cl (K.take d.npw) sg.1) d sg ∧ (Cl (K.take d.npw) sg.1 → Cl R sg.2) := by
  obtain ⟨t1, t2, t3, t4⟩ := hT
  obtain ⟨hKl, hpn, hRl, hR1⟩ := defOk_res hdo
  have kb : Cl (K.take d.npw) sg.1 → KB K (sg.1.map some ++ List.replicate (d.nslots - d.npw) none) := fun h => .start h t1
  have cl : ∀ {es : List Nat} {ks : List Kd}, EK es ks → Cl es ks := fun h q hq => h q 1 hq rfl
  unfold defOk at hdo; rw [ite_eq_left ⟨hKl, hpn⟩] at hdo
  obtain ⟨k, hr, hk⟩ := Option.bind_eq_some_iff.1 hdo
  split at hk
  · cases hk
    simp only at hr
    generalize hb : d.body = b at t4 hr
    cases t4 with
    | plain t =>
      have hnl : ∀ z s, b ≠ .loop z s := fun z s e => by subst e; cases t
      have hr : ((chk { ps, rs, K, npw := d.npw, ids } b (List.replicate d.nslots false)).bind fun x => (tr x.1 x.2).map fun y => y.2) = some R := by
        cases b <;> first | exact hr | exact absurd rfl (hnl _ _)
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have a := kb_node hD hK2 t kb h1
      exact ⟨⟨t1, t2, t3, hb ▸ .plain a.1⟩, fun hg => cl (trK_ek h3 (a.2 hg))⟩
    | loop hg tz ts =>
      simp only at hr
      obtain ⟨z0, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨z1, h2, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨s0, h3, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨s1, h4, hr⟩ := Option.bind_eq_some_iff.1 hr
      split at hr
      · cases hr
        have a := kb_node hD hK2 tz kb h1
        have hz : Cl (K.take d.npw) sg.1 → Cl z1.2 sg.2 := fun hg => cl (trK_ek h2 (a.2 hg))
        have V := chk_view { ps, rs, K, npw := d.npw, selfR := some z1.2, ids } z1.2 hpl (.inr rfl) _ _ _ h3
        have cs : ∀ {A : List (List Nat)} {a : List Nat} {i : Nat} {P : List Nat}, (A ++ [a])[i]? = some P → (i < A.length ∧ A[i]? = some P) ∨ (i = A.length ∧ P = a) := fun h => by
          rename_i A a i P
          rcases Nat.lt_or_ge i A.length with hi | hi
          · rw [List.getElem?_append_left hi] at h; exact .inl ⟨hi, h⟩
          · have : i = A.length := by have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
            subst this; rw [List.getElem?_concat_length] at h; cases h; exact .inr ⟨rfl, rfl⟩
        have hD' : DefsC (Cx.view { ps, rs, K, npw := d.npw, selfR := some z1.2, ids } z1.2) D G := by
          refine ⟨⟨rfl, hD.r.2.1, fun i R' sg' hr hs => ?_⟩, fun i R' hr => ?_, hD.id, fun i P R' sg' hp hr hs hc => ?_⟩
          · simp only [Cx.view] at hr
            rcases cs hr with ⟨-, hr⟩ | ⟨rfl, rfl⟩
            · exact hD.r.2.2 i R' sg' hr hs
            · rw [← hpl, hsn] at hs; cases hs; omega
          · simp only [Cx.view] at hr
            rcases cs hr with ⟨-, hr⟩ | ⟨-, rfl⟩
            · exact hD.le i R' hr
            · exact hR1
          · simp only [Cx.view] at hp hr
            rcases cs hp with ⟨h, hp⟩ | ⟨rfl, rfl⟩
            · rcases cs hr with ⟨-, hr⟩ | ⟨rfl, -⟩
              · exact hD.par i P R' sg' hp hr hs hc
              · omega
            · rw [hsn] at hs; cases hs
              rcases cs hr with ⟨h, -⟩ | ⟨-, rfl⟩
              · omega
              · exact ⟨hG hc, hz hc⟩
        have b := kb_node hD' hK2 ts kb V
        exact ⟨⟨t1, t2, t3, hb ▸ .loop hg a.1 b.1⟩, hz⟩
      · cases hr
  · cases hk

/-- the good defs: the claims about their parameters are true; or they are identities, which only hand their words on -/
def Good (p : List DefA) (sigs : List Sig) (Ks : List (List Nat)) (i : Nat) : Prop :=
  Cl ((Ks.getD i []).take (dA p i).npw) (sigs.getD i ([], [])).1 ∨ isId (dA p i) = true

/-- **a program**: weakly typed defs that the ownership check accepts are well typed, with the defs `Good` as the good ones; main is one -/
theorem kb_prog {p : List DefA} {sigs : List Sig} {Ks : List (List Nat)} (hl : sigs.length = p.length)
    (hW : ∀ (i : Nat) d sg, p[i]? = some d → sigs[i]? = some sg → ∃ G0 g0, TyGDef (sigs.take (i + 1)) G0 g0 d sg)
    (hlast : sigs.getLast? = some ([], [.b])) (hO : progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) : TyGProg p sigs (Good p sigs Ks) := by
  have main : ∀ n, n ≤ p.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧ progI ((p.take n).map isId) ps rs (Ks.drop n) (p.drop n) = true ∧
      ∀ i, i < n → TyGDef (sigs.take (i + 1)) (Good p sigs Ks) (Good p sigs Ks i) (dA p i) (sigs.getD i ([], [])) ∧
        ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ ps[i]? = some ((Ks.getD i []).take (dA p i).npw) ∧ R.length = (dA p i).nres ∧
          (Cl ((Ks.getD i []).take (dA p i).npw) (sigs.getD i ([], [])).1 → Cl R (sigs.getD i ([], [])).2) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[], [], rfl, rfl, hO, fun i hi => absurd hi (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨ps, rs, hl1, hl2, hpo, hall⟩ := ih (by omega)
      have hdn : p.drop n = p[n] :: p.drop (n + 1) := List.drop_eq_getElem_cons (by omega)
      rw [hdn] at hpo
      obtain ⟨K, Ks', hK⟩ : ∃ K Ks', Ks.drop n = K :: Ks' := by
        cases h : Ks.drop n with
        | nil => rw [h] at hpo; simp [progI] at hpo
        | cons K Ks' => exact ⟨K, Ks', rfl⟩
      rw [hK] at hpo; simp only [progI] at hpo
      split at hpo
      · rename_i R hd
        have hk0 : Ks[n]? = some K := by
          have := congrArg (·[0]?) hK; simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
        have hKn : Ks.getD n [] = K := by simp [List.getD_eq_getElem?_getD, hk0]
        obtain ⟨hKl, hpn, hRl, hR1⟩ := defOk_res hd
        have hda := dA_get p n (by omega)
        have hsn : n < sigs.length := by omega
        have hsg : sigs.getD n ([], []) = sigs[n] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn]
        obtain ⟨G0, g0, hT⟩ := hW n p[n] sigs[n] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        have hsi : ∀ i sg, (sigs.take (n + 1))[i]? = some sg → sigs.getD i ([], []) = sg ∧ i < n + 1 ∧ sigs[i]? = some sg := fun i sg h => by
          have hi : i < n + 1 := by have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
          rw [List.getElem?_take_of_lt hi] at h; exact ⟨by simp [List.getD_eq_getElem?_getD, h], hi, h⟩
        have hids : ∀ i, ((p.take n).map isId).getD i false = true → i < n ∧ isId (dA p i) = true := fun i h => by
          obtain ⟨hi, d, hd, hb⟩ := ids_get h
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi, hd] at h
          exact ⟨hi, by rw [dA, List.getD_eq_getElem?_getD, hd]; simpa using h⟩
        have hD : DefsC { ps, rs, K, npw := p[n].npw, ids := (p.take n).map isId } (sigs.take (n + 1)) (Good p sigs Ks) := by
          refine ⟨⟨rfl, fun i sg h hs => ?_, fun i R' sg hr hs => ?_⟩, fun i R' hr => ?_, fun i h => .inr (hids i h).2, fun i P R' sg hp hr hs hc => ?_⟩
          · obtain ⟨hi, hb⟩ := hids i h
            obtain ⟨e, -, -⟩ := hsi i sg hs
            obtain ⟨⟨t1, -, -, t4⟩, -⟩ := hall i hi
            rw [e] at t1 t4
            have hb : (dA p i).body = .loc 0 (dA p i).npw := by
              unfold isId at hb; split at hb
              · rename_i w hw; rw [hw, beq_iff_eq.1 hb]
              · cases hb
            rw [hb] at t4
            cases t4 with
            | plain t =>
              cases t with
              | loc hk =>
                have := hk.2
                rw [List.drop_zero, List.take_append_of_le_length (by simp [t1]), List.take_of_length_le (by simp [t1])] at this
                exact (List.map_inj_right (by simp)).1 this.symm
          · have hi : i < n := by have h : i < rs.length := (List.getElem?_eq_some_iff.1 hr).1; omega
            obtain ⟨⟨-, -, t3, -⟩, R0, h0, -, -, h1, -⟩ := hall i hi
            rw [hr] at h0; cases h0; rw [(hsi i sg hs).1] at t3; omega
          · have hi : i < n := by have h : i < rs.length := (List.getElem?_eq_some_iff.1 hr).1; omega
            obtain ⟨-, R0, h0, h1, -⟩ := hall i hi
            rw [hr] at h0; cases h0; exact h1
          · have hi : i < n := by have h : i < rs.length := (List.getElem?_eq_some_iff.1 hr).1; omega
            obtain ⟨-, R0, h0, -, h1, -, h2⟩ := hall i hi
            simp only at hp hr
            rw [hr] at h0; cases h0; rw [hp] at h1; cases h1
            rw [(hsi i sg hs).1] at h2; exact ⟨.inl (by rw [(hsi i sg hs).1]; exact hc), h2 hc⟩
        have a := kb_def (hl1.trans hl2.symm) (by rw [hl1, List.getElem?_take_of_lt (by omega)]; exact List.getElem?_eq_getElem hsn) hD (fun s => by
            rw [List.getD_eq_getElem?_getD]
            cases h : K[s]? with
            | none => simp
            | some k => exact hK2 K (List.mem_of_getElem? hk0) k (List.mem_of_getElem? h)) hT hd
          (fun h => by rw [hl1]; exact .inl (by rw [hKn, hda, hsg]; exact h))
        have hn' : TyGDef (sigs.take (n + 1)) (Good p sigs Ks) (Good p sigs Ks n) p[n] sigs[n] := by
          by_cases hc : Cl (K.take p[n].npw) sigs[n].1
          · have : Good p sigs Ks n = Cl (K.take p[n].npw) sigs[n].1 := propext ⟨fun _ => hc, fun h => .inl (by rw [hKn, hda, hsg]; exact h)⟩
            rw [this]; exact a.1
          · by_cases hi : isId p[n] = true
            · obtain ⟨t1, t2, t3, t4⟩ := hT
              refine ⟨t1, t2, t3, ?_⟩
              have hb : p[n].body = .loc 0 p[n].npw := by
                unfold isId at hi; split at hi
                · rename_i w hw; rw [hw, beq_iff_eq.1 hi]
                · cases hi
              rw [hb] at t4 ⊢
              cases t4 with | plain t => cases t with | loc hk => exact .plain (.loc hk)
            · have : Good p sigs Ks n = Cl (K.take p[n].npw) sigs[n].1 :=
                propext ⟨fun h => h.elim (fun h => by rw [hKn, hda, hsg] at h; exact h) (fun h => absurd (hda ▸ h) hi), fun h => absurd h hc⟩
              rw [this]; exact a.1
        refine ⟨ps ++ [K.take p[n].npw], rs ++ [R], by simp [hl1], by simp [hl2], ?_, fun i hi => ?_⟩
        · have e1 : Ks.drop (n + 1) = Ks' := by
            have := congrArg List.tail hK; simpa [List.tail_drop] using this
          rw [e1, List.take_succ_eq_append_getElem (show n < p.length by omega), List.map_append]; exact hpo
        · rcases Nat.lt_or_ge i n with h | h
          · obtain ⟨T, R0, h0, h1, h2, h3⟩ := hall i h
            exact ⟨T, R0, by rw [List.getElem?_append_left (by omega)]; exact h0, h1, by rw [List.getElem?_append_left (by omega)]; exact h2, h3⟩
          · obtain rfl : i = n := by omega
            rw [hKn, hda, hsg]
            exact ⟨hn', R, by simp [hl2], hR1, by simp [hl1], hRl, a.2⟩
      · simp at hpo
  obtain ⟨_, _, -, -, -, hall⟩ := main p.length (Nat.le_refl _)
  have hpos : 0 < p.length := by
    rw [← hl]; exact List.length_pos_iff.2 fun e => by simp [e] at hlast
  refine ⟨hl, fun i d sg hd hs => ?_, hlast, .inl fun q hq => ?_⟩
  · have hi := (List.getElem?_eq_some_iff.1 hd).1
    have := (hall i hi).1
    rwa [show dA p i = d by rw [dA, List.getD_eq_getElem?_getD, hd]; rfl, show sigs.getD i ([], []) = sg by simp [List.getD_eq_getElem?_getD, hs]] at this
  · have t1 := (hall (p.length - 1) (by omega)).1.1
    rw [show sigs.getD (p.length - 1) ([], []) = ([], [.b]) by
      rw [List.getLast?_eq_getElem?, hl] at hlast; simp [List.getD_eq_getElem?_getD, hlast]] at t1
    rw [t1] at hq; simp at hq
end NanoMain
