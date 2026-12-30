/- Nano/SelfHost/Bridge/EraseTy: **a def with frees that passed the checks is typed**, weakly: `free` takes any slot that is set, of which KdOwn shows that it holds a
list.  The old def is typed; `wk_ty` goes through the new body and its erased form together.  The new def's self-calls are the allowed ones as well. -/
import Nano.SelfHost.Bridge.EraseScope
import Nano.SelfHost.Bridge.EraseProg
import Nano.SelfHost.Bridge.TyFree
import Nano.Main.SemStable
namespace NanoMain
open ParSpec Templates

/-- what Γ0 knows, Γ knows too -/
def Sub (Γ0 Γ : List (Option Kd)) : Prop := ∀ (k : Nat) kd, Γ0[k]? = some (some kd) → Γ[k]? = some (some kd)
theorem known_iff {Γ : List (Option Kd)} {s w : Nat} {ks : List Kd} : known Γ s w ks ↔ s + w ≤ Γ.length ∧ ks.length = w ∧ ∀ (j : Nat) kd, ks[j]? = some kd → Γ[s + j]? = some (some kd) := by
  constructor
  · rintro ⟨h1, h2⟩
    have l := congrArg List.length h2; simp at l
    refine ⟨h1, by omega, fun j kd h => ?_⟩
    have hj := (List.getElem?_eq_some_iff.1 h).1
    have := congrArg (·[j]?) h2
    simpa only [List.getElem?_take_of_lt (show j < w by omega), List.getElem?_drop, List.getElem?_map, h, Option.map_some] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, List.ext_getElem? fun j => ?_⟩
    rw [List.getElem?_map]
    rcases Nat.lt_or_ge j w with hj | hj
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, h3 j _ (List.getElem?_eq_getElem (by omega))]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
theorem known_sub {Γ0 Γ : List (Option Kd)} (h : Sub Γ0 Γ) {s w : Nat} {a c : List Kd} (h1 : known Γ0 s w a) (h2 : known Γ s w c) : a = c := by
  obtain ⟨-, a1, a2⟩ := known_iff.1 h1; obtain ⟨-, c1, c2⟩ := known_iff.1 h2
  refine List.ext_getElem? fun j => ?_
  rcases Nat.lt_or_ge j w with hj | hj
  · have x := h _ _ (a2 j _ (List.getElem?_eq_getElem (by omega))); have y := c2 j _ (List.getElem?_eq_getElem (by omega))
    rw [x] at y; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; exact Option.some.inj y
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem setK_get {Γ : List (Option Kd)} {s : Nat} {vs : List Kd} (h : s + vs.length ≤ Γ.length) (k : Nat) :
    (setK Γ s vs)[k]? = if s ≤ k ∧ k < s + vs.length then (vs[k - s]?).map some else Γ[k]? := by
  by_cases hk : s ≤ k ∧ k < s + vs.length
  · rw [ite_eq_left hk]; unfold setK
    rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_map]
    congr 2; simp; omega
  · rw [ite_eq_right hk, setK_get_out h k (by omega)]
theorem Sub.set {Γ0 Γ : List (Option Kd)} (h : Sub Γ0 Γ) {s : Nat} {vs : List Kd} (h0 : s + vs.length ≤ Γ0.length) (h1 : s + vs.length ≤ Γ.length) : Sub (setK Γ0 s vs) (setK Γ s vs) := by
  intro k kd hk; rw [setK_get h0] at hk; rw [setK_get h1]; split at hk <;> rename_i c
  · rw [ite_eq_left c]; exact hk
  · rw [ite_eq_right c]; exact h k kd hk
/-- a let of slots that were not set -/
theorem sub_set {Γ : List (Option Kd)} {s : Nat} {vs : List Kd} (h1 : s + vs.length ≤ Γ.length) (h2 : ∀ k, s ≤ k → k < s + vs.length → Γ[k]? = some none) : Sub Γ (setK Γ s vs) := by
  intro k kd hk; rw [setK_get h1, ite_eq_right (fun c => by rw [h2 k c.1 c.2] at hk; cases hk)]; exact hk
theorem Sub.trans {a b c : List (Option Kd)} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := fun k kd h => h2 k kd (h1 k kd h)

mutual
/-- a node has one list of kinds, also where more slots are set -/
theorem ty_uniq {D : List Sig} : ∀ {Γ0 o vs}, TyN D Γ0 none o vs → ∀ {Γ S ks}, Sub Γ0 Γ → TyN D Γ S o ks → vs = ks
  | _, _, _, .const, _, _, _, _, .const => rfl
  | _, _, _, .loc h, _, _, _, hs, .loc h' => known_sub hs h h'
  | _, _, _, .bin .., _, _, _, _, .bin .. => rfl
  | _, _, _, .ite _ _ _ t _, _, _, _, hs, .ite _ _ _ t' _ => ty_uniq t hs t'
  | _, _, _, .letE a1 a2 a3 _ a5, _, _, _, hs, .letE b1 b2 b3 _ b5 => by
    have e := ty_uniq a1 hs b1; subst e
    exact ty_uniq a5 (hs.set (by omega) (by omega)) b5
  | _, _, _, .pair l, _, _, _, hs, .pair l' => tyL_uniq l hs l'
  | _, _, _, .call _ h, _, _, _, _, .call _ h' => by rw [h] at h'; cases h'; rfl
  | _, _, _, .prim l h _, _, _, _, hs, .prim l' h' _ => by have e := tyL_uniq l hs l'; subst e; rw [h] at h'; cases h'; rfl
theorem tyL_uniq {D : List Sig} : ∀ {Γ0 l vs}, TyL D Γ0 l vs → ∀ {Γ ks}, Sub Γ0 Γ → TyL D Γ l ks → vs = ks
  | _, _, _, .nil, _, _, _, .nil => rfl
  | _, _, _, .cons h l _, _, _, hs, .cons h' l' _ => by rw [ty_uniq h hs h', tyL_uniq l hs l']
end

/-! ## self-calls -/
theorem mem_self {k : Nat} {c : Nd} : ∀ {l : List Nd}, c ∈ l → (selfOkSL k l = true → selfOkS k c = true) ∧ (callsLtL k l = true → callsLt k c = true)
  | [], h => by cases h
  | x :: l, h => by
    simp only [selfOkSL, callsLtL, Bool.and_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fun h => h.1, fun h => h.1⟩
    · have := mem_self (k := k) h; exact ⟨fun h => this.1 h.2, fun h => this.2 h.2⟩
theorem self_loc {k : Nat} {r : List Nd} : selfOkSL k (.loc 0 1 :: r) = selfOkSL k r := by rw [selfOkSL, selfOkS]; rfl
theorem self_call {k i : Nat} {as : List Nd} : selfOkS k (.call i as) = true ↔ (i = k ∧ (∃ r, as = .loc 0 1 :: r) ∨ i ≠ k ∧ i < k) ∧ selfOkSL k as = true := by
  rw [selfOkS_call]
  by_cases h : i = k
  · rw [ite_eq_left h]
    constructor
    · intro h1; obtain ⟨r, rfl, h2⟩ := selfArgs h1; exact ⟨.inl ⟨h, _, rfl⟩, by rw [self_loc]; exact h2⟩
    · rintro ⟨⟨-, r, rfl⟩ | ⟨h1, -⟩, h2⟩
      · rw [self_loc] at h2; exact h2
      · exact absurd h h1
  · rw [ite_eq_right h, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h1 => ⟨.inr ⟨h, h1.1⟩, h1.2⟩, fun h1 => ⟨(h1.1.resolve_left fun q => h q.1).2, h1.2⟩⟩
theorem dem_self {k : Nat} {v o : Nd} (h : Dem v o) : (selfOkS k o = true → selfOkS k v = true) ∧ (callsLt k o = true → callsLt k v = true) := by
  induction h with
  | self => exact ⟨id, id⟩
  | binL _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.1, fun h => ih.2 h.1⟩
  | binR _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.2, fun h => ih.2 h.2⟩
  | iteL _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.1.1.1, fun h => ih.2 h.1.1.1⟩
  | iteR _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.1.1.2, fun h => ih.2 h.1.1.2⟩
  | letV _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.1.2, fun h => ih.2 h.1⟩
  | letB _ _ ih => simp only [selfOkS, callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 h.2, fun h => ih.2 h.2⟩
  | pair hc _ ih => simp only [selfOkS, callsLt]; exact ⟨fun h => ih.1 ((mem_self hc).1 h), fun h => ih.2 ((mem_self hc).2 h)⟩
  | call hc _ ih => rw [self_call]; simp only [callsLt, Bool.and_eq_true]; exact ⟨fun h => ih.1 ((mem_self hc).1 h.2), fun h => ih.2 ((mem_self hc).2 h.2)⟩
  | prim hc _ ih => simp only [selfOkS, callsLt]; exact ⟨fun h => ih.1 ((mem_self hc).1 h), fun h => ih.2 ((mem_self hc).2 h)⟩
  | cont _ ih => exact ih

/-- the self-calls of e are allowed if those of the old node o are -/
def SO (b k : Nat) (o e : Nd) : Prop := (0 < b → selfOkS k o = true → selfOkS k e = true) ∧ (callsLt k o = true → callsLt k e = true)
def SOL (b k : Nat) (o e : List Nd) : Prop := (0 < b → selfOkSL k o = true → selfOkSL k e = true) ∧ (callsLtL k o = true → callsLtL k e = true)

/-! ## the typing -/
/-- the slots of the new def: the old ones as in the old def, S = those that are set, and a name holds what it stands for -/
structure RelE (D : List Sig) (b n : Nat) (S : Nat → Prop) (Γ Γn : List (Option Kd)) (γ : Sc) (ρ : Nat → Nd) : Prop where
  l : Γ.length = b
  ln : Γn.length = n
  old : ∀ k, k < b → Γn[k]? = Γ[k]?
  st : ∀ k, S k ↔ ∃ kd, Γn[k]? = some (some kd)
  nm : ∀ x ∈ γ, b ≤ x.1 ∧ ∃ Γ0 vs, TyN D Γ0 none (ρ x.1) vs ∧ Sub Γ0 Γ ∧ known Γn x.1 x.2.1 vs

theorem RelE.unset {D b n S Γ Γn γ ρ} (h : RelE D b n S Γ Γn γ ρ) {k : Nat} (hk : k < n) (hs : ¬ S k) : Γn[k]? = some none := by
  rw [h.st] at hs; rw [List.getElem?_eq_getElem (by rw [h.ln]; exact hk)] at hs ⊢
  cases hc : Γn[k]'(by rw [h.ln]; exact hk) with
  | none => rfl
  | some kd => exact absurd ⟨kd, by rw [hc]⟩ hs
theorem set_st {S : Nat → Prop} {Γn : List (Option Kd)} (h : ∀ k, S k ↔ ∃ kd, Γn[k]? = some (some kd)) {s w : Nat} {vs : List Kd} (hw : vs.length = w) (h1 : s + w ≤ Γn.length) (k : Nat) :
    (S k ∨ (s ≤ k ∧ k < s + w)) ↔ ∃ kd, (setK Γn s vs)[k]? = some (some kd) := by
  subst hw; rw [setK_get h1]
  by_cases c : s ≤ k ∧ k < s + vs.length
  · rw [ite_eq_left c, List.getElem?_eq_getElem (by omega)]; simp [c]
  · rw [ite_eq_right c, h]; simp [c]
theorem known_set {Γn : List (Option Kd)} {s w q r : Nat} {vs ks : List Kd} (hw : vs.length = w) (h1 : s + w ≤ Γn.length) (h : known Γn q r ks) (hd : q + r ≤ s ∨ s + w ≤ q) :
    known (setK Γn s vs) q r ks := by
  subst hw; obtain ⟨a, c, d⟩ := known_iff.1 h
  refine known_iff.2 ⟨by rw [setK_length h1]; exact a, c, fun j kd hj => ?_⟩
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [setK_get h1, ite_eq_right (by omega)]; exact d j kd hj
theorem known_new {Γn : List (Option Kd)} {s w : Nat} {vs : List Kd} (hw : vs.length = w) (h1 : s + w ≤ Γn.length) : known (setK Γn s vs) s w vs := by
  subst hw
  refine known_iff.2 ⟨by rw [setK_length h1]; exact h1, rfl, fun j kd hj => ?_⟩
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [setK_get h1, ite_eq_left (by omega), show s + j - s = j by omega, hj]; rfl
/-- an old let -/
theorem RelE.oldLet {D b n S Γ Γn γ ρ} (h : RelE D b n S Γ Γn γ ρ) (hbn : b ≤ n) {s w : Nat} {vs : List Kd} (hw : vs.length = w) (h1 : s + w ≤ Γ.length)
    (h2 : ∀ k, s ≤ k → k < s + w → Γ[k]? = some none) : RelE D b n (fun k => S k ∨ (s ≤ k ∧ k < s + w)) (setK Γ s vs) (setK Γn s vs) γ ρ := by
  have hl := h.l; have hln := h.ln
  refine ⟨by rw [setK_length (by omega)]; exact hl, by rw [setK_length (by omega)]; exact hln, fun k hk => ?_, set_st h.st hw (by omega), fun x hx => ?_⟩
  · rw [setK_get (by omega), setK_get (by omega), h.old k hk]
  · obtain ⟨a, Γ0, vs0, a1, a2, a3⟩ := h.nm x hx
    exact ⟨a, Γ0, vs0, a1, a2.trans (sub_set (by omega) (by rw [hw]; exact h2)), known_set hw (by omega) a3 (.inr (by omega))⟩
/-- a new let that is no name: a `free` -/
theorem RelE.newLet {D b n S Γ Γn γ ρ} (h : RelE D b n S Γ Γn γ ρ) {s w : Nat} {vs : List Kd} (hw : vs.length = w) (hb : b ≤ s) (h1 : s + w ≤ n) (hd : Dj γ s w) :
    RelE D b n (fun k => S k ∨ (s ≤ k ∧ k < s + w)) Γ (setK Γn s vs) γ ρ := by
  have hln := h.ln
  refine ⟨h.l, by rw [setK_length (by omega)]; exact hln, fun k hk => ?_, set_st h.st hw (by omega), fun x hx => ?_⟩
  · rw [setK_get (by omega), ite_eq_right (by omega)]; exact h.old k hk
  · obtain ⟨a, Γ0, vs0, a1, a2, a3⟩ := h.nm x hx
    exact ⟨a, Γ0, vs0, a1, a2, known_set hw (by omega) a3 (hd x hx)⟩
/-- a name -/
theorem RelE.name {D b n S Γ Γn γ ρ} (h : RelE D b n S Γ Γn γ ρ) {s w y : Nat} {o : Nd} {vs : List Kd} (hw : vs.length = w) (h0 : 0 < w) (hb : b ≤ s) (h1 : s + w ≤ n) (hd : Dj γ s w)
    (hp : ∀ x ∈ γ, 0 < x.2.1) (ho : TyN D Γ none o vs) :
    RelE D b n (fun k => S k ∨ (s ≤ k ∧ k < s + w)) Γ (setK Γn s vs) ((s, w, y) :: γ) (fun k => if k = s then o else ρ k) := by
  have a := h.newLet hw hb h1 hd
  refine ⟨a.l, a.ln, a.old, a.st, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hb, Γ, vs, by simp only [ite_true]; exact ho, fun _ _ h => h, known_new hw (by rw [h.ln]; exact h1)⟩
  · have := hd x hx; have := hp x hx
    rw [ite_eq_right (by omega)]; exact a.nm x hx

abbrev WkG (D : List Sig) := TyG D (fun _ => False) False
abbrev WkL (D : List Sig) := TyGL D (fun _ => False) False

mutual
/-- **the new node is typed as its erased form is** -/
theorem wk_ty {D : List Sig} {I : List Bool} {b n m : Nat} (hI : IdOK D I) (hbn : b ≤ n) (hn : n ≤ 2 ^ 21) : ∀ (e : Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd} {Γ Γn Q ks} {S : Nat → Prop},
    Ok b e γ c y → Rg D I b n e → SkE b m S e → TyN D Γ Q (era b e ρ) ks → RelE D b n S Γ Γn γ ρ → Sco D I b γ ρ → WkG D Γn Q e ks ∧ SO b m (era b e ρ) e
  | .const _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _ => by simp only [era] at ht ⊢; cases ht; exact ⟨.const, fun _ h => h, fun h => h⟩
  | .loc s w, γ, _, _, ρ, _, _, _, _, _, h, _, _, ht, hr, _ => by
    refine ⟨?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [era] at ht
    by_cases hs : s < b
    · rw [ite_eq_left hs] at ht
      cases ht with
      | loc hk =>
        obtain ⟨a1, a2, a3⟩ := known_iff.1 hk; have := hr.l; have := hr.ln
        exact .loc (known_iff.2 ⟨by omega, a2, fun j kd hj => by have := (List.getElem?_eq_some_iff.1 hj).1; rw [hr.old _ (by omega)]; exact a3 j kd hj⟩)
    · rw [ite_eq_right hs] at ht
      obtain ⟨-, Γ0, vs, a1, a2, a3⟩ := hr.nm _ (h (by omega))
      rw [← ty_uniq a1 a2 ht]; exact .loc a3
  | .bin _ x z, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | bin o t1 t2 =>
      have a := wk_ty hI hbn hn x h.1 r.1 k.1 t1 hr hs; have c := wk_ty hI hbn hn z h.2 r.2 k.2 t2 hr hs
      refine ⟨.bin o a.1 c.1, ?_, ?_⟩ <;> simp only [selfOkS, callsLt, Bool.and_eq_true]
      · exact fun h0 h => ⟨a.2.1 h0 h.1, c.2.1 h0 h.2⟩
      · exact fun h => ⟨a.2.2 h.1, c.2.2 h.2⟩
  | .ite _ x z t e, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | ite o t1 t2 t3 t4 =>
      have a1 := wk_ty hI hbn hn x h.1 r.1 k.1 t1 hr hs; have a2 := wk_ty hI hbn hn z h.2.1 r.2.1 k.2.1 t2 hr hs
      have a3 := wk_ty hI hbn hn t h.2.2.1 r.2.2.1 k.2.2.1 t3 hr hs; have a4 := wk_ty hI hbn hn e h.2.2.2 r.2.2.2 k.2.2.2 t4 hr hs
      refine ⟨.ite o a1.1 a2.1 a3.1 a4.1, ?_, ?_⟩ <;> simp only [selfOkS, callsLt, Bool.and_eq_true]
      · exact fun h0 h => ⟨⟨⟨a1.2.1 h0 h.1.1.1, a2.2.1 h0 h.1.1.2⟩, a3.2.1 h0 h.1.2⟩, a4.2.1 h0 h.2⟩
      · exact fun h => ⟨⟨⟨a1.2.2 h.1.1.1, a2.2.2 h.1.1.2⟩, a3.2.2 h.1.2⟩, a4.2.2 h.2⟩
  | .letE s w v bd, γ, c, y, ρ, Γ, Γn, Q, ks, S, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    obtain ⟨k1, k2, k3, k4⟩ := k
    have hln := hr.ln; have hl := hr.l
    have val : ∀ {c y vs}, Ok b v γ c y → TyN D Γ none (un1 v (era b v ρ)) vs → vs.length = w → 0 < w → WkG D Γn none v vs ∧ SO b m (un1 v (era b v ρ)) v := fun h t hw h0 => by
      match v, h, r.2.1, k3, t with
      | .pair [x], h, r2, k3, t =>
        rw [era_un1] at t ⊢; simp only [Ok, OkEL] at h; simp only [Rg, RgL] at r2; simp only [SkE, SkEL] at k3
        have a := wk_ty hI hbn hn x h.1 r2.1 k3.1 t hr hs
        refine ⟨.pair ?_, ?_, ?_⟩
        · have := TyGL.cons a.1 .nil (fun e => by rw [e] at hw; simp at hw; omega); rwa [List.append_nil] at this
        · simp only [selfOkS, selfOkSL, Bool.and_true]; exact a.2.1
        · simp only [callsLt, callsLtL, Bool.and_true]; exact a.2.2
      | .pair [], h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .pair (_ :: _ :: _), h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .const _, h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .loc _ _, h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .bin .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .ite .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .letE .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .call .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .prim .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .loop .., h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
      | .cont _, h, r2, k3, t => exact wk_ty hI hbn hn _ h r2 k3 t hr hs
    by_cases hb : s < b
    · rw [ite_eq_left hb] at h ht ⊢
      cases ht with
      | letE t1 t2 t3 t4 t5 =>
        have a := wk_ty hI hbn hn v h.1 r.2.1 k3 t1 hr hs
        have c := wk_ty hI hbn hn bd h.2 r.2.2 k4 t5 (hr.oldLet hbn t2 t3 t4) hs
        refine ⟨.letE (.val a.1) t2 (by omega) (fun k h1 h2 => by rw [hr.old k (by omega)]; exact t4 k h1 h2) c.1, ?_, ?_⟩ <;> simp only [selfOkS, callsLt, Bool.and_eq_true]
        · exact fun h0 h => ⟨⟨h.1.1, a.2.1 h0 h.1.2⟩, c.2.1 h0 h.2⟩
        · exact fun h => ⟨a.2.2 h.1, c.2.2 h.2⟩
    · rw [ite_eq_right hb] at h ht ⊢
      obtain ⟨hd, h⟩ := h
      have r1 := r.1 (by omega)
      have new : ∀ k, s ≤ k → k < s + w → Γn[k]? = some none := fun k h1 h2 => hr.unset (by omega) (k1 (by omega) k h1 h2)
      by_cases hF : isF v = true
      · rw [ite_eq_left hF] at h ht ⊢
        obtain ⟨rfl, ⟨q, rfl⟩, h⟩ := h
        rw [ite_eq_left hF] at r1
        have hq := r1.2 q rfl
        obtain ⟨kd, hkd⟩ := (hr.st q).1 (k2 q (by omega) rfl)
        have c := wk_ty hI hbn hn bd h r.2.2 k4 ht (hr.newLet (vs := [.w]) rfl (by omega) r1.1 hd) hs
        refine ⟨.letE (.free hkd fun h => h.elim) rfl (by omega) new c.1, ?_, ?_⟩ <;> simp only [selfOkS, selfOkSL, callsLt, callsLtL, Bool.and_eq_true, decide_eq_true_eq]
        · exact fun h0 h => ⟨⟨by omega, trivial, trivial⟩, c.2.1 h0 h⟩
        · exact fun h => ⟨⟨trivial, trivial⟩, c.2.2 h⟩
      · rw [ite_eq_right hF] at h ht ⊢
        rw [ite_eq_right hF] at r1
        obtain ⟨h1, h2, h3, h4⟩ := h
        have a := fst_dem bd h4 ht (List.mem_cons_self ..) h1 (by omega) h2
        simp only [ite_true] at a
        obtain ⟨a1, S', ks', a2⟩ := a
        have nc := nc_era v h3 r.2.1 hs
        have a3 := nc_ty a2 (nc_un1 nc.1)
        have hw := (ar_un1 v).trans (nc.2.trans r1.2)
        have hw' : ks'.length = w := by rw [← ar_ty hI a3]; exact hw
        have a := val h3 a3 hw' h1
        have c := wk_ty hI hbn hn bd h4 r.2.2 k4 ht (hr.name hw' h1 (by omega) r1.1 hd (fun x hx => (hs x hx).2.1) a3) (hs.up (by omega) h1 hd (nc_un1 nc.1) hw)
        have d := dem_self (k := m) a1
        refine ⟨.letE (.val a.1) hw' (by omega) new c.1, ?_, ?_⟩ <;> simp only [selfOkS, callsLt, Bool.and_eq_true, decide_eq_true_eq]
        · exact fun h0 h => ⟨⟨by omega, a.2.1 h0 (d.1 h)⟩, c.2.1 h0 h⟩
        · exact fun h => ⟨a.2.2 (d.2 h), c.2.2 h⟩
  | .pair cs, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | pair t => have a := wkL_ty hI hbn hn cs h r k t hr hs; exact ⟨.pair a.1, a.2⟩
  | .call i as, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | call t hd =>
      have a := wkL_ty hI hbn hn as h r k.2 t hr hs
      refine ⟨.call a.1 hd fun h => h.elim, ?_, ?_⟩
      · rw [self_call, self_call]
        rintro h0 ⟨h1, h2⟩
        refine ⟨?_, a.2.1 h0 h2⟩
        rcases h1 with ⟨h1, h3⟩ | h1
        · refine .inl ⟨h1, ?_⟩
          rcases k.1 h1 with rfl | h4
          · obtain ⟨r, e⟩ := h3; cases e
          · exact h4
        · exact .inr h1
      · simp only [callsLt, Bool.and_eq_true]; exact fun h => ⟨h.1, a.2.2 h.2⟩
  | .prim _ as, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | prim t hp hz =>
      have a := wkL_ty hI hbn hn as h r k t hr hs
      exact ⟨.prim a.1 hp fun h => by have := congrArg List.length (hz h); rw [eraL_length] at this; exact List.length_eq_zero_iff.1 this, a.2⟩
  | .loop .., _, _, _, _, _, _, _, _, _, _, r, _, _, _, _ => r.elim
  | .cont e, _, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [Ok] at h; simp only [Rg] at r; simp only [SkE] at k; simp only [era] at ht ⊢
    cases ht with
    | cont t => have a := wk_ty hI hbn hn e h.2 r k t hr hs; exact ⟨.cont a.1, a.2⟩
theorem wkL_ty {D : List Sig} {I : List Bool} {b n m : Nat} (hI : IdOK D I) (hbn : b ≤ n) (hn : n ≤ 2 ^ 21) : ∀ (l : List Nd) {γ : Sc} {c : Bool} {y : Nat} {ρ : Nat → Nd} {Γ Γn ks} {S : Nat → Prop},
    OkEL b l γ c y → RgL D I b n l → SkEL b m S l → TyL D Γ (eraL b l ρ) ks → RelE D b n S Γ Γn γ ρ → Sco D I b γ ρ → WkL D Γn l ks ∧ SOL b m (eraL b l ρ) l
  | [], _, _, _, _, _, _, _, _, _, _, _, ht, _, _ => by simp only [eraL] at ht ⊢; cases ht; exact ⟨.nil, fun _ _ => rfl, fun _ => rfl⟩
  | x :: l, _, _, _, _, _, _, _, _, h, r, k, ht, hr, hs => by
    simp only [OkEL] at h; simp only [RgL] at r; simp only [SkEL] at k; simp only [eraL] at ht ⊢
    cases ht with
    | cons t1 t2 t3 =>
      have a := wk_ty hI hbn hn x h.1 r.1 k.1 t1 hr hs; have c := wkL_ty hI hbn hn l h.2 r.2 k.2 t2 hr hs
      refine ⟨.cons a.1 c.1 t3, ?_, ?_⟩ <;> simp only [selfOkSL, callsLtL, Bool.and_eq_true]
      · exact fun h0 h => ⟨a.2.1 h0 h.1, c.2.1 h0 h.2⟩
      · exact fun h => ⟨a.2.2 h.1, c.2.2 h.2⟩
end

theorem pre_uniq : ∀ {a c : List Kd} {n m : Nat}, a.map some ++ List.replicate n none = c.map some ++ List.replicate m none → a = c
  | [], [], _, _, _ => rfl
  | [], x :: c, n, m, h => by cases n <;> simp [List.replicate_succ] at h
  | x :: a, [], n, m, h => by cases m <;> simp [List.replicate_succ] at h
  | x :: a, y :: c, n, m, h => by simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h; rw [h.1, pre_uniq h.2]

/-- **one def that passed the checks of the eraser and of the scopes** is typed, weakly, and its self-calls are the allowed ones -/
theorem wk_def {D : List Sig} {I : List Bool} {d' d : DefA} {sg : Sig} {m : Nat} (hI : IdOK D I) (ht : TyDef D d sg) (h : Chkd D I d' d) (hn : d'.nslots ≤ 2 ^ 21)
    (hk : SkE d.nslots m (fun k => k < d.npw) d'.body) (hs : SelfOK m d = true) : TyGDef D (fun _ => False) False d' sg ∧ SelfOK m d' = true := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  obtain ⟨h1, h2, h3, h4, ⟨y, h5⟩, h6⟩ := h
  have g0 : ∀ N, RelE D d.nslots N (fun k => k < d.npw) (sg.1.map some ++ List.replicate (d.nslots - d.npw) none) (sg.1.map some ++ List.replicate (N - d.npw) none) [] (fun _ => .const 0) ∨ N < d.nslots :=
    fun N => by
      rcases Nat.lt_or_ge N d.nslots with q | q
      · exact .inr q
      · refine .inl ⟨by simp; omega, by simp; omega, fun k hk => ?_, fun k => ?_, fun x hx => by cases hx⟩
        · rcases Nat.lt_or_ge k d.npw with c | c
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
          · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_replicate, List.getElem?_replicate]
            simp only [List.length_map]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rcases Nat.lt_or_ge k d.npw with c | c
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]; simp [c]
          · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]; constructor
            · omega
            · rintro ⟨kd, e⟩; split at e <;> cases e
  have hr := (g0 d'.nslots).resolve_right (by omega)
  have s0 : Sco D I d.nslots [] (fun _ => .const 0) := fun x hx => by cases hx
  unfold TyGDef SelfOK; rw [h1, h2]
  refine (fun h => ⟨⟨t1, Nat.le_trans t2 h3, t3, h.1⟩, h.2⟩ : TyGB D _ False _ d'.body sg.2 ∧ _ → _) ?_
  unfold SelfOK at hs
  generalize hΓ : sg.1.map some ++ List.replicate (d.nslots - d.npw) none = Γ at t4 hr
  generalize hΓn : sg.1.map some ++ List.replicate (d'.nslots - d.npw) none = Γn at hr ⊢
  generalize d'.body = N at h4 h5 h6 hk ⊢
  generalize d.body = B at h4 t4 hs
  subst h4
  by_cases hl : ∃ z s, N = .loop z s
  · obtain ⟨z, s, rfl⟩ := hl
    simp only [era] at t4 hs; simp only [Ok] at h5; simp only [RgB] at h6; simp only [SkE] at hk
    simp only [Bool.and_eq_true] at hs
    cases t4 with
    | plain t => cases t
    | @loop _ _ sk n _ hg tz ts =>
      have e : sg.1 = .w :: sk := pre_uniq (n := d.nslots - d.npw) (m := n) (hΓ.trans hg)
      have a := wk_ty hI h3 hn z h5.1 h6.1 hk.1 tz hr s0
      have c := wk_ty hI h3 hn s h5.2 h6.2 hk.2 ts hr s0
      have hb : 0 < d.nslots := by have := congrArg List.length e; simp at this; omega
      exact ⟨.loop (n := d'.nslots - d.npw) (by rw [← hΓn, e]; rfl) a.1 c.1, by simp only [Bool.and_eq_true]; exact ⟨a.2.2 hs.1, c.2.1 hb hs.2⟩⟩
  · have hr' : Rg D I d.nslots d'.nslots N := by
      cases N <;> first | exact h6 | exact absurd ⟨_, _, rfl⟩ hl
    have nl := era_nl N h5 hr' (ρ := fun _ => .const 0) (fun x hx => by cases hx)
    have er := fun S ks t => wk_ty (Q := S) (ks := ks) (ρ := fun _ => .const 0) hI h3 hn N h5 hr' hk t hr s0
    generalize era d.nslots N (fun _ => .const 0) = B at t4 nl er hs
    cases t4 with
    | loop => exact absurd rfl (nl _ _)
    | plain t =>
      have a := er _ _ t
      refine ⟨.plain a.1, ?_⟩
      have := a.2.2 (by cases B <;> first | exact hs | exact absurd rfl (nl _ _))
      cases N <;> first | exact this | exact absurd ⟨_, _, rfl⟩ hl
end NanoMain
