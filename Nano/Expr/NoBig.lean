/- Nano/Expr/NoBig: **the marks `big` and `huge` (a plain number from 256 on, from 2^32 on) stay with the number**: no variable, parameter or result has one, alone or inside a pair.
So a variable's shape says what Lean's type is. -/
import Nano.Parser.MainTyP
namespace ParSpec

/-- the shape of a stored value: `big`, `huge` and `any` are nowhere in it -/
def Sh.ok : Sh → Bool | .big | .huge | .any => false | .p a b => a.ok && b.ok | _ => true
def Ps.ok : Ps → Bool | .sh s => s.ok | _ => true
/-- `big` and `huge` only as the whole type -/
def GT (t : Ty) : Prop := (t = .s .big ∨ t = .s .huge) ∨ ∀ s, t = .s s → s.ok = true
/-- what the parser knows is without `big` -/
def NB (cx : Cx) : Prop := cx.sres.ok = true ∧ (∀ d ∈ cx.defs, d.res.ok = true) ∧ ∀ n s p, findEnv cx.env n = some (s, p) → p.ok = true

theorem Sh.ok_ne {s : Sh} (h : s.ok = true) : s ≠ .big ∧ s ≠ .huge := ⟨(by rintro rfl; cases h), (by rintro rfl; cases h)⟩
theorem GT.of {s : Sh} (h : s.ok = true) : GT (.s s) := .inr fun x e => by cases e; exact h
theorem GT.shape {t : Ty} {s : Sh} (h : GT t) (hs : tyShape t = some s) : s.ok = true := by
  cases t with
  | s x => rcases h with (h | h) | h
           · cases h; cases hs; rfl
           · cases h; cases hs; rfl
           · have := h x rfl; cases x <;> cases hs <;> first | rfl | exact this
  | lit => cases hs; rfl
  | _ => cases hs
theorem GT.let_ {t : Ty} {s : Sh} (h : GT t) (hs : tyLet t = some s) : s.ok = true := by
  cases t with
  | s x => by_cases e : x = .big
           · subst e; cases hs; rfl
           by_cases e' : x = .huge
           · subst e'; cases hs; rfl
           · exact h.shape (by cases x <;> first | exact hs | exact absurd rfl e | exact absurd rfl e')
  | lit => cases hs; rfl
  | _ => cases hs
theorem GT.join {a b t : Ty} (ha : GT a) (hb : GT b) (h : a.join b = some t) : GT t := by
  unfold Ty.join at h; split at h <;> first | (cases h; done) | (cases h; first | exact ha | exact hb | (right; intro s e; cases e; done)) | skip
  split at h
  · cases h; exact ha
  · cases h

theorem findEnv_push {x : List Nat} {s p env n} : findEnv ((x, s, p) :: env) n = if x == n then some (s, p) else findEnv env n := by
  unfold findEnv; rw [List.find?_cons]; cases (x == n) <;> simp
theorem NB.push {cx : Cx} (h : NB cx) (x : List Nat) (k : Nat) {s : Sh} (hs : s.ok = true) : NB { cx with env := (x, k, .sh s) :: cx.env } :=
  ⟨h.1, h.2.1, fun n k' p hn => by
    simp only [findEnv_push] at hn; split at hn
    · cases hn; exact hs
    · exact h.2.2 n k' p hn⟩

/-- **a type of an expression has `big` only as a whole** -/
theorem gt_all (f : Nat) :
    (HE (fun _ cx _ _ _ _ ty _ _ => NB cx → GT ty) f) ∧ (HB (fun _ cx _ _ _ _ _ ty _ _ => NB cx → GT ty) f) ∧
    (HL (fun _ cx _ _ ta _ _ _ ty _ _ => NB cx → GT ta → GT ty) f) ∧ (HA (fun _ cx _ _ _ _ ty _ _ => NB cx → GT ty) f) ∧
    (HC (fun _ cx _ _ _ _ ty _ _ => NB cx → GT ty) f) ∧ (HG (fun _ _ _ _ _ _ _ _ => True) f) ∧
    (HT (fun _ cx _ _ _ _ ty _ _ => NB cx → GT ty) f) ∧ (HU (fun _ cx _ _ _ s _ _ => NB cx → s.ok = true) f) := by
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  all_goals first
    | (intros; trivial)
    | (intros; rename_i n h; exact n h)
    | (intros; right; intro s e; cases e; done)
    | (intros; exact GT.of (by decide))
    | skip
  case E.let_ => intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ hs _ _ n1 n2 h; exact n2 (h.push _ _ ((n1 h).let_ hs))
  case E.letp =>
    intro cx tl x y r nx w tw r2 nx1 l rr b tb r3 nx3 _ hs _ _ n1 n2 h
    have k := (n1 h).shape hs; simp only [Sh.ok, Bool.and_eq_true] at k
    exact n2 ((h.push x nx1 k.1).push y (nx1 + l.width) k.2)
  case E.ite =>
    intro cx tl r nx a ta c r2 nx1 b tb r4 nx2 t tt r6 nx3 e te r7 nx4 ty _ _ _ _ _ _ _ _ hj _ _ nt ne h
    exact (nt h).join (ne h) hj
  case B.op => intro cx minp ts nx a ta t r0 nx1 a' ta' r' nx2 e ty rr nxr _ _ _ _ _ n2 nl h; exact nl h (n2 h)
  case B.one => intro cx tl minp ts nx a ta r1 nx1 e ty rr nxr _ _ _ na nl h; exact nl h (na h)
  case L.bin => intro cx minp a ta t r nx op p b tb r' nx2 e ty rr nxr _ _ _ _ _ _ _ nl h _; exact nl h (GT.of rfl)
  case L.nat => intro cx minp a ta t r nx op p b tb r' nx2 c e ty rr nxr _ _ _ _ _ _ _ _ _ nl h _; exact nl h (GT.of rfl)
  case L.bin8 => intro cx minp a ta t r nx op p b tb r' nx2 w m k hw e ty rr nxr _ _ _ _ _ _ nl h _; exact nl h (GT.of (by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl))
  case A.mark => intro cx tl t r nx a ta r1 nx1 e ty _ _ hm _ _; rcases mark_s hm with rfl | rfl | rfl <;> exact GT.of rfl
  case A.prim =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ _ _
    unfold primSig at hp; split at hp <;> cases hp <;> exact GT.of rfl
  case A.blt =>
    intro cx tl t r nx pid ps rs as r1 nx1 hp _ _ _ _ _
    unfold primSig at hp; split at hp <;> cases hp <;> exact GT.of rfl
  case A.self => intros; rename_i h; exact GT.of h.1
  case C => intro cx n r nx id d as r1 nx1 hd _ _ _ h; exact GT.of (h.2.1 d (List.mem_of_getElem? (NanoMain.findDef_get hd)))
  case T.num => intro cx tl k r nx _; unfold numTy; split; exact .inr (fun s e => by cases e); split; exact .inl (.inl rfl); exact .inl (.inr rfl)
  case T.var => intros; rename_i hn h; exact GT.of (h.2.2 _ _ _ hn)
  case T.const => intros; rename_i hd _ h; exact GT.of (h.2.1 _ (List.mem_of_getElem? (NanoMain.findDef_get hd)))
  case T.tup =>
    intro cx tl r nx e t r0 nx0 e1 t1 r1 nx1 s1 e2 st r3 nx3 _ _ hs _ _ n1 n2 h
    exact GT.of (by simp only [Sh.ok, (n1 h).shape hs, n2 h]; rfl)
  case U.last => intro cx r nx e t r2 nx1 s _ hs n1 h; exact (n1 h).shape hs
  case U.more =>
    intro cx r nx e t r2 nx1 s e2 sr r3 nx3 _ hs _ n1 n2 h
    simp only [Sh.ok, (n1 h).shape hs, n2 h]; rfl

/-! ## the headers: a written type is without `big` -/
theorem ty_ok : ∀ f, (∀ ts t r, pTyAtom f ts = some (t, r) → (trRes t).ok = true) ∧ ∀ ts t r, pTy f ts = some (t, r) → (trRes t).ok = true
  | 0 => ⟨fun ts t r h => by simp [pTyAtom] at h, fun ts t r h => by simp [pTy] at h⟩
  | f + 1 => by
    obtain ⟨ia, it⟩ := ty_ok f
    constructor
    · intro ts t r h
      unfold pTyAtom at h
      split at h
      · cases h
      iterate 6 (cases h; rfl)
      · rename_i g r1 e; cases Nat.succ.inj e
        obtain ⟨⟨t1, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h; split at h <;> cases h
        exact it _ _ _ h1
      · cases h
    · intro ts t r h
      unfold pTy at h
      obtain ⟨⟨a, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h; split at h
      · obtain ⟨⟨b, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        simp only [trRes, Sh.ok, Bool.and_eq_true]; exact ⟨ia _ _ _ h1, it _ _ _ h2⟩
      · cases h; exact ia _ _ _ h1
theorem arrows_ok : ∀ f ts l r, pArrows f ts = some (l, r) → ∀ t ∈ l, (trRes t).ok = true
  | 0, ts, l, r, h => by simp [pArrows] at h
  | f + 1, ts, l, r, h => by
    unfold pArrows at h
    obtain ⟨⟨a, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have ha := (ty_ok f).2 _ _ _ h1
    simp only at h; split at h
    · obtain ⟨⟨b, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      cases h; intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ha
      · exact arrows_ok f _ _ _ h2 t ht
    · cases h; intro t ht; rw [List.mem_singleton.1 ht]; exact ha
theorem pick_ok {u b : Bool} {t : TyR} (h : (trRes t).ok = true) : (pickPs u b t).1.ok = true := by
  cases t with
  | sh s => exact h
  | lst => unfold pickPs; dsimp only; split <;> rfl
theorem state_ok : ∀ (l : List TyR) (u : Bool), (∀ t ∈ l, (trRes t).ok = true) → ∀ p ∈ stateKinds u l, p.ok = true
  | [], _, _, p, hp => by simp [stateKinds] at hp
  | t :: ts, u, h, p, hp => by
    simp only [stateKinds, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact pick_ok (h t (List.mem_cons_self ..))
    · exact state_ok ts _ (fun t ht => h t (List.mem_cons_of_mem _ ht)) p hp
theorem go_ok (q : Ps) (hq : q.ok = true) : ∀ (l : List (List Nat)) (s : Nat), ∀ p ∈ (bindSlots.go q s l).2.1, p.ok = true
  | [], _, p, hp => by simp [bindSlots.go] at hp
  | n :: l, s, p, hp => by
    simp only [bindSlots.go, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hq
    · exact go_ok q hq l _ p hp
theorem slots_ok : ∀ (g : List (List (List Nat) × TyR)) (s : Nat) (u : Bool), (∀ e ∈ g, (trRes e.2).ok = true) → ∀ p ∈ (bindSlots s u g).2.1, p.ok = true
  | [], _, _, _, p, hp => by simp [bindSlots] at hp
  | (ns, t) :: g, s, u, h, p, hp => by
    simp only [bindSlots, List.mem_append] at hp
    rcases hp with hp | hp
    · exact go_ok _ (pick_ok (h _ (List.mem_cons_self ..))) _ _ p hp
    · exact slots_ok g _ _ (fun e he => h e (List.mem_cons_of_mem _ he)) p hp
theorem binders_ty : ∀ f b ts g r, pBinders f b ts = some (g, r) → ∀ e ∈ g, (trRes e.2).ok = true
  | 0, _, ts, g, r, h => by simp [pBinders] at h
  | f + 1, b, ts, g, r, h => by
    unfold pBinders at h
    split at h
    · cases h
    · rename_i g0 _ r0 e; cases Nat.succ.inj e
      obtain ⟨⟨ns, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h; split at h
      · obtain ⟨⟨t, r3⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        have ht := (ty_ok _).2 _ _ _ h2
        simp only at h; split at h
        · obtain ⟨⟨g1, r5⟩, h3, h⟩ := Option.map_eq_some_iff.1 h
          cases h; intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact ht
          · exact binders_ty _ _ _ _ _ h3 e he
        · obtain ⟨⟨g1, r5⟩, h3, h⟩ := Option.map_eq_some_iff.1 h
          cases h; intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact ht
          · exact binders_ty _ _ _ _ _ h3 e he
        · cases h
      · cases h
    · cases h; simp

theorem lay_NB {ps : List Ps} {start : Nat} {env : List (List Nat × Nat × Ps)} {cx : Cx} (hL : NanoMain.Lay ps start env) (he : cx.env = env.reverse)
    (hp : ∀ p ∈ ps, p.ok = true) (hd : ∀ d ∈ cx.defs, d.res.ok = true) (hs : cx.sres.ok = true) : NB cx :=
  ⟨hs, hd, fun n s p hn => by
    have := NanoMain.findEnv_mem hn
    rw [he, List.mem_reverse] at this
    obtain ⟨i, hi, h1, -⟩ := hL _ this
    simp only at h1; subst h1; exact hp _ (List.getElem_mem hi)⟩

end ParSpec
