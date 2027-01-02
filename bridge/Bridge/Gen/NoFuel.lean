/- Bridge.Gen.NoFuel: the loop bodies the emitter produces do not mention the fuel variable.
The zero body `zx` (when `z` has no CONTINUE, which the parser guarantees: the zero arm is parsed with no self) and
the succ body `sx` (always: its CONTINUEs refer to the innermost fuel binder, the predecessor) do not mention the
outer fuel binder. A CONTINUE in the zero arm would mention it (`emit_cont_zero_mentions` below is the witness). -/
import Bridge.Gen.XshOk
import Nano.Expr.EmitInduct

namespace Bridge.Gen.NoFuel
open ExprSpec ParSpec

-- no CONTINUE anywhere
mutual
def noCont : Na → Bool
  | .const _ | .loc _ _ | .nil _ => true
  | .bin _ a b => noCont a && noCont b
  | .nat _ a b => noCont a && noCont b
  | .ite _ a b t e => noCont a && noCont b && noCont t && noCont e
  | .letE _ _ _ v b => noCont v && noCont b
  | .pair cs => noContL cs
  | .call _ as => noContL as
  | .prim _ as => noContL as
  | .blt _ as => noContL as
  | .con _ e => noCont e
  | .loop z s => noCont z && noCont s
  | .cont _ => false
def noContL : List Na → Bool
  | [] => true
  | a :: as => noCont a && noContL as
end


/-- no call to a def named like the loop itself (`cx.self.1`) -/
def ncalls (cx : ExprSpec.Cx) (i : Nat) : Bool :=
  match cx.defs[i]? with
  | none => true
  | some d => nameS d.name != cx.self.1

/- no CONTINUE, no self-call (a `.call` to a def named `cx.self.1`) and no read of slot 0 (the counter's) anywhere: the guard of
the zero arm. All three emit the innermost fuel binder. -/
mutual
def ncs (cx : ExprSpec.Cx) : Na → Bool
  | .const _ | .nil _ => true
  | .loc s _ => s != 0
  | .bin _ a b => ncs cx a && ncs cx b
  | .nat _ a b => ncs cx a && ncs cx b
  | .ite _ a b t e => ncs cx a && ncs cx b && ncs cx t && ncs cx e
  | .letE _ _ _ v b => ncs cx v && ncs cx b
  | .pair cs => ncsL cx cs
  | .call i as => ncalls cx i && ncsL cx as
  | .prim _ as => ncsL cx as
  | .blt _ as => ncsL cx as
  | .con _ e => ncs cx e
  | .loop z s => ncs cx z && ncs cx s
  | .cont _ => false
def ncsL (cx : ExprSpec.Cx) : List Na → Bool
  | [] => true
  | a :: as => ncs cx a && ncsL cx as
end

/-- no `pi` (the emitter never produces one) -/
def noPi : X → Bool
  | .bv _ | .c _ _ | .nat _ => true
  | .app f a => noPi f && noPi a
  | .lam t b => noPi t && noPi b
  | .pi _ _ => false
  | .lt _ t v b => noPi t && noPi v && noPi b

/-- the two facts about an emitted term -/
def OK (j : Nat) (x : X) : Prop := noPi x = true ∧ mentions j x = false

theorem mentions_apps (j : Nat) : ∀ (xs : List X) (f : X),
    mentions j (apps f xs) = (mentions j f || xs.any (mentions j))
  | [], f => by simp [apps]
  | a :: as, f => by
    have := mentions_apps j as (.app f a)
    simp only [apps, List.foldl_cons] at this ⊢
    rw [this]; simp [mentions, Bool.or_assoc]

theorem noPi_apps : ∀ (xs : List X) (f : X), noPi (apps f xs) = (noPi f && xs.all noPi)
  | [], f => by simp [apps]
  | a :: as, f => by
    have := noPi_apps as (.app f a)
    simp only [apps, List.foldl_cons] at this ⊢
    rw [this]; simp [noPi, Bool.and_assoc]

theorem OK_apps {j : Nat} {f : X} {xs : List X} (hf : OK j f) (hx : ∀ y ∈ xs, OK j y) : OK j (apps f xs) := by
  refine ⟨?_, ?_⟩
  · rw [noPi_apps]; simp only [Bool.and_eq_true, List.all_eq_true]; exact ⟨hf.1, fun y hy => (hx y hy).1⟩
  · rw [mentions_apps]; simp only [Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨hf.2, fun y hy => by simpa using (hx y hy).2⟩

theorem OK_c (j : Nat) (n : String) (ls : List Nat) : OK j (.c n ls) := ⟨rfl, rfl⟩
theorem OK_bv {j i : Nat} (h : (i == j) = false) : OK j (.bv i) := ⟨rfl, h⟩
theorem OK_app {j : Nat} {f a : X} (hf : OK j f) (ha : OK j a) : OK j (.app f a) := by
  simp_all [OK, noPi, mentions]
theorem OK_lam {j : Nat} {t b : X} (ht : OK j t) (hb : OK (j + 1) b) : OK j (.lam t b) := by
  simp_all [OK, noPi, mentions]
theorem OK_lt {j : Nat} {nd : Bool} {t v b : X} (ht : OK j t) (hv : OK j v) (hb : OK (j + 1) b) : OK j (.lt nd t v b) := by
  simp_all [OK, noPi, mentions]

theorem OK_shTy (j : Nat) : ∀ s : Sh, OK j (shTy s)
  | .uw | .b8 | .big | .w32 | .huge | .any | .bf | .ls | .nt => by simp [shTy, U, OK, noPi, mentions]
  | .p a b => by
    simp only [shTy]
    exact OK_apps (OK_c _ _ _) (by
      intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact OK_shTy j _)

theorem OK_lit (j : Nat) (s : Sh) (k : Nat) : OK j (lit s k) := by
  unfold lit; split <;>
  exact OK_apps (OK_c _ _ _) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> first | exact OK_c _ _ _ | exact ⟨rfl, rfl⟩ | exact OK_app (OK_c _ _ _) ⟨rfl, rfl⟩)

theorem OK_binX (j op : Nat) {a b : X} (ha : OK j a) (hb : OK j b) : OK j (binX op a b) := by
  unfold binX
  split <;>
  exact OK_apps (OK_c _ _ _) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact OK_c _ _ _ | assumption | exact OK_apps (OK_c _ _ _) (by
        intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact OK_c _ _ _))

theorem OK_binN (j op : Nat) {a b : X} (ha : OK j a) (hb : OK j b) : OK j (binN op a b) := by
  unfold binN
  exact OK_apps (OK_c _ _ _) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact OK_c _ _ _ | assumption | exact OK_apps (OK_c _ _ _) (by
        intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact OK_c _ _ _))

theorem uses_eq_mentions : ∀ (x : X) (k : Nat), X.uses k x = mentions k x
  | .bv i, k => by by_cases h : i = k <;> simp [X.uses, mentions, h]
  | .app f a, k => by simp [X.uses, mentions, uses_eq_mentions f, uses_eq_mentions a]
  | .lam t b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions b]
  | .pi t b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions b]
  | .lt _ t v b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions v, uses_eq_mentions b]
  | .c _ _, _ => rfl
  | .nat _, _ => rfl

theorem noPi_inst : ∀ (y : X) (k : Nat), noPi y = true → noPi (X.inst (.bv 0) k y) = true
  | .bv i, k, _ => by simp [X.inst, X.lift]; split <;> simp [noPi]
  | .app f a, k, h => by
    simp only [noPi, Bool.and_eq_true] at h
    simp [X.inst, noPi, noPi_inst f k h.1, noPi_inst a k h.2]
  | .lam t b, k, h => by
    simp only [noPi, Bool.and_eq_true] at h
    simp [X.inst, noPi, noPi_inst t k h.1, noPi_inst b (k + 1) h.2]
  | .pi _ _, _, h => by simp [noPi] at h
  | .lt _ t v b, k, h => by
    simp only [noPi, Bool.and_eq_true] at h
    simp [X.inst, noPi, noPi_inst t k h.1.1, noPi_inst v k h.1.2, noPi_inst b (k + 1) h.2]
  | .c _ _, _, h => by simpa [X.inst] using h
  | .nat _, _, h => by simpa [X.inst] using h

theorem mentions_inst : ∀ (y : X) (k o : Nat), k ≤ o → noPi y = true → mentions k y = false →
    mentions (o + 1) y = false → mentions o (X.inst (.bv 0) k y) = false
  | .bv i, k, o, hko, _, h1, h2 => by
    simp only [mentions, beq_eq_false_iff_ne, ne_eq] at h1 h2
    simp only [X.inst, X.lift]
    split
    · rename_i e; exact absurd e h1
    · simp only [mentions, beq_eq_false_iff_ne, ne_eq]; split <;> omega
  | .app f a, k, o, hko, hp, h1, h2 => by
    simp only [noPi, Bool.and_eq_true] at hp
    simp only [mentions, Bool.or_eq_false_iff] at h1 h2
    simp [X.inst, mentions, mentions_inst f k o hko hp.1 h1.1 h2.1, mentions_inst a k o hko hp.2 h1.2 h2.2]
  | .lam t b, k, o, hko, hp, h1, h2 => by
    simp only [noPi, Bool.and_eq_true] at hp
    simp only [mentions, Bool.or_eq_false_iff] at h1 h2
    simp [X.inst, mentions, mentions_inst t k o hko hp.1 h1.1 h2.1,
      mentions_inst b (k + 1) (o + 1) (by omega) hp.2 h1.2 h2.2]
  | .pi _ _, _, _, _, hp, _, _ => by simp [noPi] at hp
  | .lt _ t v b, k, o, hko, hp, h1, h2 => by
    simp only [noPi, Bool.and_eq_true] at hp
    simp only [mentions, Bool.or_eq_false_iff] at h1 h2
    simp [X.inst, mentions, mentions_inst t k o hko hp.1.1 h1.1.1 h2.1.1, mentions_inst v k o hko hp.1.2 h1.1.2 h2.1.2,
      mentions_inst b (k + 1) (o + 1) (by omega) hp.2 h1.2 h2.2]
  | .c _ _, k, o, _, _, _, _ => by simp [X.inst, mentions]
  | .nat _, k, o, _, _, _, _ => by simp [X.inst, mentions]

theorem dropHead_OK : ∀ (x : X) (j : Nat), OK j x → OK j x.dropHead
  | .lt nd t v b, j, h => by
    have hb1 : OK (j + 1) b := by simp_all [OK, noPi, mentions]
    unfold X.dropHead
    split
    · exact h
    · rename_i hu
      have hu' : mentions 0 b = false := by rw [← uses_eq_mentions]; simpa using hu
      have hb0 : OK 0 b := ⟨hb1.1, hu'⟩
      have i1 := dropHead_OK b (j + 1) hb1
      have i0 := dropHead_OK b 0 hb0
      exact ⟨noPi_inst _ 0 i1.1, mentions_inst _ 0 j (Nat.zero_le _) i1.1 i0.2 i1.2⟩
  | .bv _, _, h | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h | .c _ _, _, h | .nat _, _, h => by
    simpa [X.dropHead] using h

theorem OK_apps_iff {j : Nat} {f : X} {xs : List X} : OK j (apps f xs) ↔ OK j f ∧ ∀ y ∈ xs, OK j y := by
  constructor
  · intro h
    have h1 := h.1; have h2 := h.2
    rw [noPi_apps] at h1; rw [mentions_apps] at h2
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_false_iff, List.any_eq_false] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, fun y hy => ⟨h1.2 y hy, by simpa using h2.2 y hy⟩⟩
  · exact fun ⟨hf, hx⟩ => OK_apps hf hx

theorem OK_iteC (j : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X}
    (ha : OK j a) (hb : OK j b) (ht : OK j t) (he : OK j e) : OK j (iteC r n cmp a b t e) := by
  have hda := dropHead_OK a j ha
  have hdb := dropHead_OK b j hb
  have hr := OK_shTy j r
  have hu : OK j U := ⟨rfl, rfl⟩
  have hN : OK j (X.c "Nat" []) := ⟨rfl, rfl⟩
  cases n <;> simp only [iteC] <;> split <;>
    simp [beqInstU, OK_apps_iff, OK_c, ha, hb, ht, he, hda, hdb, hr, hu, hN]

theorem OK_iteX (j : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X}
    (ha : OK j a) (hb : OK j b) (ht : OK j t) (he : OK j e) : OK j (iteX r n cmp a b t e) := by
  unfold iteX; split
  · exact OK_iteC j r n 2 hb ha ht he
  · exact OK_iteC j r n cmp ha hb ht he

/-! ## binder kinds -/

/-- the kind of binder `i` -/
def kd (bs : Bs) (i : Nat) : Option Ps := (bs[i]?).map (·.2)

/-- the binder a slot stands for: the nearest one with this slot that is not the input's -/
theorem findSlot_spec : ∀ {s : Nat} {bs : Bs} {i : Nat} {sh : Sh}, findSlot s bs = some (i, sh) →
    (∃ p, bs[i]? = some (s, p) ∧ p ≠ .inp) ∧ ∀ (k : Nat) p, bs[k]? = some (s, p) → p ≠ .inp → i ≤ k
  | s, [], i, sh, h => by simp [findSlot] at h
  | s, (s', p) :: bs, i, sh, h => by
    have tl : ∀ {i' sh'}, findSlot s bs = some (i', sh') → (s' = s → p = .inp) →
        (∃ q, ((s', p) :: bs)[i' + 1]? = some (s, q) ∧ q ≠ .inp) ∧ ∀ (k : Nat) q, ((s', p) :: bs)[k]? = some (s, q) → q ≠ .inp → i' + 1 ≤ k := by
      intro i' sh' h1 hn
      obtain ⟨⟨q, hq, hq'⟩, hle⟩ := findSlot_spec h1
      refine ⟨⟨q, by simpa using hq, hq'⟩, fun k r hk hr => ?_⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk; exact absurd (hk.2 ▸ hn hk.1) hr
      | succ k => have := hle k r (by simpa using hk) hr; omega
    cases p with
    | inp =>
      simp only [findSlot] at h
      obtain ⟨⟨i', sh'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact tl h1 fun _ => rfl
    | _ =>
      simp only [findSlot] at h
      split at h
      · rename_i e; cases h; subst e; exact ⟨⟨_, rfl, by simp⟩, fun _ _ _ _ => Nat.zero_le _⟩
      · rename_i e; obtain ⟨⟨i', sh'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; exact tl h1 fun e' => absurd e' e

theorem findB_spec {q : Nat × Ps → Bool} : ∀ {bs : Bs} {i : Nat}, findB q bs = some i →
    (∃ b, bs[i]? = some b ∧ q b = true) ∧ ∀ k b, bs[k]? = some b → q b = true → i ≤ k
  | [], i, h => by simp [findB] at h
  | b :: bs, i, h => by
    simp only [findB] at h
    split at h
    · rename_i hq
      simp at h; subst h
      exact ⟨⟨b, by simp, hq⟩, fun k _ _ _ => Nat.zero_le _⟩
    · rcases h1 : findB q bs with _ | i' <;> rw [h1] at h <;> simp at h
      subst h
      obtain ⟨⟨b', hb', hq'⟩, hle⟩ := findB_spec h1
      refine ⟨⟨b', by simpa using hb', hq'⟩, fun k b'' hk hq'' => ?_⟩
      cases k with
      | zero => simp at hk; subst hk; exact absurd hq'' (by simp_all)
      | succ k => have := hle k b'' (by simpa using hk) hq''; omega

/-- the invariant on the binder stack at index `j`: `j` is a fuel binder (they all have slot 0), and either the term does not
name the counter (`ncs`) or a fuel binder is nearer than `j` (the counter's name, a CONTINUE and a self-call refer to the nearest) -/
def GD (j : Nat) (bs : Bs) (nc : Bool) : Prop := bs[j]? = some (0, .fuel) ∧ (nc = true ∨ ∃ k, k < j ∧ bs[k]? = some (0, .fuel))

theorem GD_mono {j bs} {nc nc' : Bool} (h : GD j bs nc) (hn : nc = true → nc' = true) : GD j bs nc' :=
  ⟨h.1, h.2.imp hn id⟩

theorem GD_push {j bs} {nc : Bool} (p : Nat × Ps) (h : GD j bs nc) : GD (j + 1) (p :: bs) nc :=
  ⟨by simpa using h.1, h.2.imp id fun ⟨k, hk, hk'⟩ => ⟨k + 1, by omega, by simpa using hk'⟩⟩

theorem GD_ne {j bs} {nc : Bool} {i : Nat} {p : Ps} (h : GD j bs nc) (hi : kd bs i = some p) (hp : p ≠ .fuel) :
    (i == j) = false := by
  rcases h with ⟨h1, _⟩
  by_cases e : i = j
  · subst e; simp only [kd, h1, Option.map_some, Option.some.injEq] at hi; exact absurd hi.symm hp
  · simp [e]


variable (cx : ExprSpec.Cx)

def EP (e : Na) : Prop :=
  ∀ bs exp x os j, emit cx bs exp e = some (x, os) → GD j bs (ncs cx e) → OK j x

def AP (as : List Na) : Prop :=
  ∀ bs ps xs j, args cx bs ps as = some xs → GD j bs (ncsL cx as) → ∀ y ∈ xs, OK j y

/-- `EP` / `AP` as motives of the emitter's induction principle (`ExprSpec.emit_induct`); there `j` and its guard come
after the emit equation -/
abbrev NM : MotN := fun bs _ e x _ => ∀ j, GD j bs (ncs cx e) → OK j x
abbrev NA : MotA := fun bs _ as xs => ∀ j, GD j bs (ncsL cx as) → ∀ y ∈ xs, OK j y

variable {cx}

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ∀ y ∈ ys, ∃ q ∈ l, f q = some y
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | a :: l, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    rcases h1 : f a with _ | b <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : l.mapM f with _ | ys' <;> rw [h2] at h <;> simp [pure] at h
    subst h
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨q, hq, hq'⟩ := mapM_mem h2 y hy
      exact ⟨q, by simp [hq], hq'⟩

theorem inpX_OK {bs : Bs} {x : X} {j : Nat} {nc : Bool} (h : inpX bs = some x) (hg : GD j bs nc) : OK j x := by
  simp only [inpX] at h
  rcases h1 : findB (fun b => b.2 == .inp) bs with _ | i <;> rw [h1] at h <;> simp at h
  subst h
  obtain ⟨⟨b, hb, hq⟩, _⟩ := findB_spec h1
  have : kd bs i = some .inp := by simp [kd, hb] at hq ⊢; exact hq
  exact OK_bv (GD_ne hg this (by simp))

theorem inps_OK {bs : Bs} {j : Nat} {nc : Bool} (hg : GD j bs nc) : ∀ (ps : List Ps) (xs : List X),
    inps bs ps = some xs → ∀ y ∈ xs, OK j y
  | [], xs, h => by simp [inps] at h; subst h; simp
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | r <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact inpX_OK h1 hg
    · exact inps_OK hg ps r h2 y hy
  | .fuel :: _, _, h => by simp [inps] at h
  | .sh _ :: _, _, h => by simp [inps] at h

/-- with a fuel binder below `j`, the nearest fuel binder is not `j` -/
theorem findB_ne {bs : Bs} {j fi : Nat} (hsh : ∃ k, k < j ∧ bs[k]? = some (0, .fuel))
    (hfi : findB (fun b => b.2 == .fuel) bs = some fi) : (fi == j) = false := by
  obtain ⟨k, hk, hk'⟩ := hsh
  obtain ⟨_, hle⟩ := findB_spec hfi
  have := hle k _ hk' (by simp)
  simp; omega

/-- the emit clauses: the result has no `pi` and does not mention the guarded binder `j` -/
theorem emit_cl : EmitCl cx (NM cx) (NA cx) where
  const := fun _ _ _ _ _ => OK_lit _ _ _
  loc := by
    intro bs exp s w i sh h1 _ j hg
    obtain ⟨⟨p, hb, hp⟩, hle⟩ := findSlot_spec h1
    refine OK_bv ?_
    rcases hg.2 with h' | ⟨k, hk, hk'⟩
    · have hs : s ≠ 0 := by simpa [ncs] using h'
      by_cases e : i = j
      · subst e; rw [hg.1] at hb; cases hb; exact absurd rfl hs
      · simp [e]
    · by_cases e : i = j
      · subst e; rw [hg.1] at hb; cases hb
        have := hle k _ hk' (by simp); omega
      · simp [e]
  bin := by
    intro bs exp op a b x y _ _ _ na nb j hg
    have hg' : GD j bs (ncs cx a && ncs cx b) := by simpa [ncs, ncsL] using hg
    exact OK_binX _ _ (na j (GD_mono hg' (by simp_all))) (nb j (GD_mono hg' (by simp_all)))
  nat := by
    intro bs exp op a b x y _ _ _ na nb j hg
    have hg' : GD j bs (ncs cx a && ncs cx b) := by simpa [ncs, ncsL] using hg
    exact OK_binN _ _ (na j (GD_mono hg' (by simp_all))) (nb j (GD_mono hg' (by simp_all)))
  ite := by
    intro bs exp cmp a b t e n x y tx ex ts es r _ _ _ _ _ _ _ _ _ na nb nt ne j hg
    have hg' : GD j bs (ncs cx a && ncs cx b && ncs cx t && ncs cx e) := by simpa [ncs, ncsL] using hg
    exact OK_iteX _ _ _ _ (na j (GD_mono hg' (by simp_all))) (nb j (GD_mono hg' (by simp_all)))
      (nt j (GD_mono hg' (by simp_all))) (ne j (GD_mono hg' (by simp_all)))
  let_ := by
    intro bs exp s w e1 b ev x1 s1 bx bsh _ _ _ _ n1 nb j hg
    have hg' : GD j bs (ncs cx e1 && ncs cx b) := by simpa [ncs, ncsL] using hg
    exact OK_lt (OK_shTy _ _) (n1 j (GD_mono hg' (by simp_all))) (nb (j + 1) (GD_push _ (GD_mono hg' (by simp_all))))
  letp := by
    intro bs exp s w e1 b x1 l r bx bsh R _ _ _ _ _ n1 nb j hg
    have hg' : GD j bs (ncs cx e1 && ncs cx b) := by simpa [ncs, ncsL] using hg
    have h1 := n1 j (GD_mono hg' (by simp_all))
    have hb := nb (j + 2) (GD_push _ (GD_push _ (GD_mono hg' (by simp_all))))
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact OK_shTy _ _
    · exact OK_shTy _ _
    · exact OK_lam (OK_shTy _ _) (OK_shTy _ _)
    · exact h1
    · exact OK_lam (OK_shTy _ _) (OK_lam (OK_shTy _ _) hb)
  pair := by
    intro bs exp a b ax bx A B _ _ _ na nb j hg
    have hg' : GD j bs (ncs cx a && ncs cx b) := by simpa [ncs, ncsL] using hg
    have ha := na j (GD_mono hg' (by simp_all))
    have hb := nb j (GD_mono hg' (by simp_all))
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact OK_shTy _ _
    · exact OK_shTy _ _
    · exact ha
    · exact hb
  call := by
    intro bs exp i as d xs _ _ _ na j hg
    exact OK_apps (OK_c _ _ _) fun y hy => na j (GD_mono hg (by simp [ncs])) y (mv_mem.1 hy)
  self := by
    -- G5 self-call: emits the nearest fuel binder, which is not `j` since `ncalls` excludes the self-call when no CONTINUE
    intro bs exp i a0 rest d fi b xs h1 hnm _ _ hfi _ _ _ na j hg
    have hsh : ∃ k, k < j ∧ bs[k]? = some (0, .fuel) := by
      rcases hg.2 with h' | h'
      · simp [ncs, ncalls, h1, hnm] at h'
      · exact h'
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [mv_mem, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact OK_bv (findB_ne hsh hfi)
    · exact na j (GD_mono hg (by simp [ncs, ncsL])) y hy
  con := fun _ _ _ _ _ _ ne j hg => ne j (by simpa [ncs] using hg)
  nil := ⟨fun _ _ _ _ => OK_app (OK_c _ _ _) (OK_c _ _ _), fun _ _ _ _ => OK_c _ _ _⟩
  prim := by
    intro bs exp p as xs _ _ na j hg
    exact OK_apps (OK_c _ _ _) (na j (by simpa [ncs, ncsL] using hg))
  blt := by
    intro bs exp p as xs _ _ na j hg
    exact OK_apps (OK_c _ _ _) (na j (by simpa [ncs, ncsL] using hg))
  cont := by
    intro bs exp e fi p x xs _ _ hfi _ _ _ hm ne j hg
    have hsh : ∃ k, k < j ∧ bs[k]? = some (0, .fuel) := by
      rcases hg.2 with h' | h'
      · simp [ncs] at h'
      · exact h'
    have hg' : GD j bs (ncs cx e) := ⟨hg.1, Or.inr hsh⟩
    have hxe := ne j hg'
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [mv_mem, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact OK_bv (findB_ne hsh hfi)
    · obtain ⟨q, _, hq⟩ := mapM_mem hm y hy
      by_cases hqi : (q == .inp) = true
      · rw [ite_eq_left hqi] at hq; exact inpX_OK hq hg'
      · rw [ite_eq_right hqi] at hq; cases hq; exact hxe
  contp := by
    intro bs exp cs fi xs _ _ hfi _ _ na j hg
    have hsh : ∃ k, k < j ∧ bs[k]? = some (0, .fuel) := by
      rcases hg.2 with h' | h'
      · simp [ncs] at h'
      · exact h'
    have hg' : GD j bs (ncs cx (.pair cs)) := ⟨hg.1, Or.inr hsh⟩
    have := na j (by simpa [ncs, ncsL] using hg')
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [mv_mem, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact OK_bv (findB_ne hsh hfi)
    · exact this y hy
  anil := fun _ ps xs h _ hg => inps_OK hg ps xs h
  acons := by
    intro bs ps a as n p ps' ix x rest _ hix _ _ na nas j hg y hy
    have hg1 : GD j bs (ncs cx a) := GD_mono hg (by simp [ncsL]; intro h _; exact h)
    have hg2 : GD j bs (ncsL cx as) := GD_mono hg (by simp [ncsL])
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨hn, rfl⟩ | rfl | hy
    · exact inpX_OK (hix hn) hg
    · exact na j hg1
    · exact nas j hg2 y hy

theorem emit_ok : ∀ e : Na, EP cx e := fun e bs exp x os j h => (emit_induct emit_cl).1 e bs exp x os h j

/-! ## the def -/

theorem binders_app : ∀ (s : Nat) (ps : List Ps) (bs : Bs), binders s ps bs = binders s ps [] ++ bs
  | _, [], bs => by simp [binders]
  | s, p :: ps, bs => by rw [binders, binders, binders_app _ ps ((s, p) :: bs), binders_app _ ps [(s, p)]]; simp

/-- the counter's place in the binder stack in the order of the source -/
theorem fuel_kd {ps : List Ps} (cj : Nat) (h : ps.head? = some .fuel) :
    (srcV cj (binders 0 ps []))[(srcV cj (binders 0 ps [])).length - 1 - cj]? = some (0, .fuel) := by
  rcases ps with _ | ⟨p, ps'⟩
  · simp at h
  have hp : p = .fuel := by simpa using h
  subst hp
  have hb : binders 0 (Ps.fuel :: ps') [] = (binders 1 ps' []).reverse.reverse ++ [(0, Ps.fuel)] := by
    rw [List.reverse_reverse]; exact binders_app 1 ps' [(0, .fuel)]
  have hlen : (srcV cj (binders 0 (Ps.fuel :: ps') [])).length = (binders 1 ps' []).reverse.length + 1 := by
    rw [hb]; simp [srcV, mv_length]
  rw [hlen, Nat.add_sub_cancel, hb]
  exact srcV_idx cj (binders 1 ps' []).reverse (0, .fuel)

theorem binders_pos {ps : List Ps} (cj : Nat) (h : ps.head? = some .fuel) : 0 < (srcV cj (binders 0 ps [])).length := by
  rcases ps with _ | ⟨p, ps'⟩
  · simp at h
  · simp [srcV, mv_length, ExprSpec.binders_len]

/-- **the fuel variable is absent from the loop bodies**: for a def `emitDef` accepts whose body is a loop with a
CONTINUE-free zero arm (the parser parses the zero arm with no self call), the zero body `zx` does not mention the
fuel parameter (index `bs.length - 1 - cj`, `cj` its place among the parameters) and the succ body `sx` does not mention it
either (one more, under the succ binder). The succ arm's CONTINUEs refer to the succ binder (index 0), the predecessor. -/
theorem emitDef_noFuel {defs : List DefI} {di : DefI} {z s : Na} {ty v : X}
    (h : emitDef defs di (.loop z s) = some (ty, v))
    (hz : ncs (ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)) z = true) :
    ∃ zx sx, v = lamX (mv di.cj di.params) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
        .bv ((srcV di.cj (binders 0 di.params [])).length - 1 - di.cj), zx, .lam (.c "Nat" []) sx]) ∧
      mentions ((srcV di.cj (binders 0 di.params [])).length - 1 - di.cj) zx = false ∧
      mentions ((srcV di.cj (binders 0 di.params [])).length - 1 - di.cj + 1) sx = false := by
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)
    = cx at h hz
  split at h
  · cases h
  rename_i hhd
  have hhd : di.params.head? = some .fuel := by simpa using hhd
  simp only [bind, Option.bind] at h
  rcases hz' : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz'] at h <;>
    simp only at h
  · cases h
  rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
    simp only at h
  · cases h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hkd := fuel_kd di.cj hhd
    refine ⟨zx, sx, rfl, (emit_ok z _ _ _ _ _ hz' ⟨hkd, Or.inl hz⟩).2, ?_⟩
    exact (emit_ok s _ _ _ _ _ hs ⟨by simpa using hkd, Or.inr ⟨0, by omega, rfl⟩⟩).2
  · cases h

/-- the zero arm CAN mention the fuel when it contains a CONTINUE (which the parser never produces there): the smallest
witness, `emit` on `CONTINUE 0` in a def `[fuel, state]` (zero body `f #fuel #state`) -/
example : ((emit { defs := [], self := ("f", [.sh .uw]), res := .uw, loop := true }
    [(1, .sh .uw), (0, .fuel)] (some .uw) (.cont (.const 0))).map fun p => mentions 1 p.1) = some true := by
  decide +kernel

end Bridge.Gen.NoFuel
