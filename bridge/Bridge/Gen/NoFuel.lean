/- Bridge.Gen.NoFuel: the loop bodies the emitter produces do not mention the fuel variable.
The zero body `zx` (when `z` has no CONTINUE, which the parser guarantees: the zero arm is parsed with no self) and
the succ body `sx` (always: its CONTINUEs refer to the innermost fuel binder, the predecessor) do not mention the
outer fuel binder. A CONTINUE in the zero arm would mention it (`emit_cont_zero_mentions` below is the witness). -/
import Bridge.Gen.XshOk

namespace Bridge.Gen.NoFuel
open ExprSpec ParSpec

/-- free occurrence of de Bruijn index `j` -/
def mentions : Nat → X → Bool
  | j, .bv i => i == j
  | j, .app f a => mentions j f || mentions j a
  | j, .lam t b => mentions j t || mentions (j + 1) b
  | j, .pi t b => mentions j t || mentions (j + 1) b
  | j, .lt _ t v b => mentions j t || mentions j v || mentions (j + 1) b
  | _, .c _ _ => false
  | _, .nat _ => false

-- no CONTINUE anywhere
mutual
def noCont : Na → Bool
  | .const _ | .loc _ _ | .nil _ => true
  | .bin _ a b => noCont a && noCont b
  | .ite _ a b t e => noCont a && noCont b && noCont t && noCont e
  | .letE _ _ _ v b => noCont v && noCont b
  | .pair cs => noContL cs
  | .call _ as => noContL as
  | .prim _ as => noContL as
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

/- no CONTINUE and no self-call (a `.call` to a def named `cx.self.1`) anywhere: the guard of the zero arm. A self-call
(`emitSelf`) emits the innermost fuel binder `.bv fi` exactly as a CONTINUE does. -/
mutual
def ncs (cx : ExprSpec.Cx) : Na → Bool
  | .const _ | .loc _ _ | .nil _ => true
  | .bin _ a b => ncs cx a && ncs cx b
  | .ite _ a b t e => ncs cx a && ncs cx b && ncs cx t && ncs cx e
  | .letE _ _ _ v b => ncs cx v && ncs cx b
  | .pair cs => ncsL cx cs
  | .call i as => ncalls cx i && ncsL cx as
  | .prim _ as => ncsL cx as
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
  | .uw | .bf | .ls | .nt => by simp [shTy, U, OK, noPi, mentions]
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

theorem uses_eq_mentions : ∀ (x : X) (k : Nat), X.uses k x = mentions k x
  | .bv i, k => by by_cases h : i = k <;> simp [X.uses, mentions, h]
  | .app f a, k => by simp [X.uses, mentions, uses_eq_mentions f, uses_eq_mentions a]
  | .lam t b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions b]
  | .pi t b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions b]
  | .lt _ t v b, k => by simp [X.uses, mentions, uses_eq_mentions t, uses_eq_mentions v, uses_eq_mentions b]
  | .c _ _, _ => rfl
  | .nat _, _ => rfl

theorem noPi_inst : ∀ (y : X) (k : Nat), noPi y = true → noPi (X.inst (.bv 0) k y) = true
  | .bv i, k, _ => by simp [X.inst, X.lift, noPi]; split <;> simp [noPi]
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

theorem OK_iteX (j : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X}
    (ha : OK j a) (hb : OK j b) (ht : OK j t) (he : OK j e) : OK j (iteX r n cmp a b t e) := by
  have hda := dropHead_OK a j ha
  have hdb := dropHead_OK b j hb
  have hr := OK_shTy j r
  have hu : OK j U := ⟨rfl, rfl⟩
  have hN : OK j (X.c "Nat" []) := ⟨rfl, rfl⟩
  cases n <;> simp only [iteX] <;> split <;>
    simp [beqInstU, OK_apps_iff, OK_c, ha, hb, ht, he, hda, hdb, hr, hu, hN, OK_app]

/-! ## binder kinds -/

/-- the kind of binder `i` -/
def kd (bs : Bs) (i : Nat) : Option Ps := (bs[i]?).map (·.2)

theorem findSlot_kd : ∀ {s : Nat} {bs : Bs} {i : Nat} {sh : Sh}, findSlot s bs = some (i, sh) → kd bs i = some (.sh sh)
  | s, [], i, sh, h => by simp [findSlot] at h
  | s, (s', p) :: bs, i, sh, h => by
    cases p with
    | sh t =>
      simp only [findSlot] at h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simp_all [kd]
      · rcases h1 : findSlot s bs with _ | ⟨i', sh'⟩ <;> rw [h1] at h <;> simp at h
        obtain ⟨rfl, rfl⟩ := h
        have := findSlot_kd h1; simpa [kd] using this
    | inp =>
      simp only [findSlot] at h
      rcases h1 : findSlot s bs with _ | ⟨i', sh'⟩ <;> rw [h1] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := findSlot_kd h1; simpa [kd] using this
    | fuel =>
      simp only [findSlot] at h
      rcases h1 : findSlot s bs with _ | ⟨i', sh'⟩ <;> rw [h1] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := findSlot_kd h1; simpa [kd] using this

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

/-- the invariant on the binder stack at index `j`: `j` is a fuel binder, and either the term has no CONTINUE or a
fuel binder is nearer than `j` (a CONTINUE refers to the nearest) -/
def GD (j : Nat) (bs : Bs) (nc : Bool) : Prop := kd bs j = some .fuel ∧ (nc = true ∨ ∃ k, k < j ∧ kd bs k = some .fuel)

theorem GD_mono {j bs} {nc nc' : Bool} (h : GD j bs nc) (hn : nc = true → nc' = true) : GD j bs nc' :=
  ⟨h.1, h.2.imp hn id⟩

theorem GD_push {j bs} {nc : Bool} (p : Nat × Ps) (h : GD j bs nc) : GD (j + 1) (p :: bs) nc :=
  ⟨by simpa [kd] using h.1, h.2.imp id fun ⟨k, hk, hk'⟩ => ⟨k + 1, by omega, by simpa [kd] using hk'⟩⟩

theorem GD_ne {j bs} {nc : Bool} {i : Nat} {p : Ps} (h : GD j bs nc) (hi : kd bs i = some p) (hp : p ≠ .fuel) :
    (i == j) = false := by
  rcases h with ⟨h1, _⟩
  by_cases e : i = j
  · subst e; rw [h1] at hi; cases hi; exact absurd rfl hp
  · simp [e]


variable (cx : ExprSpec.Cx)

def EP (e : Na) : Prop :=
  ∀ bs exp x os j, emit cx bs exp e = some (x, os) → GD j bs (ncs cx e) → OK j x

def AP (as : List Na) : Prop :=
  ∀ bs ps xs j, args cx bs ps as = some xs → GD j bs (ncsL cx as) → ∀ y ∈ xs, OK j y

variable {cx}

theorem const_case (v : UInt64) : EP cx (.const v) := by
  intro bs exp x os j h _
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact OK_lit _ _ _

theorem loc_case (sl w : Nat) : EP cx (.loc sl w) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; exact OK_bv (GD_ne hg (findSlot_kd h1) (by simp))
  · cases h

theorem bin_case {op : Nat} {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.bin op a b) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  have hg' : GD j bs (ncs cx a && ncs cx b) := by simpa [ncs, ncsL] using hg
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact OK_binX _ _ (iha _ _ _ _ _ h1 (GD_mono hg' (by simp_all))) (ihb _ _ _ _ _ h2 (GD_mono hg' (by simp_all)))
  · cases h

theorem ite_case {c : Nat} {a b t e : Na} (iha : EP cx a) (ihb : EP cx b) (iht : EP cx t)
    (ihe : EP cx e) : EP cx (.ite c a b t e) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  have hg' : GD j bs (ncs cx a && ncs cx b && ncs cx t && ncs cx e) := by simpa [ncs, ncsL] using hg
  generalize hn : (natE cx.nat bs a && natE cx.nat bs b) = n at h
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at h
  rcases h1 : emit cx bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;>
    simp only at h
  · cases h
  rcases h3 : emit cx bs exp t with _ | ⟨xt, st⟩ <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases h4 : emit cx bs exp e with _ | ⟨xe, se⟩ <;> rw [h4] at h <;> simp only at h
  · cases h
  rcases hr : (exp <|> st <|> se) with _ | r <;> rw [hr] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact OK_iteX _ _ _ _ (iha _ _ _ _ _ h1 (GD_mono hg' (by simp_all))) (ihb _ _ _ _ _ h2 (GD_mono hg' (by simp_all)))
      (iht _ _ _ _ _ h3 (GD_mono hg' (by simp_all))) (ihe _ _ _ _ _ h4 (GD_mono hg' (by simp_all)))
  · cases h

theorem let_case {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EP cx v) (ihb : EP cx b) :
    EP cx (.letE pr sl w v b) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  have hg' : GD j bs (ncs cx v && ncs cx b) := by simpa [ncs, ncsL] using hg
  split at h
  · cases h
  generalize hv : (if (!pr && cx.nat sl && natE cx.nat bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx := ihv _ _ _ _ _ h1 (GD_mono hg' (by simp_all))
  split at h
  · cases h
  cases pr with
  | true =>
    simp only [ite_true] at h
    rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((sl + l.width, .sh r) :: (sl, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · cases h
      have hb := ihb _ _ _ _ (j + 2) h2
        (GD_push _ (GD_push _ (GD_mono hg' (by simp_all))))
      refine OK_apps (OK_c _ _ _) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact OK_shTy _ _
      · exact OK_shTy _ _
      · exact OK_lam (OK_shTy _ _) (OK_shTy _ _)
      · exact hvx
      · exact OK_lam (OK_shTy _ _) (OK_lam (OK_shTy _ _) hb)
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb := ihb _ _ _ _ (j + 1) h2 (GD_push _ (GD_mono hg' (by simp_all)))
    exact OK_lt (OK_shTy _ _) hvx hb

theorem pair_case {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.pair [a, b]) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  have hg' : GD j bs (ncs cx a && ncs cx b) := by simpa [ncs, ncsL] using hg
  rcases h1 : emit cx bs (expSplit exp).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expSplit exp).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · cases h
    have ha := iha _ _ _ _ _ h1 (GD_mono hg' (by simp_all))
    have hb := ihb _ _ _ _ _ h2 (GD_mono hg' (by simp_all))
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact OK_shTy _ _
    · exact OK_shTy _ _
    · exact ha
    · exact hb
  · cases h

theorem pair_other {cs : List Na} (hc : cs.length ≠ 2) : EP cx (.pair cs) := by
  intro bs exp x os j h _
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem call_case {i : Nat} {as : List Na} (ih : AP cx as) (iht : ∀ a0 rest, as = a0 :: rest → AP cx rest) :
    EP cx (.call i as) := by
  intro bs exp x os j h hg
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  have hgs : GD j bs (ncsL cx as) := GD_mono hg (by simp [ncs, ncsL])
  split at h
  · -- G5 self-call: emits the nearest fuel binder, which is not `j` since `ncalls` excludes the self-call when no CONTINUE
    rename_i hnm
    have hsh : ∃ k, k < j ∧ kd bs k = some .fuel := by
      rcases hg.2 with h' | h'
      · simp [ncs, ncalls, h1, hnm] at h'
      · exact h'
    split at h
    · cases h
    cases as with
    | nil => simp [emitSelf] at h
    | cons a0 rest =>
      simp only [emitSelf] at h
      split at h
      · cases h
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      have hne : (fi == j) = false := by
        obtain ⟨k, hk, hk'⟩ := hsh
        obtain ⟨_, hle⟩ := findB_spec hfi
        simp only [kd, Option.map_eq_some_iff] at hk'
        obtain ⟨b, hb, hb2⟩ := hk'
        have := hle k b hb (by simp [hb2])
        simp; omega
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      split at h
      · cases h
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine OK_apps (OK_c _ _ _) ?_
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact OK_bv hne
      · exact iht a0 rest rfl _ _ _ _ h2 (GD_mono hg (by simp [ncs, ncsL])) y hy
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact OK_apps (OK_c _ _ _) (ih _ _ _ _ h2 hgs)

theorem prim_case {p : Nat} {as : List Na} (ih : AP cx as) : EP cx (.prim p as) := by
  intro bs exp x os j h hg
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h
  simp only at h
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact OK_apps (OK_c _ _ _) (ih _ _ _ _ h2 (by simpa [ncs, ncsL] using hg))

theorem nil_case (lst : Bool) : EP cx (.nil lst) := by
  intro bs exp x os j h _
  simp only [emit, Option.some.injEq] at h
  cases lst
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact OK_c _ _ _
  · simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact OK_app (OK_c _ _ _) (OK_c _ _ _)

theorem loop_case (z s : Na) : EP cx (.loop z s) := by
  intro bs exp x os j h _
  simp [emit] at h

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

theorem cont_case {e : Na} (ihe : EP cx e) (hcs : ∀ cs, e = .pair cs → AP cx cs) :
    EP cx (.cont e) := by
  intro bs exp x os j h hg
  have hsh : ∃ k, k < j ∧ kd bs k = some .fuel := by
    rcases hg.2 with h' | h'
    · simp [ncs, ncsL] at h'
    · exact h'
  have hne : ∀ fi, findB (fun b => b.2 == .fuel) bs = some fi → (fi == j) = false := by
    intro fi hfi
    obtain ⟨k, hk, hk'⟩ := hsh
    obtain ⟨_, hle⟩ := findB_spec hfi
    simp only [kd, Option.map_eq_some_iff] at hk'
    obtain ⟨b, hb, hb2⟩ := hk'
    have := hle k b hb (by simp [hb2])
    simp; omega
  have hg' : GD j bs (ncs cx e) := ⟨hg.1, Or.inr hsh⟩
  unfold emit at h
  split at h
  · cases h
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h; simp only at h
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  have hfv : OK j (.bv fi) := OK_bv (hne fi hfi)
  split at h
  · rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hxe := ihe _ _ _ _ _ hee hg'
    refine OK_apps (OK_c _ _ _) ?_
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hfv
    · obtain ⟨q, _, hq⟩ := mapM_mem hm y hy
      by_cases hqi : (q == .inp) = true
      · rw [if_pos hqi] at hq; exact inpX_OK hq hg'
      · rw [if_neg hqi] at hq; cases hq; exact hxe
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := hcs cs rfl _ _ _ _ ha (by simpa [ncs, ncsL] using hg')
      refine OK_apps (OK_c _ _ _) ?_
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hfv
      · exact this y hy
    | _ => simp at h

theorem args_nil_case : AP cx [] := by
  intro bs ps xs j h hg
  simp only [args] at h
  exact inps_OK hg ps xs h

theorem args_cons_case {a : Na} {as : List Na} (iha : EP cx a) (ihas : AP cx as) : AP cx (a :: as) := by
  intro bs ps xs j h hg
  have hg1 : GD j bs (ncs cx a) := GD_mono hg (by simp [ncs, ncsL]; intro h _; exact h)
  have hg2 : GD j bs (ncsL cx as) := GD_mono hg (by simp [ncs, ncsL])
  simp only [args] at h
  rcases hl : leadInp ps with ⟨m, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at h <;> simp only at h
  · cases h
  simp only [bind, Option.bind] at h
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true] at h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.replicate_zero, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact iha _ _ _ _ _ h1 hg1
    · exact ihas _ _ _ _ h2 hg2 y hy
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨_, rfl⟩ | rfl | hy
    · exact inpX_OK hix hg
    · exact iha _ _ _ _ _ h1 hg1
    · exact ihas _ _ _ _ h2 hg2 y hy

mutual
theorem emit_ok : ∀ e : Na, EP cx e
  | .const v => const_case v
  | .loc sl w => loc_case sl w
  | .bin _ a b => bin_case (emit_ok a) (emit_ok b)
  | .ite _ a b t e => ite_case (emit_ok a) (emit_ok b) (emit_ok t) (emit_ok e)
  | .letE _ _ _ v b => let_case (emit_ok v) (emit_ok b)
  | .pair [a, b] => pair_case (emit_ok a) (emit_ok b)
  | .pair [] => pair_other (by simp)
  | .pair [_] => pair_other (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other (by simp)
  | .call _ as => call_case (args_ok as) (fun _ rest h => by subst h; exact args_ok rest)
  | .prim _ as => prim_case (args_ok as)
  | .nil l => nil_case l
  | .loop z s => loop_case z s
  | .cont (.pair cs) => cont_case (emit_ok (.pair cs)) (fun cs' h => by cases h; exact args_ok cs)
  | .cont (.const v) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_case (emit_ok _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_case (emit_ok _) (fun _ h => by cases h)
theorem args_ok : ∀ as : List Na, AP cx as
  | [] => args_nil_case
  | a :: as => args_cons_case (emit_ok a) (args_ok as)
end

/-! ## the def -/

theorem binders_kinds : ∀ (s : Nat) (ps : List Ps) (bs : Bs),
    (binders s ps bs).map (·.2) = ps.reverse ++ bs.map (·.2)
  | _, [], bs => by simp [binders]
  | s, p :: ps, bs => by rw [binders, binders_kinds]; simp

theorem fuel_kd {ps : List Ps} (h : ps.head? = some .fuel) :
    kd (binders 0 ps []) ((binders 0 ps []).length - 1) = some .fuel := by
  have hk := binders_kinds 0 ps []
  rcases ps with _ | ⟨p, ps'⟩
  · simp at h
  have hp : p = .fuel := by simpa using h
  subst hp
  have hlen : (binders 0 (Ps.fuel :: ps') []).length = ps'.length + 1 := by
    simpa using congrArg List.length hk
  rw [hlen]
  have : ((binders 0 (Ps.fuel :: ps') []).map (·.2))[ps'.length]? = some .fuel := by
    rw [binders_kinds]; simp
  simpa [kd, List.getElem?_map] using this

theorem binders_pos {ps : List Ps} (h : ps.head? = some .fuel) : 0 < (binders 0 ps []).length := by
  have := binders_kinds 0 ps []
  rcases ps with _ | ⟨p, ps'⟩
  · simp at h
  · have := congrArg List.length this
    simp at this; omega

/-- **the fuel variable is absent from the loop bodies**: for a def `emitDef` accepts whose body is a loop with a
CONTINUE-free zero arm (the parser parses the zero arm with no self call), the zero body `zx` does not mention the
fuel parameter (index `bs.length - 1`) and the succ body `sx` does not mention it either (index `bs.length`, under the
succ binder). The succ arm's CONTINUEs refer to the succ binder (index 0), the predecessor. -/
theorem emitDef_noFuel {defs : List DefI} {nat : Nat → Bool} {di : DefI} {z s : Na} {ty v : X}
    (h : emitDef defs nat di (.loop z s) = some (ty, v))
    (hz : ncs (ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat) z = true) :
    ∃ zx sx, v = lamX di.params (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
        .bv ((binders 0 di.params []).length - 1), zx, .lam (.c "Nat" []) sx]) ∧
      mentions ((binders 0 di.params []).length - 1) zx = false ∧
      mentions (binders 0 di.params []).length sx = false := by
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h hz
  split at h
  · cases h
  rename_i hhd
  have hhd : di.params.head? = some .fuel := by simpa using hhd
  simp only [bind, Option.bind] at h
  rcases hz' : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz'] at h <;>
    simp only at h
  · cases h
  rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
    simp only at h
  · cases h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have hkd := fuel_kd hhd
    refine ⟨zx, sx, rfl, (emit_ok z _ _ _ _ _ hz' ⟨hkd, Or.inl hz⟩).2, ?_⟩
    refine (emit_ok s _ _ _ _ _ hs ⟨?_, Or.inr ⟨0, binders_pos hhd, by simp [kd]⟩⟩).2
    have : (binders 0 di.params []).length = (binders 0 di.params []).length - 1 + 1 := by
      have := binders_pos hhd; omega
    rw [this]
    simpa [kd] using hkd
  · cases h

/-- the zero arm CAN mention the fuel when it contains a CONTINUE (which the parser never produces there): the smallest
witness, `emit` on `CONTINUE 0` in a def `[fuel, state]` (zero body `f #fuel #state`) -/
example : ((emit { defs := [], self := ("f", [.sh .uw]), res := .uw, loop := true, nat := fun _ => false }
    [(1, .sh .uw), (0, .fuel)] (some .uw) (.cont (.const 0))).map fun p => mentions 1 p.1) = some true := by
  decide +kernel

end Bridge.Gen.NoFuel
