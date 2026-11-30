import Bridge.GenR

namespace Bridge.GenNorm
open ConLeche Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.NanoTiny (apps_c_inj)

theorem sc_apps_iff (n : Nat) : ∀ (as : List Expr) (f : Expr),
    sc n (Engine.apps f as) = true ↔ sc n f = true ∧ ∀ a ∈ as, sc n a = true
  | [], f => by simp [Engine.apps]
  | a :: as, f => by
    simp only [Engine.apps, sc_apps_iff n as, sc, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem sc_mono {k m : Nat} (h : k ≤ m) : ∀ {e : Expr}, sc k e = true → sc m e = true
  | .bvar j, he => by simp only [sc, decide_eq_true_eq] at he ⊢; omega
  | .sort _, _ | .const _ _, _ => rfl
  | .lit (.natVal _), _ => rfl
  | .app f a, he => by
    simp only [sc, Bool.and_eq_true] at he ⊢; exact ⟨sc_mono h he.1, sc_mono h he.2⟩
  | .fvar _ _, he => by simp [sc] at he
  | .lit (.strVal _), he => by simp [sc] at he
  | .lam .., he => by simp [sc] at he
  | .forallE .., he => by simp [sc] at he
  | .letE .., he => by simp [sc] at he
  | .proj .., he => by simp [sc] at he

theorem sc_bvarsE : ∀ n, ∀ a ∈ bvarsE n, sc n a = true
  | 0, a, h => by simp [bvarsE] at h
  | n + 1, a, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · simp [sc]
    · exact sc_mono (Nat.le_succ n) (sc_bvarsE n a h)

theorem sc_trS : ∀ s : Sh, sc 0 (trS s) = true
  | .uw | .nt | .ls | .bf => rfl
  | .p a b => by
    have : trS (.p a b) = Engine.apps (.const (trName "Prod") [.zero, .zero]) [trS a, trS b] := rfl
    rw [this]
    simp [Engine.apps, sc, sc_trS a, sc_trS b]

theorem apps_snoc (f : X) (as : List X) (a : X) :
    ExprSpec.apps f (as ++ [a]) = .app (ExprSpec.apps f as) a := by
  simp [ExprSpec.apps, List.foldl_append]

theorem spine_eq' : ∀ {e h : X} {as : List X}, spine e = (h, as) → e = ExprSpec.apps h as
  | .app f a, h, as, hs => by
    simp only [ExprSpec.spine, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have := spine_eq' (e := f) rfl
    rw [apps_snoc, ← this]
  | .bv _, _, _, hs | .c _ _, _, _, hs | .nat _, _, _, hs | .lam _ _, _, _, hs | .pi _ _, _, _, hs
  | .lt _ _ _ _, _, _, hs => by
    simp only [ExprSpec.spine, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs; rfl

theorem N_app_gen (d : Name) (i : Nat) (Γ : List Sh) (n : String) (ls : List Nat) (as : List X) (a : X)
    (hc : as.length ≠ 4 ∨ (n ≠ "Prod.casesOn" ∧ n ≠ "ite")) :
    N d i Γ (.app (ExprSpec.apps (.c n ls) as) a) =
      .app (N d (i + 1) Γ (ExprSpec.apps (.c n ls) as)) (N d (i + 1 + size (ExprSpec.apps (.c n ls) as)) Γ a) := by
  apply N.eq_9
  · intro ls' A B Mo v t t1 b h _
    have := apps_c_inj (h.trans (show _ = ExprSpec.apps (.c "Prod.casesOn" ls') [A, B, Mo, v] from rfl))
    obtain ⟨h1, -, h3⟩ := this
    rcases hc with hc | hc
    · exact hc (by rw [h3]; rfl)
    · exact hc.1 h1
  · intro ls' T c dd t h
    have := apps_c_inj (h.trans (show _ = ExprSpec.apps (.c "ite" ls') [T, c, dd, t] from rfl))
    obtain ⟨h1, -, h3⟩ := this
    rcases hc with hc | hc
    · exact hc (by rw [h3]; rfl)
    · exact hc.2 h1

theorem sc_N_apps (d : Name) (Γ : List Sh) (m : Nat) (n : String) (ls : List Nat) :
    ∀ (len : Nat) (as : List X), as.length = len → (as.length ≤ 4 ∨ (n ≠ "Prod.casesOn" ∧ n ≠ "ite")) →
      (∀ a ∈ as, ∀ i, sc m (N d i Γ a) = true) → ∀ i, sc m (N d i Γ (ExprSpec.apps (.c n ls) as)) = true := by
  intro len
  induction len with
  | zero =>
    intro as hn _ _ i
    have : as = [] := List.length_eq_zero_iff.1 hn
    subst this; simp [ExprSpec.apps, N, sc]
  | succ len ih =>
    intro as hn hc ha i
    obtain ⟨as, a, rfl⟩ : ∃ as' a, as = as' ++ [a] := by
      rcases List.eq_nil_or_concat as with h | ⟨L, b, h⟩
      · subst h; simp at hn
      · exact ⟨L, b, by simpa using h⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hn hc
    have h1 : as.length ≠ 4 ∨ (n ≠ "Prod.casesOn" ∧ n ≠ "ite") := by
      rcases hc with hc | hc
      · left; omega
      · right; exact hc
    have h2 : as.length ≤ 4 ∨ (n ≠ "Prod.casesOn" ∧ n ≠ "ite") := by
      rcases hc with hc | hc
      · left; omega
      · right; exact hc
    rw [apps_snoc, N_app_gen d i Γ n ls as a h1]
    simp only [sc, Bool.and_eq_true]
    exact ⟨ih as hn h2 (fun b hb => ha b (by simp [hb])) _, ha a (by simp) _⟩

theorem sc_decOf {n : Nat} {a b : Expr} (ha : sc n a = true) (hb : sc n b = true) : sc n (decOf a b) = true := by
  unfold decOf
  split
  · rename_i na nb h1 h2 h3 h4 h5 h6 h7 h8
    simp only [sc, Bool.and_eq_true] at ha hb ⊢
    simp_all
  · rename_i T na nb h1 h2 h3 h4 h5 h6 h7
    simp only [sc, Bool.and_eq_true] at ha hb ⊢
    simp_all
  · exact hb

theorem sc_N_shTy (d : Name) (m : Nat) (Γ : List Sh) : ∀ (s : Sh) (i : Nat), sc m (N d i Γ (shTy s)) = true
  | .uw, i | .nt, i | .bf, i => by simp [shTy, N, sc, ExprSpec.U]
  | .ls, i => by
    show sc m (N d i Γ (ExprSpec.apps (.c "List" [0]) [.c "UInt8" []])) = true
    exact sc_N_apps d Γ m "List" [0] 1 _ rfl (.inl (by simp)) (by simp [N, sc]) i
  | .p a b, i => by
    show sc m (N d i Γ (ExprSpec.apps (.c "Prod" [0, 0]) [shTy a, shTy b])) = true
    exact sc_N_apps d Γ m "Prod" [0, 0] 2 _ rfl (.inl (by simp))
      (by intro x hx j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> apply sc_N_shTy) i

theorem mapM_some {f : X → Option Sh} : ∀ {as : List X} {ss : List Sh}, as.mapM f = some ss →
    ∀ a ∈ as, ∃ s, f a = some s
  | [], ss, _, a, ha => by simp at ha
  | b :: as, ss, hx, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨s, hs, ss', hss, rfl⟩ := hx
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨s, hs⟩
    · exact mapM_some hss a ha

theorem N_a1 (d : Name) (j : Nat) (Γ : List Sh) (n : String) (ls : List Nat) (x1 : X) :
    ∃ i1, N d j Γ (ExprSpec.apps (.c n ls) [x1]) = .app (.const (trName n) (ls.map trLevel)) (N d i1 Γ x1) := by
  refine ⟨j + 1 + size (ExprSpec.apps (.c n ls) []), ?_⟩
  rw [show ExprSpec.apps (.c n ls) [x1] = .app (ExprSpec.apps (.c n ls) []) x1 from rfl,
    N_app_gen d j Γ n ls [] x1 (by simp)]
  rfl

theorem N_a2 (d : Name) (j : Nat) (Γ : List Sh) (n : String) (ls : List Nat) (x1 x2 : X) :
    ∃ i1 i2, N d j Γ (ExprSpec.apps (.c n ls) [x1, x2]) =
      .app (.app (.const (trName n) (ls.map trLevel)) (N d i1 Γ x1)) (N d i2 Γ x2) := by
  obtain ⟨i1, h1⟩ := N_a1 d (j + 1) Γ n ls x1
  refine ⟨i1, j + 1 + size (ExprSpec.apps (.c n ls) [x1]), ?_⟩
  rw [show ExprSpec.apps (.c n ls) [x1, x2] = .app (ExprSpec.apps (.c n ls) [x1]) x2 from rfl,
    N_app_gen d j Γ n ls [x1] x2 (by simp), h1]

theorem N_a3 (d : Name) (j : Nat) (Γ : List Sh) (n : String) (ls : List Nat) (x1 x2 x3 : X) :
    ∃ i1 i2 i3, N d j Γ (ExprSpec.apps (.c n ls) [x1, x2, x3]) =
      .app (.app (.app (.const (trName n) (ls.map trLevel)) (N d i1 Γ x1)) (N d i2 Γ x2)) (N d i3 Γ x3) := by
  obtain ⟨i1, i2, h1⟩ := N_a2 d (j + 1) Γ n ls x1 x2
  refine ⟨i1, i2, j + 1 + size (ExprSpec.apps (.c n ls) [x1, x2]), ?_⟩
  rw [show ExprSpec.apps (.c n ls) [x1, x2, x3] = .app (ExprSpec.apps (.c n ls) [x1, x2]) x3 from rfl,
    N_app_gen d j Γ n ls [x1, x2] x3 (by simp), h1]

theorem N_a4 (d : Name) (j : Nat) (Γ : List Sh) (n : String) (ls : List Nat) (x1 x2 x3 x4 : X) :
    ∃ i1 i2 i3 i4, N d j Γ (ExprSpec.apps (.c n ls) [x1, x2, x3, x4]) =
      .app (.app (.app (.app (.const (trName n) (ls.map trLevel)) (N d i1 Γ x1)) (N d i2 Γ x2)) (N d i3 Γ x3))
        (N d i4 Γ x4) := by
  obtain ⟨i1, i2, i3, h1⟩ := N_a3 d (j + 1) Γ n ls x1 x2 x3
  refine ⟨i1, i2, i3, j + 1 + size (ExprSpec.apps (.c n ls) [x1, x2, x3]), ?_⟩
  rw [show ExprSpec.apps (.c n ls) [x1, x2, x3, x4] = .app (ExprSpec.apps (.c n ls) [x1, x2, x3]) x4 from rfl,
    N_app_gen d j Γ n ls [x1, x2, x3] x4 (by simp), h1]

theorem decOf_lt {n : Nat} {a : Name} {ls : List Level} {A B na nb h x y : Expr}
    (hna : sc n na = true) (hnb : sc n nb = true) (hh : sc n h = true) :
    sc n (decOf (.app (.app (.app (.app (.const a ls) A) B) na) nb) (.app (.app h x) y)) = true := by
  simp [decOf, sc, hna, hnb, hh]

theorem decOf_eq {n : Nat} {a c : Name} {ls ls' : List Level} {Bo T I na nb tt nd : Expr}
    (hna : sc n na = true) (hnb : sc n nb = true) :
    sc n (decOf (.app (.app (.app (.const a ls) Bo) (.app (.app (.app (.app (.const c ls') T) I) na) nb)) tt) nd)
      = true := by
  unfold decOf
  split <;> (try split) <;> simp_all [sc]

theorem decHead_shape {d : X} {n : String} (h : decHead d = n) (hn : n ≠ "") :
    ∃ x y, d = ExprSpec.apps (.c n []) [x, y] := by
  unfold decHead at h
  generalize hsp : ExprSpec.spine d = sp at h
  have := spine_eq' hsp
  split at h
  · rename_i m x y z
    subst h
    exact ⟨y, z, this⟩
  · exact absurd h.symm hn

theorem sc_iteCond (sig : String → Option (List Sh × Sh)) (k : Nat)
    (ih : ∀ (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh),
      xsh sig k Γ x = some s → noNC x = true → sc Γ.length (N d i Γ x) = true)
    (d : Name) (Γ : List Sh) (c dd : X) (hc : iteCond (xsh sig k Γ) c dd = true) (hnc : noNC c = true) :
    ∀ j j', sc Γ.length (N d j Γ c) = true ∧ sc Γ.length (decOf (N d j Γ c) (N d j' Γ dd)) = true := by
  have ha := noNC_args hnc
  unfold iteCond at hc
  have hce := spine_eq' (rfl : ExprSpec.spine c = ExprSpec.spine c)
  generalize ExprSpec.spine c = sp at hc ha hce
  subst hce
  split at hc
  · rename_i _ ls T I a b
    simp only [decide_eq_true_eq] at hc
    dsimp only at ha hnc ⊢
    intro j j'
    obtain ⟨i1, i2, i3, i4, hN⟩ := N_a4 d j Γ "LT.lt" ls T I a b
    rw [hN]
    have haa : noNC a = true := ha a (by simp)
    have hbb : noNC b = true := ha b (by simp)
    have key : ∀ (hd : String) (xs : Sh), decHead dd = hd → hd ≠ "" → xsh sig k Γ a = some xs →
        xsh sig k Γ b = some xs →
        sc Γ.length (N d i1 Γ T) = true → sc Γ.length (N d i2 Γ I) = true →
        sc Γ.length (.app (.app (.app (.app (.const (trName "LT.lt") (ls.map trLevel)) (N d i1 Γ T)) (N d i2 Γ I))
          (N d i3 Γ a)) (N d i4 Γ b)) = true ∧
        sc Γ.length (decOf (.app (.app (.app (.app (.const (trName "LT.lt") (ls.map trLevel)) (N d i1 Γ T))
          (N d i2 Γ I)) (N d i3 Γ a)) (N d i4 Γ b)) (N d j' Γ dd)) = true := by
      intro hd xs h4 hne h5 h6 sT sI
      have sa := ih d i3 Γ a _ h5 haa
      have sb := ih d i4 Γ b _ h6 hbb
      obtain ⟨x, y, hdd⟩ := decHead_shape h4 hne
      subst hdd
      obtain ⟨k1, k2, hN2⟩ := N_a2 d j' Γ hd [] x y
      rw [hN2]
      refine ⟨by simp [sc, sT, sI, sa, sb], ?_⟩
      exact decOf_lt sa sb (by simp [sc])
    rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · subst h2 h3
      exact key _ _ h4 (by decide) h5 h6 (by simp [N, sc, ExprSpec.U]) (by simp [N, sc])
    · subst h2 h3
      exact key _ _ h4 (by decide) h5 h6 (by simp [N, sc]) (by simp [N, sc])
  · rename_i _ ls Bo q tt
    dsimp only at ha hnc ⊢
    have hq := noNC_args (ha q (by simp))
    have hqe := spine_eq' (rfl : ExprSpec.spine q = ExprSpec.spine q)
    generalize ExprSpec.spine q = sp2 at hc hqe hq
    subst hqe
    split at hc
    · rename_i _ ls' T I a b
      simp only [decide_eq_true_eq] at hc
      dsimp only at hq ⊢
      intro j j'
      obtain ⟨i1, i2, i3, hN⟩ := N_a3 d j Γ "Eq" ls Bo (ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b]) tt
      obtain ⟨m1, m2, m3, m4, hq4⟩ := N_a4 d i2 Γ "BEq.beq" ls' T I a b
      rw [hN, hq4]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      subst h2 h3
      have hab : ∃ s, xsh sig k Γ a = some s ∧ xsh sig k Γ b = some s := by
        rcases h6 with ⟨_, _, x, y⟩ | ⟨_, _, x, y⟩
        · exact ⟨_, x, y⟩
        · exact ⟨_, x, y⟩
      obtain ⟨s, hxa, hxb⟩ := hab
      have sa := ih d m3 Γ a _ hxa (hq a (by simp))
      have sb := ih d m4 Γ b _ hxb (hq b (by simp))
      have sTI : sc Γ.length (N d m1 Γ T) = true ∧ sc Γ.length (N d m2 Γ I) = true := by
        rcases h6 with ⟨hT, hI, _, _⟩ | ⟨hT, hI, _, _⟩ <;> subst hT hI
        · refine ⟨by simp [N, sc, ExprSpec.U], ?_⟩
          exact sc_N_apps d Γ _ "instBEqOfDecidableEq" [0] 2 _ rfl (.inl (by simp))
            (by intro x hx j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> simp [N, sc, ExprSpec.U]) m2
        · refine ⟨by simp [N, sc], ?_⟩
          exact sc_N_apps d Γ _ "instBEqOfDecidableEq" [0] 2 _ rfl (.inl (by simp))
            (by intro x hx j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> simp [N, sc]) m2
      have hq4' : sc Γ.length (.app (.app (.app (.app (.const (trName "BEq.beq") (ls'.map trLevel)) (N d m1 Γ T))
          (N d m2 Γ I)) (N d m3 Γ a)) (N d m4 Γ b)) = true := by
        simp [sc, sTI.1, sTI.2, sa, sb]
      subst h1
      refine ⟨?_, decOf_eq sa sb⟩
      have e1 : sc Γ.length (N d i1 Γ (.c "Bool" [])) = true := by simp [N, sc]
      have e3 : sc Γ.length (N d i3 Γ (.c "Bool.true" [])) = true := by simp [N, sc]
      simp only [sc, Bool.and_eq_true] at hq4' e1 e3 ⊢
      simp_all
    · cases hc
  · cases hc

theorem sc_N_key (sig : String → Option (List Sh × Sh)) (hsig : sig "ite" = none ∧ sig "Prod.casesOn" = none)
    (k : Nat) (ih : ∀ (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh),
      xsh sig k Γ x = some s → noNC x = true → sc Γ.length (N d i Γ x) = true)
    (d : Name) (Γ : List Sh) (e : X) (s : Sh) (hx : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) :
    ∀ i, sc Γ.length (N d i Γ e) = true := by
  have hh := noNC_spine hnc
  have ha := noNC_args hnc
  unfold xshApp at hx
  have he := spine_eq' (rfl : ExprSpec.spine e = ExprSpec.spine e)
  generalize ExprSpec.spine e = sp at hx hh ha he
  subst he
  split at hx
  case h_1 =>
    split at hx
    · rename_i hc
      intro j
      refine sc_N_apps d Γ _ _ _ 3 _ rfl (.inl (by simp)) ?_ j
      intro a ha j'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [hc.2.1] at ha
      rcases ha with rfl | rfl | rfl <;> simp [N, sc]
    · cases hx
  case h_2 =>
    split at hx
    · rename_i hc
      intro j
      refine sc_N_apps d Γ _ _ _ 3 _ rfl (.inl (by simp)) ?_ j
      intro a ha j'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [hc.2] at ha
      rcases ha with rfl | rfl | rfl <;> simp [N, sc]
    · cases hx
  case h_3 => 
    rename_i _ ls T c dd t f
    dsimp only at ha hnc ⊢
    split at hx
    · rename_i a b _ _
      split at hx
      · rename_i hc
        intro j
        have hcn : noNC c = true := ha c (by simp)
        obtain ⟨hc1, hc2⟩ := sc_iteCond sig k ih d Γ c dd hc.2.2.2.2 hcn
          (j + 4 + size (.app (.c "ite" ls) T)) (j + 3 + size (.app (.app (.c "ite" ls) T) c))
        have hT : sc Γ.length (tr T) = true := by
          rw [hc.2.2.1]; exact sc_mono (Nat.zero_le _) (sc_trS a)
        show sc _ (N d j Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f))
        simp only [N]
        rw [sc_apps_iff]
        refine ⟨by simp [sc], ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hT
        · exact hc1
        · exact hc2
        · exact (sc_apps_iff _ _ _).2 ⟨by simp [sc], sc_bvarsE _⟩
        · exact (sc_apps_iff _ _ _).2 ⟨by simp [sc], sc_bvarsE _⟩
      · cases hx
    · cases hx
  case h_4 =>
    rename_i _ ls A B a b
    dsimp only at ha hnc ⊢
    split at hx
    · rename_i sa sb hsa hsb
      split at hx
      · rename_i hc
        intro j
        refine sc_N_apps d Γ _ _ _ 4 _ rfl (.inl (by simp)) ?_ j
        intro x hx j'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hc.2.1]; exact sc_N_shTy d _ Γ sa j'
        · rw [hc.2.2.1]; exact sc_N_shTy d _ Γ sb j'
        · exact ih d j' Γ _ _ hsa (ha _ (by simp))
        · exact ih d j' Γ _ _ hsb (ha _ (by simp))
      · cases hx
    · cases hx
  case h_5 =>
    rename_i _ ls A B Mo v T1 T2 body
    dsimp only at ha hnc ⊢
    split at hx
    · rename_i l r hv
      intro j
      show sc _ (N d j Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body))))
      simp only [N]
      rw [sc_apps_iff]
      refine ⟨by simp [sc], ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact sc_bvarsE _ x hx
      · exact ih d _ Γ _ _ hv (ha _ (by simp))
    · cases hx
  case h_6 =>
    simp [noNC, outside] at hh
  case h_7 =>
    rename_i _ ls T
    split at hx
    · rename_i hc
      intro j
      refine sc_N_apps d Γ _ _ _ 1 _ rfl (.inl (by simp)) ?_ j
      intro x hx j'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx, hc.2]; simp [N, sc]
    · cases hx
  case h_8 n ls as _ _ _ _ _ _ _ =>
    have hn : n ∉ outside := by simpa [noNC] using hh
    dsimp only at ha hnc ⊢
    -- arguments of a successful call are typed
    have call : ∀ ps, as.mapM (xsh sig k Γ) = some ps → (n ≠ "Prod.casesOn" ∧ n ≠ "ite") →
        ∀ i, sc Γ.length (N d i Γ (ExprSpec.apps (.c n ls) as)) = true := by
      intro ps hm hne i
      refine sc_N_apps d Γ _ _ _ _ _ rfl (.inr hne) ?_ i
      intro x hx j
      obtain ⟨sx, hsx⟩ := mapM_some hm x hx
      exact ih d j Γ x sx hsx (ha x hx)
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i, j⟩ := q
      rw [hbi] at hx; dsimp only at hx
      have hne : n ≠ "Prod.casesOn" ∧ n ≠ "ite" :=
        ⟨fun h => by subst h; simp [binInst] at hbi, fun h => by subst h; simp [binInst] at hbi⟩
      rcases as with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨inst, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        (try (dsimp only at hx; cases hx; done))
      dsimp only at hx
      by_cases hc : ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = ExprSpec.apps (.c i [0]) [U, .c j []] ∧
          xsh sig k Γ a = some .uw ∧ xsh sig k Γ b = some .uw
      · intro j0
        refine sc_N_apps d Γ _ _ _ 6 _ rfl (.inr hne) ?_ j0
        intro x hx' j'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hc.2.1]; simp [N, sc, ExprSpec.U]
        · rw [hc.2.2.1]; simp [N, sc, ExprSpec.U]
        · rw [hc.2.2.2.1]; simp [N, sc, ExprSpec.U]
        · rw [hc.2.2.2.2.1]
          refine sc_N_apps d Γ _ _ _ 2 _ rfl (.inl (by simp)) ?_ j'
          intro y hy j''
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> simp [N, sc, ExprSpec.U]
        · exact ih d j' Γ _ _ hc.2.2.2.2.2.1 (ha _ (by simp))
        · exact ih d j' Γ _ _ hc.2.2.2.2.2.2 (ha _ (by simp))
      · rw [if_neg hc] at hx; cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      by_cases hl : ls = []
      · rw [if_pos hl] at hx
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hx; dsimp only at hx
          by_cases hm : as.mapM (xsh sig k Γ) = some ps
          · refine call ps hm ⟨?_, ?_⟩
            · rintro rfl; rw [hsig.2] at hs; cases hs
            · rintro rfl; rw [hsig.1] at hs; cases hs
          · rw [if_neg hm] at hx; cases hx
        | none =>
          rw [hs] at hx; dsimp only at hx
          cases hp : primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hx; dsimp only at hx
            by_cases hm : as.mapM (xsh sig k Γ) = some ps
            · have := primSig_names hp
              refine call ps hm ⟨?_, ?_⟩ <;> (intro h; subst h; simp at this)
            · rw [if_neg hm] at hx; cases hx
          | none => rw [hp] at hx; cases hx
      · rw [if_neg hl] at hx; cases hx
  case h_9 => cases hx

/-- **the normal form of a checked fragment term is scoped** (needs `sig` not to define `ite` / `Prod.casesOn`,
which `ProgSh.noRes` gives) -/
theorem sc_N (sig : String → Option (List Sh × Sh)) (hsig : sig "ite" = none ∧ sig "Prod.casesOn" = none) :
    ∀ (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) (s : Sh),
      xsh sig k Γ x = some s → noNC x = true → sc Γ.length (N d i Γ x) = true
  | 0, _, _, _, _, _, hx, _ => by simp [xsh] at hx
  | k + 1, d, i, Γ, .bv j, s, hx, _ => by
    simp only [xsh] at hx
    simp only [N, sc, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.1 hx).1
  | k + 1, d, i, Γ, .lt nd t v b, s, hx, hnc => by
    simp only [xsh] at hx
    split at hx
    · rename_i sv hv
      simp only [noNC, Bool.and_eq_true] at hnc
      simp only [N]
      rw [sc_apps_iff]
      refine ⟨by simp [sc], ?_⟩
      intro x hx'
      simp only [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx' | rfl
      · exact sc_bvarsE _ x hx'
      · exact sc_N sig hsig k d _ Γ v sv hv hnc.1.2
    · cases hx
  | k + 1, d, i, Γ, .c n ls, s, hx, hnc =>
    sc_N_key sig hsig k (sc_N sig hsig k) d Γ _ s (by simpa [xsh] using hx) hnc i
  | k + 1, d, i, Γ, .app f a, s, hx, hnc =>
    sc_N_key sig hsig k (sc_N sig hsig k) d Γ _ s (by simpa [xsh] using hx) hnc i
  | _ + 1, _, _, _, .lam _ _, _, hx, _ | _ + 1, _, _, _, .pi _ _, _, hx, _
  | _ + 1, _, _, _, .nat _, _, hx, _ => by simp [xsh] at hx
