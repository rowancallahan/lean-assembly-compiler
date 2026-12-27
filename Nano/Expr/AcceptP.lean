/- Nano/Expr/AcceptP: **what the compiler accepts has a Lean term** (`emitXs_of_accept`, `emitXs_of_compile`).

`nano_theorem` and its companions speak of a program only if `emitXs src = .ok o`.  Here: the compiler's acceptance alone implies that.  Together with them, a program that
compiles is covered.

The stages of `emitXs`, in its order: the lexer finds the token words the lexer's specification allows (`lexN_complete`); desugaring, parser and number rule are the
specification's own (`compiler_correctG` gives them); the emitter (`emitAll_some`, EmitSome); the names (`names_ok`: no def is named like something of the emitter's own
environment); `main`'s signature; the decision terms (`emitAllL_dd`, DdLow); the layout check. -/
import Nano.Expr.EmitSome
import Nano.Expr.DdLow
import Nano.Expr.Chk
import Nano.Main.Compile
import Nano.Main.ParCapBnd
namespace ExprSpec
open ParSpec NanoMain

/-! ## the lexer -/
theorem lexAcc_complete {l : List UInt8} {t : List UInt64} (h : LexSpec.Lexes l t) : ∀ (f : Nat) (acc : List UInt64), l.length < f →
    lexAcc f l acc = some (acc.reverse ++ t) := by
  induction h with
  | nil => intro f acc hf; cases f <;> simp [lexAcc]
  | @cons l e r t hs _ ih =>
    intro f acc hf
    cases l with
    | nil => cases hs
    | cons c l =>
      cases f with
      | zero => omega
      | succ f =>
        have := (step_len' _ _ _ hs).2
        simp only [lexAcc, hs, Option.bind_some]
        rw [ih f _ (by omega)]; simp

theorem lexS_complete {n : Nat} {s : List Nat} {l : List UInt8} {t : List UInt64} (h : LexSpec.LexesS n s l t) : ∀ (f : Nat), l.length + s.length < f →
    LexSpec.lexS n f s l = some t := by
  induction h with
  | nil => intro f hf; cases f with | zero => omega | succ f => simp [LexSpec.lexS]
  | @site i s l t hi _ ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      simp only [LexSpec.lexS, List.head?_cons, Option.any_some, hi, beq_self_eq_true, ite_true, List.tail_cons, ih f (by omega), Option.map_some]
  | @cons s l e r t hn hs _ ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have h0 : (s.head?.any fun i => i + l.length == n) = false := by
        cases h1 : s.head? with
        | none => rfl
        | some i => simpa using hn i h1
      cases l with
      | nil => cases hs
      | cons c l =>
        have := (step_len' _ _ _ hs).2
        simp only [LexSpec.lexS, h0, Bool.false_eq_true, ite_false, hs, Option.bind_some, ih f (by omega), Option.map_some]

theorem lexN_complete {x : List UInt8} {t : List UInt64} (h : LexSpec.LexesN x t) : lexN x = some t := by
  obtain ⟨t0, h0, h1⟩ := h
  have h2 : lexAll (x.length + 1) x = some t0 := by unfold lexAll; rw [lexAcc_complete h0 _ _ (by omega)]; rfl
  unfold lexN
  rw [h2, Option.bind_some]
  split at h1
  · rename_i hb; rw [ite_eq_left hb, h1]
  · rename_i hb; rw [ite_eq_right hb]
    have := LaySpec.sites_len x
    exact lexS_complete h1 _ (by omega)

/-! ## the names of defs, in the token list -/
/-- a name that a def may have: no prelude word, no root name of Lean, made of bytes, no dot -/
structure NameGood (n : List Nat) : Prop where
  byte : ∀ c ∈ n, c < 256
  dot : 46 ∉ n
  pre : n ∉ preW.map (·.map UInt8.toNat)
  root : n ∉ NameSpec.rootNames

theorem nmOK_good {nm : List UInt64} (h : NmND nm) (hr : nm.map UInt64.toNat ∉ NameSpec.rootNames) : NameGood (nm.map UInt64.toNat) := by
  refine ⟨fun c hc => ?_, fun hd => ?_, fun hp => ?_, hr⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc; exact h.1.2.1 u hu
  · obtain ⟨u, hu, e⟩ := List.mem_map.1 hd; exact h.2 u hu (UInt64.toNat_inj.1 e)
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 hp
    refine h.1.2.2 (List.mem_map.2 ⟨w, hw, ?_⟩)
    refine List.map_inj_right (f := UInt64.toNat) (fun a b h => UInt64.toNat_inj.1 h) |>.1 ?_
    rw [← e]; simp

/-- the def name that the ascription stage adds (`AscSpec.dsA`) -/
theorem nameGood_at : NameGood [64] := ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- the word after a `def` token -/
def DefsGood (toks : List Tok) : Prop := ∀ n post, (Tok.k 1 :: .id n :: post) <:+ toks → NameGood n

theorem nm_flat (nm r : List UInt64) : NameSpec.nm (nm.flatMap (fun c => [1, c]) ++ 0 :: r) = nm.map UInt64.toNat := by
  induction nm with
  | nil => rw [List.flatMap_nil, List.nil_append, NameSpec.nm_ne (by decide)]; rfl
  | cons c nm ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, NameSpec.nm_cons, ih]
theorem skip_flat (nm r : List UInt64) : NameSpec.skip (nm.flatMap (fun c => [1, c]) ++ 0 :: r) = r := by
  induction nm with
  | nil => rw [List.flatMap_nil, List.nil_append, NameSpec.skip_ne (by decide)]
  | cons c nm ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, NameSpec.skip_cons, ih]

theorem suffix_cons_cases {α : Type} {a : α} {l m : List α} (h : l <:+ a :: m) : l = a :: m ∨ l <:+ m := List.suffix_cons_iff.1 h

theorem defs_good {ts : List UInt64} {toks : List Tok} (h : TokD ts toks) : ∀ f, NameSpec.okT f ts = true → DefsGood toks := by
  induction h with
  | nil => intro f _ n post hs; have := hs.length_le; simp at this
  | @kw r toks t h5 h14 hok hr ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [NameSpec.okT, h5, h14, ite_false] at hf
      rcases suffix_cons_cases hs with h | h
      · simp only [List.cons.injEq, Tok.k.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have ht : t = 1 := UInt64.toNat_inj.1 h1.symm
        subst h2
        rw [ite_eq_left ht] at hf
        cases hr with
        | @id r' _ nm hne _ =>
          simp only [List.cons_append, NameSpec.dn, nm_flat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf
          exact nmOK_good hne hf.1
      · refine ih f ?_ n post h
        split at hf
        · split at hf
          · exact (Bool.and_eq_true_iff.1 hf).2
          · exact hf
        · exact hf
  | @num r toks bs hb _ _ ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [List.cons_append, NameSpec.okT, ite_true] at hf
      rw [List.drop_left' hb] at hf
      rcases suffix_cons_cases hs with h | h
      · cases h
      · exact ih f hf n post h
  | @id r toks nm hne _ ih =>
    intro f hf n post hs
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [List.cons_append, NameSpec.okT] at hf
      rw [ite_eq_right (by decide)] at hf
      simp only [ite_true, skip_flat] at hf
      rcases suffix_cons_cases hs with h | h
      · cases h
      · exact ih f hf n post h

/-! ## what the parser leaves is an end of what it got -/
theorem suf (f : Nat) :
    (HE (fun _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧ (HB (fun _ _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧ (HL (fun _ _ _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧
    (HA (fun _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧ (HC (fun _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧ (HG (fun _ _ _ ts _ _ r _ => r <:+ ts) f) ∧
    (HT (fun _ _ _ ts _ _ _ r _ => r <:+ ts) f) ∧ (HU (fun _ _ ts _ _ _ r _ => r <:+ ts) f) := by
  have c1 : ∀ {a : Tok} {l m : List Tok}, l <:+ m → l <:+ a :: m := fun h => h.trans (List.suffix_cons _ _)
  have c2 : ∀ {a : Tok} {l m : List Tok}, a :: l <:+ m → l <:+ m := fun h => (List.suffix_cons _ _).trans h
  refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor
  case E.let_ => intros; rename_i h1 h2; exact h2.trans (c2 (c1 (c1 (c1 h1))))
  case E.letp => intros; rename_i h1 h2; exact h2.trans (c2 (c1 (c1 (c1 (c1 (c1 (c1 (c1 h1))))))))
  case E.ite => intros; rename_i h1 h2 h3 h4; exact h4.trans (c2 (h3.trans (c2 (h2.trans (c2 (c1 h1))))))
  case E.bin => intros; assumption
  case B.op => intros; rename_i h1 h2 h3; exact h3.trans h2
  case B.one => intros; rename_i h1 h2; exact h2.trans h1
  case L.ret => intros; exact List.suffix_refl _
  case L.bin => intros; rename_i h1 h2; exact h2.trans (c1 h1)
  case A.prim => intros; rename_i h1; exact c1 h1
  case A.atom => intros; assumption
  case A.cont => intros; rename_i h1; exact c1 (c1 h1)
  case A.self => intros; rename_i h1; exact c1 (c1 h1)
  case A.call => intros; rename_i h1; exact c1 h1
  case C => intros; assumption
  case G.nil => intros; exact List.suffix_refl _
  case G.cons => intros; rename_i h1 h2; exact h2.trans h1
  case T.num => intros; exact c1 (List.suffix_refl _)
  case T.lnil => intros; exact c1 (c1 (List.suffix_refl _))
  case T.bnew => intros; exact c1 (List.suffix_refl _)
  case T.var => intros; exact c1 (List.suffix_refl _)
  case T.inp => intros; exact c1 (List.suffix_refl _)
  case T.const => intros; exact c1 (List.suffix_refl _)
  case T.paren => intros; rename_i h1; exact c1 (c2 h1)
  case T.tup => intros; rename_i h1 h2 h3; exact c1 (h3.trans h2)
  case U.last => intros; rename_i h1; exact c1 (c2 h1)
  case U.more => intros; rename_i h1 h2; exact c1 (h2.trans h1)

theorem suf1 {a : Tok} {l m : List Tok} (h : l <:+ m) : l <:+ a :: m := h.trans (List.suffix_cons _ _)
theorem suf2 {a : Tok} {l m : List Tok} (h : a :: l <:+ m) : l <:+ m := (List.suffix_cons _ _).trans h

theorem pTy_suf : ∀ (f : Nat), (∀ ts t r, pTyAtom f ts = some (t, r) → r <:+ ts) ∧ (∀ ts t r, pTy f ts = some (t, r) → r <:+ ts)
  | 0 => by constructor <;> intro ts t r h <;> simp [pTyAtom, pTy] at h
  | f + 1 => by
    obtain ⟨ia, it⟩ := pTy_suf f
    constructor
    · intro ts t r h
      unfold pTyAtom at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact List.suffix_cons _ _
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact List.suffix_cons _ _
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact List.suffix_cons _ _
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact suf1 (List.suffix_cons _ _)
      · rename_i hf; cases hf
        obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact suf1 (suf2 (it _ _ _ h1))
        · cases h
      · cases h
    · intro ts t r h
      simp only [pTy] at h
      obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact (it _ _ _ h2).trans (suf2 (ia _ _ _ h1))
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ia _ _ _ h1

theorem pArrows_suf : ∀ (f : Nat) (ts : List Tok) l r, pArrows f ts = some (l, r) → r <:+ ts
  | 0, _, _, _, h => by simp [pArrows] at h
  | f + 1, ts, l, r, h => by
    simp only [pArrows] at h
    obtain ⟨⟨t1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (pArrows_suf f _ _ _ h2).trans (suf2 ((pTy_suf f).2 _ _ _ h1))
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact (pTy_suf f).2 _ _ _ h1

theorem armPat_suf (n : Nat) : ∀ (k : Nat) (ts : List Tok) l r, ts.length ≤ k → armPat n ts = some (l, r) → r <:+ ts
  | 0, [], _, _, _, h => by simp [armPat] at h
  | k + 1, ts, l, r, hk, h => by
    unfold armPat at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact List.suffix_cons _ _
    · obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact suf1 (suf1 (armPat_suf n k _ _ _ (by simp at hk; omega) h2))
    · cases h

theorem ids_suf : ∀ (ts : List Tok) l r, pBinders.ids ts = some (l, r) → r <:+ ts
  | .id a :: ts, l, r, h => by
    simp only [pBinders.ids] at h
    obtain ⟨⟨t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact suf1 (ids_suf _ _ _ h2)
  | [], _, _, h => by simp [pBinders.ids] at h; rw [h.2]; exact List.suffix_refl _
  | .k _ :: _, _, _, h => by simp [pBinders.ids] at h; rw [h.2]; exact List.suffix_refl _
  | .num _ :: _, _, _, h => by simp [pBinders.ids] at h; rw [h.2]; exact List.suffix_refl _

theorem pBinders_suf : ∀ (f : Nat) (b : Bool) (ts : List Tok) l r, pBinders f b ts = some (l, r) → r <:+ ts
  | 0, _, _, _, _, h => by simp [pBinders] at h
  | f + 1, b, ts, l, r, h => by
    unfold pBinders at h
    split at h
    · cases h
    · rename_i hf; cases hf
      obtain ⟨⟨ns, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      split at h
      · obtain ⟨⟨t, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
        have s1 := suf2 (ids_suf _ _ _ h1); have s3 := (pTy_suf _).2 _ _ _ h3
        simp only at h
        split at h
        · obtain ⟨⟨g, r5⟩, h5, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact suf1 (((pBinders_suf f _ _ _ _ h5).trans (suf2 s3)).trans s1)
        · obtain ⟨⟨g, r5⟩, h5, h⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          exact suf1 (((pBinders_suf f _ _ _ _ h5).trans (suf2 s3)).trans s1)
        · cases h
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact List.suffix_refl _

theorem pDef_suf {fuel : Nat} {defs : List DefI} {ts : List Tok} {di : DefI} {da : DefA} {r : List Tok} (h : pDef fuel defs ts = some (di, da, r)) :
    (∃ post, ts = .k 1 :: .id di.name :: post) ∧ r <:+ ts := by
  have hE := (suf fuel).1
  unfold pDef at h
  split at h
  · rename_i name ts0
    split at h
    · cases h
    split at h
    · rename_i r0
      obtain ⟨⟨tys, r1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
      have s1 := pArrows_suf _ _ _ _ ha
      simp only at h
      split at h
      · split at h
        · cases h
        · split at h
          · obtain ⟨⟨zn, r3⟩, hz, h⟩ := Option.bind_eq_some_iff.1 h
            have s2 := armPat_suf _ _ _ _ _ (Nat.le_refl _) hz
            simp only at h
            split at h
            · cases h
            · obtain ⟨envZ, hZ, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨⟨z, tz, r4, nx1⟩, hpz, h⟩ := Option.bind_eq_some_iff.1 h
              have s3 := hE _ _ _ _ _ _ _ _ hpz
              simp only at h
              split at h
              · cases h
              · split at h
                · obtain ⟨⟨sn, r6⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
                  have s4 := armPat_suf _ _ _ _ _ (Nat.le_refl _) hs
                  simp only at h
                  split at h
                  · cases h
                  · obtain ⟨envS, hS, h⟩ := Option.bind_eq_some_iff.1 h
                    obtain ⟨⟨sb, ts', r7, nx2⟩, hps, h⟩ := Option.bind_eq_some_iff.1 h
                    have s5 := hE _ _ _ _ _ _ _ _ hps
                    simp only at h
                    split at h
                    · split at h
                      · cases h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, -, rfl⟩ := h
                      refine ⟨⟨_, rfl⟩, ?_⟩
                      exact suf1 (suf1 (suf1 (suf1 (suf1 ((s5.trans (s4.trans (suf2 (suf2 (suf2 (suf2 s3)))))).trans (s2.trans (suf2 (suf2 s1))))))))
                    · cases h
                · cases h
          · cases h
      · cases h
    · obtain ⟨⟨groups, r1⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
      have s1 := pBinders_suf _ _ _ _ _ hb
      simp only at h
      split at h
      · obtain ⟨⟨resT, r3⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
        have s2 := (pTy_suf _).2 _ _ _ ht
        simp only at h
        split at h
        · split at h
          · cases h
          · obtain ⟨⟨b, tb, r5, nx⟩, hpe, h⟩ := Option.bind_eq_some_iff.1 h
            have s3 := hE _ _ _ _ _ _ _ _ hpe
            simp only at h
            split at h
            · cases h
            · split at h
              · cases h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              exact ⟨⟨_, rfl⟩, suf1 (suf1 ((s3.trans (suf2 s2)).trans (suf2 s1)))⟩
        · cases h
      · cases h
  · cases h

theorem pDefs_names (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) (ds : List DefI) (as : List DefA), pDefs fuel f defs ts = some (ds, as) →
    ∀ d ∈ ds, d ∈ defs ∨ ∃ post, (.k 1 :: .id d.name :: post) <:+ ts
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | f + 1, defs, [], ds, as, h => by simp only [pDefs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; intro d hd; exact .inl hd
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    obtain ⟨⟨di, da, r⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ds', as'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨post, h1⟩, h2⟩ := pDef_suf hd
    intro d hm
    rcases pDefs_names fuel f _ r ds' as' hr d hm with h3 | ⟨post', h3⟩
    · rcases List.mem_append.1 h3 with h3 | h3
      · exact .inl h3
      · simp only [List.mem_singleton] at h3; subst h3
        exact .inr ⟨post, by rw [h1]; exact List.suffix_refl _⟩
    · exact .inr ⟨post', h3.trans h2⟩

/-! ## names as strings -/
theorem char_val {a : Nat} (h : a < 256) : (Char.ofNat a).toNat = a := (by decide +kernel : ∀ a < 256, (Char.ofNat a).toNat = a) a h
theorem ofNat_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Char.ofNat a = Char.ofNat b) : a = b := by
  have h1 := char_val ha
  have h2 := char_val hb
  rw [← h1, ← h2, h]

theorem nameS_inj {m n : List Nat} (hm : ∀ c ∈ m, c < 256) (hn : ∀ c ∈ n, c < 256) (h : nameS m = nameS n) : m = n := by
  have h1 : m.map Char.ofNat = n.map Char.ofNat := String.ofList_injective h
  induction m generalizing n with
  | nil => cases n <;> simp_all
  | cons a m ih =>
    cases n with
    | nil => simp at h1
    | cons b n =>
      simp only [List.map_cons, List.cons.injEq] at h1
      rw [ofNat_inj (hm a (by simp)) (hn b (by simp)) h1.1, ih (fun c hc => hm c (by simp [hc])) (fun c hc => hn c (by simp [hc])) (congrArg String.ofList h1.2) h1.2]

/-- the letters of a string -/
def lettersOf (s : String) : List Nat := s.toList.map Char.toNat
theorem name_eq {n : List Nat} (hn : ∀ c ∈ n, c < 256) {s : String} (h : nameS n = s) : n = lettersOf s := by
  subst h
  simp only [lettersOf, nameS, String.toList_ofList, List.map_map]
  conv => lhs; rw [← List.map_id n]
  refine List.map_congr_left fun c hc => ?_
  exact (char_val (hn c hc)).symm

def fixedNames : List String := ["ite", "rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush",
    "Nat", "instOfNatNat", "cond", "instHMod", "instHAdd", "instAddNat", "outParam", "instHMul", "instMulUInt64", "instAddUInt64", "instMulNat", "instHSub", "instSubUInt64", "List", "UInt8", "UInt64", "Bool", "instHAndOfAndOp", "instAndOpUInt64", "instHOrOfOrOp", "instOrOpUInt64", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64", "instHShiftRightOfShiftRight", "instShiftRightUInt64", "instHDiv",
    "instHXorOfXorOp", "instXorOpUInt64", "instDivUInt64", "instModUInt64", "Eq", "DecidableEq", "instBEqOfDecidableEq", "instDecidableEqUInt64", "instDecidableEqNat", "Prod", "instLTNat", "instLTUInt64", "Buf", "bgetN", "bsetN", "instHAppendOfAppend", "instDecidableEqBool"]

/-- every name the emitter keeps for itself is a prelude word, a listed name, or has a dot -/
theorem fixed_bad : ∀ s ∈ fixedNames ++ fragNames, 46 ∈ lettersOf s ∨ lettersOf s ∈ preW.map (·.map UInt8.toNat) ∨ lettersOf s ∈ NameSpec.rootNames := by decide +kernel

theorem NameGood.fixed {n : List Nat} (h : NameGood n) : nameS n ∉ fixedNames ++ fragNames := by
  intro hm
  have := name_eq h.byte (s := nameS n) rfl
  rcases fixed_bad _ hm with h1 | h1 | h1 <;> rw [← this] at h1
  · exact h.dot h1
  · exact h.pre h1
  · exact h.root h1

theorem NameGood.ok {n : List Nat} (h : NameGood n) : reserved (nameS n) = false := by
  have h1 := h.fixed
  rw [List.mem_append, not_or] at h1
  unfold reserved
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, decide_eq_false h1.1⟩
  rw [List.any_eq_false]
  intro c hc
  simp only [nameS, String.toList_ofList, List.mem_map] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  simp only [beq_iff_eq]
  intro e
  exact h.dot (by rw [← ofNat_inj (h.byte a ha) (by decide : 46 < 256) (e.trans (by decide))]; exact ha)

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.2 (fun b hb => by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; rintro rfl; exact h.1 hb), eraseDups_nodup h.2]

theorem nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) → l.Nodup → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hg, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map (fun x hx y hy => hg x (by simp [hx]) y (by simp [hy])) h.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    rw [hg b (by simp [hb]) a (by simp) e] at hb; exact h.1 hb

/-- no two defs have the same name -/
theorem PSh.nodup {ds : List DefI} : ∀ {i as st bs}, PSh ds i as st bs → (((ds.drop i).take as.length).map fun d => d.name).Nodup := by
  intro i as st bs h
  induction h with
  | nil => simp
  | @cons i da as st b st' bs di hi hid ha hs hw hn hnt hP ih =>
    obtain ⟨hil, he⟩ := List.getElem?_eq_some_iff.1 hi
    rw [List.drop_eq_getElem_cons hil, he]
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    -- a later def with this name would have been refused
    have key : ∀ {k as st bs}, PSh ds k as st bs → i < k → ∀ e ∈ (ds.drop k).take as.length, e.name ≠ di.name := by
      intro k as st bs hP
      induction hP with
      | nil => intro _ e he; simp at he
      | @cons k da as st b st' bs dk hk _ _ _ _ hnk _ _ ih2 =>
        intro hik e hem
        obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.1 hk
        rw [List.drop_eq_getElem_cons hkl, hke] at hem
        simp only [List.length_cons, List.take_succ_cons, List.mem_cons] at hem
        rcases hem with rfl | hem
        · intro hnn
          exact findDef_none hnk di (List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt hik]; exact hi)) hnn.symm
        · exact ih2 (by omega) e hem
    intro hm
    obtain ⟨e, he1, he2⟩ := List.mem_map.1 hm
    exact key hP (by omega) e he1 he2

/-! ## the theorem -/
/-- a program that the reference front end reads up to the number rule, with Lean's layout, passes the rest of `emitXs`, if the names are as asked: every name is
made of bytes and is no prelude word (`TokL`), and a def's name also has no dot and is no root name of Lean (`DefsGood`) -/
theorem emitXs_of_toks {x : List UInt8} {ts : List UInt64} {toks : List Tok} {p : List DefA} (hl : DsSpec.LexesD x ts) (hT : TokL ts toks) (hgood : DefsGood toks)
    (hp : ParsesProgram ts p) (hn : NumSpec.numOkP p = true) (hy : LaySpec.layOk x = true) : ∃ o, emitXs x = .ok o := by
  obtain ⟨t0, h0, hd⟩ := hl
  have hL := lexN_complete h0
  have htk := tokens_of hT
  unfold ParsesProgram refParse at hp
  rw [htk, Option.bind_some] at hp
  simp only at hp
  obtain ⟨⟨ds, as⟩, hpd, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  have hm : ∃ dl, ds.getLast? = some dl ∧ isMain dl = true ∧ as = p := by
    split at hp
    · split at hp
      · cases hp; exact ⟨_, ‹_›, ‹_›, rfl⟩
      · cases hp
    · cases hp
  obtain ⟨dl, hlast, hmain, rfl⟩ := hm
  -- the names
  have hng : ∀ d ∈ ds, NameGood d.name := by
    intro d hd
    rcases pDefs_names _ _ _ _ _ _ hpd d hd with h | ⟨post, h⟩
    · simp at h
    · exact hgood _ _ h
  have hinj : Inj ds := fun j k d e h1 h2 h3 => nameS_inj (hng d (List.mem_of_getElem? h1)).byte (hng e (List.mem_of_getElem? h2)).byte h3
  obtain ⟨o, he, hom⟩ := emitAll_some hpd hn hinj
  obtain ⟨bs, ⟨nw, hnw, hlen2⟩, hP⟩ := pDefs_shape _ _ _ _ _ _ hpd
  rw [List.nil_append] at hnw; subst hnw
  have hnd : (o.map (·.1)).Nodup := by
    rw [hom]
    have h1 : (ds.map (·.name)).Nodup := by have := hP.nodup; simpa [← hlen2] using this
    have h2 : ds.map (fun d => nameS d.name) = (ds.map (·.name)).map nameS := by simp
    rw [h2]
    refine nodup_map ?_ h1
    intro a ha b hb e
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha; obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hb
    exact nameS_inj (hng d hd).byte (hng d' hd').byte e
  have hdup : (o.map (·.1)).eraseDups.length = (o.map (·.1)).length := by rw [eraseDups_nodup hnd]
  have hmem : ∀ n ∈ o.map (·.1), ∃ d ∈ ds, n = nameS d.name := by
    intro n hn; rw [hom] at hn; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn; exact ⟨d, hd, rfl⟩
  have hres : (o.map (·.1)).any reserved = false := by
    rw [List.any_eq_false]; intro n hn; obtain ⟨d, hd, rfl⟩ := hmem n hn; rw [(hng d hd).ok]; simp
  have hfn : namesB o = true := by
    unfold namesB; rw [List.all_eq_true]; intro n hn; obtain ⟨d, hd, rfl⟩ := hmem n hn
    have := (hng d hd).fixed
    rw [List.mem_append, not_or] at this
    simpa using this.2
  -- `main`
  have hsig : (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) = some ([109], [.inp], .ls) := by
    obtain ⟨nw', hnw', _, _, hls⟩ := pDefs_ok _ _ _ _ _ _ hpd
    rw [List.nil_append] at hnw'; subst hnw'
    rw [← hlen2, ← List.getLast?_eq_getElem?, hlast]
    simp only [isMain, Bool.and_eq_true, beq_iff_eq] at hmain
    simp only [Option.map_some, hmain.1.1, hmain.1.2, hls dl (List.mem_of_getLast? hlast) hmain.2]
  have hdd : (o.all fun e => ddAllB e.2.2) = true := by
    refine emitAllL_dd (fun d hd h => ?_) _ _ _ _ _ he
    exact (hng d hd).fixed (by rw [h]; decide)
  refine ⟨o, ?_⟩
  unfold emitXs
  simp only [hL, hd, htk, hpd, hlast, hmain, hn, he, hdup, hres, hfn, hsig, hdd, hy]
  simp
  rfl

/-- the same: the stages before the parser give such names -/
theorem emitXs_of_parse {x : List UInt8} {ts : List UInt64} {p : List DefA} (hl : DsSpec.LexesD x ts) (hp : ParsesProgram ts p)
    (hn : NumSpec.numOkP p = true) (hy : LaySpec.layOk x = true) : ∃ o, emitXs x = .ok o := by
  obtain ⟨t0, h0, hd⟩ := id hl
  obtain ⟨⟨toks, hT⟩, -⟩ := DsSpec.ds_tokWF (lexesN_tokWF h0) hd
  have hkeep : NameSpec.namesOk ts = true := by
    obtain ⟨c0, h, hk⟩ := Option.bind_eq_some_iff.1 (show (((PropSpec.props t0).bind DsSpec.dsN).bind AscSpec.dsA).bind NameSpec.keep = some ts from hd)
    unfold NameSpec.keep at hk; split at hk
    · cases hk; assumption
    · cases hk
  exact emitXs_of_toks hl (hT.mono fun _ h => h.1) (defs_good hT _ hkeep) hp hn hy

/-- **what the compiler accepts has a Lean term**: if nano makes code for a text of at most 1 MiB, the reference front end reads it, so the main theorem speaks of it -/
theorem emitXs_of_accept (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : NanoMain.mC x ≠ []) : ∃ o, emitXs x = .ok o := by
  obtain ⟨ts, p, hl, hp, hn, -, -⟩ := compiler_correctG bndStage (fun _ _ hp hts => (Templates.parsed_bnd hp hts).2) (fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) x hx h
  exact emitXs_of_parse hl hp hn (LaySpec.l10_sound x (by omega) (mC_ne h).1)

/-- the same from the compiler as a function -/
theorem emitXs_of_compile {s : SrcC} {code : Proven.Top.Alloc.CompiledA} (h : compileC s = some code) : ∃ o, emitXs s.text = .ok o := by
  unfold compileC at h
  split at h
  · rename_i hc; exact emitXs_of_accept _ hc.2 hc.1
  · cases h

end ExprSpec
