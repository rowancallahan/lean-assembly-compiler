/- Bridge.GenR: the general theorem's semantic invariant over the λ-lifted form (DENOTES_GENERAL §5.2–5.4, §6).

`R vs e r`: the emitted term `e`, with the values `vs` substituted into its normal form `N`, denotes what the value
`r`'s encoding denotes (`Same`), whenever `e` passes the shape check and its aux equations are stored.  A
`Nat.casesOn` node (only at a fuel loop's top) instead carries its branch's fact, so the call case can use the
loop's `n.zero`/`n.succ` equation.  `ev_R`: every evaluation satisfies `R`, given the per-rule lemmas `Cases`.
`general`: the end-to-end statement for any emitted program, from `Cases` and the stream facts. -/
import Bridge.GenNorm

namespace Bridge.GenR
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)
open Bridge.Real.NanoLDen (litC u64ofC)

universe w
variable {V : Type w} [SetTheory V]

/-- the closed encoding of a nano value (buffers: the prelude's choice `encB`) -/
def encV (encB : List UInt64 → Expr) : ExprSpec.V → Expr
  | .w x => u64ofC (litC x.toNat)
  | .n k => litC k
  | .l bs => encL bs
  | .b ws => encB ws
  | .p a b => apps (.const (nm2 "Prod" "mk") [.zero, .zero]) [trS (valSh a), trS (valSh b), encV encB a, encV encB b]

/-- pointwise relation of two lists -/
inductive Pw {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Pw r [] []
  | cons {a b as bs} : r a b → Pw r as bs → Pw r (a :: as) (b :: bs)

section
variable {env : Env} (M : Model V env) (φ : LevelParam → Nat) (encB : List UInt64 → Expr)
  (o : List (String × X × X)) (kf : Nat) (thms : List Thm)

/-- the constants outside the proved fragment (so far): `Nat.casesOn` (only at a fuel loop's top, handled at the
def level), and `ite`, pairs and the primitives (their `Cases` fields are not proved yet) -/
def outside : List String :=
  ["Nat.casesOn"]

/-- in the fragment: none of `outside` anywhere -/
def noNC : X → Bool
  | .c n _ => !(outside.contains n)
  | .app f a => noNC f && noNC a
  | .lt _ t v b => noNC t && noNC v && noNC b
  | .lam t b => noNC t && noNC b
  | .pi t b => noNC t && noNC b
  | _ => true

/-! ## flat shapes (the values the fragment computes; their encodings are typed by the prelude) -/

def SigFlat (sig : String → Option (List Sh × Sh)) : Prop :=
  ∀ n ps res, sig n = some (ps, res) → (∀ p ∈ ps, flatSh p = true) ∧ flatSh res = true

theorem noNC_spine : ∀ {e : X}, noNC e = true → noNC (ExprSpec.spine e).1 = true
  | .app f a, h => by
    simp only [noNC, Bool.and_eq_true] at h
    have := noNC_spine h.1
    simpa [ExprSpec.spine] using this
  | .bv _, h | .c _ _, h | .nat _, h | .lam _ _, h | .pi _ _, h | .lt _ _ _ _, h => by simpa [ExprSpec.spine] using h

theorem primSig_flat {n : String} {ps : List Sh} {res : Sh} (h : Bridge.Real.VType.primSig n = some (ps, res))
    (hn : n ∉ outside) : flatSh res = true := by
  unfold Bridge.Real.VType.primSig at h
  split at h <;> (try cases h) <;> simp_all [outside, flatSh, baseSh]

theorem noNC_args : ∀ {e : X}, noNC e = true → ∀ a ∈ (ExprSpec.spine e).2, noNC a = true
  | .app f a, h, x, hx => by
    simp only [noNC, Bool.and_eq_true] at h
    simp only [ExprSpec.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact noNC_args h.1 x hx
    · exact h.2
  | .bv _, _, _, hx | .c _ _, _, _, hx | .nat _, _, _, hx | .lam _ _, _, _, hx | .pi _ _, _, _, hx
  | .lt _ _ _ _, _, _, hx => by simp [ExprSpec.spine] at hx

theorem xshApp_flat {sig : String → Option (List Sh × Sh)} (hsig : SigFlat sig) {rec : List Sh → X → Option Sh}
    {Γ : List Sh} {e : X} {s : Sh} (hΓ : ∀ g ∈ Γ, flatSh g = true)
    (hrec : ∀ Γ' e' s', (∀ g ∈ Γ', flatSh g = true) → noNC e' = true → rec Γ' e' = some s' → flatSh s' = true)
    (hnc : noNC e = true) (hx : xshApp sig rec Γ e = some s) : flatSh s = true := by
  have hh := noNC_spine hnc
  have ha := noNC_args hnc
  unfold xshApp at hx
  generalize ExprSpec.spine e = sp at hx hh ha
  split at hx
  case h_8 n ls as _ _ _ _ _ _ _ =>
    have hn : n ∉ outside := by simpa [noNC] using hh
    cases hbi : binInst n with
    | some q =>
      rw [hbi] at hx; dsimp only at hx
      split at hx
      · split at hx
        · rename_i ho
          split at hx
          · cases hx; rcases opSh_cases ho with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
          · cases hx
        · cases hx
      · cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      split at hx
      · cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hx; dsimp only at hx
          split at hx
          · cases hx; exact (hsig n _ _ hs).2
          · cases hx
        | none =>
          rw [hs] at hx; dsimp only at hx
          cases hp : Bridge.Real.VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hx; dsimp only at hx
            split at hx
            · cases hx; exact primSig_flat hp hn
            · cases hx
          | none => rw [hp] at hx; cases hx
      · cases hx
  all_goals (try dsimp only at hx hh) <;> (try simp [noNC, outside] at hh)
  all_goals first
    | (cases hx; done)
    | (split at hx
       · cases hx; rfl
       · cases hx
       done)
    | (split at hx
       · split at hx
         · rename_i hc; cases hx; exact hc.2.2.2.1
         · cases hx
       · cases hx
       done)
    | (split at hx
       · split at hx
         · rename_i hc; cases hx; simp [flatSh, hc.2.2.2.1, hc.2.2.2.2]
         · cases hx
       · cases hx
       done)
    | (split at hx
       · rename_i l r hv
         split at hx
         · have hp := hrec _ _ _ hΓ (ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             List.mem_cons_self)))) hv
           have hb : flatSh l = true ∧ flatSh r = true := by simpa [flatSh] using hp
           have hl := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_cons_of_mem _ List.mem_cons_self))))
           simp only [noNC, Bool.and_eq_true] at hl
           exact hrec _ _ _ (List.forall_mem_cons.2 ⟨hb.2, List.forall_mem_cons.2 ⟨hb.1, hΓ⟩⟩)
             hl.2.2 hx
         · cases hx
       · cases hx
       done)

/-- a checked fragment term has a flat shape -/
theorem xsh_flat {sig : String → Option (List Sh × Sh)} (hsig : SigFlat sig) :
    ∀ {k : Nat} {Γ : List Sh} {e : X} {s : Sh}, (∀ g ∈ Γ, flatSh g = true) → noNC e = true →
      xsh sig k Γ e = some s → flatSh s = true
  | 0, _, _, _, _, _, hx => by simp [xsh] at hx
  | k + 1, Γ, .bv i, s, hΓ, _, hx => hΓ s (List.mem_of_getElem? hx)
  | k + 1, Γ, .lt _ t v b, s, hΓ, hnc, hx => by
    simp only [noNC, Bool.and_eq_true] at hnc
    simp only [xsh] at hx
    split at hx
    · rename_i sv hv
      split at hx
      · have hf := xsh_flat hsig hΓ hnc.1.2 hv
        exact xsh_flat hsig (List.forall_mem_cons.2 ⟨hf, hΓ⟩) hnc.2 hx
      · cases hx
    · cases hx
  | k + 1, Γ, .c n ls, s, hΓ, hnc, hx => by
    simp only [xsh] at hx; exact xshApp_flat hsig hΓ (fun _ _ _ h1 h2 h3 => xsh_flat hsig h1 h2 h3) hnc hx
  | k + 1, Γ, .app f a, s, hΓ, hnc, hx => by
    simp only [xsh] at hx; exact xshApp_flat hsig hΓ (fun _ _ _ h1 h2 h3 => xsh_flat hsig h1 h2 h3) hnc hx
  | k + 1, Γ, .lam _ _, s, _, _, hx | k + 1, Γ, .pi _ _, s, _, _, hx | k + 1, Γ, .nat _, s, _, _, hx => by
    simp [xsh] at hx

/-- a term denotes what a value's encoding denotes -/
def Same (t : Expr) (r : ExprSpec.V) : Prop :=
  ∀ ρ : BVarIdx → V, ∃ X, Denotes M.cval env φ ρ t X ∧ Denotes M.cval env φ ρ (encV encB r) X

/-- **the invariant** -/
def R : List ExprSpec.V → X → ExprSpec.V → Prop
  | vs, .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv fi)) z) (.lam _ s), r =>
    (vs[fi]? = some (.n 0) ∧ R vs z r) ∨ (∃ k, vs[fi]? = some (.n (k + 1)) ∧ R (.n k :: vs) s r)
  | vs, e, r => (∀ v ∈ vs, flatSh (valSh v) = true) → ∀ sh, noNC e = true → xsh (sigOf o) kf (vs.map valSh) e = some sh →
      ∀ (d : Name) (i : Nat), (∀ t ∈ auxEqs (sigOf o) kf d i (vs.map valSh) e, t ∈ thms) →
      Same M φ encB (substB (vs.map (encV encB)) (N d i (vs.map valSh) e)) r

/-- a condition's operands satisfy `R`, and the Boolean is the comparison of their values -/
def RB (vs : List ExprSpec.V) (c : X) (bb : Bool) : Prop :=
  (∃ ls T I a b x y, c = ExprSpec.apps (.c "LT.lt" ls) [T, I, a, b] ∧
      Ev (progOf o) vs a (.w x) ∧ Ev (progOf o) vs b (.w y) ∧
      R M φ encB o kf thms vs a (.w x) ∧ R M φ encB o kf thms vs b (.w y) ∧ bb = decide (x < y)) ∨
  (∃ ls T I a b x y, c = ExprSpec.apps (.c "LT.lt" ls) [T, I, a, b] ∧
      Ev (progOf o) vs a (.n x) ∧ Ev (progOf o) vs b (.n y) ∧
      R M φ encB o kf thms vs a (.n x) ∧ R M φ encB o kf thms vs b (.n y) ∧ bb = decide (x < y)) ∨
  (∃ ls ls' B T I a b tr x y, c = ExprSpec.apps (.c "Eq" ls) [B, ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b], tr] ∧
      Ev (progOf o) vs a (.w x) ∧ Ev (progOf o) vs b (.w y) ∧
      R M φ encB o kf thms vs a (.w x) ∧ R M φ encB o kf thms vs b (.w y) ∧ bb = (x == y)) ∨
  (∃ ls ls' B T I a b tr x y, c = ExprSpec.apps (.c "Eq" ls) [B, ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b], tr] ∧
      Ev (progOf o) vs a (.n x) ∧ Ev (progOf o) vs b (.n y) ∧
      R M φ encB o kf thms vs a (.n x) ∧ R M φ encB o kf thms vs b (.n y) ∧ bb = (x == y))

local notation "R'" => R M φ encB o kf thms
local notation "RB'" => RB M φ encB o kf thms
local notation "P" => progOf o

/-- **the per-rule lemmas** (each `Ev` rule's step; the structural ones are proved in `GenCases`) -/
structure Cases : Prop where
  bv {vs i v} : vs[i]? = some v → R' vs (.bv i) v
  lt {vs nd t v b a r} : Ev P vs v a → R' vs v a → R' (a :: vs) b r → R' vs (.lt nd t v b) r
  litU {vs ls k i} : R' vs (ExprSpec.apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (.w (UInt64.ofNat k))
  litN {vs ls k i} : R' vs (ExprSpec.apps (.c "OfNat.ofNat" ls) [.c "Nat" [], .nat k, i]) (.n k)
  bin {vs n ls t1 t2 t3 i a b x y z} : binV n x y = some z → Ev P vs a (.w x) → R' vs a (.w x) → R' vs b (.w y) →
    R' vs (ExprSpec.apps (.c n ls) [t1, t2, t3, i, a, b]) (.w z)
  binN {vs n ls t1 t2 t3 i a b x y z} : binNV n x y = some z → Ev P vs a (.n x) → R' vs a (.n x) → R' vs b (.n y) →
    R' vs (ExprSpec.apps (.c n ls) [t1, t2, t3, i, a, b]) (.n z)
  iteT {vs ls T c d t e r} : EvB P vs c true → RB' vs c true → R' vs t r → R' vs (ExprSpec.apps (.c "ite" ls) [T, c, d, t, e]) r
  iteF {vs ls T c d t e r} : EvB P vs c false → RB' vs c false → R' vs e r → R' vs (ExprSpec.apps (.c "ite" ls) [T, c, d, t, e]) r
  pmk {vs ls A B a b x y} : Ev P vs a x → Ev P vs b y → R' vs a x → R' vs b y → R' vs (ExprSpec.apps (.c "Prod.mk" ls) [A, B, a, b]) (.p x y)
  cases {vs ls A B M v T1 T2 body x y r} : Ev P vs v (.p x y) → R' vs v (.p x y) → R' (y :: x :: vs) body r →
    R' vs (ExprSpec.apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)]) r
  natZ {vs ls M d z T s r} : Ev P vs d (.n 0) → R' vs z r →
    R' vs (ExprSpec.apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r
  natS {vs ls M d z T s k r} : Ev P vs d (.n (k + 1)) → R' (.n k :: vs) s r →
    R' vs (ExprSpec.apps (.c "Nat.casesOn" ls) [M, d, z, .lam T s]) r
  nil {vs ls T} : R' vs (.app (.c "List.nil" ls) T) (.l [])
  prim {vs n as vs' r} : EvL P vs as vs' → Pw (R' vs) as vs' → ExprSpec.prim n vs' = some r →
    R' vs (ExprSpec.apps (.c n []) as) r
  call {vs n as vs' body b r} : EvL P vs as vs' → Pw (R' vs) as vs' → (progOf o).lookup n = some body →
    strip vs'.length body = some b → Ev P vs'.reverse b r → R' vs'.reverse b r →
    R' vs (ExprSpec.apps (.c n []) as) r

variable {M φ encB o kf thms}

mutual
/-- **the induction** -/
theorem ev_R (h : Cases M φ encB o kf thms) :
    ∀ {vs e r}, Ev P vs e r → R' vs e r
  | _, _, _, .bv hi => h.bv hi
  | _, _, _, .lt h1 h2 => h.lt h1 (ev_R h h1) (ev_R h h2)
  | _, _, _, .litU => h.litU
  | _, _, _, .litN => h.litN
  | _, _, _, .bin hb h1 h2 => h.bin hb h1 (ev_R h h1) (ev_R h h2)
  | _, _, _, .binN hb h1 h2 => h.binN hb h1 (ev_R h h1) (ev_R h h2)
  | _, _, _, .iteT hc ht => h.iteT hc (evB_R h hc) (ev_R h ht)
  | _, _, _, .iteF hc he => h.iteF hc (evB_R h hc) (ev_R h he)
  | _, _, _, .mk h1 h2 => h.pmk h1 h2 (ev_R h h1) (ev_R h h2)
  | _, _, _, .cases hv hb => h.cases hv (ev_R h hv) (ev_R h hb)
  | _, _, _, .natZ hd hz => h.natZ hd (ev_R h hz)
  | _, _, _, .natS hd hs => h.natS hd (ev_R h hs)
  | _, _, _, .nil => h.nil
  | _, _, _, .prim ha hp => h.prim ha (evL_R h ha) hp
  | _, _, _, .call ha hl hs hb => h.call ha (evL_R h ha) hl hs hb (ev_R h hb)
theorem evB_R (h : Cases M φ encB o kf thms) :
    ∀ {vs c bb}, EvB P vs c bb → RB' vs c bb
  | _, _, _, .lt h1 h2 => .inl ⟨_, _, _, _, _, _, _, rfl, h1, h2, ev_R h h1, ev_R h h2, rfl⟩
  | _, _, _, .ltN h1 h2 => .inr (.inl ⟨_, _, _, _, _, _, _, rfl, h1, h2, ev_R h h1, ev_R h h2, rfl⟩)
  | _, _, _, .eq h1 h2 => .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, h1, h2, ev_R h h1, ev_R h h2, rfl⟩))
  | _, _, _, .eqN h1 h2 => .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, h1, h2, ev_R h h1, ev_R h h2, rfl⟩))
theorem evL_R (h : Cases M φ encB o kf thms) :
    ∀ {vs as vs'}, EvL P vs as vs' → Pw (R' vs) as vs'
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (ev_R h h1) (evL_R h h2)
end
end

/-- the last step: `m` at the encoded input denotes the encoded output ⇒ the denotation statement -/
theorem final_of_same {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
    {inp out : List UInt8} (h : Same M φ encB (.app (.const (nm "m") []) (encL inp)) (.l out)) (ρ : BVarIdx → V) :
    ∃ x, Denotes M.cval env φ ρ (encL inp) x ∧
      ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨X, d1, d2⟩ := h ρ
  obtain ⟨F, x, dF, dx, rfl⟩ := app_inv d1
  refine ⟨x, dx, fun Y hY => ?_⟩
  obtain rfl := Denotes_functional hY d2
  rw [NanoDen.tr_mainX]
  cases dF with
  | const hf hl => exact .app (.const hf hl) .bvar

theorem N_mainX : N .anonymous 0 [.ls] NanoTiny.mainX = .app (.const (nm "m") []) (.bvar 0) := by decide +kernel

/-- **THE GENERAL THEOREM (semantic form)**: for any emitted program `o`, given the per-rule lemmas and the
main's shape check, every run of `m` is the con-leche denotation of `m` at the input -/
theorem general {env : Env} (M : Model V env) (φ : LevelParam → Nat) {encB : List UInt64 → Expr}
    {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
    (hcases : Cases M φ encB o kf thms)
    (hm : xsh (sigOf o) kf [.ls] NanoTiny.mainX = some .ls)
    {inp out : List UInt8} (hev : Ev (progOf o) [.l inp] NanoTiny.mainX (.l out)) (ρ : BVarIdx → V) :
    ∃ x, Denotes M.cval env φ ρ (encL inp) x ∧
      ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  have hR := ev_R hcases hev
  have hS : Same M φ encB (substB [encL inp] (N .anonymous 0 [.ls] NanoTiny.mainX)) (.l out) :=
    hR (by simp [valSh, flatSh, baseSh]) .ls (by decide) hm .anonymous 0
      (by intro t ht; simp [auxEqs] at ht)
  rw [N_mainX] at hS
  exact final_of_same hS ρ

end Bridge.GenR
