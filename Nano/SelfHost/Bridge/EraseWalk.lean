/- Nano/SelfHost/Bridge/EraseWalk: **the walk of the eraser (`C.w24`) checks what `Ok` says and that `era` of the new node is the old node**.  A name's value is
walked where the name is used, so the walk is not along the tree; that the table entry found there belongs to a name in scope follows from places: a place in the
words belongs to one node of the tree (`occ_uniq`), and `w11` had found the place on a way down from the name (`fst_occ`). -/
import Nano.SelfHost.Bridge.EraseWord
namespace NanoMain
open C ParSpec OwnP
open NumP (kids hdr ser_hdr serL_append hdr_pos ser_len_kids kid_len)
open Templates (SerAt SerAt.app SerAt.cons)

/-- a name: slot, words, the place of its use, the place of its value, the value -/
structure Ent where
  q : Nat
  w : Nat
  u : Nat
  d : Nat
  V : Nd
def sc (T : List Ent) : Sc := T.map fun E => (E.q, E.w, E.u)
/-- what the names stand for -/
def rho (b : Nat) : List Ent → Nat → Nd
  | [] => fun _ => .const 0
  | E :: T => fun k => if k = E.q then un1 E.V (era b E.V (rho b T)) else rho b T k

def mkE (b s w : Nat) (v bd : Nd) (y : Nat) : Ent := ⟨s, w, fst s b bd (y + 3 + v.ser.length), y + 3, v⟩
/-- the names in scope at kid i -/
def kT (b y : Nat) : Nd → List Ent → Nat → List Ent
  | .letE s w v bd, T, i => if b ≤ s ∧ isF v = false ∧ i = 1 then mkE b s w v bd y :: T else T
  | _, T, _ => T

/-- `Occ b y N T y' N' T'`: in the tree N at word y, below the names T, the node N' stands at word y', below the names T' -/
inductive Occ (b : Nat) : Nat → Nd → List Ent → Nat → Nd → List Ent → Prop
  | here {y N T} : Occ b y N T y N T
  | kid {y N T pre K post y' N' T'} : kids N = pre ++ K :: post → Occ b (y + (hdr N).length + (serL pre).length) K (kT b y N T pre.length) y' N' T' →
      Occ b y N T y' N' T'

theorem ser_pos' (e : Nd) : 1 ≤ e.ser.length := by have := ser_len_kids e; omega
theorem kids_len {N : Nd} {pre post : List Nd} {K : Nd} (h : kids N = pre ++ K :: post) :
    N.ser.length = (hdr N).length + (serL pre).length + K.ser.length + (serL post).length := by
  rw [ser_hdr N, h, serL_append]; simp [serL]; omega

theorem occ_range {b y N T y' N' T'} (h : Occ b y N T y' N' T') : y ≤ y' ∧ y' + N'.ser.length ≤ y + N.ser.length := by
  induction h with
  | here => omega
  | kid hk _ ih => have := kids_len hk; omega
theorem occ_trans {b y N T y' N' T' y2 N2 T2} (h : Occ b y N T y' N' T') (h2 : Occ b y' N' T' y2 N2 T2) : Occ b y N T y2 N2 T2 := by
  induction h with
  | here => exact h2
  | kid hk _ ih => exact .kid hk (ih h2)
theorem pre_len {l pre pre' post post' : List Nd} {K K' : Nd} (h : l = pre ++ K :: post) (h' : l = pre' ++ K' :: post') (hl : pre.length < pre'.length) :
    (serL pre).length + K.ser.length ≤ (serL pre').length := by
  obtain ⟨t, e⟩ := List.prefix_of_prefix_length_le (l₁ := pre ++ [K]) (l₂ := pre') (l₃ := l) ⟨post, by simp [h]⟩ ⟨_, h'.symm⟩ (by simp; omega)
  rw [← e, serL_append, serL_append]; simp [serL]
/-- a place belongs to one node -/
theorem occ_uniq {b y N T y' N1 T1} (h : Occ b y N T y' N1 T1) : ∀ {N2 T2}, Occ b y N T y' N2 T2 → N1 = N2 ∧ T1 = T2 := by
  have low : ∀ {y N T pre K post y' N' T'}, kids N = pre ++ K :: post → Occ b (y + (hdr N).length + (serL pre).length) K (kT b y N T pre.length) y' N' T' → y < y' :=
    fun {_ N _ _ _ _ _ _ _} _ h => by have := occ_range h; have := hdr_pos N; omega
  induction h with
  | here =>
    intro N2 T2 h2
    cases h2 with
    | here => exact ⟨rfl, rfl⟩
    | kid hk h => have := low hk h; omega
  | @kid y N T pre K post y' N' T' hk h ih =>
    intro N2 T2 h2
    cases h2 with
    | here => have := low hk h; omega
    | @kid _ _ _ pre' K' post' _ _ _ hk' h' =>
      have r := occ_range h; have r' := occ_range h'
      have p := ser_pos' N'; have p' := ser_pos' N2
      have e : pre.length = pre'.length := by
        rcases Nat.lt_trichotomy pre.length pre'.length with hl | hl | hl
        · have := pre_len hk hk' hl; omega
        · exact hl
        · have := pre_len hk' hk hl; omega
      have e2 := List.append_inj (hk.symm.trans hk') e
      obtain ⟨rfl, e3⟩ := e2
      cases e3
      exact ih h'
theorem kid_at {z : Buf} {y : Nat} {N K : Nd} {pre post : List Nd} (h : SerAt z y N.ser) (hk : kids N = pre ++ K :: post) :
    SerAt z (y + (hdr N).length + (serL pre).length) K.ser := by
  rw [ser_hdr N, hk, serL_append] at h
  have a := h.app.2.app.2
  simp only [serL] at a; exact a.app.1
theorem occ_at {z : Buf} {b y N T y' N' T'} (h : Occ b y N T y' N' T') : SerAt z y N.ser → SerAt z y' N'.ser := by
  induction h with
  | here => exact fun h => h
  | kid hk _ ih => exact fun h => ih (kid_at h hk)
theorem occ_wa {b y N T y' N' T'} (h : Occ b y N T y' N' T') : WA N → WA N' := by
  induction h with
  | here => exact fun h => h
  | kid hk _ ih => exact fun h => ih (h.kid _ (by rw [hk]; simp))
theorem rgL_mem {D : List Sig} {I : List Bool} {b n : Nat} : ∀ {l : List Nd}, RgL D I b n l ↔ ∀ c ∈ l, Rg D I b n c
  | [] => by simp [RgL]
  | x :: l => by simp [RgL, rgL_mem (l := l)]
theorem rg_kid {D : List Sig} {I : List Bool} {b n : Nat} {N : Nd} (h : RgB D I b n N) : ∀ c ∈ kids N, Rg D I b n c := by
  cases N <;> simp only [RgB, Rg] at h <;> simp only [kids] <;> first
    | exact rgL_mem.1 h
    | simp [h]
theorem occ_rg {D : List Sig} {I : List Bool} {n b y N T y' N' T'} (h : Occ b y N T y' N' T') : RgB D I b n N → RgB D I b n N' := by
  induction h with
  | here => exact fun h => h
  | kid hk _ ih => exact fun h => ih (rgB_of (rg_kid h _ (by rw [hk]; simp)))

/-- the place that `fst` finds is a use of the slot below the node, and below every name that the node is below -/
theorem fst_occ {q b : Nat} : ∀ (n : Nat) (N : Nd), N.ser.length ≤ n → ∀ y, fst q b N y ≠ 0 → ∀ T, ∃ w X, Occ b y N T (fst q b N y) (.loc q w) (X ++ T)
  | 0, N, hn => by have := ser_pos' N; omega
  | n + 1, N, hn => by
    have ih := fst_occ (q := q) (b := b) n
    have hL : ∀ (l : List Nd), (∀ c ∈ l, c.ser.length ≤ n) → ∀ y, fstL q b l y ≠ 0 → ∃ pre K post, l = pre ++ K :: post ∧
        fst q b K (y + (serL pre).length) = fstL q b l y := by
      intro l
      induction l with
      | nil => intro _ y h; exact absurd rfl h
      | cons c l ihl =>
        intro hc y h
        simp only [fstL] at h ⊢
        by_cases h0 : fst q b c y = 0
        · rw [ite_eq_left h0] at h ⊢
          obtain ⟨pre, K, post, e1, e2⟩ := ihl (fun c hc' => hc c (by simp [hc'])) _ h
          exact ⟨c :: pre, K, post, by simp [e1], by rw [← e2]; simp [serL, Nat.add_assoc]⟩
        · rw [ite_eq_right h0]; exact ⟨[], c, l, rfl, by simp [serL]⟩
    intro y h T
    have hks : ∀ c ∈ kids N, c.ser.length ≤ n := fun c hc => by have := kid_len hc; omega
    have gen : fst q b N y = fstL q b (kids N) (y + (hdr N).length) → ∃ w X, Occ b y N T (fst q b N y) (.loc q w) (X ++ T) := fun e => by
      rw [e] at h ⊢
      obtain ⟨pre, K, post, e1, e2⟩ := hL _ hks _ h
      rw [← e2] at h ⊢
      obtain ⟨w, X, h3⟩ := ih K (hks K (by rw [e1]; simp)) _ h (kT b y N T pre.length)
      have : ∃ X', kT b y N T pre.length = X' ++ T := by
        unfold kT; split
        · split
          · exact ⟨[_], rfl⟩
          · exact ⟨[], rfl⟩
        · exact ⟨[], rfl⟩
      obtain ⟨X', e3⟩ := this
      exact ⟨w, X ++ X', by have := Occ.kid e1 h3; rw [e3] at this; simpa using this⟩
    by_cases c1 : ∃ c a d t f, N = .ite c a d t f
    · obtain ⟨c, a, d, t, f, rfl⟩ := c1; exact absurd rfl h
    by_cases c2 : ∃ w, N = .loc q w
    · obtain ⟨w, rfl⟩ := c2; exact ⟨w, [], by simp only [fst, ite_true]; exact .here⟩
    by_cases c3 : ∃ s w v bd, N = .letE s w v bd ∧ ¬ (b ≤ s ∧ isF v = false)
    · obtain ⟨s, w, v, bd, rfl, c3⟩ := c3
      simp only [fst] at h ⊢
      by_cases hs : s < b
      · rw [ite_eq_left hs] at h; exact absurd rfl h
      · have hF : isF v = true := by
          cases h : isF v
          · exact absurd ⟨by omega, h⟩ c3
          · rfl
        rw [ite_eq_right hs, ite_eq_left hF] at h ⊢
        obtain ⟨w', X, h3⟩ := ih bd (hks bd (by simp [kids])) _ h T
        refine ⟨w', X, .kid (pre := [v]) (post := []) rfl ?_⟩
        simpa [kT, hF, serL, hdr] using h3
    exact gen (fst_kids y (fun c a d t f e => c1 ⟨c, a, d, t, f, e⟩) (fun w e => c2 ⟨w, e⟩) fun s w v bd e => Decidable.of_not_not fun h => c3 ⟨s, w, v, bd, e, h⟩)

/-! ## nodes that are walked by header and kids -/
/-- a node whose header stays -/
def Gn (b : Nat) (c : Bool) : Nd → Prop
  | .loc s _ => s < b
  | .letE s _ _ _ => s < b
  | .cont _ => c = true
  | _ => True
theorem gn_kT {b y c i T} {N : Nd} (h : Gn b c N) : kT b y N T i = T := by
  cases N <;> simp only [kT, Gn] at * ; rw [ite_eq_right (by omega)]
theorem gn_ok {b y c γ} {N : Nd} (h : Gn b c N) (hk : OkEL b (kids N) γ c (y + (hdr N).length)) : Ok b N γ c y := by
  cases N with
  | const => trivial
  | loc s w => simp only [Gn] at h; simp only [Ok]; intro h1; omega
  | letE s w v bd => simp only [Gn] at h; simp only [Ok]; rw [ite_eq_left h]; simpa [kids, hdr, OkEL, Nat.add_assoc] using hk
  | pair => simpa [Ok, kids, hdr] using hk
  | cont e => exact ⟨h, by simpa [kids, hdr, OkEL] using hk⟩
  | bin => simpa [Ok, kids, hdr, OkEL, Nat.add_assoc] using hk
  | ite => simpa [Ok, kids, hdr, OkEL, Nat.add_assoc] using hk
  | loop => simpa [Ok, kids, hdr, OkEL, Nat.add_assoc] using hk
  | call => simpa [Ok, kids, hdr] using hk
  | prim => simpa [Ok, kids, hdr] using hk
theorem gn_ser {b c ρ} {N : Nd} (h : Gn b c N) : (era b N ρ).ser = hdr N ++ serL (eraL b (kids N) ρ) := by
  cases N with
  | loc s w => simp only [era]; rw [ite_eq_left (show s < b from h)]; simp [Nd.ser, hdr, kids, eraL, serL, toU']
  | letE s w v bd => simp only [era]; rw [ite_eq_left (show s < b from h)]; simp [Nd.ser, hdr, kids, eraL, serL, toU']
  | _ => simp [era, Nd.ser, hdr, kids, eraL, eraL_length, serL, toU']
theorem gn_fst {b c y q} {N : Nd} (h : Gn b c N) (hq : b ≤ q) (hf : fst q b N y ≠ 0) : fstL q b (kids N) (y + (hdr N).length) ≠ 0 := by
  cases N with
  | ite => exact absurd rfl hf
  | loc s w => simp only [Gn] at h; simp only [fst] at hf; rw [ite_eq_right (by omega)] at hf; exact absurd rfl hf
  | letE s w v bd => simp only [Gn] at h; simp only [fst] at hf; rw [ite_eq_left h] at hf; exact absurd rfl hf
  | _ => rw [← fst_kids y (by simp) (by simp) (by simp)]; exact hf

/-! ## the walk -/
/-- the place of the value determines the place where the name may be read; a name in the tree N0 at y0 -/
def NmAt (b y0 : Nat) (N0 : Nd) (E : Ent) (TE : List Ent) : Prop :=
  ∃ y bd, Occ b y0 N0 [] y (.letE E.q E.w E.V bd) TE ∧ b ≤ E.q ∧ isF E.V = false ∧ E = mkE b E.q E.w E.V bd y ∧ E.u ≠ 0
/-- the table: an entry with a place of use belongs to a name of the tree -/
def TI (b y0 : Nat) (N0 : Nd) (e : Buf) : Prop := ∀ j, e.getD (4 * j + 2) 0 ≠ 0 →
  ∃ E TE, NmAt b y0 N0 E TE ∧ E.q = j ∧ e.getD (4 * j + 2) 0 = u E.u ∧ e.getD (4 * j) 0 = u E.d
/-- the slots of the names in scope are marked -/
def MT (e : Buf) (T : List Ent) : Prop := ∀ E ∈ T, ∀ t, t < E.w → e.getD (4 * (E.q + t)) 0 ≠ 0
def GT (T : List Ent) : Prop := (∀ E ∈ T, 0 < E.w) ∧ T.Pairwise fun A B => B.q + B.w ≤ A.q ∨ A.q + A.w ≤ B.q
/-- marks stay, and so do the lowest k words of the stack -/
def Ext (k : Nat) (e e' : Buf) : Prop := (∀ j, j < k → e'.getD (2 * j + 1) 0 = e.getD (2 * j + 1) 0) ∧ ∀ j, e.getD (4 * j) 0 ≠ 0 → e'.getD (4 * j) 0 ≠ 0
theorem Ext.refl {k e} : Ext k e e := ⟨fun _ _ => rfl, fun _ h => h⟩
theorem Ext.trans {k k' e e' e2} (h : Ext k e e') (h2 : Ext k' e' e2) (hk : k ≤ k') : Ext k e e2 :=
  ⟨fun j hj => (h2.1 j (by omega)).trans (h.1 j hj), fun j hj => h2.2 j (h.2 j hj)⟩
theorem MT.ext {k e e' T} (h : MT e T) (h2 : Ext k e e') : MT e' T := fun E hE t ht => h2.2 _ (h E hE t ht)

/-- the names whose values have been walked: the value was checked, and so were the values of the names that it needs in any case -/
inductive Okv (b : Nat) : List Ent → Prop
  | mk {E T} : Ok b E.V (sc T) false E.d → (∀ E' T', (E' :: T') <:+ T → fst E'.q b E.V E.d ≠ 0 → Okv b (E' :: T')) → Okv b (E :: T)
/-- the names that the node at y needs in any case have been walked -/
def Need (b : Nat) (T : List Ent) (f : Nat → Nat) : Prop := ∀ E' T', (E' :: T') <:+ T → f E'.q ≠ 0 → Okv b (E' :: T')

theorem rho_suf {b : Nat} {E : Ent} {TE : List Ent} : ∀ {X : List Ent}, GT (X ++ E :: TE) → rho b (X ++ E :: TE) E.q = un1 E.V (era b E.V (rho b TE))
  | [], _ => by simp [rho]
  | A :: X, h => by
    have h1 := (List.pairwise_cons.1 h.2).1 E (by simp)
    have h2 := h.1 A (by simp); have h3 := h.1 E (by simp)
    simp only [List.cons_append, rho]; rw [ite_eq_right (by omega)]
    exact rho_suf ⟨fun B hB => h.1 B (by simp at hB ⊢; exact .inr hB), (List.pairwise_cons.1 h.2).2⟩
theorem GT.suf {X T : List Ent} (h : GT (X ++ T)) : GT T := ⟨fun B hB => h.1 B (by simp [hB]), (List.pairwise_append.1 h.2).2.1⟩

/-- the tree z, y0, N0 that is walked -/
structure Wk (z : Buf) (b n y0 : Nat) (N0 : Nd) (D : List Sig) (I : List Bool) : Prop where
  at_ : SerAt z y0 N0.ser
  wa : WA N0
  rg : RgB D I b n N0
  n21 : n ≤ 2 ^ 21
  len : N0.ser.length < 67108864
  pos : 0 < y0
  yb : y0 + N0.ser.length < 2 ^ 40
  bn : b ≤ n

/-- what holds before a step with fuel m -/
structure Bf (b y0 : Nat) (N0 : Nd) (m i n k : Nat) (e : Buf) (T : List Ent) : Prop where
  ti : TI b y0 N0 e
  mt : MT e T
  gt : GT T
  kl : 2 * k ≤ e.length
  el : e.length < 2 ^ 42
  i : i + 4 * m < 2 ^ 42
  n : n + 2 ^ 33 * m < 2 ^ 60
  k : k + 2 * m < 2 ^ 40
  qb : ∀ E ∈ T, b ≤ E.q

variable {z x : Buf} {b n0 y0 : Nat} {N0 : Nd} {D : List Sig} {I : List Bool}
/-- the walk of nodes with the words `O` in x, `L` words in z, gives this -/
def ResE (x z : Buf) (b y0 : Nat) (N0 : Nd) (T : List Ent) (m i y n k : Nat) (e : Buf) (O : List UInt64) (L : Nat) (ok : Prop) (f : Nat → Nat) : Prop :=
  ∃ m' e', m' ≤ m ∧ i + O.length + 4 * m' ≤ i + 4 * m ∧ w24 m' x z (u b) (u (i + O.length)) (u (y + L)) (u n) (u k) e' = 1 ∧
    Bf b y0 N0 m' (i + O.length) n k e' T ∧ Ext k e e' ∧ SerAt x i O ∧ ok ∧ Need b T f

/-- one node -/
def P (x z : Buf) (b y0 : Nat) (N0 : Nd) (m : Nat) : Prop := ∀ (N : Nd) (T : List Ent) (i y n k : Nat) (e : Buf), Occ b y0 N0 [] y N T → Bf b y0 N0 m i n k e T →
  w24 m x z (u b) (u i) (u y) (u (n + 1)) (u k) e = 1 →
  ResE x z b y0 N0 T m i y n k e (era b N (rho b T)).ser N.ser.length (Ok b N (sc T) (decide (k = 0)) y) (fun q => fst q b N y)

theorem list_walk {M : Nat} (hP : ∀ m, m < M → P x z b y0 N0 m) : ∀ (l : List Nd) (T : List Ent) (m i y n k : Nat) (e : Buf), m < M →
    (∀ pre K post, l = pre ++ K :: post → Occ b y0 N0 [] (y + (serL pre).length) K T) → Bf b y0 N0 m i (n + l.length) k e T →
    w24 m x z (u b) (u i) (u y) (u (n + l.length)) (u k) e = 1 → l.length < 2 ^ 32 →
    ResE x z b y0 N0 T m i y n k e (serL (eraL b l (rho b T))) (serL l).length (OkEL b l (sc T) (decide (k = 0)) y) (fun q => fstL q b l y)
  | [], T, m, i, y, n, k, e, _, _, hB, h, _ => ⟨m, e, Nat.le_refl _, by simp [eraL, serL], by simpa [eraL, serL] using h, by simpa [eraL, serL] using hB, .refl,
      fun j hj => by simp [eraL, serL] at hj, trivial, fun _ _ _ h => absurd rfl h⟩
  | N :: l, T, m, i, y, n, k, e, hm, hO, hB, h, hl => by
    have hl' : l.length + 1 < 2 ^ 32 := by simpa using hl
    have hn := hB.n
    simp only [List.length_cons] at hn
    by_cases hm0 : m = 0
    · subst hm0; simp [w24] at h
    obtain ⟨m1, e1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hP m hm N T i y (n + l.length) k e (by simpa [serL] using hO [] N l rfl)
      ⟨hB.ti, hB.mt, hB.gt, hB.kl, hB.el, hB.i, by omega, hB.k, hB.qb⟩ (by simpa [Nat.add_assoc] using h)
    obtain ⟨m2, e2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := list_walk hP l T m1 _ _ n k e1 (by omega)
      (fun pre K post hp => by have := hO (N :: pre) K post (by simp [hp]); simpa [serL, Nat.add_assoc] using this)
      a4 a3 (by omega)
    refine ⟨m2, e2, by omega, by simp only [eraL, serL, List.length_append]; omega, by simpa [eraL, serL, Nat.add_assoc] using b3, by simpa [eraL, serL, Nat.add_assoc] using b4,
      a5.trans b5 (Nat.le_refl _), ?_, ⟨a7, b7⟩, fun E' T' hs hf => ?_⟩
    · simp only [eraL, serL]
      intro j hj
      by_cases h1 : j < (era b N (rho b T)).ser.length
      · rw [a6 j h1]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
      · have := b6 (j - (era b N (rho b T)).ser.length) (by simp at hj ⊢; omega)
        rw [show ∀ c, i + c + (j - c) = i + (c + (j - c)) from fun c => Nat.add_assoc .., show ∀ c, ¬ j < c → c + (j - c) = j from fun c h => by omega] at this
        rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h1)]
        exact h1
    · simp only [fstL] at hf
      by_cases h0 : fst E'.q b N y = 0
      · rw [ite_eq_left h0] at hf; exact b8 E' T' hs hf
      · exact a8 E' T' hs h0

theorem suf_uniq {E E' : Ent} {TE T' : List Ent} (hq : E.q = E'.q) : ∀ {X X' : List Ent}, X ++ E :: TE = X' ++ E' :: T' → GT (X ++ E :: TE) → E :: TE = E' :: T'
  | [], [], h, _ => by simpa using h
  | [], A :: X', h, g => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := (List.pairwise_cons.1 g.2).1 E' (by simp)
    have h2 := g.1 E (by simp); have h3 := g.1 E' (by simp); omega
  | A :: X, [], h, g => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := (List.pairwise_cons.1 g.2).1 E (by simp)
    have h2 := g.1 E (by simp); have h3 := g.1 A (by simp); omega
  | A :: X, B :: X', h, g => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact suf_uniq hq h.2 ⟨fun B hB => g.1 B (by simp at hB ⊢; exact .inr hB), (List.pairwise_cons.1 g.2).2⟩

theorem dj_of {e : Buf} {T : List Ent} {s w : Nat} (hM : MT e T) (hG : GT T) (hw : 0 < w) (h : ∀ t, t < w → e.getD (4 * (s + t)) 0 = 0) : Dj (sc T) s w := by
  intro p hp
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hp
  have hq := hG.1 E hE
  simp only
  refine Decidable.byContradiction fun hc => ?_
  by_cases h1 : E.q ≤ s
  · have := hM E hE (s - E.q) (by omega); rw [show E.q + (s - E.q) = s + 0 by omega] at this; exact this (h 0 hw)
  · have := hM E hE 0 hq; rw [show E.q + 0 = s + (E.q - s) by omega] at this; exact this (h _ (by omega))

theorem uE_ne {n : Nat} (h : 0 < n) (h2 : n < 2 ^ 64) : u n ≠ 0 := by rw [lit 0]; exact fun e => by have := (u_inj h2 (by omega)).1 e; omega

/-- the entry of a name lies in the tree -/
theorem nm_range (W : Wk z b n0 y0 N0 D I) {E TE} (h : NmAt b y0 N0 E TE) : 3 ≤ E.d ∧ E.d < 2 ^ 40 ∧ 0 < E.u ∧ E.u < 2 ^ 40 := by
  obtain ⟨y, bd, h1, h2, h3, h4, h5⟩ := h
  have r := occ_range h1; have yb := W.yb
  have l1 : (Nd.letE E.q E.w E.V bd).ser.length = 3 + E.V.ser.length + bd.ser.length := by simp [Nd.ser]; omega
  have e1 : E.d = y + 3 := by rw [h4]; rfl
  have e2 : E.u = fst E.q b bd (y + 3 + E.V.ser.length) := by rw [h4]; rfl
  obtain ⟨w, X, h6⟩ := fst_occ _ bd (Nat.le_refl _) (y + 3 + E.V.ser.length) (e2 ▸ h5) []
  have r2 := occ_range h6
  have := ser_pos' (.loc E.q w)
  rw [← e2] at r2; omega

/-- the marks of new slots keep the table right -/
theorem ti_mark (W : Wk z b n0 y0 N0 D I) {e e1 : Buf} {s w : Nat} {a : UInt64} (hT : TI b y0 N0 e) (h0 : ∀ t, t < w → e.getD (4 * (s + t)) 0 = 0)
    (h1 : ∀ k, e1.getD k 0 = if k = 4 * s ∧ 0 < w then a else if ∃ t, t < w ∧ k = 4 * (s + t) then 1 else e.getD k 0) :
    TI b y0 N0 e1 ∧ (∀ j, e1.getD (4 * j + 2) 0 = e.getD (4 * j + 2) 0) ∧ (∀ t, t < w → e.getD (4 * (s + t) + 2) 0 = 0) := by
  have e2 : ∀ j, e1.getD (4 * j + 2) 0 = e.getD (4 * j + 2) 0 := fun j => by
    rw [h1, ite_eq_right (by omega), ite_eq_right (by rintro ⟨t, -, h⟩; omega)]
  have nz : ∀ j, e.getD (4 * j + 2) 0 ≠ 0 → e.getD (4 * j) 0 ≠ 0 := fun j hj => by
    obtain ⟨E, TE, a1, a2, a3, a4⟩ := hT j hj
    rw [a4]; have := nm_range W a1; exact uE_ne (by omega) (by omega)
  refine ⟨fun j hj => ?_, e2, fun t ht => Decidable.byContradiction fun h => nz _ h (h0 t ht)⟩
  rw [e2] at hj
  obtain ⟨E, TE, a1, a2, a3, a4⟩ := hT j hj
  refine ⟨E, TE, a1, a2, by rw [e2]; exact a3, ?_⟩
  rw [h1, ite_eq_right (fun h => nz j hj (by rw [show j = s + 0 by omega]; exact h0 0 h.2)), ite_eq_right (by rintro ⟨t, h, h2⟩; exact nz j hj (by rw [h2]; exact h0 t h))]
  exact a4

theorem ext_mark {k : Nat} {e e1 : Buf} {s w : Nat} {a : UInt64} (ha : a ≠ 0)
    (h1 : ∀ k, e1.getD k 0 = if k = 4 * s ∧ 0 < w then a else if ∃ t, t < w ∧ k = 4 * (s + t) then 1 else e.getD k 0) : Ext k e e1 := by
  refine ⟨fun j _ => by rw [h1, ite_eq_right (by omega), ite_eq_right (by rintro ⟨t, -, h⟩; omega)], fun j hj => ?_⟩
  rw [h1]; split
  · exact ha
  · split
    · decide
    · exact hj

/-- a `free` node by its words -/
theorem free_shape {y s w : Nat} {v bd : Nd} (hz : SerAt z y (Nd.letE s w v bd).ser) (hv : WA v) (hF : isF v = true) (hb : y + 10 < 2 ^ 64) (hw : w < 2 ^ 64)
    (h : ((u w ^^^ 1) ||| (bget z (u y + 5) ^^^ 2)) ||| (bget z (u y + 7) ^^^ 1) = 0) : w = 1 ∧ ∃ q, v = .prim 10 [.loc q 1] := by
  obtain ⟨h12, h3⟩ := UInt64.or_eq_zero_iff.1 h
  obtain ⟨h1, h2⟩ := UInt64.or_eq_zero_iff.1 h12
  have h1 : u w = u 1 := UInt64.xor_eq_zero_iff.1 h1; have h2 := UInt64.xor_eq_zero_iff.1 h2; have h3 : _ = u 1 := UInt64.xor_eq_zero_iff.1 h3
  refine ⟨(u_inj hw (by omega)).1 h1, ?_⟩
  cases v with
  | prim p as =>
    simp only [isF, beq_iff_eq] at hF; subst hF
    have hl : as.length = 1 := hv.hd.2
    match as, hl with
    | [c], _ =>
      have hc := (hv.kid c (by simp [kids])).hd
      have hzc : SerAt z (y + 5) c.ser := by
        have : SerAt z y ([5, u s, u w, 9, u 10] ++ (c.ser ++ bd.ser)) := by simpa [Nd.ser, serL, toU'] using hz
        exact this.app.2.app.1
      have g0 : bget z (u (y + 5)) = (hdr c).getD 0 0 := by
        have : SerAt z (y + 5) (hdr c) := by rw [ser_hdr c] at hzc; exact hzc.app.1
        exact sa_get this (hdr_pos c) (by omega)
      rw [show u y + 5 = u (y + 5) by rw [lit 5, u_add], g0] at h2
      cases c with
      | loc q w' =>
        have g2 : bget z (u (y + 5 + 2)) = u w' := sa_get hzc (by simp [Nd.ser]) (by omega)
        rw [show u y + 7 = u (y + 5 + 2) by rw [lit 7, u_add], g2] at h3
        exact ⟨q, by rw [(u_inj hc.2 (by omega)).1 h3]⟩
      | _ => exact absurd h2 (by simp [hdr])
  | _ => simp [isF] at hF

theorem sa_glue {i : Nat} {l1 l2 : List UInt64} (h1 : SerAt x i l1) (h2 : SerAt x (i + l1.length) l2) : SerAt x i (l1 ++ l2) := by
  intro j hj
  by_cases hj1 : j < l1.length
  · rw [h1 j hj1]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
  · have := h2 (j - l1.length) (by simp at hj; omega)
    rw [show i + l1.length + (j - l1.length) = i + j by omega] at this
    rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj1)]

/-- the header of a pair of one -/
theorem ser_one (v : Nd) (hv : Hd v) : ∃ a c r, v.ser = a :: c :: r ∧ ((a ^^^ 6 ||| c ^^^ 1) = 0 ↔ ∃ x, v = .pair [x]) := by
  have no : ∀ (a c : UInt64), (a ^^^ 6) ≠ 0 → ¬ (a ^^^ 6 ||| c ^^^ 1) = 0 := fun a c h e => h (UInt64.or_eq_zero_iff.1 e).1
  obtain ⟨a, c, r, h, -⟩ := ser_two v hv
  refine ⟨a, c, r, h, ?_⟩
  cases v with
  | pair cs =>
    simp only [Nd.ser, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    constructor
    · intro e
      have e : cs.length.toUInt64 = 1 := UInt64.xor_eq_zero_iff.1 (UInt64.or_eq_zero_iff.1 e).2
      have := (u_inj (Nat.lt_trans hv (by decide)) (by omega)).1 (show u cs.length = u 1 from e)
      match cs, this with
      | [x], _ => exact ⟨x, rfl⟩
    · rintro ⟨x, e⟩; cases e; show ((6 : UInt64) ^^^ 6 ||| (1 : UInt64) ^^^ 1) = 0; decide
  | _ =>
    simp only [Nd.ser, List.cons.injEq, List.cons_append] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun e => absurd e (no _ _ (by decide)), fun ⟨x, e⟩ => by cases e⟩

theorem node_walk (W : Wk z b n0 y0 N0 D I) : ∀ (M m : Nat), m < M → P x z b y0 N0 m
  | 0, _, h => by omega
  | M + 1, 0, _ => fun N T i y n k e _ _ h => by simp [w24] at h
  | M + 1, m + 1, hM => fun N T i y n k e hO hB h => by
    have IH : ∀ m', m' < m + 1 → P x z b y0 N0 m' := fun m' h' => node_walk W M m' (by omega)
    have hz := occ_at hO W.at_
    have wa := occ_wa hO W.wa
    have rg := occ_rg hO W.rg
    have r := occ_range hO
    have yb := W.yb; have ln := W.len; have pos := W.pos; have n21 := W.n21; have bn := W.bn
    have bi := hB.i; have bN := hB.n; have bk := hB.k; have kl := hB.kl; have el := hB.el
    have hh := by have := hz; rw [ser_hdr N] at this; exact this.app.1
    have he := wa.hd
    have k32 := kids_lt he; have h3 := hdr_le N; have hp := hdr_pos N
    have te : N.ser.length = (hdr N).length + (serL (kids N)).length := by rw [ser_hdr N, List.length_append]
    have hx := hdr_at hh he (by omega)
    have g0 : bget z (u y) = (hdr N).getD 0 0 := sa_get hh (hdr_pos N) (by omega)
    have g1 : 1 < (hdr N).length → bget z (u y + 1) = (hdr N).getD 1 0 := fun hl => by rw [lit 1, u_add]; exact sa_get hh hl (by omega)
    have g2 : 2 < (hdr N).length → bget z (u y + 2) = (hdr N).getD 2 0 := fun hl => by rw [lit 2, u_add]; exact sa_get hh hl (by omega)
    have nn : ¬ u (n + 1) = 0 := uE_ne (by omega) (by omega)
    have b64 : b < 2 ^ 64 := by omega
    simp only [w24, beq_iff_eq, bne_iff_ne] at h
    rw [ite_eq_right nn] at h
    -- the nodes that are compared by their header
    have gen : Gn b (decide (k = 0)) N → (if w28 8 x z (u i) (u y) (w2 z (u y)) = 1 then
        w24 m x z (u b) (u i + w2 z (u y)) (u y + w2 z (u y)) (u (n + 1) - 1 + w1 z (u y)) (u k) e else 0) = 1 →
        ResE x z b y0 N0 T (m + 1) i y n k e (era b N (rho b T)).ser N.ser.length (Ok b N (sc T) (decide (k = 0)) y) (fun q => fst q b N y) := fun hg h => by
      split at h
      · rename_i h28
        rw [hx.2] at h28 h
        rw [hx.1, u_add, u_add, lit 1, u_sub (by omega) (by omega), u_add, Nat.add_sub_cancel] at h
        have s1 : SerAt x i (hdr N) := fun j hj => by rw [← hh j hj]; exact w28_eq 8 _ (by omega) (by omega) h28 j hj
        obtain ⟨m1, e1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := list_walk IH (kids N) T m (i + (hdr N).length) (y + (hdr N).length) n k e (by omega)
          (fun pre K post hk => by have := occ_trans hO (.kid hk .here); rwa [gn_kT hg] at this)
          ⟨hB.ti, hB.mt, hB.gt, hB.kl, hB.el, by omega, by omega, by omega, hB.qb⟩ h (by omega)
        have es := gn_ser (ρ := rho b T) hg
        have el' : (era b N (rho b T)).ser.length = (hdr N).length + (serL (eraL b (kids N) (rho b T))).length := by rw [es, List.length_append]
        refine ⟨m1, e1, by omega, by omega, ?_, ?_, a5, ?_, gn_ok hg a7, fun E' T' hs hf => a8 E' T' hs ?_⟩
        · rw [el', te, ← Nat.add_assoc, ← Nat.add_assoc]; exact a3
        · rw [el', ← Nat.add_assoc]; exact a4
        · rw [es]; exact sa_glue s1 a6
        · exact gn_fst hg (hB.qb E' (hs.subset (by simp))) hf
      · exact absurd h (by decide)
    cases N with
    | const c => rw [show bget z (u y) = 1 from g0] at h; exact gen trivial h
    | bin op a c => rw [show bget z (u y) = 3 from g0] at h; exact gen trivial h
    | ite op a c t f => rw [show bget z (u y) = 4 from g0] at h; exact gen trivial h
    | call j as => rw [show bget z (u y) = 8 from g0] at h; exact gen trivial h
    | prim p as => rw [show bget z (u y) = 9 from g0] at h; exact gen trivial h
    | loop a c => rw [show bget z (u y) = 10 from g0] at h; exact gen trivial h
    | cont a =>
      rw [show bget z (u y) = 11 from g0] at h
      by_cases hk : k = 0
      · subst hk; exact gen (by simp [Gn]) h
      · have : ¬ u k = 0 := uE_ne (by omega) (by omega)
        simp [k0_ne, this] at h
    | pair cs => rw [show bget z (u y) = 6 from g0] at h; exact gen trivial h
    | loc s w =>
      rw [show bget z (u y) = 2 from g0, show bget z (u y + 1) = u s from g1 (by simp [hdr])] at h
      by_cases hs : s < b
      · simp only [show ¬ (2 : UInt64) = 5 by decide, show ¬ (2 : UInt64) = 6 by decide, show ¬ (2 : UInt64) = 11 by decide, u_lt he.1 b64, hs, ite_false, ite_true, k0_ne, ne_eq,
          not_true_eq_false, show ¬ (0 : UInt64) = 1 by decide] at h
        exact gen hs h
      · simp only [show ¬ (2 : UInt64) = 5 by decide, u_lt he.1 b64, hs, ite_false, ite_true, k0_ne] at h
        -- the table entry
        have hs64 : s < 2 ^ 64 := he.1
        obtain ⟨j, j1, j2⟩ : ∃ j, (4 * u s + 2 : UInt64) = u (4 * j + 2) ∧ (4 * u s : UInt64) = u (4 * j) ∧ 4 * j + 2 < 2 ^ 64 ∧ (s < 2 ^ 21 → j = s) := by
          refine ⟨s % 2 ^ 62, ?_, ?_, by omega, fun h => Nat.mod_eq_of_lt (by omega)⟩
          · apply UInt64.toNat_inj.1; rw [lit 4, lit 2, u_mul, u_add]; simp only [u, UInt64.toNat_ofNat']; omega
          · apply UInt64.toNat_inj.1; rw [lit 4, u_mul]; simp only [u, UInt64.toNat_ofNat']; omega
        obtain ⟨j2, j3, j4⟩ := j2
        rw [j1, j2, bget_u e j3, bget_u e (by omega)] at h
        by_cases c1 : e.getD (4 * j + 2) 0 = u y
        · obtain ⟨E, TE, hE, q1, q2, q3⟩ := hB.ti j (by rw [c1]; exact uE_ne (by omega) (by omega))
          have rE := nm_range W hE
          have uy : E.u = y := (u_inj (by omega) (by omega)).1 (q2.symm.trans c1)
          obtain ⟨y1, bd, o1, o2, o3, o4, o5⟩ := hE
          have d1 : E.d = y1 + 3 := by rw [o4]; rfl
          have u1 : E.u = fst E.q b bd (y1 + 3 + E.V.ser.length) := by rw [o4]; rfl
          obtain ⟨w', X, o6⟩ := fst_occ _ bd (Nat.le_refl _) (y1 + 3 + E.V.ser.length) (u1 ▸ o5) (E :: TE)
          rw [← u1, uy] at o6
          have o7 : Occ b y1 (.letE E.q E.w E.V bd) TE y (.loc E.q w') (X ++ E :: TE) := by
            refine .kid (pre := [E.V]) (post := []) rfl ?_
            have e1 : kT b y1 (.letE E.q E.w E.V bd) TE 1 = E :: TE := by simp only [kT, o2, o3, and_self, ite_true]; rw [← o4]
            simp only [List.length_singleton, e1]; simpa [hdr, serL] using o6
          obtain ⟨o8, o9⟩ := occ_uniq hO (occ_trans o1 o7)
          cases o8
          have hzE := occ_at o1 W.at_
          have waE := occ_wa o1 W.wa
          have rE2 := occ_range o1
          have w1' : bget z (u E.d - 1) = u E.w := by
            rw [d1, lit 1, u_sub (by omega) (by omega), show y1 + 3 - 1 = y1 + 2 by omega]; exact sa_get hzE (by simp [Nd.ser]) (by omega)
          rw [ite_eq_left c1, q3, w1', show bget z (u y + 2) = u w from g2 (by simp [hdr])] at h
          by_cases c2 : u E.w = u w
          · have ew : E.w = w := (u_inj (Nat.lt_trans waE.hd.2 (by decide : 2 ^ 20 < 2 ^ 64)) he.2).1 c2
            simp only [c2, ite_true] at h
            -- the stack
            obtain ⟨s1, s2⟩ := w0_spec (e := e) (j := 2 * k + 1) (u n) (by omega) (by omega) (by omega)
            obtain ⟨s3, s4⟩ := w0_spec (e := w0 e (u (2 * k + 1)) (u n)) (j := 2 * k + 3) (u (y + 3)) (by omega) (by omega) (by omega)
            rw [show (u (n + 1) - 1 : UInt64) = u n by rw [lit 1, u_sub (by omega) (by omega)]; rfl, show (2 * u k + 1 : UInt64) = u (2 * k + 1) by rw [lit 2, lit 1, u_mul, u_add],
              show (2 * u k + 3 : UInt64) = u (2 * k + 3) by rw [lit 2, lit 3, u_mul, u_add], show (u y + 3 : UInt64) = u (y + 3) by rw [lit 3, u_add],
              show (u k + 2 : UInt64) = u (k + 2) by rw [lit 2, u_add]] at h
            generalize he3 : w0 (w0 e (u (2 * k + 1)) (u n)) (u (2 * k + 3)) (u (y + 3)) = e3 at h s3 s4
            have ev : ∀ t, e3.getD (2 * t) 0 = e.getD (2 * t) 0 := fun t => by rw [s4, ite_eq_right (by omega), s2, ite_eq_right (by omega)]
            have x1 : Ext k e e3 := ⟨fun t ht => by rw [s4, ite_eq_right (by omega), s2, ite_eq_right (by omega)],
              fun t ht => by rw [show 4 * t = 2 * (2 * t) by omega, ev]; rwa [show 2 * (2 * t) = 4 * t by omega]⟩
            have gT := o9 ▸ hB.gt
            have oV : Occ b y0 N0 [] E.d E.V TE := occ_trans o1 (.kid (pre := []) (post := [bd]) rfl (by
              rw [d1]; have : kT b y1 (.letE E.q E.w E.V bd) TE 0 = TE := by simp [kT]
              simp only [List.length_nil, this]; simpa [hdr, serL] using Occ.here))
            have bf : Bf b y0 N0 m i 0 (k + 2) e3 TE :=
              ⟨fun t ht => by
                  rw [show 4 * t + 2 = 2 * (2 * t + 1) by omega, ev, show 2 * (2 * t + 1) = 4 * t + 2 by omega] at ht
                  obtain ⟨F, TF, f1, f2, f3, f4⟩ := hB.ti t ht
                  refine ⟨F, TF, f1, f2, ?_, ?_⟩
                  · rw [show 4 * t + 2 = 2 * (2 * t + 1) by omega, ev, show 2 * (2 * t + 1) = 4 * t + 2 by omega]; exact f3
                  · rw [show 4 * t = 2 * (2 * t) by omega, ev, show 2 * (2 * t) = 4 * t by omega]; exact f4,
                fun F hF => (hB.mt.ext x1) F (by rw [o9]; simp [hF]), (GT.suf (X := [E]) (GT.suf gT)), by omega, by omega, by omega, by omega, by omega,
                fun F hF => hB.qb F (by rw [o9]; simp [hF])⟩
            have hzV := occ_at oV W.at_
            have waV := occ_wa oV W.wa
            have lV := occ_range oV
            obtain ⟨m1, e1, a1, a2, ⟨y', a3⟩, a4, a5, a6, a7, a8⟩ : ∃ m1 e1, m1 ≤ m ∧ i + (un1 E.V (era b E.V (rho b TE))).ser.length + 4 * m1 ≤ i + 4 * m ∧
                (∃ y', w24 m1 x z (u b) (u (i + (un1 E.V (era b E.V (rho b TE))).ser.length)) y' (u 0) (u (k + 2)) e1 = 1) ∧
                Bf b y0 N0 m1 (i + (un1 E.V (era b E.V (rho b TE))).ser.length) 0 (k + 2) e1 TE ∧ Ext (k + 2) e3 e1 ∧ SerAt x i (un1 E.V (era b E.V (rho b TE))).ser ∧
                Ok b E.V (sc TE) false E.d ∧ Need b TE (fun q => fst q b E.V E.d) := by
              obtain ⟨c0, c1, l, hl, hiff⟩ := ser_one E.V waV.hd
              have h30 : bget z (u E.d) = c0 := by have := sa_get (j := 0) hzV (by rw [hl]; simp) (by omega); rw [hl] at this; exact this
              have h31 : bget z (u E.d + 1) = c1 := by rw [lit 1, u_add]; have := sa_get (j := 1) hzV (by rw [hl]; simp) (by omega); rw [hl] at this; exact this
              rw [h30, h31] at h
              rcases one_or E.V with ⟨c, hV⟩ | hV
              · rw [ite_eq_left (hiff.2 ⟨c, hV⟩), lit 2, u_add] at h
                rw [hV] at oV ⊢
                rw [era_un1]
                obtain ⟨m1, e1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := IH m (by omega) c TE i (E.d + 2) 0 (k + 2) e3
                  (occ_trans oV (.kid (pre := []) (post := []) rfl (by simpa [hdr, serL, kT] using Occ.here))) bf h
                refine ⟨m1, e1, a1, a2, ⟨_, a3⟩, a4, a5, a6, ⟨by simpa using a7, trivial⟩, fun E' T' hs hf => a8 E' T' hs ?_⟩
                simp only [fst, fstL] at hf ⊢
                split at hf
                · exact absurd rfl hf
                · exact hf
              · rw [ite_eq_right (fun e => by obtain ⟨c, e⟩ := hiff.1 e; exact hV c e)] at h
                rw [un1_np hV]
                obtain ⟨m1, e1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := IH m (by omega) E.V TE i E.d 0 (k + 2) e3 oV bf h
                exact ⟨m1, e1, a1, a2, ⟨_, a3⟩, a4, a5, a6, by simpa using a7, a8⟩
            -- back from the value
            by_cases m0 : m1 = 0
            · subst m0; simp [w24] at a3
            obtain ⟨m2, rfl⟩ : ∃ m2, m1 = m2 + 1 := ⟨m1 - 1, by omega⟩
            have kl1 := a4.kl; have el1 := a4.el
            simp only [w24, beq_iff_eq] at a3
            rw [ite_eq_left (show u 0 = 0 from rfl), ite_eq_right (uE_ne (by omega) (by omega)), lit 2, lit 1, lit 3, u_mul, u_sub (by omega) (by omega), u_sub (by omega) (by omega),
              u_sub (by omega) (by omega), show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega, show 2 * (k + 2) - 3 = 2 * k + 1 by omega, bget_u _ (by omega), bget_u _ (by omega),
              a5.1 (k + 1) (by omega), a5.1 k (by omega), s4, ite_eq_left (by omega), s4, ite_eq_right (by omega), s2, ite_eq_left rfl, Nat.add_sub_cancel] at a3
            have er : era b (.loc E.q w) (rho b T) = un1 E.V (era b E.V (rho b TE)) := by
              simp only [era]; rw [ite_eq_right hs, o9]; exact rho_suf gT
            have x2 : Ext k e e1 := x1.trans a5 (by omega)
            refine ⟨m2, e1, by omega, by rw [er]; omega, by rw [er]; exact a3, ?_, x2, by rw [er]; exact a6, fun _ => ?_, fun E' T' hs' hf => ?_⟩
            · rw [er]; exact ⟨a4.ti, hB.mt.ext x2, hB.gt, by omega, a4.el, by have := a4.i; omega, by omega, by omega, hB.qb⟩
            · rw [o9]; exact List.mem_map.2 ⟨E, by simp, by rw [uy, ew]⟩
            · have q0 : E.q = E'.q := by
                simp only [fst] at hf; by_cases h : E.q = E'.q
                · exact h
                · rw [ite_eq_right h] at hf; exact absurd rfl hf
              obtain ⟨X', hX⟩ := hs'
              have := suf_uniq q0 (o9.symm.trans hX.symm) gT
              rw [← this]; exact .mk a7 a8
          · simp [c2] at h
        · rw [ite_eq_right c1, ite_eq_right k0_ne] at h; exact absurd h (by decide)
    | letE s w v bd =>
      have he : s < 2 ^ 64 ∧ w < 2 ^ 64 := ⟨Nat.lt_trans he.1 (by decide), Nat.lt_trans he.2 (by decide)⟩
      rw [show bget z (u y) = 5 from g0, show bget z (u y + 1) = u s from g1 (by simp [hdr]), show bget z (u y + 2) = u w from g2 (by simp [hdr])] at h
      by_cases hs : s < b
      · simp only [show ¬ (5 : UInt64) = 2 by decide, show ¬ (5 : UInt64) = 6 by decide, show ¬ (5 : UInt64) = 11 by decide, u_lt he.1 b64, hs, ite_false, ite_true, k0_ne, ne_eq,
          not_true_eq_false, show ¬ (0 : UInt64) = 1 by decide] at h
        exact gen hs h
      · simp only [u_lt he.1 b64, hs, ite_false, ite_true] at h
        have hbs : b ≤ s := by omega
        have r1 := rg; simp only [RgB, Rg] at r1
        have sn := (r1.1 hbs).1
        have wv := wa.kid v (by simp [kids]); have wbd := wa.kid bd (by simp [kids])
        have l1 : (Nd.letE s w v bd).ser.length = 3 + v.ser.length + bd.ser.length := by simp [Nd.ser]; omega
        have e3 : (u y + 3 : UInt64) = u (y + 3) := by rw [lit 3, u_add]
        have hz3 : SerAt z (y + 3) v.ser ∧ SerAt z (y + 3 + v.ser.length) bd.ser := by
          have : SerAt z y ([5, u s, u w] ++ (v.ser ++ bd.ser)) := by simpa [Nd.ser, toU'] using hz
          exact this.app.2.app
        rw [e3] at h
        rcases hp : w27 16777216 e (u s) (u w) (u (y + 3)) with ⟨e1, r0⟩
        simp only [hp] at h
        by_cases hr0 : r0 = 0
        · rw [ite_eq_left hr0] at h; exact absurd h (by decide)
        rw [ite_eq_right hr0] at h
        obtain ⟨v0, v1, v2, v3, v4⟩ := w27_spec _ hp hr0 (uE_ne (by omega) (by omega)) (by omega) el
        have hw : 0 < w := by
          rcases Nat.eq_zero_or_pos w with h0 | h0
          · have : u (y + 3) = u 1 := v0 h0
            have := (u_inj (by omega) (by omega)).1 this; omega
          · exact h0
        obtain ⟨t1, t2, t3⟩ := ti_mark W hB.ti v3 v4
        have x1 : Ext k e e1 := ext_mark (uE_ne (by omega) (by omega)) v4
        have dj := dj_of hB.mt hB.gt hw v3
        have w5 := w32_eq hz wv.hd (by omega)
        by_cases hF : isF v = true
        · rw [ite_eq_left (w5.2 hF)] at h
          split at h
          · rename_i hsh
            obtain ⟨rfl, q, rfl⟩ := free_shape hz wv hF (by omega) he.2 hsh
            have lv : (Nd.prim 10 [Nd.loc q 1]).ser.length = 5 := by simp [Nd.ser, serL]
            have oc : Occ b y0 N0 [] (y + 8) bd T := occ_trans hO (.kid (pre := [.prim 10 [.loc q 1]]) (post := []) rfl (by
              have : kT b y (.letE s 1 (.prim 10 [.loc q 1]) bd) T 1 = T := by simp [kT, isF]
              simp only [List.length_singleton, this]; simpa [hdr, serL, lv] using Occ.here))
            obtain ⟨m1, e2, a1, a2, a3, a4, a5, a6, a7, a8⟩ := IH m (by omega) bd T i (y + 8) n k e1 oc
              ⟨t1, hB.mt.ext x1, hB.gt, by omega, by omega, by omega, by omega, by omega, hB.qb⟩ (by rw [← u_add]; exact h)
            have er : era b (.letE s 1 (.prim 10 [.loc q 1]) bd) (rho b T) = era b bd (rho b T) := by simp only [era]; rw [ite_eq_right hs, ite_eq_left hF]
            refine ⟨m1, e2, by omega, by rw [er]; omega, ?_, by rw [er]; exact a4, x1.trans a5 (Nat.le_refl _), by rw [er]; exact a6, ?_, fun E' T' hs' hf => a8 E' T' hs' ?_⟩
            · rw [er, l1, lv, show y + (3 + 5 + bd.ser.length) = y + 8 + bd.ser.length by omega]; exact a3
            · simp only [Ok]; rw [ite_eq_right hs, ite_eq_left hF, lv]; exact ⟨dj, trivial, ⟨q, rfl⟩, a7⟩
            · simp only [fst] at hf; rw [ite_eq_right hs, ite_eq_left hF, lv] at hf; exact hf
          · exact absurd h (by decide)
        · have hF' : isF v = false := by simpa using hF
          rw [ite_eq_right (fun h => hF (w5.1 h)), w3_one hz3.1 wv (by omega) (by omega)] at h
          have w11e := w11_run (z := z) (q := s) (b := b) he.1 b64 67108864 [bd] (y + 3 + v.ser.length) (by simpa [serL] using hz3.2) (by simpa using wbd) (by omega)
            (by simp [serL]; omega) (by simp [serL]; omega) (by simp [serL]; omega)
          have f1 : fstL s b [bd] (y + 3 + v.ser.length) = fst s b bd (y + 3 + v.ser.length) := by simp only [fstL]; split <;> simp_all
          rw [f1, show (u [bd].length : UInt64) = 1 from rfl] at w11e
          rw [w11e] at h
          by_cases hu : fst s b bd (y + 3 + v.ser.length) = 0
          · rw [hu, ite_eq_left (show u 0 = 0 from rfl)] at h; exact absurd h (by decide)
          obtain ⟨w', X, o6⟩ := fst_occ (q := s) (b := b) _ bd (Nat.le_refl _) (y + 3 + v.ser.length) hu []
          have r6 := occ_range o6
          have := ser_pos' (.loc s w')
          rw [ite_eq_right (uE_ne (by omega) (by omega)), show (4 * u s + 2 : UInt64) = u (4 * s + 2) by rw [lit 4, lit 2, u_mul, u_add]] at h
          obtain ⟨s1, s2⟩ := w0_spec (e := e1) (j := 4 * s + 2) (u (fst s b bd (y + 3 + v.ser.length))) (by omega) (by omega) (by omega)
          generalize he2 : w0 e1 (u (4 * s + 2)) (u (fst s b bd (y + 3 + v.ser.length))) = e2 at h s1 s2
          have hE : NmAt b y0 N0 (mkE b s w v bd y) T := ⟨y, bd, hO, hbs, hF', rfl, hu⟩
          have kt : kT b y (.letE s w v bd) T 1 = mkE b s w v bd y :: T := by simp [kT, hbs, hF']
          have oc : Occ b y0 N0 [] (y + 3 + v.ser.length) bd (mkE b s w v bd y :: T) := occ_trans hO (.kid (pre := [v]) (post := []) rfl (by
            simp only [List.length_singleton, kt]; simpa [hdr, serL] using Occ.here))
          have x2 : Ext k e1 e2 := ⟨fun j _ => by rw [s2, ite_eq_right (by omega)], fun j hj => by rw [s2, ite_eq_right (by omega)]; exact hj⟩
          have x3 := x1.trans x2 (Nat.le_refl _)
          have ti2 : TI b y0 N0 e2 := fun j hj => by
            by_cases hjs : j = s
            · subst hjs
              refine ⟨_, T, hE, rfl, by rw [s2, ite_eq_left rfl]; rfl, ?_⟩
              rw [s2, ite_eq_right (by omega), v4, ite_eq_left ⟨rfl, hw⟩]; rfl
            · rw [s2, ite_eq_right (by omega)] at hj
              obtain ⟨F, TF, f1, f2, f3, f4⟩ := t1 j hj
              exact ⟨F, TF, f1, f2, by rw [s2, ite_eq_right (by omega)]; exact f3, by rw [s2, ite_eq_right (by omega)]; exact f4⟩
          have mt2 : MT e2 (mkE b s w v bd y :: T) := fun F hF t ht => by
            rcases List.mem_cons.1 hF with rfl | hF
            · simp only [mkE] at ht ⊢
              rw [s2, ite_eq_right (by omega), v4]; split
              · exact uE_ne (by omega) (by omega)
              · rw [ite_eq_left ⟨t, ht, rfl⟩]; decide
            · exact (hB.mt.ext x3) F hF t ht
          have gt2 : GT (mkE b s w v bd y :: T) := by
            refine ⟨fun F hF => ?_, List.pairwise_cons.2 ⟨fun F hF => ?_, hB.gt.2⟩⟩
            · rcases List.mem_cons.1 hF with rfl | hF
              · exact hw
              · exact hB.gt.1 F hF
            · exact dj (F.q, F.w, F.u) (List.mem_map.2 ⟨F, hF, rfl⟩)
          obtain ⟨m1, e4, a1, a2, a3, a4, a5, a6, a7, a8⟩ := IH m (by omega) bd _ i (y + 3 + v.ser.length) n k e2 oc
            ⟨ti2, mt2, gt2, by omega, by omega, by omega, by omega, by omega, fun F hF => by
              rcases List.mem_cons.1 hF with rfl | hF
              · exact hbs
              · exact hB.qb F hF⟩ h
          have er : era b (.letE s w v bd) (rho b T) = era b bd (rho b (mkE b s w v bd y :: T)) := by
            simp only [era]; rw [ite_eq_right hs, ite_eq_right hF]; rfl
          have ov : Okv b (mkE b s w v bd y :: T) := a8 _ _ (List.suffix_refl _) hu
          obtain ⟨ov1, ov2⟩ : Ok b v (sc T) false (y + 3) ∧ Need b T (fun q => fst q b v (y + 3)) := by
            cases ov with
            | mk h1 h2 => exact ⟨h1, h2⟩
          refine ⟨m1, e4, by omega, by rw [er]; omega, ?_, ?_, x3.trans a5 (Nat.le_refl _), by rw [er]; exact a6, ?_, fun E' T' hs' hf => ?_⟩
          · rw [er, l1, show y + (3 + v.ser.length + bd.ser.length) = y + 3 + v.ser.length + bd.ser.length by omega]; exact a3
          · rw [er]; exact ⟨a4.ti, hB.mt.ext (x3.trans a5 (Nat.le_refl _)), hB.gt, a4.kl, a4.el, a4.i, a4.n, a4.k, hB.qb⟩
          · simp only [Ok]; rw [ite_eq_right hs, ite_eq_right hF]; exact ⟨dj, hw, hu, ov1, a7⟩
          · simp only [fst] at hf; rw [ite_eq_right hs, ite_eq_right hF] at hf
            by_cases h0 : fst E'.q b v (y + 3) = 0
            · rw [ite_eq_left h0] at hf
              exact a8 E' T' (hs'.trans (List.suffix_cons _ _)) hf
            · exact ov2 E' T' hs' h0

/-- **the eraser**: where `w3` finds a tree and `w24` says 1, z holds a node N; and if the ownership check gives the ranges and arities of N's new slots, then x holds N
without its names and frees, and N has passed every condition of `Ok` -/
theorem erase_ok {x z : Buf} {b n i y : Nat} (hbn : b ≤ n) (hn : n ≤ 2 ^ 21) (hy : 0 < y) (hy2 : y < 2 ^ 39) (hi : i < 2 ^ 41)
    (h3 : w3 16777216 z (u y) 1 ≠ 0) (h : w24 16777216 x z (u b) (u i) (u y) 1 0 bnew = 1) :
    ∃ N, WA N ∧ SerAt z y N.ser ∧ N.ser.length ≤ 3 * 16777216 ∧ ∀ {D : List Sig} {I : List Bool}, (RgB D I b n N → SerAt x i (era b N fun _ => .const 0).ser ∧ Ok b N [] true y) := by
  obtain ⟨l, l1, l2, l3, l4⟩ := w3_parse 16777216 1 y h3 (by omega) (by omega)
  match l, l1 with
  | [N], _ =>
    simp only [serL, List.append_nil] at l3 l4
    refine ⟨N, l2 N (by simp), l3, l4, fun {D I} hr => ?_⟩
    have W : Wk z b n y N D I := ⟨l3, l2 N (by simp), hr, hn, by omega, hy, by omega, hbn⟩
    obtain ⟨_, _, -, -, -, -, -, a6, a7, -⟩ := node_walk (x := x) W _ 16777216 (Nat.lt_succ_self _) N [] i y 0 0 bnew .here
      ⟨fun j hj => absurd (by simp [bnew]) hj, fun _ h => (by cases h), ⟨fun _ h => (by cases h), .nil⟩, by omega, by simp [bnew], by omega, by omega, by omega, fun _ h => (by cases h)⟩ h
    exact ⟨a6, a7⟩

/-! ## the assumptions can be met -/
def exX : Buf := List.replicate 6 0 ++ exOld.body.ser
def exZ : Buf := List.replicate 6 0 ++ exNew.body.ser
theorem ex_w3 : w3 16777216 exZ (u 6) 1 ≠ 0 := by decide
theorem ex_w24 : w24 16777216 exX exZ (u 0) (u 6) (u 6) 1 0 bnew = 1 := by decide
/-- the words of `exNew` (two names, one free) pass both functions -/
theorem ex_erase : ∃ N, WA N ∧ SerAt exZ 6 N.ser ∧ (RgB [] [] 0 3 N → SerAt exX 6 (era 0 N fun _ => .const 0).ser ∧ Ok 0 N [] true 6) := by
  obtain ⟨N, a, b, _, c⟩ := erase_ok (b := 0) (n := 3) (by decide) (by decide) (by decide) (by decide) (by decide) ex_w3 ex_w24
  exact ⟨N, a, b, c⟩
/-- with another width of the `free`'s name (word 25) they do not -/
example : w24 16777216 exX (exZ.set 25 2) (u 0) (u 6) (u 6) 1 0 bnew = 0 := by decide
end NanoMain
