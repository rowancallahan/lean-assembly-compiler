/- Nano/Lexer/SmlSound2: the code of the small forms (Nano/Lexer/Sml.lean) against `SmlSpec`, part 2: parameters in front of the `:` of a def with equations (`defn`). -/
import Nano.Lexer.SmlSound1
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-- where a place below the end is, its word; else 0 -/
theorem wordAt (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) {c : UInt64} (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) :
    ((if i < e then bget t i else 0) == c) = true ↔ ∃ L', L = [c] :: L' ∧ TokIn t e (i + 1) L' := by
  cases L with
  | nil =>
    have h : i = e := h
    subst h; rw [ite_eq_right (UInt64.lt_irrefl i)]; simp [Ne.symm c0]
  | cons a L =>
    rw [ite_eq_left h.lt, beq_iff_eq, ← h.one T c c5 c14]
    constructor
    · intro hc; subst hc
      have hb := (h.one T c c5 c14).1 rfl
      have e1 := (t0_one t i T h.1 (hb ▸ c5) (hb ▸ c14)).1
      have e2 : t0 t i = i + 1 := UInt64.toNat_inj.1 (by rw [e1, add1 (by have := h.1; omega)])
      exact ⟨L, rfl, e2 ▸ h.2.2.2.2⟩
    · rintro ⟨L', h1, -⟩; exact (List.cons.inj h1).1

theorem add1_lt (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) : (i + 1).toNat = i.toNat + 1 := add1 (by have := h.1; omega)

/-- writing a part of the text -/
theorem cp (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) (o : Buf) : t6 16777216 t i e o = o ++ L.flatten := by
  rw [h.flat, t6_eq _ t i e o T he (by have := h.le; omega) (by omega)]

theorem isNm_iff {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) : isNm a = true ↔ bget t i = 14 := by simp [isNm, h.head]

/-- the names -/
theorem t503_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i : UInt64), TokIn t e i L → L.length < n →
    TokIn t (t503 n t e i) i (L.takeWhile isNm) ∧ TokIn t e (t503 n t e i) (L.dropWhile isNm)
  | 0, _, _, _, h => by omega
  | n + 1, [], i, h, _ => by
    have h : i = e := h
    subst h; rw [t503, ite_eq_right (UInt64.lt_irrefl i)]; exact ⟨rfl, rfl⟩
  | n + 1, a :: L, i, h, hn => by
    rw [t503, ite_eq_left h.lt]
    by_cases c : bget t i = 14
    · rw [ite_eq_left (bT c), List.takeWhile_cons_of_pos ((isNm_iff h).2 c), List.dropWhile_cons_of_pos ((isNm_iff h).2 c)]
      obtain ⟨h1, h2⟩ := t503_sound T n L _ h.2.2.2.2 (by simp at hn; omega)
      exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h1⟩, h2⟩
    · have c' : ¬ isNm a = true := fun x => c ((isNm_iff h).1 x)
      rw [ite_eq_right (by simpa using c), List.takeWhile_cons_of_neg c', List.dropWhile_cons_of_neg c']; exact ⟨rfl, h⟩

theorem len_lt (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) : L.length < 16777216 := by have := h.le; omega
theorem nil_iff {e i : UInt64} {L : List W} (h : TokIn t e i L) : L = [] ↔ e = i := by
  constructor
  · rintro rfl; exact (show i = e from h).symm
  · rintro rfl; have := h.le; exact List.eq_nil_of_length_eq_zero (by omega)

/-- what `t504` finds -/
def Grp (t : Buf) (e i : UInt64) (L : List W) : Option (List W × List W × List W) → UInt64 × UInt64 → Prop
  | none, r => r.1 = 0
  | some (ns, A, R), (p, q) => i.toNat < p.toNat ∧ p.toNat < q.toNat ∧ q.toNat < e.toNat ∧ (∀ a ∈ ns, isNm a = true) ∧ ns ≠ [] ∧ L = [6] :: ns ++ [8] :: A ++ [7] :: R ∧
      TokIn t p (i + 1) ns ∧ TokIn t q (p + 1) A ∧ TokIn t e (q + 1) R

theorem t504_sound (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) : Grp t e i L (grp L) (t504 t e i) := by
  unfold t504
  by_cases c6 : ((if i < e then bget t i else 0) == 6) = true
  case neg =>
    rw [ite_eq_right c6]
    have : grp L = none := by
      rw [grp.eq_def]; split
      · rename_i r; exact absurd ((wordAt T h (by decide) (by decide) (by decide)).2 ⟨r, rfl, by
          have hb := (h.one T 6 (by decide) (by decide)).1 rfl
          have e1 := (t0_one t i T h.1 (by rw [hb]; decide) (by rw [hb]; decide)).1
          exact (UInt64.toNat_inj.1 (by rw [e1, add1_lt T h]) : t0 t i = i + 1) ▸ h.2.2.2.2⟩) c6
      · rfl
    rw [this]; rfl
  obtain ⟨r, rfl, hr⟩ := (wordAt T h (by decide) (by decide) (by decide)).1 c6
  have i1 := add1_lt T h
  rw [ite_eq_left c6]
  obtain ⟨n1, n2⟩ := t503_sound T 16777216 r (i + 1) hr (len_lt T hr he)
  generalize hp : t503 16777216 t e (i + 1) = p at n1 n2 ⊢
  have p0 : p ≠ 0 := by rintro rfl; have := n1.le; rw [i1] at this; simp at this
  dsimp only
  have p0' : (p == 0) = false := by simpa using p0
  simp only [p0', Bool.false_eq_true, ite_false]
  simp only [grp]
  by_cases cn : p = i + 1
  · have : r.takeWhile isNm = [] := (nil_iff n1).2 cn
    have cn' : (p == i + 1) = true := by simpa using cn
    simp only [cn', ite_true, this, true_or, show ((0 : UInt64) == 8) = false from rfl, Bool.false_eq_true, ite_false]
    split
    · split <;> rfl
    · rfl
  have hn : r.takeWhile isNm ≠ [] := fun x => cn ((nil_iff n1).1 x)
  have cn' : (p == i + 1) = false := by simpa using cn
  simp only [cn', Bool.false_eq_true, ite_false]
  by_cases c8 : ((if p < e then bget t p else 0) == 8) = true
  case neg =>
    rw [ite_eq_right c8]
    split
    · rename_i r1 hr1
      rw [hr1] at n2
      exact absurd (by
        rw [ite_eq_left n2.lt, (n2.one T 8 (by decide) (by decide)).1 rfl]; rfl) c8
    · rfl
  obtain ⟨r1, hr1, h1⟩ := (wordAt T n2 (by decide) (by decide) (by decide)).1 c8
  rw [hr1] at n2 ⊢
  have p1 := add1_lt T n2
  rw [ite_eq_left c8]
  obtain ⟨q1, q2⟩ := t501_sound T (e := e) (c1 := 7) (c2 := 7) (by decide) (by decide) (ks := []) (fun a => by simp) 16777216 r1 (p + 1) 0 h1 (len_lt T h1 he) (by have := len_lt T h1 he; simpa using this)
  rw [show (0 : UInt64).toNat = 0 from rfl] at q1 q2
  generalize hq : t501 16777216 t e 7 7 (p + 1) 0 = q at q1 q2 ⊢
  have ha := upTo_app [] r1 0
  obtain ⟨A, R, hA⟩ : ∃ A R, upTo [] r1 0 = (A, R) := ⟨_, _, rfl⟩
  simp only [hA] at q1 q2 ha ⊢
  by_cases ca : q = p + 1
  · have : A = [] := (nil_iff q1).2 ca
    have ca' : (q == p + 1) = true := by simpa using ca
    simp only [ca', ite_true, this, or_true, show ((0 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false]
    split <;> rfl
  have hA' : A ≠ [] := fun x => ca ((nil_iff q1).1 x)
  have ca' : (q == p + 1) = false := by simpa using ca
  simp only [ca', Bool.false_eq_true, ite_false]
  by_cases c7 : ((if q < e then bget t q else 0) == 7) = true
  case neg =>
    rw [ite_eq_right c7]
    split
    · exact absurd (by rw [ite_eq_left q2.lt, (q2.one T 7 (by decide) (by decide)).1 rfl]; rfl) c7
    · rfl
  obtain ⟨R', rfl, h2⟩ := (wordAt T q2 (by decide) (by decide) (by decide)).1 c7
  rw [ite_eq_left c7]
  simp only [hn, hA', or_self, ite_false]
  have l1 := n1.le; have l2 := q1.le; have l3 := q2.le
  have l4 := List.length_pos_iff.2 hA'
  simp only [List.length_cons] at l3
  refine ⟨by omega, by omega, by omega, fun a ha => ?_, hn, ?_, n1, q1, h2⟩
  · exact List.all_eq_true.1 (List.all_takeWhile (p := isNm) (l := r)) a ha
  · rw [List.cons_append, List.cons_append, List.append_assoc, List.cons_append, ← ha, ← hr1, List.takeWhile_append_dropWhile]

/-- `w` for each name -/
theorem t505_sound (T : t.length < 16777216) {p a b : UInt64} {A : List W} (hA : TokIn t b a A) (hb : b.toNat ≤ t.length) : ∀ (n : Nat) (ns : List W) (i : UInt64) (o : Buf), TokIn t p i ns → ns.length < n →
    t505 n t i p a b o = o ++ (ns.flatMap fun _ => A ++ [[17]]).flatten
  | 0, _, _, _, _, h => by omega
  | n + 1, [], i, o, h, _ => by
    have h : i = p := h
    subst h; rw [t505, ite_eq_right (UInt64.lt_irrefl i)]; simp
  | n + 1, x :: ns, i, o, h, hn => by
    rw [t505, ite_eq_left h.lt, t505_sound T hA hb n ns _ _ h.2.2.2.2 (by simp at hn; omega), cp T hA hb]
    simp [t26, bpush]

theorem TokIn.pos {e i : UInt64} {L : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) : i.toNat + L.flatten.length = e.toNat := by
  have := h.le; rw [h.flat, slice_len (by omega) he]; omega

theorem grp_len {L ns A R : List W} (h : L = [6] :: ns ++ [8] :: A ++ [7] :: R) : R.length + 3 ≤ L.length := by
  subst h; simp only [List.length_append, List.length_cons]; omega

/-- a group, and where the code found it -/
theorem grp_some (T : t.length < 16777216) {e i : UInt64} {L ns A R : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) (hg : grp L = some (ns, A, R)) :
    ∃ p q, t504 t e i = (p, q) ∧ p ≠ 0 ∧ (i.toNat < q.toNat ∧ p.toNat < q.toNat) ∧ (q + 1).toNat = q.toNat + 1 ∧ R.length + 3 ≤ L.length ∧ ns.length < 16777216 ∧
      q.toNat ≤ t.length ∧ TokIn t p (i + 1) ns ∧ TokIn t q (p + 1) A ∧ TokIn t e (q + 1) R := by
  have g := t504_sound T h he
  rw [hg] at g
  rcases hpq : t504 t e i with ⟨p, q⟩
  rw [hpq] at g
  obtain ⟨g1, g2, g3, -, -, g4, g5, g6, g7⟩ := g
  have := grp_len g4; have := len_lt T h he; have := g5.le
  exact ⟨p, q, rfl, by rintro rfl; simp at g1, ⟨by omega, g2⟩, add1 (by omega), by omega, by omega, by omega, g5, g6, g7⟩
theorem grp_none (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) (he : e.toNat ≤ t.length) (hg : grp L = none) : (t504 t e i).1 = 0 := by
  have g := t504_sound T h he; rw [hg] at g; exact g

/-- the groups: where they end -/
theorem t507_sound (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i : UInt64), TokIn t e i L → L.length < n → L.length ≤ f →
    TokIn t e (t507 n t e i) (groups f L).2 ∧ i.toNat ≤ (t507 n t e i).toNat
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, 0, L, i, h, _, hf => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    have g := grp_none T h he rfl
    simp only [t507, g, groups]; exact ⟨h, Nat.le_refl _⟩
  | n + 1, f + 1, L, i, h, hn, hf => by
    simp only [groups]
    cases hg : grp L with
    | none => simp only [t507, grp_none T h he hg]; exact ⟨h, Nat.le_refl _⟩
    | some x =>
      obtain ⟨ns, A, R⟩ := x
      obtain ⟨p, q, g1, g2, g3, g4, g5, -, -, -, -, g6⟩ := grp_some T h he hg
      have p0 : (p == 0) = false := by simpa using g2
      simp only [t507, g1, p0, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := t507_sound T he n f R (q + 1) g6 (by omega) (by omega)
      exact ⟨h1, by omega⟩

theorem grp_full {L ns A R : List W} (h : grp L = some (ns, A, R)) : L = [6] :: ns ++ [8] :: A ++ [7] :: R ∧ ∀ a ∈ ns, isNm a = true := by
  rw [grp.eq_def] at h; split at h
  · rename_i r
    split at h
    · rename_i r1 hr
      split at h
      rename_i A' r2 hu
      split at h
      · rename_i r3
        dsimp only at h
        split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := upTo_app [] r1 0; rw [hu] at this
          refine ⟨?_, fun a ha => List.all_eq_true.1 (List.all_takeWhile (p := isNm) (l := r)) a ha⟩
          dsimp only at this
          have e : r = r.takeWhile isNm ++ [8] :: (A' ++ [7] :: r3) := by rw [← this, ← hr, List.takeWhile_append_dropWhile]
          exact (congrArg ([6] :: ·) e).trans (by simp)
      · cases h
    · cases h
  · cases h
theorem grp_app {L ns A R : List W} (h : grp L = some (ns, A, R)) : ∃ X, L = X ++ R := ⟨[6] :: ns ++ [8] :: A ++ [[7]], by rw [(grp_full h).1]; simp⟩
theorem groups_app : ∀ (f : Nat) (L : List W), ∃ X, L = X ++ (groups f L).2
  | 0, L => ⟨[], rfl⟩
  | f + 1, L => by
    simp only [groups]
    cases hg : grp L with
    | none => exact ⟨[], rfl⟩
    | some x =>
      obtain ⟨ns, A, R⟩ := x
      obtain ⟨X, hX⟩ := grp_app hg; obtain ⟨Y, hY⟩ := groups_app f R
      exact ⟨X ++ Y, by dsimp only; rw [List.append_assoc, ← hY]; exact hX⟩

/-- what is written for the groups, `w ns A` for each -/
theorem groups_loop (T : t.length < 16777216) {e u : UInt64} (he : e.toNat ≤ t.length) {F : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf} {w : List W → List W → List W} {g : Buf → UInt64 → UInt64 → UInt64 → Buf → Buf}
    (F1 : ∀ n i o, F (n + 1) t e i u o = if i < u then F n t e ((t504 t e i).2 + 1) u (g t i (t504 t e i).1 (t504 t e i).2 o) else o)
    (hg : ∀ i p q ns A o, TokIn t p (i + 1) ns → TokIn t q (p + 1) A → ns.length < 16777216 → p.toNat < q.toNat → q.toNat ≤ t.length → g t i p q o = o ++ (w ns A).flatten) :
    ∀ (n f : Nat) (L : List W) (i : UInt64) (o : Buf), TokIn t e i L → TokIn t e u (groups f L).2 → L.length < n →
    F n t e i u o = o ++ ((groups f L).1.flatMap fun (ns, A) => w ns A).flatten
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, f, L, i, o, h, hu, hn => by
    have stop : groups f L = ([], L) → F (n + 1) t e i u o = o ++ ((groups f L).1.flatMap fun (ns, A) => w ns A).flatten := fun hs => by
      rw [hs] at hu ⊢
      dsimp only at hu ⊢
      have : i = u := UInt64.toNat_inj.1 (by have := h.pos he; have := hu.pos he; omega)
      subst this; rw [F1, ite_eq_right (UInt64.lt_irrefl i)]; simp
    cases f with
    | zero => exact stop rfl
    | succ f =>
      cases hg' : grp L with
      | none => exact stop (by simp only [groups, hg'])
      | some x =>
        obtain ⟨ns, A, R⟩ := x
        obtain ⟨p, q, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := grp_some T h he hg'
        simp only [groups, hg'] at hu ⊢
        have hlt : i < u := by
          have h1 := g10.pos he; have h2 := hu.pos he
          have h3 : (groups f R).2.flatten.length ≤ R.flatten.length := by
            obtain ⟨X, hX⟩ := groups_app f R
            have := congrArg (fun l => (List.flatten l).length) hX; simp only [List.flatten_append, List.length_append] at this; omega
          exact UInt64.lt_iff_toNat_lt.2 (by omega)
        rw [F1, ite_eq_left hlt, g1]
        dsimp only
        rw [groups_loop T he F1 hg n f R (q + 1) _ g10 hu (by omega), hg i p q ns A o g8 g9 g6 g3.2 g7]
        simp

theorem t509_sound (T : t.length < 16777216) {p : UInt64} (hp : p.toNat ≤ t.length) : ∀ (n : Nat) (ns : List W) (i : UInt64) (o : Buf), TokIn t p i ns → ns.length < n →
    t509 n t i p o = o ++ (ns.flatMap fun a => [a, [15]]).flatten
  | 0, _, _, _, _, h => by omega
  | n + 1, [], i, o, h, _ => by
    have h : i = p := h
    subst h; rw [t509, ite_eq_right (UInt64.lt_irrefl i)]; simp
  | n + 1, a :: ns, i, o, h, hn => by
    rw [t509, ite_eq_left h.lt, t509_sound T hp n ns _ _ h.2.2.2.2 (by simp at hn; omega), t6_eq _ t i _ o T h.2.2.1 (by have := h.2.1; omega) (by have := h.2.2.1; omega), ← h.2.2.2.1]
    simp [t26, bpush]

theorem t508_sound (T : t.length < 16777216) {e u i : UInt64} (he : e.toNat ≤ t.length) {f : Nat} {L : List W} (o : Buf) (h : TokIn t e i L) (hu : TokIn t e u (groups f L).2) :
    t508 16777216 t e i u o = o ++ ((groups f L).1.flatMap fun (ns, A) => ns.flatMap fun _ => A ++ [[17]]).flatten :=
  groups_loop T he (F := t508) (w := fun ns A => ns.flatMap fun _ => A ++ [[17]]) (g := fun t i p q o => t505 16777216 t (i + 1) p (p + 1) q o) (fun _ _ _ => rfl)
    (fun _ _ _ ns _ o h1 h2 h3 _ h4 => t505_sound T h2 h4 _ ns _ o h1 h3) _ f L i o h hu (len_lt T h he)

theorem t510_sound (T : t.length < 16777216) {e u i : UInt64} (he : e.toNat ≤ t.length) {f : Nat} {L : List W} (o : Buf) (h : TokIn t e i L) (hu : TokIn t e u (groups f L).2) :
    t510 16777216 t e i u o = o ++ (((groups f L).1.flatMap (·.1)).flatMap fun n => [n, [15]]).flatten := by
  rw [List.flatMap_assoc]
  exact groups_loop T he (F := t510) (w := fun ns _ => ns.flatMap fun a => [a, [15]]) (g := fun t i p _ o => t509 16777216 t (i + 1) p o) (fun _ _ _ => rfl)
    (fun _ _ _ ns _ o h1 _ h3 h5 h4 => t509_sound T (by omega) _ ns _ o h1 h3) _ f L i o h hu (len_lt T h he)

theorem t506_step (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) (n f : Nat) (L : List W) (i : UInt64) (o : Buf) (h : TokIn t e i L)
    (ih : ∀ (L' : List W) (i' : UInt64) (o' : Buf), TokIn t e i' L' → L'.length < L.length → t506 n t e i' o' = o' ++ (arrows f L').flatten) :
    t506 (n + 1) t e i o = o ++ (arrows (f + 1) L).flatten := by
  have plain : (∀ ns A r, grp L ≠ some (ns, A, [17] :: r)) → ((if (t504 t e i).1 == 0 then 0 else if (t504 t e i).2 + 1 < e then bget t ((t504 t e i).2 + 1) else 0) == 17) = false →
      t506 (n + 1) t e i o = o ++ (arrows (f + 1) L).flatten := fun h1 h2 => by
    rcases hpq : t504 t e i with ⟨p, q⟩
    rw [hpq] at h2
    rw [t506, hpq]
    dsimp only at h2 ⊢
    rw [h2]
    simp only [Bool.false_eq_true, ite_false]
    have ea : arrows (f + 1) L = (let (T, r) := upTo [[17]] L 0; match r with | [17] :: r' => T ++ [17] :: arrows f r' | _ => T ++ r) := by
      rw [arrows]; split
      · rename_i ns A r hg; exact absurd hg (h1 ns A r)
      · rfl
    obtain ⟨q1, q2⟩ := t501_sound T (e := e) (c1 := 17) (c2 := 17) (by decide) (by decide) (ks := [[17]]) (fun a => by simp) 16777216 L i 0 h (len_lt T h he) (by simpa using len_lt T h he)
    rw [show (0 : UInt64).toNat = 0 from rfl] at q1 q2
    have hap := upTo_app [[17]] L 0
    rw [ea]
    obtain ⟨A, B, hA⟩ : ∃ A B, upTo [[17]] L 0 = (A, B) := ⟨_, _, rfl⟩
    simp only [hA] at q1 q2 hap ⊢
    generalize t501 16777216 t e 17 17 i 0 = u at q1 q2 ⊢
    by_cases c : ((if u < e then bget t u else 0) == 17) = true
    · obtain ⟨B', rfl, h3⟩ := (wordAt T q2 (by decide) (by decide) (by decide)).1 c
      rw [ite_eq_left c, ih B' _ _ h3 (by rw [hap]; simp; omega), cp T q1 (by have := q2.le; omega)]
      simp [t26, bpush]
    · rw [ite_eq_right c, cp T h he, hap]
      congr 2
      split
      · rename_i B'; exact absurd (by rw [ite_eq_left q2.lt, (q2.one T 17 (by decide) (by decide)).1 rfl]; rfl) c
      · rfl
  cases hg : grp L with
  | none => exact plain (fun _ _ _ h => by rw [hg] at h; cases h) (by rw [grp_none T h he hg]; rfl)
  | some x =>
    obtain ⟨ns, A, R⟩ := x
    obtain ⟨p, q, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := grp_some T h he hg
    have p0 : (p == 0) = false := by simpa using g2
    by_cases c : ((if q + 1 < e then bget t (q + 1) else 0) == 17) = true
    · obtain ⟨R', rfl, h3⟩ := (wordAt T g10 (by decide) (by decide) (by decide)).1 c
      have e2 : q + 2 = q + 1 + 1 := by rw [UInt64.add_assoc]; rfl
      rw [t506, g1]
      simp only [p0, Bool.false_eq_true, ite_false, c, ite_true, arrows, hg]
      rw [e2, ih R' _ _ h3 (by simp at g5; omega), t505_sound T g9 g7 _ ns _ o g8 g6]
      simp
    · refine plain (fun ns' A' r h' => ?_) ?_
      · rw [hg] at h'; cases h'
        exact c (by rw [ite_eq_left g10.lt, (g10.one T 17 (by decide) (by decide)).1 rfl]; rfl)
      · rw [g1]; simpa only [p0, Bool.false_eq_true, ite_false, Bool.not_eq_true] using c

/-- the type of the def -/
theorem t506_sound (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i : UInt64) (o : Buf), TokIn t e i L → L.length < n → L.length ≤ f →
    t506 n t e i o = o ++ (arrows f L).flatten
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, 0, L, i, o, h, hn, hf => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    exact t506_step T he n 0 [] i o h (fun _ _ _ _ h => by simp at h)
  | n + 1, f + 1, L, i, o, h, hn, hf => t506_step T he n f L i o h (fun L' i' o' h1 h2 => t506_sound T he n f L' i' o' h1 (by omega) (by omega))

/-- the clauses -/
theorem t511_sound (T : t.length < 16777216) {e a u : UInt64} (he : e.toNat ≤ t.length) {ns : List W} (hP : ∀ o, t510 16777216 t e a u o = o ++ (ns.flatMap fun n => [n, [15]]).flatten) :
    ∀ (n : Nat) (L : List W) (i m d : UInt64) (o : Buf), TokIn t e i L → L.length < n → d.toNat + L.length < 16777216 →
    t511 n t e a u i m d o = o ++ (clauses ns (m != 0) L d.toNat).flatten
  | 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, [], i, m, d, o, h, _, _ => by
    have h : i = e := h
    subst h; rw [t511, ite_eq_right (UInt64.lt_irrefl i)]; simp [clauses]
  | n + 1, x :: L, i, m, d, o, h, hn, hd => by
    have f18 := h.one T 18 (by decide) (by decide); have f19 := h.one T 19 (by decide) (by decide)
    simp only [List.length_cons] at hn hd
    have h0 : (d = 0) ↔ (d.toNat = 0) := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
    have tl := h.2.2.2.2
    have wr : ∀ o, t6 16777216 t i (t0 t i) o = o ++ x := fun o => by
      rw [t6_eq _ t i _ o T h.2.2.1 (by have := h.2.1; omega) (by have := h.2.2.1; omega), ← h.2.2.2.1]
    have hm : (if bget t i == 14 then (if m == 0 then t2 t i (t0 t i) else 0) else 0) == 1 ↔ (x = MATCH ∧ (m != 0) = false) := by
      rw [t2_eq t i _ T h.2.1 h.2.2.1, ← h.2.2.2.1]
      by_cases c14 : bget t i = 14
      · by_cases m0 : m = 0 <;> by_cases cx : x = MATCH <;> simp [c14, m0, cx]
      · have : x ≠ MATCH := by rintro rfl; have := h.head; simp [MATCH] at this; exact c14 this.symm
        simp [c14, this]
    rw [t511, ite_eq_left h.lt]
    dsimp only
    simp only [clauses]
    by_cases d0 : d = 0
    · have d0' : d.toNat = 0 := h0.1 d0
      have dz : (d == 0) = true := by simpa using d0
      simp only [dz, ite_true, d0', true_and]
      by_cases c18 : bget t i = 18
      · rw [ite_eq_left (bT c18), ite_eq_left (f18.2 c18), t511_sound T he hP n L _ 1 d _ tl (by omega) (by omega), hP, d0', f18.2 c18]
        simp [t26, bpush]
      have c18' : ¬ (bget t i == 18) = true := by simpa using c18
      rw [ite_eq_right c18', ite_eq_right (mt f18.1 c18)]
      by_cases c19 : bget t i = 19
      · rw [ite_eq_left (bT c19), ite_eq_left (f19.2 c19), t511_sound T he hP n L _ 0 d _ tl (by omega) (by omega), d0', f19.2 c19]
        simp [t26, bpush]
      have c19' : ¬ (bget t i == 19) = true := by simpa using c19
      rw [ite_eq_right c19', ite_eq_right (mt f19.1 c19)]
      by_cases cm : x = MATCH ∧ (m != 0) = false
      · rw [ite_eq_left (hm.2 cm), ite_eq_left cm, cp T h he]
      · rw [ite_eq_right (mt hm.1 cm), ite_eq_right cm]
        have e1 := t502_eq T h (d := d) (by omega); have e2 := dep_le x d.toNat
        rw [t511_sound T he hP n L _ m _ _ tl (by omega) (by rw [e1]; omega), wr, e1, d0']
        simp [dep]
    · have d0' : ¬ d.toNat = 0 := mt h0.2 d0
      have dz : (d == 0) = false := by simpa using d0
      simp only [dz, Bool.false_eq_true, ite_false, d0', false_and, show ((0 : UInt64) == 18) = false from rfl, show ((0 : UInt64) == 19) = false from rfl, show ((0 : UInt64) == 14) = false from rfl, show ((0 : UInt64) == 1) = false from rfl]
      have e1 := t502_eq T h (d := d) (by omega); have e2 := dep_le x d.toNat
      rw [t511_sound T he hP n L _ m _ _ tl (by omega) (by rw [e1]; omega), wr, e1]
      simp [dep]

/-- how long the type can get: a name in a group may bring the whole type of the group -/
theorem arrows_len (M : Nat) : ∀ (f : Nat) (L : List W), L.flatten.length ≤ M → (arrows f L).flatten.length ≤ L.flatten.length * (M + 1)
  | 0, L, _ => by simp only [arrows]; exact Nat.le_mul_of_pos_right _ (by omega)
  | f + 1, L, h => by
    rw [arrows]
    split
    · rename_i ns A r hg
      obtain ⟨g1, g2⟩ := grp_full hg
      have hn : ns.length ≤ ns.flatten.length := by
        clear hg g1
        induction ns with
        | nil => simp
        | cons a ns ih =>
          have h1 := ih (fun b hb => g2 b (List.mem_cons_of_mem _ hb))
          have h2 : 1 ≤ a.length := by have := g2 a (by simp); cases a with | nil => simp [isNm] at this | cons => simp
          simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
      have hl : L.flatten.length = 1 + ns.flatten.length + 1 + A.flatten.length + 1 + 1 + r.flatten.length := by rw [g1]; simp; omega
      have ih := arrows_len M f r (by omega)
      have h3 : (ns.flatMap fun _ => A ++ [[17]]).flatten.length = ns.length * (A.flatten.length + 1) := by
        clear hg g1 g2 hl ih hn
        induction ns with
        | nil => simp
        | cons a ns ih => rw [List.flatMap_cons, List.flatten_append, List.length_append, ih, List.length_cons, Nat.succ_mul]; simp; omega
      rw [List.flatten_append, List.length_append, h3]
      calc ns.length * (A.flatten.length + 1) + (arrows f r).flatten.length
          ≤ ns.flatten.length * (M + 1) + r.flatten.length * (M + 1) := Nat.add_le_add (Nat.mul_le_mul hn (by omega)) ih
        _ = (ns.flatten.length + r.flatten.length) * (M + 1) := (Nat.add_mul _ _ _).symm
        _ ≤ L.flatten.length * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    · have hap := upTo_app [[17]] L 0
      obtain ⟨A, B, hA⟩ : ∃ A B, upTo [[17]] L 0 = (A, B) := ⟨_, _, rfl⟩
      simp only [hA] at hap ⊢
      have hl : L.flatten.length = A.flatten.length + B.flatten.length := by rw [hap]; simp
      split
      · rename_i B'
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hl
        have ih := arrows_len M f B' (by omega)
        have e : (A ++ [17] :: arrows f B').flatten.length = A.flatten.length + 1 + (arrows f B').flatten.length := by simp; omega
        rw [e]
        calc A.flatten.length + 1 + (arrows f B').flatten.length
            ≤ (A.flatten.length + 1) * (M + 1) + B'.flatten.length * (M + 1) := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) ih
          _ = (A.flatten.length + 1 + B'.flatten.length) * (M + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ L.flatten.length * (M + 1) := Nat.mul_le_mul_right _ (by omega)
      · rw [← hap]; exact Nat.le_mul_of_pos_right _ (by omega)

/-- **a def** -/
theorem t512_sound (T : t.length < 16777216) {e i : UInt64} (he : e.toNat ≤ t.length) {L : List W} (o : Buf) (h : TokIn t e i L) (h0 : t512 t e i o ≠ []) :
    t512 t e i o = o ++ (defn L).flatten := by
  cases L with
  | nil =>
    have h' : i = e := h
    subst h'
    have hu : t507 16777216 t i i = i := by
      have := (t507_sound T he 16777216 0 [] i h (by simp) (by simp)).1; exact this
    unfold t512; rw [ite_eq_right (UInt64.lt_irrefl i)]; dsimp only
    rw [hu, ite_eq_right (UInt64.lt_irrefl i), ite_eq_right (by decide), cp T h he]; rfl
  | cons nm r =>
    have tl := h.2.2.2.2
    have wnm : ∀ o, t6 16777216 t i (t0 t i) o = o ++ nm := fun o => by
      rw [t6_eq _ t i _ o T h.2.2.1 (by have := h.2.1; omega) (by have := h.2.2.1; omega), ← h.2.2.2.1]
    unfold t512 at h0 ⊢
    rw [ite_eq_left h.lt] at h0 ⊢
    dsimp only at h0 ⊢
    obtain ⟨u1, u2⟩ := t507_sound T he 16777216 r.length r (t0 t i) tl (len_lt T tl he) (Nat.le_refl _)
    obtain ⟨X, hX⟩ := groups_app r.length r
    generalize hu : t507 16777216 t e (t0 t i) = u at h0 u1 u2 ⊢
    obtain ⟨gs, r1, hg⟩ : ∃ gs r1, groups r.length r = (gs, r1) := ⟨_, _, rfl⟩
    have hg2 : (groups r.length r).2 = r1 := by rw [hg]
    have hu' : TokIn t e u (groups r.length r).2 := u1
    rw [hg2] at u1 hX
    by_cases c8 : ((if u < e then bget t u else 0) == 8) = true
    case neg =>
      rw [ite_eq_right c8, cp T h he]
      have : defn (nm :: r) = nm :: r := by
        simp only [defn, hg]; split
        · rename_i r2
          exact absurd (by rw [ite_eq_left u1.lt, (u1.one T 8 (by decide) (by decide)).1 rfl]; rfl) c8
        · rfl
      rw [this]
    obtain ⟨r2, rfl, h2⟩ := (wordAt T u1 (by decide) (by decide) (by decide)).1 c8
    rw [ite_eq_left c8] at h0 ⊢
    obtain ⟨q1, q2⟩ := t501_sound T (e := e) (c1 := 18) (c2 := 9) (by decide) (by decide) (ks := [[18], [9]]) (fun a => by simp [or_assoc]) 16777216 r2 (u + 1) 0 h2 (len_lt T h2 he) (by simpa using len_lt T h2 he)
    rw [show (0 : UInt64).toNat = 0 from rfl] at q1 q2
    obtain ⟨A, B, hA⟩ : ∃ A B, upTo [[18], [9]] r2 0 = (A, B) := ⟨_, _, rfl⟩
    simp only [hA] at q1 q2
    generalize hb : t501 16777216 t e 18 9 (u + 1) 0 = b at h0 q1 q2 ⊢
    have hbe : b.toNat ≤ t.length := by have := q2.le; omega
    have hs : t506 16777216 t b (u + 1) bnew = (arrows A.length A).flatten := by
      rw [t506_sound T hbe 16777216 A.length A (u + 1) bnew q1 (len_lt T q1 hbe) (Nat.le_refl _)]; rfl
    rw [hs] at h0 ⊢
    generalize hS : (arrows A.length A).flatten = s at h0 ⊢
    by_cases cs : bsize s < 16777216
    case neg => rw [ite_eq_right cs] at h0; exact absurd rfl h0
    rw [ite_eq_left cs] at h0 ⊢
    have hAl : A.flatten.length < 16777216 := by have := q1.pos hbe; omega
    have hsl := arrows_len 16777216 A.length A (by omega)
    rw [hS] at hsl
    have bs : (bsize s).toNat = s.length := by
      have : s.length < 2 ^ 64 := by have := Nat.mul_le_mul_right 16777217 (Nat.le_of_lt hAl); omega
      simp only [bsize, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt this
    have ls : s.length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 cs; rw [bs] at this; exact this
    have ws : ∀ o, t6 16777216 s 0 (bsize s) o = o ++ s := fun o => by
      rw [t6_eq _ s 0 _ o ls (by omega) (by simp) (by simp; omega), bs]; simp [slice]
    have hN : (t157 16777216 s 0 1 == 1) = hasNat true s := by
      have := t157_eq 16777216 s 0 1 ls (by simp) (by simp; omega); simpa using this
    have heqju : t0 t i = u ↔ gs = [] := by
      have hpos := tl.pos he; have hpu := u1.pos he
      constructor
      · intro hju
        cases hl : r.length with
        | zero => rw [hl] at hg; simp only [groups, Prod.mk.injEq] at hg; exact hg.1.symm
        | succ f =>
          rw [hl] at hg
          simp only [groups] at hg
          cases hgr : grp r with
          | none => rw [hgr] at hg; simp only [Prod.mk.injEq] at hg; exact hg.1.symm
          | some x =>
            exfalso
            obtain ⟨ns, A', R⟩ := x
            obtain ⟨p, q, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := grp_some T tl he hgr
            rw [hgr] at hg; simp only [Prod.mk.injEq] at hg
            obtain ⟨Y, hY⟩ := groups_app f R
            rw [hg.2] at hY
            have hR := g10.pos he
            have := congrArg (fun l => (List.flatten l).length) hY; simp only [List.flatten_append, List.length_append] at this
            rw [hju] at g3; omega
      · rintro rfl
        have : r = [8] :: r2 := by
          cases hl : r.length with
          | zero => rw [hl] at hg; simp only [groups, Prod.mk.injEq] at hg; exact hg.2
          | succ f =>
            rw [hl] at hg; simp only [groups] at hg
            cases hgr : grp r with
            | none => rw [hgr] at hg; simp only [Prod.mk.injEq] at hg; exact hg.2
            | some x => rw [hgr] at hg; simp at hg
        rw [this] at hpos; exact UInt64.toNat_inj.1 (by omega)
    have c18 : ((if b < e then bget t b else 0) == 18) = true ↔ B.head? = some [18] := by
      rw [wordAt T q2 (by decide) (by decide) (by decide)]
      constructor
      · rintro ⟨L', rfl, -⟩; rfl
      · intro hB
        cases B with
        | nil => cases hB
        | cons x B => simp only [List.head?_cons, Option.some.injEq] at hB; subst hB; exact ((wordAt T q2 (by decide) (by decide) (by decide)).1 (by rw [ite_eq_left q2.lt, (q2.one T 18 (by decide) (by decide)).1 rfl]; rfl))
    have hc : ((if (if b < e then bget t b else 0) == 18 then (if t0 t i == u then 0 else t157 16777216 s 0 1) else 0) == 1) = true ↔ (B.head? = some [18] ∧ hasNat true s = true ∧ gs ≠ []) := by
      rw [← c18, ← hN, Ne, ← heqju]
      by_cases x : ((if b < e then bget t b else 0) == 18) = true <;> by_cases y : t0 t i = u <;> simp [x, y]
    have hd : defn (nm :: r) = if B.head? = some [18] ∧ hasNat true s = true ∧ gs ≠ [] then
        nm :: [8] :: gs.flatMap (fun (ns, A) => ns.flatMap fun _ => A ++ [[17]]) ++ arrows A.length A ++ clauses (gs.flatMap (·.1)) false B 0
        else nm :: r.take (r.length - r2.length) ++ arrows A.length A ++ B := by
      simp only [defn, hg, hA, hS]
    rw [hd]
    by_cases c : B.head? = some [18] ∧ hasNat true s = true ∧ gs ≠ []
    · rw [ite_eq_left (hc.2 c), ite_eq_left c, wnm, ws]
      have h8 := t508_sound T he (t26 (o ++ nm) 8) tl hu'
      have hP : ∀ o, t510 16777216 t e (t0 t i) u o = o ++ ((gs.flatMap (·.1)).flatMap fun n => [n, [15]]).flatten := fun o => by
        rw [t510_sound T he o tl hu', hg]
      rw [h8, t511_sound T he hP 16777216 B b 0 0 _ q2 (len_lt T q2 he) (by simpa using len_lt T q2 he), hg, ← hS]
      simp [t26, bpush]
    · rw [ite_eq_right (mt hc.1 c), ite_eq_right c, cp T q2 he, ws]
      have hr : r.take (r.length - r2.length) = X ++ [[8]] := by
        rw [hX]; rw [show (X ++ [8] :: r2).length - r2.length = (X ++ [[8]]).length by simp; omega, show X ++ [8] :: r2 = (X ++ [[8]]) ++ r2 by simp, List.take_left']; rfl
      have hup : TokIn t (u + 1) i (nm :: (X ++ [[8]])) := by
        have h3 : TokIn t e i ((nm :: (X ++ [[8]])) ++ r2) := by rw [hX] at h; simpa using h
        obtain ⟨m, m1, m2⟩ := TokIn.app.1 h3
        have : m = u + 1 := UInt64.toNat_inj.1 (by have := m2.pos he; have := h2.pos he; omega)
        rw [this] at m1; exact m1
      rw [hr, cp T hup (by have := h2.le; omega), ← hS]
      simp
end SmlSpec
