/- Nano/Run/NatOp: **`+ - *` on Nats** (prims 11, 12, 13; Gen's g87): the values (`natW`), the code (`natT`), and its two outcomes.
`fin2_nat`: a result below 2^64 is the value, exactly; `fin2_natK`: a result of 2^64 or more ends at word 2, the second word of the stub for missing memory,
with a0 = 2^64 − 75 (−75). -/
import Nano.Run.CapRun
import Nano.Run.StarRules
namespace Templates
open CallProbe SimW SafeRun

/-- `*`, tested by one division: the wrapped product divided by `a` reaches `b` exactly if the product has a word -/
theorem mul_fits (a b : UInt64) : (b.toNat ≤ (aluf 9 (aluf 3 a b) a).toNat) ↔ a.toNat * b.toNat < 2 ^ 64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  show b.toNat ≤ (if a = 0 then (0 : UInt64) - 1 else (a * b) / a).toNat ↔ _
  split
  · rename_i h; subst h
    rw [show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 by decide, show (0 : UInt64).toNat = 0 by decide]; omega
  · rename_i h
    have h0 : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun e => h (UInt64.toNat.inj (by rw [e]; rfl))
      omega
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.le_div_iff_mul_le h0, Nat.mul_comm b.toNat]
    constructor
    · intro hle; have := Nat.mod_lt (a.toNat * b.toNat) (show 0 < 2 ^ 64 by omega); omega
    · intro hlt; rw [Nat.mod_eq_of_lt hlt]; exact Nat.le_refl _
/-- `+`: the wrapped sum reaches `b` exactly if the sum has a word -/
theorem add_fits (a b : UInt64) : (b.toNat ≤ (aluf 1 a b).toNat) ↔ a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  show b.toNat ≤ (a + b).toNat ↔ _
  rw [UInt64.toNat_add]; omega

/-- −75 without a negative immediate -/
theorem neg75 (z : UInt64) (h : z = 0) : aluf 2 z (UInt64.ofNat 75) = 18446744073709551541 := by subst h; decide

section
variable {KL : LayW} {C : List J} {q hb E0 : Nat} {s : St} {H : Hp}

/-- the operands: t0 the left one, t1 the right one, the stack pointer at the result's cell -/
theorem popT8 {l : List J} (hC : At C q (popT 8 ++ l)) (hR : HRel hb s H) (K : StkOK KL hb E0 2 s) (h31 : (s.x 31).toNat + 16 < 2 ^ 63) :
    ∃ s1, SStarX KL C (q, s) (q + 3, s1) ∧ s1.m = s.m ∧ s1.x 5 = s.m ((s.x 31).toNat + 8) ∧ s1.x 6 = s.m (s.x 31).toNat ∧
      (s1.x 31).toNat = (s.x 31).toNat + 8 ∧ ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 31 → s1.x r = s.x r := by
  have h0 := hC 0 (by simp [popT]); have h1 := hC 1 (by simp [popT]); have h2 := hC 2 (by simp [popT])
  simp only [popT, List.cons_append, Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2
  have b1 := hR.hbTop; have b2 := hR.topSp; have k1 := K.lo; have k2 := K.hi; have k3 := K.top; have k4 := K.a31
  refine ⟨_, Templates.SStarX.ld h0 (s.x 31).toNat (by simp) ⟨by omega, by omega, k4⟩ (by decide)
    (Templates.SStarX.ld h1 ((s.x 31).toNat + 8) (by simp) ⟨by omega, by omega, by omega⟩ (by decide)
      (Templates.SStarX.addi h2 ((s.x 31).toNat + 8) (by simp) (by omega) (by decide) (.refl _))), rfl, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp; omega
  · intro r r5 r6 r31; simp [r5, r6, r31]

/-- the result, in t0, goes to the stack's top cell: the end of every operator -/
theorem putT0 {n : Nat} {v : UInt64} {s1 s2 : St} {p : Nat} (hp : p + 1 = n) (h : C[p]? = some (.sd 5 31 0)) (hR : HRel hb s H) (K : StkOK KL hb E0 2 s)
    (h31 : (s.x 31).toNat + 16 < 2 ^ 63) (A : HAl H) (r : SStarX KL C (q, s) (p, s2)) (m1 : s1.m = s.m) (m2 : s2.m = s1.m) (e5 : s2.x 5 = v)
    (e31 : (s1.x 31).toNat = (s.x 31).toNat + 8) (x1 : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 31 → s1.x r = s.x r) (x2 : ∀ r, r ≠ 5 → r ≠ 7 → r ≠ 14 → s2.x r = s1.x r) :
    ∃ s3 : St, SStarX KL C (q, s) (n, s3) ∧ (s3.x 31).toNat = (s.x 31).toNat + 8 ∧ s3.m ((s.x 31).toNat + 8) = v ∧ s3.x 5 = v ∧ HRel hb s3 H ∧ HAl H ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 15 → r ≠ 31 → r ≠ 1 → r ≠ 10 → r ≠ 11 → r ≠ 30 → s3.x r = s.x r) ∧
      ∀ a, a ≠ (s.x 31).toNat + 8 → ¬ (hb ≤ a ∧ a < (s.x 31).toNat) → s3.m a = s.m a := by
  have b1 := hR.hbTop; have b2 := hR.topSp; have k1 := K.lo; have k2 := K.hi; have k3 := K.top; have k4 := K.a31
  have x31 : (s2.x 31).toNat = (s.x 31).toNat + 8 := by rw [x2 31 (by decide) (by decide) (by decide), e31]
  subst hp
  refine ⟨_, r.trans (Templates.SStarX.sd h ((s.x 31).toNat + 8) (by rw [x31]; simp) ⟨by omega, by omega, by omega⟩ (by decide) (.refl _)), x31, by simp [e5], e5, ?_, A, ?_, ?_⟩
  · exact HRel_stack hR (by show s2.x 30 = _; rw [x2 30 (by decide) (by decide) (by decide), x1 30 (by decide) (by decide) (by decide)]) (by show _ ≤ (s2.x 31).toNat; rw [x31]; omega)
      (fun a _ h2 => by show (if a = _ then _ else s2.m a) = _; rw [ite_eq_right (by omega), m2, m1])
  · intro r r5 r6 r7 r14 _ r31 _ _ _ _; show s2.x r = _; rw [x2 r r5 r7 r14, x1 r r5 r6 r31]
  · intro a ha _; show (if a = _ then _ else s2.m a) = _; rw [ite_eq_right ha, m2, m1]

/-- **a result below 2^64 is the value** -/
theorem fin2_nat {Inv : St → Prop} {pn : Nat} (h : pn = 11 ∨ pn = 12 ∨ pn = 13) (hC : At C q (natT pn q)) :
    Fin2S KL C q (natL pn) Inv hb E0 (fun a b _ H => (natW pn a b).map (·, H)) := by
  intro s2 H2 v H3 _ _ hR hl K A hF
  obtain ⟨w, hw, hF⟩ := Option.map_eq_some_iff.1 hF
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
  have at' : ∀ i, i < natL pn → C[q + i]? = (natT pn q)[i]? := fun i hi => hC i (by rw [natT_len]; exact hi)
  obtain ⟨s1, r1, m1, x5, x6, x31, xr⟩ := popT8 (KL := KL) hC hR K hl
  generalize s2.m ((s2.x 31).toNat + 8) = a at x5 hw
  generalize s2.m (s2.x 31).toNat = b at x6 hw
  rcases h with rfl | rfl | rfl
  · have c3 := at' 3 (by decide); have c4 := at' 4 (by decide); have c8 := at' 8 (by decide)
    simp [natT, popT] at c3 c4 c8
    simp (decide := true) only [natW, ite_true, ite_false] at hw
    split at hw
    case isFalse => cases hw
    case isTrue hfit =>
    cases hw
    refine putT0 (n := q + 9) (p := q + 8) (s1 := s1) rfl c8 hR K hl A (r1.trans (Templates.SStarX.alu c3 (by decide) (Templates.SStarX.bgeu (off := 4) c4 (by decide) (fun _ => .refl _) (fun hn => ?_)))) m1 rfl ?_ x31 xr ?_
    · exfalso; simp only [put_x] at hn; simp [x5, x6] at hn
      have := (add_fits a b).2 hfit; simp [aluf] at this hn; omega
    · simp [x5, x6, aluf]
    · intro r r5 _ _; simp [r5]
  · have c3 := at' 3 (by decide); have c4 := at' 4 (by decide); have c5 := at' 5 (by decide); have c6 := at' 6 (by decide)
    simp [natT, popT] at c3 c4 c5 c6
    simp (decide := true) only [natW, ite_true, Option.some.injEq] at hw
    subst hw
    by_cases hlt : a < b
    · have hl' := UInt64.lt_iff_toNat_lt.1 hlt
      refine putT0 (n := q + 7) (p := q + 6) (s1 := s1) rfl c6 hR K hl A (r1.trans (Templates.SStarX.bgeu (off := 2) c3 (by decide) (fun hn => absurd hn (by rw [x5, x6]; omega)) (fun _ =>
        Templates.SStarX.addi c4 (s1.x 6).toNat (by simp) (UInt64.toNat_lt _) (by decide) (Templates.SStarX.alu c5 (by decide) (.refl _))))) m1 rfl ?_ x31 xr ?_
      · simp [x6, aluf, hlt]
      · intro r r5 _ _; simp [r5]
    · have hl' : b.toNat ≤ a.toNat := by rw [UInt64.lt_iff_toNat_lt] at hlt; omega
      refine putT0 (n := q + 7) (p := q + 6) (s1 := s1) rfl c6 hR K hl A (r1.trans (Templates.SStarX.bgeu (off := 2) c3 (by decide) (fun _ => Templates.SStarX.alu c5 (by decide) (.refl _)) (fun hn =>
        absurd hn (by rw [x5, x6]; omega)))) m1 rfl ?_ x31 xr ?_
      · simp [x5, x6, aluf, hlt]
      · intro r r5 _ _; simp [r5]
  · have c3 := at' 3 (by decide); have c4 := at' 4 (by decide); have c5 := at' 5 (by decide); have c9 := at' 9 (by decide); have c10 := at' 10 (by decide)
    simp [natT, popT] at c3 c4 c5 c9 c10
    simp (decide := true) only [natW, ite_false] at hw
    split at hw
    case isFalse => cases hw
    case isTrue hfit =>
    cases hw
    have hq := (mul_fits a b).2 hfit
    refine putT0 (n := q + 11) (p := q + 10) (s1 := s1) rfl c10 hR K hl A (r1.trans (Templates.SStarX.alu c3 (by decide) (Templates.SStarX.alu c4 (by decide) (Templates.SStarX.bgeu (off := 4) c5 (by decide) (fun _ =>
      Templates.SStarX.addi c9 (a * b).toNat (by simp [x5, x6, aluf]) (UInt64.toNat_lt _) (by decide) (.refl _)) (fun hn => ?_))))) m1 rfl ?_ x31 xr ?_
    · exfalso; simp only [put_x] at hn; simp [x5, x6] at hn; omega
    · simp only [put_x, ite_true, UInt64.ofNat_toNat]
    · intro r r5 r7 r14; simp [r5, r7, r14]

/-- **a result of 2^64 or more**: the run ends at word 2 with −75 in a0 -/
theorem fin2_natK {Inv G : St → Prop} {p : Nat} {fk : Fail} {tg : Nat} {pn : Nat} (h : pn = 11 ∨ pn = 12 ∨ pn = 13) (hk : fk ≠ .stuck) (t2 : fk = .big → tg = 2)
    (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (h2 : 2 < C.length ∧ C.length < 2 ^ 18) (hC : At C q (natT pn q)) :
    Fin2Cap fk tg KL C q p Inv G hb E0 (fun a b _ H => ofO .big ((natW pn a b).map (·, H))) := by
  intro s2 H2 I2 z2 hR hl K A h8 hF
  have at' : ∀ i, i < natL pn → C[q + i]? = (natT pn q)[i]? := fun i hi => hC i (by rw [natT_len]; exact hi)
  obtain ⟨s1, r1, m1, x5, x6, x31, xr⟩ := popT8 (KL := KL) hC hR K hl
  generalize s2.m ((s2.x 31).toNat + 8) = a at x5 hF
  generalize s2.m (s2.x 31).toNat = b at x6 hF
  dsimp only at hF
  cases hw : natW pn a b with
  | some w => rw [hw] at hF; cases hF
  | none =>
  rw [hw] at hF
  obtain rfl : Fail.big = fk := by injection hF
  obtain rfl := t2 rfl
  -- the stop, from the two words that set a0
  have stop : ∀ (k : Nat) (s4 : St), SStarX KL C (q, s2) (k, s4) → C[k]? = some (.addi 10 0 75) → C[k + 1]? = some (.alu 2 10 0 10) →
      C[k + 2]? = some (.jal 0 (((2 : Nat) : Int) - ((k + 2 : Nat) : Int))) → s4.m = s2.m → (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 14 → r ≠ 31 → s4.x r = s2.x r) →
      ∃ s3 : St, SStarX KL C (q, s2) (2, s3) ∧ G s3 ∧ Z0 .big s3 := fun k s4 r4 d0 d1 d2 m4 x4 => by
    have z4 : s4.x 0 = 0 := by rw [x4 0 (by decide) (by decide) (by decide) (by decide) (by decide), z2]
    have r5 := r4.trans (Templates.SStarX.addi d0 75 (by rw [z4]; rfl) (by decide) (by decide) (Templates.SStarX.alu d1 (by decide) (Templates.SStarX.jmp d2 2 (by omega) h2 (.refl _))))
    refine ⟨_, r5, hG _ (hI s2 _ I2 ?_ ?_ ?_ r5.star.b r5.star.w (fun y _ => by simp only [put_m, m4])), ?_, fun _ => ?_⟩
    · simp [x4 8]
    · simp [x4 28]
    · simp [x4 29]
    · simp [z4]
    · simp only [put_x]; simp (decide := true) only [ite_true, ite_false]; exact neg75 _ z4
  rcases h with rfl | rfl | rfl
  · have c3 := at' 3 (by decide); have c4 := at' 4 (by decide); have c5 := at' 5 (by decide); have c6 := at' 6 (by decide); have c7 := at' 7 (by decide)
    simp [natT, popT] at c3 c4 c5 c6 c7
    simp (decide := true) only [natW, ite_true, ite_false] at hw
    split at hw
    case isTrue => cases hw
    case isFalse hfit =>
    refine stop (q + 5) _ (r1.trans (Templates.SStarX.alu c3 (by decide) (Templates.SStarX.bgeu (off := 4) c4 (by decide) (fun hn => ?_) (fun _ => .refl _)))) c5 c6 (by have h := c7; rw [show ((q : Int) + 7) = ((q + 5 + 2 : Nat) : Int) by omega] at h; exact h) m1 ?_
    · exact absurd ((add_fits a b).1 (by simpa [x5, x6] using hn)) hfit
    · intro r r5 r6 _ _ r31; simp [r5]; exact xr r r5 r6 r31
  · simp (decide := true) only [natW, ite_true] at hw; cases hw
  · have c3 := at' 3 (by decide); have c4 := at' 4 (by decide); have c5 := at' 5 (by decide); have c6 := at' 6 (by decide); have c7 := at' 7 (by decide); have c8 := at' 8 (by decide)
    simp [natT, popT] at c3 c4 c5 c6 c7 c8
    simp (decide := true) only [natW, ite_false] at hw
    split at hw
    case isTrue => cases hw
    case isFalse hfit =>
    refine stop (q + 6) _ (r1.trans (Templates.SStarX.alu c3 (by decide) (Templates.SStarX.alu c4 (by decide) (Templates.SStarX.bgeu (off := 4) c5 (by decide) (fun hn => ?_) (fun _ => .refl _))))) c6 c7 (by have h := c8; rw [show ((q : Int) + 8) = ((q + 6 + 2 : Nat) : Int) by omega] at h; exact h) m1 ?_
    · exact absurd ((mul_fits a b).1 (by simpa [x5, x6] using hn)) hfit
    · intro r r5 r6 r7 r14 r31; simp [r7, r14]; exact xr r r5 r6 r31
end
end Templates
