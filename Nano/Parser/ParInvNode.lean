/- Nano/Parser/ParInvNode: facts about one represented node (`RNRep`): the input-local word `inpC` is `RN.isInp`; its records are few; a pair with one field and the
test `v302` for `len' o` of a built variable. -/
import Nano.Parser.ParInvVal
import Nano.Parser.ParInvRep
namespace ParInv
open C BufL ParSpec ParRun

/-! ## the input-local word of a represented node -/
theorem fld_eq (h : Buf) (u k : UInt64) : fld h u k = bget h ((d5 + 8*u) + k) := rfl

/-- the input-local word of a represented node -/
theorem inpC_rn {h : Buf} {u : UInt64} {n : RN} {ids : List UInt64} (r : RNRep h u n ids) :
    inpC h u = if n.tag = 2 ∧ n.b.toUInt64 = 0 then 1 else 0 := by
  cases r with
  | @mk u t a b sh p ks ids a0 a1 a2 a3 a4 a6 ht hab k =>
    unfold inpC
    rw [← fld_eq, ← fld_eq, a0, a2]
    simp only [RN.tag, RN.b, beq_iff_eq]
    have et : (t.toUInt64 = 2) ↔ t = 2 := by
      constructor
      · intro e; have := congrArg UInt64.toNat e; simp [Nat.toUInt64, Nat.mod_eq_of_lt ht] at this; exact this
      · intro e; subst e; rfl
    by_cases h1 : t = 2 <;> by_cases h2 : b.toUInt64 = 0 <;> simp [h1, h2, et, show k0 = 0 from rfl, show k1 = 1 from rfl]

/-- B's input test, as the machine reads it (holds once `RN.isInp` compares the width mod 2^64) -/
def IsInpW : Prop := ∀ n : RN, n.isInp = (n.tag == 2 && n.b.toUInt64 == 0)

theorem toU_beq0 (b : Nat) : (b.toUInt64 == 0) = (b % 2 ^ 64 == 0) := by
  have hz : b.toUInt64 = 0 ↔ b % 2 ^ 64 = 0 := by
    constructor
    · intro h; have := congrArg UInt64.toNat h; simpa using this
    · intro h; apply UInt64.toNat_inj.mp; simpa using h
  cases h1 : (b.toUInt64 == 0) <;> cases h2 : (b % 2 ^ 64 == 0) <;> simp_all

/-- B's `RN.isInp` compares the width word mod 2^64, so `IsInpW` holds -/
theorem isInpW : IsInpW := by
  intro n
  cases n with
  | mk t a b sh p ks => simp only [RN.isInp, RN.tag, RN.b, toU_beq0]

theorem inpC_isInp (hW : IsInpW) {h : Buf} {u : UInt64} {n : RN} {ids : List UInt64} (r : RNRep h u n ids) :
    inpC h u = if n.isInp then 1 else 0 := by
  rw [inpC_rn r, hW n]
  by_cases h1 : n.tag = 2 <;> by_cases h2 : n.b.toUInt64 = 0 <;> simp [h1, h2]

/-! ## one kid -/
theorem RNRep.pos {h : Buf} {u : UInt64} {n : RN} {ids : List UInt64} (r : RNRep h u n ids) : 1 ≤ ids.length := by
  obtain ⟨t, rfl⟩ := r.head; simp
theorem KidsR.len {h : Buf} : ∀ {ks : List RN} {f : UInt64} {ids : List UInt64}, KidsR h f ks ids → ks.length ≤ ids.length
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, _, _, .cons r k => by have := r.pos; have := k.len; simp; omega
theorem ids_len {ids : List UInt64} (nd : ids.Nodup) (hl : ∀ x ∈ ids, x.toNat < 16384) : ids.length ≤ 16384 := by
  have := nd.length_le_of_subset (l₂ := (List.range 16384).map Nat.toUInt64) fun x hx =>
    List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr (hl x hx), by simp⟩
  simpa using this
theorem KidsR.one {h : Buf} {f : UInt64} {ks : List RN} {ids : List UInt64} (k : KidsR h f ks ids) (hl : ids.length ≤ 16384) (e : ks.length.toUInt64 = 1) :
    ∃ n i1, ks = [n] ∧ RNRep h f n i1 ∧ i1.length ≤ 16384 := by
  have h1 := k.len
  have : ks.length = 1 := by have := congrArg UInt64.toNat e; simp at this; omega
  cases k with
  | nil => simp at this
  | @cons _ n ns i1 ids r k =>
    have : ns = [] := by simpa using this
    subst this
    exact ⟨n, i1, rfl, r, by simp at hl; omega⟩

theorem toU_lit {t c : Nat} (ht : t < 2 ^ 64) (hc : c < 2 ^ 64) : t.toUInt64 = c.toUInt64 ↔ t = c := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; simpa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hc] using this
  · rintro rfl; rfl

/-- `v302`: `len' o` of a built variable -/
theorem v302_isBl {h : Buf} {q : UInt64} {A B : Nat} {sh : Option Sh} {p : Bool} {ks : List RN} {ids : List UInt64}
    (r : RNRep h q (.mk 6 A B sh p ks) ids) (hl : ids.length ≤ 16384) : v302 h (d5 + 8 * q) = 1 ↔ RN.isBl ks = true := by
  have f0 : ∀ u, bget h (d5 + 8 * u) = fld h u 0 := fun u => by simp [fld]
  have fk : ∀ u k, bget h (d5 + 8 * u + k) = fld h u k := fun _ _ => rfl
  cases r with
  | mk _ _ _ _ _ a6 _ _ k =>
  unfold v302
  simp only [f0, fk, beq_iff_eq]
  constructor
  · intro e
    repeat' split at e
    all_goals first | (exact absurd e (by decide)) | skip
    rename_i c1 c2 c3 c4 c5 c6 c7
    obtain ⟨n, i1, rfl, r1, l1⟩ := k.one (by simp at hl; omega) (a6 ▸ c1)
    cases r1 with
    | mk b0 _ _ _ _ b6 bt _ k1 =>
    obtain ⟨n2, i2, rfl, r2, l2⟩ := k1.one (by simp at l1; omega) (b6 ▸ c3)
    cases r2 with
    | mk d0 d1 _ _ _ e6 dt dab k2 =>
    obtain ⟨n3, i3, rfl, r3, l3⟩ := k2.one (by simp at l2; omega) (e6 ▸ c6)
    cases r3 with
    | mk g0 _ _ _ _ _ gt _ _ =>
    have e1 := (toU_lit bt (c := 6) (by decide)).mp (b0 ▸ c2)
    have e2 := (toU_lit dt (c := 9) (by decide)).mp (d0 ▸ c4)
    subst e1 e2
    have e3 := (toU_lit (dab (by decide) (by decide)).1 (c := 6) (by decide)).mp (d1 ▸ c5)
    have e4 := (toU_lit gt (c := 2) (by decide)).mp (g0 ▸ c7)
    subst e3 e4; rfl
  · intro e
    unfold RN.isBl at e; split at e
    case h_2 => cases e
    cases k with | cons r1 k' => cases k'; cases r1 with | mk b0 _ _ _ _ b6 _ _ k1 =>
    cases k1 with | cons r2 k' => cases k'; cases r2 with | mk d0 d1 _ _ _ e6 _ _ k2 =>
    cases k2 with | cons r3 k' => cases k'; cases r3 with | mk g0 _ _ _ _ _ _ _ _ =>
    simp [a6, b0, b6, d0, d1, e6, g0]

end ParInv
