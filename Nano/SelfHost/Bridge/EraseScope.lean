/- Nano/SelfHost/Bridge/EraseScope: **the check of the scopes (`C.w33`)**: every `free` is of a slot in scope, a new slot is not written again in its own scope, a pair of
one is the value of a let, and a self-call hands on the fuel (`SkE`).  The walk goes through the words once and knows a scope only by numbers: of each slot it notes the
place a and the number k of nodes left (4 q, 4 q + 2) at its last let, and for each k the last place where k nodes were left (2 k + 1).  A let's body begins when its k
comes again and is over when k - 1 comes. -/
import Nano.SelfHost.Bridge.EraseWord
namespace NanoMain
open C ParSpec OwnP
open NumP (kids hdr ser_hdr serL_append hdr_pos ser_len_kids kid_len)
open Templates (SerAt SerAt.app SerAt.cons)

mutual
/-- what the check says of a node; S = the slots in scope, b = the first new slot, m = the def itself -/
def SkE (b m : Nat) (S : Nat → Prop) : Nd → Prop
  | .const _ => True
  | .loc _ _ => True
  | .bin _ x y => SkE b m S x ∧ SkE b m S y
  | .ite _ x y t e => SkE b m S x ∧ SkE b m S y ∧ SkE b m S t ∧ SkE b m S e
  | .letE s w v bd => (b ≤ s → ∀ k, s ≤ k → k < s + w → ¬ S k) ∧ (∀ j, j < 2 ^ 60 → v = .prim 10 [.loc j 1] → S j) ∧ SkEV b m S w v ∧ SkE b m (fun k => S k ∨ (s ≤ k ∧ k < s + w)) bd
  | .pair cs => cs.length ≠ 1 ∧ SkEL b m S cs
  | .call i as => (i = m → as = [] ∨ ∃ r, as = .loc 0 1 :: r) ∧ SkEL b m S as
  | .prim _ as => SkEL b m S as
  | .loop z s => SkE b m S z ∧ SkE b m S s
  | .cont e => SkE b m S e
/-- the value of a let of w words: a pair of one is allowed -/
def SkEV (b m : Nat) (S : Nat → Prop) (w : Nat) : Nd → Prop
  | .pair [x] => 0 < w ∧ SkE b m S x
  | .pair cs => SkEL b m S cs
  | .const _ => True
  | .loc _ _ => True
  | .bin _ x y => SkE b m S x ∧ SkE b m S y
  | .ite _ x y t e => SkE b m S x ∧ SkE b m S y ∧ SkE b m S t ∧ SkE b m S e
  | .letE s w v bd => (b ≤ s → ∀ k, s ≤ k → k < s + w → ¬ S k) ∧ (∀ j, j < 2 ^ 60 → v = .prim 10 [.loc j 1] → S j) ∧ SkEV b m S w v ∧ SkE b m (fun k => S k ∨ (s ≤ k ∧ k < s + w)) bd
  | .call i as => (i = m → as = [] ∨ ∃ r, as = .loc 0 1 :: r) ∧ SkEL b m S as
  | .prim _ as => SkEL b m S as
  | .loop z s => SkE b m S z ∧ SkE b m S s
  | .cont e => SkE b m S e
def SkEL (b m : Nat) (S : Nat → Prop) : List Nd → Prop
  | [] => True
  | c :: cs => SkE b m S c ∧ SkEL b m S cs
end
theorem skV_np {b m : Nat} {S : Nat → Prop} {w : Nat} {v : Nd} (h : ∀ x, v ≠ .pair [x]) : SkEV b m S w v ↔ SkE b m S v := by
  cases v with
  | pair cs => cases cs with
    | nil => simp [SkEV, SkE]
    | cons a l => cases l with
      | nil => exact absurd rfl (h a)
      | cons c l => simp [SkEV, SkE]
  | _ => simp only [SkEV, SkE]

/-! ## the table -/
def tA (e : Buf) (q : Nat) : Nat := (e.getD (4 * q) 0).toNat
def tC (e : Buf) (q : Nat) : Nat := (e.getD (4 * q + 2) 0).toNat
def tL (e : Buf) (k : Nat) : Nat := (e.getD (2 * k + 1) 0).toNat

/-- `w35` notes the place y and the count n for the slots [s, s + w); with g = 1 they had no note -/
theorem w35_spec : ∀ (m : Nat) {e e2 : Buf} {s w y n : Nat} {g r : UInt64}, w35 m e (u s) (u w) (u y) (u n) g = (e2, r) → r ≠ 0 → s + w ≤ 2 ^ 21 → y < 2 ^ 64 → n < 2 ^ 64 →
    e.length ≤ 2 ^ 24 → e2.length ≤ 2 ^ 24 ∧ (∀ q, tA e2 q = if s ≤ q ∧ q < s + w then y else tA e q) ∧ (∀ q, tC e2 q = if s ≤ q ∧ q < s + w then n else tC e q) ∧
      (∀ k, tL e2 k = tL e k) ∧ (g = 1 → ∀ q, s ≤ q → q < s + w → tA e q = 0)
  | 0, _, _, _, _, _, _, _, _, h, hr, _, _, _, _ => by simp only [w35, Prod.mk.injEq] at h; exact absurd h.2.symm hr
  | m + 1, e, e2, s, w, y, n, g, r, h, hr, hs, hy, hn, he => by
    simp only [w35, beq_iff_eq] at h
    by_cases hw : w = 0
    · subst hw; rw [ite_eq_left (show u 0 = 0 from rfl)] at h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      exact ⟨he, fun q => by rw [ite_eq_right (by omega)], fun q => by rw [ite_eq_right (by omega)], fun _ => rfl, fun _ q _ _ => by omega⟩
    · rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; exact hw)] at h
      rw [lit 4, lit 2, u_mul, u_add, bget_u e (by omega)] at h
      by_cases h0 : (if g = 1 then e.getD (4 * s) 0 else 0) = 0
      · rw [ite_eq_left h0] at h
        obtain ⟨g1, g2⟩ := w0_spec (e := e) (j := 4 * s) (u y) (by omega) (by omega) (by omega)
        obtain ⟨g3, g4⟩ := w0_spec (e := w0 e (u (4 * s)) (u y)) (j := 4 * s + 2) (u n) (by omega) (by omega) (by omega)
        rw [lit 1, u_add, u_sub (by omega) (by omega)] at h
        obtain ⟨i1, i2, i3, i4, i5⟩ := w35_spec m h hr (by omega) hy hn (by omega)
        have hA : ∀ q, tA (w0 (w0 e (u (4 * s)) (u y)) (u (4 * s + 2)) (u n)) q = if q = s then y else tA e q := fun q => by
          simp only [tA]; rw [g4, ite_eq_right (by omega), g2]
          by_cases hq : q = s
          · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, u_toNat hy]
          · rw [ite_eq_right (by omega), ite_eq_right hq]
        have hC : ∀ q, tC (w0 (w0 e (u (4 * s)) (u y)) (u (4 * s + 2)) (u n)) q = if q = s then n else tC e q := fun q => by
          simp only [tC]; rw [g4]
          by_cases hq : q = s
          · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, u_toNat hn]
          · rw [ite_eq_right (by omega), g2, ite_eq_right (by omega), ite_eq_right hq]
        refine ⟨i1, fun q => ?_, fun q => ?_, fun k => ?_, fun hg q h1 h2 => ?_⟩
        · rw [i2, hA]; by_cases hq : q = s
          · subst hq; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
          · rw [ite_eq_right hq]; by_cases h3 : s + 1 ≤ q ∧ q < s + 1 + (w - 1)
            · rw [ite_eq_left h3, ite_eq_left (by omega)]
            · rw [ite_eq_right h3, ite_eq_right (by omega)]
        · rw [i3, hC]; by_cases hq : q = s
          · subst hq; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
          · rw [ite_eq_right hq]; by_cases h3 : s + 1 ≤ q ∧ q < s + 1 + (w - 1)
            · rw [ite_eq_left h3, ite_eq_left (by omega)]
            · rw [ite_eq_right h3, ite_eq_right (by omega)]
        · rw [i4]; simp only [tL]; rw [g4, ite_eq_right (by omega), g2, ite_eq_right (by omega)]
        · by_cases hq : q = s
          · subst hq; rw [ite_eq_left hg] at h0; unfold tA; rw [h0]; rfl
          · have := i5 hg q (by omega) (by omega); rwa [hA, ite_eq_right hq] at this
      · rw [ite_eq_right h0] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hr

/-! ## the walk -/
/-- which slots are in scope: the parameters, and those with an open let (place and count) -/
def InS (p : Nat) (Z : Nat → Option (Nat × Nat)) (q : Nat) : Prop := q < p ∨ Z q ≠ none
/-- between two nodes, at place y with n nodes left; P = the lets whose value is not over yet (slot, place, count) -/
structure Iv (e : Buf) (Z : Nat → Option (Nat × Nat)) (P : Nat → Nat → Nat → Prop) (y n : Nat) : Prop where
  len : e.length ≤ 2 ^ 24
  la : ∀ k, tL e k < y
  st : ∀ q, tA e q ≠ 0 → tA e q < y ∧ 0 < tC e q ∧ tC e q < 4194304 ∧
    (Z q = some (tA e q, tC e q) ∨ tA e q < tL e (tC e q - 1) ∨ tC e q = n + 1 ∨ (P q (tA e q) (tC e q) ∧ tL e (tC e q) ≤ tA e q))
  mz : ∀ q a c, Z q = some (a, c) → 0 < a ∧ a ≤ tA e q
  mp : ∀ q a k, P q a k → a ≤ tA e q

/-- the visit of a node: its place is noted for the count n -/
theorem Iv.visit {e Z P y n} (h : Iv e Z P y n) (hn : n < 4194304) (hy : y < 2 ^ 40) (hP : ∀ q a k, P q a k → k < n) :
    let e1 := w0 e (u (2 * n + 1)) (u y)
    e1.length ≤ 2 ^ 24 ∧ (∀ k, tL e1 k ≤ y) ∧ tL e1 n = y ∧ (∀ q, tA e1 q = tA e q) ∧ (∀ q, tC e1 q = tC e q) ∧
      ∀ q, tA e1 q ≠ 0 → tA e1 q < y ∧ 0 < tC e1 q ∧ tC e1 q < 4194304 ∧
        (Z q = some (tA e1 q, tC e1 q) ∨ tA e1 q < tL e1 (tC e1 q - 1) ∨ (P q (tA e1 q) (tC e1 q) ∧ tL e1 (tC e1 q) ≤ tA e1 q)) := by
  have hl := h.len
  obtain ⟨g1, g2⟩ := w0_spec (e := e) (j := 2 * n + 1) (u y) (by omega) (by omega) (by omega)
  have hL : ∀ k, tL (w0 e (u (2 * n + 1)) (u y)) k = if k = n then y else tL e k := fun k => by
    simp only [tL]; rw [g2]; by_cases hk : k = n
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, u_toNat (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  have hA : ∀ q, tA (w0 e (u (2 * n + 1)) (u y)) q = tA e q := fun q => by simp only [tA]; rw [g2, ite_eq_right (by omega)]
  have hC : ∀ q, tC (w0 e (u (2 * n + 1)) (u y)) q = tC e q := fun q => by simp only [tC]; rw [g2, ite_eq_right (by omega)]
  refine ⟨by omega, fun k => ?_, by rw [hL, ite_eq_left rfl], hA, hC, fun q hq => ?_⟩
  · rw [hL]; have := h.la k; split <;> omega
  · rw [hA] at hq ⊢; rw [hC]
    obtain ⟨s1, s2, s5, s3⟩ := h.st q hq
    refine ⟨s1, s2, s5, ?_⟩
    rcases s3 with s3 | s3 | s3 | ⟨s3, s4⟩
    · exact .inl s3
    · refine .inr (.inl ?_); rw [hL]; split <;> omega
    · refine .inr (.inl ?_); rw [hL, ite_eq_left (by omega)]; exact s1
    · refine .inr (.inr ⟨s3, ?_⟩); have := hP _ _ _ s3; rw [hL, ite_eq_right (by omega)]; exact s4

/-- `w34` finds a slot in scope -/
theorem w34_in {e1 : Buf} {Z : Nat → Option (Nat × Nat)} {P : Nat → Nat → Nat → Prop} {j p y : Nat} (hj : j < 2 ^ 60) (hp : p < 2 ^ 64) (he : e1.length ≤ 2 ^ 24)
    (st : ∀ q, tA e1 q ≠ 0 → tA e1 q < y ∧ 0 < tC e1 q ∧ tC e1 q < 4194304 ∧
        (Z q = some (tA e1 q, tC e1 q) ∨ tA e1 q < tL e1 (tC e1 q - 1) ∨ (P q (tA e1 q) (tC e1 q) ∧ tL e1 (tC e1 q) ≤ tA e1 q)))
    (h : w34 e1 (u j) (u p) ≠ 0) : InS p Z j := by
  unfold w34 at h
  by_cases hjp : j < p
  · exact .inl hjp
  rw [ite_eq_right (by rw [u_lt (by omega) hp]; exact hjp)] at h
  dsimp only at h
  rw [lit 4, lit 2, u_mul, u_add, bget_u _ (by omega), bget_u _ (by omega)] at h
  split at h
  · exact absurd rfl h
  rename_i h0
  have h0 : tA e1 j ≠ 0 := fun e => h0 (by rw [beq_iff_eq, ← UInt64.toNat_inj]; exact e)
  obtain ⟨-, c0, hc, s⟩ := st j h0
  have hk : e1.getD (4 * j + 2) 0 = u (tC e1 j) := (u_toNat_self _).symm
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      rw [hk, u_mul, lit 1, u_add, bget_u _ (by omega), UInt64.lt_iff_toNat_lt] at h1
      rw [hk, u_mul, lit 1, u_sub (by omega) (by omega), bget_u _ (by omega), UInt64.lt_iff_toNat_lt] at h2
      have h1 : tA e1 j < tL e1 (tC e1 j) := h1
      have h2 : tL e1 (tC e1 j - 1) < tA e1 j := by simp only [tL]; rw [show 2 * (tC e1 j - 1) + 1 = 2 * tC e1 j - 1 by omega]; exact h2
      rcases s with s | s | ⟨-, s⟩
      · exact .inr (by rw [s]; simp)
      · omega
      · omega
    · exact absurd rfl h
  · exact absurd rfl h

/-- the walk stands at word y with n nodes left and ends well -/
def Go (z : Buf) (b p d : Nat) (e : Buf) (Z : Nat → Option (Nat × Nat)) (P : Nat → Nat → Nat → Prop) (y n : Nat) : Prop :=
  Iv e Z P y n ∧ n < 2 ^ 40 ∧ ∃ m, w33 m z (u y) (u n) (u b) (u p) (u d) e = 1

theorem hdr2 {z : Buf} {y : Nat} {e : Nd} (h1 : SerAt z y (hdr e)) (hb : y + 3 < 2 ^ 64) :
    bget z (u y) = (hdr e).getD 0 0 ∧ (1 < (hdr e).length → bget z (u y + 1) = (hdr e).getD 1 0) ∧ (2 < (hdr e).length → bget z (u y + 2) = (hdr e).getD 2 0) :=
  ⟨sa_get h1 (hdr_pos e) (by omega), fun hl => by rw [lit 1, u_add]; exact sa_get h1 hl (by omega), fun hl => by rw [lit 2, u_add]; exact sa_get h1 hl (by omega)⟩

/-- a node that is no let -/
theorem go_node {z : Buf} {b p d : Nat} {e : Nd} {t : Buf} {Z P} {y n : Nat} (hn : ∀ s w v bd, e ≠ .letE s w v bd) (h1 : SerAt z y (hdr e)) (h2 : SerAt z (y + (hdr e).length) (serL (kids e)))
    (hw : WA e) (hd : d < 2 ^ 64) (hb : y + 10 < 2 ^ 40) (hn0 : 0 < n) (hP : ∀ q a k, P q a k → k < n) (h : Go z b p d t Z P y n) :
    (∃ t1, Go z b p d t1 Z P (y + (hdr e).length) ((kids e).length + (n - 1))) ∧ (∀ cs, e = .pair cs → cs.length ≠ 1) ∧
      ∀ i as, e = .call i as → i = d → as = [] ∨ ∃ r, as = .loc 0 1 :: r := by
  obtain ⟨hI, hn40, m, h⟩ := h
  cases m with
  | zero => simp [w33] at h
  | succ m =>
  obtain ⟨g0, g1, g2⟩ := hdr2 h1 (by omega)
  have hx := hdr_at h1 hw.hd (by omega)
  have k := kids_lt hw.hd
  simp only [w33, beq_iff_eq, bne_iff_ne, ne_eq, ite_not] at h
  rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; omega)] at h
  by_cases hlt : u n < 4194304
  rotate_left
  · rw [ite_eq_right hlt] at h; exact absurd h (by decide)
  rw [ite_eq_left hlt] at h
  have hlt : n < 4194304 := by rw [lit 4194304, u_lt (by omega) (by omega)] at hlt; exact hlt
  have c5 : ¬ bget z (u y) = 5 := by rw [g0]; cases e <;> first | exact absurd rfl (hn _ _ _ _) | exact (by simp only [hdr, List.getD_cons_zero]; decide)
  rw [ite_eq_right c5] at h
  by_cases hp1 : (if bget z (u y) = 6 then bget z (u y + 1) else 0) = 1
  · rw [ite_eq_left hp1] at h; exact absurd h (by decide)
  rw [ite_eq_right hp1] at h
  by_cases hc1 : (if bget z (u y) = 8 then (if bget z (u y + 1) = u d then ((bget z (u y + 3) ^^^ 2) ||| bget z (u y + 4)) ||| (bget z (u y + 5) ^^^ 1) else 0) else 0) = 0
  rotate_left
  · rw [ite_eq_right hc1] at h; exact absurd h (by decide)
  rw [ite_eq_left hc1] at h
  have e2 : 2 * u n + 1 = u (2 * n + 1) := by rw [lit 2, u_mul, lit 1, u_add]
  have e3 : u n - 1 = u (n - 1) := by rw [lit 1, u_sub (by omega) (by omega)]
  rw [hx.1, hx.2, e2, e3, u_add, u_add, Nat.add_comm (n - 1)] at h
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hI.visit hlt (by omega) hP
  have hp := hdr_pos e
  refine ⟨⟨_, ⟨v1, fun k => by have := v2 k; omega, fun q hq => ?_, fun q a c hz => by rw [v4]; exact hI.mz q a c hz, fun q a k hz => by rw [v4]; exact hI.mp q a k hz⟩, by omega, m, h⟩, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := v6 q hq
    refine ⟨by omega, a2, a3, ?_⟩
    rcases a4 with a4 | a4 | a4
    · exact .inl a4
    · exact .inr (.inl a4)
    · exact .inr (.inr (.inr a4))
  · rintro cs rfl hl
    apply hp1
    rw [ite_eq_left (show bget z (u y) = 6 from g0), g1 (by simp [hdr])]
    show u cs.length = 1; rw [hl]; rfl
  · rintro i as rfl hi
    subst hi
    cases as with
    | nil => exact .inl rfl
    | cons a r =>
      refine .inr ⟨r, ?_⟩
      have hc2 := hc1
      rw [ite_eq_left (show bget z (u y) = 8 from g0), g1 (by simp [hdr]), ite_eq_left (show (hdr (Nd.call i (a :: r))).getD 1 0 = u i from rfl)] at hc2
      obtain ⟨h12, h3⟩ := UInt64.or_eq_zero_iff.1 hc2
      obtain ⟨h1', h2'⟩ := UInt64.or_eq_zero_iff.1 h12
      have h1' := UInt64.xor_eq_zero_iff.1 h1'; have h3 := UInt64.xor_eq_zero_iff.1 h3
      have ha := (hw.kid a (by simp [kids])).hd
      have hza := (at_node (l := r) (by simpa [kids] using h2)).1
      have g := hdr2 hza (by simp [hdr]; omega)
      have e3 : u y + 3 = u (y + (hdr (Nd.call i (a :: r))).length) := by rw [lit 3, u_add]; rfl
      have e4 : u y + 4 = u (y + (hdr (Nd.call i (a :: r))).length) + 1 := by rw [lit 4, lit 1, u_add, u_add]; rfl
      have e5 : u y + 5 = u (y + (hdr (Nd.call i (a :: r))).length) + 2 := by rw [lit 5, lit 2, u_add, u_add]; rfl
      rw [e3, g.1] at h1'; rw [e4] at h2'; rw [e5] at h3
      cases a with
      | loc s w =>
        rw [g.2.1 (by simp [hdr])] at h2'; rw [g.2.2 (by simp [hdr])] at h3
        have h2' : u s = u 0 := h2'; have h3 : u w = u 1 := h3
        rw [(u_inj ha.1 (by omega)).1 h2', (u_inj ha.2 (by omega)).1 h3]
      | _ => simp only [hdr, List.getD_cons_zero] at h1'; exact absurd h1' (by decide)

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

/-- the slots [s, s + w) of a let that is not over yet -/
def Pl (P : Nat → Nat → Nat → Prop) (s w y n : Nat) (q a k : Nat) : Prop := P q a k ∨ (s ≤ q ∧ q < s + w ∧ a = y ∧ k = n)
/-- its slots are in scope -/
def Zl (Z : Nat → Option (Nat × Nat)) (s w y n : Nat) (q : Nat) : Option (Nat × Nat) := if s ≤ q ∧ q < s + w then some (y, n) else Z q
theorem inS_zl {p : Nat} {Z : Nat → Option (Nat × Nat)} {s w y n : Nat} : InS p (Zl Z s w y n) = fun k => InS p Z k ∨ (s ≤ k ∧ k < s + w) := by
  funext k; apply propext; unfold InS Zl
  by_cases h : s ≤ k ∧ k < s + w
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [h]

/-- a let: its slots are new, a `free` is of a slot in scope, and the walk goes on in the value -/
theorem go_let {z : Buf} {b p d : Nat} {s w : Nat} {v bd : Nd} {t : Buf} {Z P} {y n : Nat} (h1 : SerAt z y (Nd.letE s w v bd).ser)
    (hw : WA (.letE s w v bd)) (hp : p ≤ b) (hb0 : b < 2 ^ 64) (hy : 0 < y) (hb : y + 10 < 2 ^ 40) (hn0 : 0 < n) (hP : ∀ q a k, P q a k → k < n) (h : Go z b p d t Z P y n) :
    (b ≤ s → ∀ k, s ≤ k → k < s + w → ¬ InS p Z k) ∧ (∀ j, j < 2 ^ 60 → v = .prim 10 [.loc j 1] → InS p Z j) ∧ (∀ q a c, Z q = some (a, c) → a < y) ∧
      ∃ t1, (∀ x, v = .pair [x] → 0 < w ∧ Go z b p d t1 Z (Pl P s w y n) (y + 5) (n + 1)) ∧
        ((∀ x, v ≠ .pair [x]) → Go z b p d t1 Z (Pl P s w y n) (y + 3) (n + 1)) := by
  obtain ⟨hI, hn40, m, h⟩ := h
  cases m with
  | zero => simp [w33] at h
  | succ m =>
  have hv := hw.kid v (by simp [kids])
  have hh : SerAt z y (hdr (Nd.letE s w v bd)) := by rw [ser_hdr] at h1; exact h1.app.1
  obtain ⟨g0, g1, g2⟩ := hdr2 hh (by omega)
  have g0 : bget z (u y) = 5 := g0
  have g1 : bget z (u y + 1) = u s := g1 (by simp [hdr])
  have g2 : bget z (u y + 2) = u w := g2 (by simp [hdr])
  obtain ⟨hs20, hw20⟩ : s < 2 ^ 20 ∧ w < 2 ^ 20 := hw.hd
  have h3 : SerAt z (y + 3) v.ser := by
    have : SerAt z y ([5, u s, u w] ++ (v.ser ++ bd.ser)) := by simpa [Nd.ser, toU'] using h1
    exact this.app.2.app.1
  simp only [w33, beq_iff_eq, bne_iff_ne, ne_eq, ite_not] at h
  rw [ite_eq_right (by rw [lit 0, u_inj (by omega) (by omega)]; omega)] at h
  by_cases hlt : u n < 4194304
  rotate_left
  · rw [ite_eq_right hlt] at h; exact absurd h (by decide)
  rw [ite_eq_left hlt, ite_eq_left g0] at h
  have hlt : n < 4194304 := by rw [lit 4194304, u_lt (by omega) (by omega)] at hlt; exact hlt
  have e2 : 2 * u n + 1 = u (2 * n + 1) := by rw [lit 2, u_mul, lit 1, u_add]
  have a3 : u y + 3 = u (y + 3) := by rw [lit 3, u_add]
  have a4 : u y + 4 = u (y + 3 + 1) := by rw [lit 4, u_add]
  have a5 : u y + 5 = u (y + 5) := by rw [lit 5, u_add]
  have a6 : u y + 6 = u (y + 3 + 3) := by rw [lit 6, u_add]
  have an : u n + 1 = u (n + 1) := by rw [lit 1, u_add]
  rw [e2, g1, g2] at h
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hI.visit hlt (by omega) hP
  revert h
  generalize w0 t (u (2 * n + 1)) (u y) = t0 at v1 v2 v3 v4 v5 v6 ⊢
  intro h
  by_cases hf : (if w32 z (u y) = 0 then w34 t0 (bget z (u y + 6)) (u p) else 1) = 0
  · rw [ite_eq_left hf] at h; exact absurd h (by decide)
  rw [ite_eq_right hf] at h
  generalize hr : w35 1048576 t0 (u s) (u w) (u y) (u n) (if u s < u b then 0 else 1) = r at h
  obtain ⟨t1, r⟩ := r
  simp only at h
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0] at h; exact absurd h (by decide)
  rw [ite_eq_right hr0] at h
  obtain ⟨i1, i2, i3, i4, i5⟩ := w35_spec _ hr hr0 (by omega) (by omega) (by omega) v1
  have old : ∀ q a c, Z q = some (a, c) → 0 < a ∧ a ≤ tA t0 q ∧ a < y := fun q a c hz => by
    obtain ⟨m1, m2⟩ := hI.mz q a c hz
    rw [← v4 q] at m2; exact ⟨m1, m2, by have := (v6 q (by omega)).1; omega⟩
  have hI1 : ∀ y', y < y' → Iv t1 Z (Pl P s w y n) y' (n + 1) := fun y' hy' => by
    refine ⟨i1, fun k => by rw [i4]; have := v2 k; omega, fun q hq => ?_, fun q a c hz => ?_, fun q a k hz => ?_⟩
    · rw [i2] at hq ⊢; rw [i3]
      by_cases hs : s ≤ q ∧ q < s + w
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact ⟨hy', hn0, hlt, .inr (.inr (.inr ⟨.inr ⟨hs.1, hs.2, rfl, rfl⟩, by rw [i4, v3]; exact Nat.le_refl _⟩))⟩
      · rw [ite_eq_right hs] at hq; rw [ite_eq_right hs, ite_eq_right hs, i4, i4]
        obtain ⟨a1, a2, a3, a4⟩ := v6 q hq
        refine ⟨by omega, a2, a3, ?_⟩
        rcases a4 with a4 | a4 | a4
        · exact .inl a4
        · exact .inr (.inl a4)
        · exact .inr (.inr (.inr ⟨.inl a4.1, a4.2⟩))
    · obtain ⟨m1, m2, m3⟩ := old q a c hz
      refine ⟨m1, ?_⟩; rw [i2]; split <;> omega
    · rcases hz with hz | ⟨q1, q2, rfl, rfl⟩
      · have := hI.mp q a k hz; rw [← v4 q] at this
        rw [i2]; split
        · by_cases h0 : tA t0 q = 0
          · omega
          · have := (v6 q h0).1; omega
        · exact this
      · rw [i2, ite_eq_left ⟨q1, q2⟩]; exact Nat.le_refl _
  refine ⟨fun hbs k h1 h2 => ?_, fun j hj hv0 => ?_, fun q a c hz => (old q a c hz).2.2, t1, ?_⟩
  · have := i5 (ite_eq_right (fun e => by rw [u_lt (by omega) hb0] at e; omega)) k h1 h2
    rintro (h | h)
    · omega
    · obtain ⟨⟨a, c⟩, hz⟩ := Option.ne_none_iff_exists'.1 h
      have := old k a c hz; omega
  · subst hv0
    rw [ite_eq_left ((w32_eq h1 hv.hd (by omega)).2 rfl)] at hf
    have e6 : bget z (u y + 6) = u j := by
      rw [a6]; exact sa_get (l := Nd.ser (.prim 10 [.loc j 1])) h3 (by simp [Nd.ser, serL]) (by omega)
    rw [e6] at hf
    exact w34_in (P := P) (by omega) (by omega) v1 v6 hf
  · obtain ⟨a, c, l, hl, hiff⟩ := ser_one v hv.hd
    have h30 : bget z (u y + 3) = a := by rw [a3]; have := sa_get (l := v.ser) (j := 0) h3 (by rw [hl]; simp) (by omega); rw [hl] at this; exact this
    have h31 : bget z (u y + 4) = c := by rw [a4]; have := sa_get (l := v.ser) (j := 1) h3 (by rw [hl]; simp) (by omega); rw [hl] at this; exact this
    rw [h30, h31, a3, a5, an] at h
    constructor
    · intro x hx
      rw [ite_eq_left (hiff.2 ⟨x, hx⟩)] at h
      by_cases h0 : u w = 0
      · rw [ite_eq_left h0] at h; exact absurd h (by decide)
      rw [ite_eq_right h0] at h
      exact ⟨Nat.pos_of_ne_zero fun e => h0 (by rw [e]; rfl), hI1 _ (by omega), by omega, m, h⟩
    · intro hx
      rw [ite_eq_right (fun e => by obtain ⟨x, e⟩ := hiff.1 e; exact hx x e)] at h
      exact ⟨hI1 _ (by omega), by omega, m, h⟩

theorem sk_kids {b d : Nat} {S : Nat → Prop} {e : Nd} (hn : ∀ s w v bd, e ≠ .letE s w v bd) (hp : ∀ cs, e = .pair cs → cs.length ≠ 1)
    (hc : ∀ i as, e = .call i as → i = d → as = [] ∨ ∃ r, as = .loc 0 1 :: r) (h : SkEL b d S (kids e)) : SkE b d S e := by
  cases e with
  | letE => exact absurd rfl (hn _ _ _ _)
  | pair cs => exact ⟨hp cs rfl, h⟩
  | call i as => exact ⟨hc i as rfl, h⟩
  | _ => simp only [kids, SkEL, and_true] at h; simp only [SkE]; try exact h

/-- **the walk** over a list of nodes, with r nodes behind them -/
theorem sk_run {z : Buf} {b p d : Nat} (hp : p ≤ b) (hb0 : b < 2 ^ 64) (hd : d < 2 ^ 64) : ∀ (N : Nat) (l : List Nd) {t : Buf} {Z P} {y r : Nat}, (serL l).length ≤ N →
    SerAt z y (serL l) → (∀ c ∈ l, WA c) → 0 < y → y + (serL l).length + 10 < 2 ^ 40 → (∀ q a k, P q a k → k ≤ r) → Go z b p d t Z P y (l.length + r) →
    SkEL b d (InS p Z) l ∧ ∃ t1, Go z b p d t1 Z P (y + (serL l).length) r
  | _, [], t, _, _, _, _, _, _, _, _, _, _, h => ⟨trivial, t, by simpa [serL] using h⟩
  | 0, e :: l, _, _, _, _, _, hN, _, _, _, _, _, _ => by have := serL_pos (e :: l); simp at this; omega
  | N + 1, e :: l, t, Z, P, y, r, hN, h, hw, hy, hb, hP, hg => by
    have hwe := hw e (by simp)
    have hpos := hdr_pos e; have k := kids_lt hwe.hd
    have hs : SerAt z y e.ser ∧ SerAt z (y + e.ser.length) (serL l) := by simp only [serL] at h; exact h.app
    have tl : (serL (e :: l)).length = e.ser.length + (serL l).length := by simp [serL]
    have te : e.ser.length = (hdr e).length + (serL (kids e)).length := by rw [ser_hdr e, List.length_append]
    have hk : SerAt z y (hdr e) ∧ SerAt z (y + (hdr e).length) (serL (kids e)) := by have := hs.1; rw [ser_hdr e] at this; exact this.app
    have hn0 : 0 < (e :: l).length + r := by simp; omega
    have hn1 : (e :: l).length + r - 1 = l.length + r := by simp only [List.length_cons]; omega
    have hP' : ∀ q a k, P q a k → k < (e :: l).length + r := fun q a k h => by have := hP q a k h; simp; omega
    have rest : ∀ {t1}, Go z b p d t1 Z P (y + e.ser.length) (l.length + r) → SkEL b d (InS p Z) l ∧ ∃ t1, Go z b p d t1 Z P (y + (serL (e :: l)).length) r := fun g => by
      have := sk_run hp hb0 hd N l (by omega) hs.2 (fun c hc => hw c (by simp [hc])) (by omega) (by omega) hP g
      rw [tl, ← Nat.add_assoc]; exact this
    by_cases hlet : ∃ s w v bd, e = .letE s w v bd
    · obtain ⟨s, w, v, bd, rfl⟩ := hlet
      have hv := hwe.kid v (by simp [kids]); have hbd := hwe.kid bd (by simp [kids])
      have l1 : (Nd.letE s w v bd).ser.length = 3 + v.ser.length + bd.ser.length := by simp [Nd.ser]; omega
      have hv3 : SerAt z (y + 3) v.ser ∧ SerAt z (y + 3 + v.ser.length) bd.ser := by
        have : SerAt z (y + 3) (v.ser ++ bd.ser) := by simpa [kids, hdr, serL] using hk.2
        exact this.app
      have pv := ser_len_kids v; have pb := ser_len_kids bd
      obtain ⟨c1, c2, c3, t1, g1, g2⟩ := go_let hs.1 hwe hp hb0 hy (by omega) hn0 hP' hg
      have hPl : ∀ q a k, Pl P s w y ((Nd.letE s w v bd :: l).length + r) q a k → k ≤ (Nd.letE s w v bd :: l).length + r := fun q a k h => by
        rcases h with h | h
        · exact Nat.le_of_lt (hP' q a k h)
        · omega
      generalize hnn : (Nd.letE s w v bd :: l).length + r = n at *
      have val : SkEV b d (InS p Z) w v ∧ ∃ t2, Go z b p d t2 Z (Pl P s w y n) (y + 3 + v.ser.length) n := by
        by_cases h1 : ∃ x, v = .pair [x]
        · obtain ⟨x, rfl⟩ := h1
          have lx : (Nd.pair [x]).ser.length = 2 + x.ser.length := by simp [Nd.ser, serL]; omega
          have sx : SerAt z (y + 5) (serL [x]) := by
            have : SerAt z (y + 3) ([6, 1] ++ (serL [x])) := by simpa [Nd.ser, serL] using hv3.1
            exact this.app.2
          have a := sk_run hp hb0 hd N [x] (r := n) (by simp [serL]; omega) sx (fun c hc => hv.kid c (by simpa [kids] using hc)) (by omega) (by simp [serL]; omega) hPl
            (by rw [show [x].length + n = n + 1 by simp; omega]; exact (g1 x rfl).2)
          refine ⟨⟨(g1 x rfl).1, a.1.1⟩, ?_⟩
          have := a.2; rw [show y + 5 + (serL [x]).length = y + 3 + (Nd.pair [x]).ser.length by simp [serL]; omega] at this; exact this
        · have h1 : ∀ x, v ≠ .pair [x] := fun x e => h1 ⟨x, e⟩
          have a := sk_run hp hb0 hd N [v] (r := n) (by simp [serL]; omega) (by simpa [serL] using hv3.1) (by simpa using hv) (by omega) (by simp [serL]; omega) hPl
            (by rw [show [v].length + n = n + 1 by simp; omega]; exact g2 h1)
          exact ⟨(skV_np h1).2 a.1.1, by have := a.2; simpa [serL] using this⟩
      obtain ⟨hskv, t2, hI, hn40, m, hm⟩ := val
      have big : ∀ q, s ≤ q → q < s + w → y ≤ tA t2 q := fun q h1 h2 => hI.mp q y n (.inr ⟨h1, h2, rfl, rfl⟩)
      have g3 : Go z b p d t2 (Zl Z s w y n) P (y + 3 + v.ser.length) n := by
        refine ⟨⟨hI.len, hI.la, fun q hq => ?_, fun q a c hz => ?_, fun q a k h => hI.mp q a k (.inl h)⟩, hn40, m, hm⟩
        · obtain ⟨a1, a2, a3, a4⟩ := hI.st q hq
          refine ⟨a1, a2, a3, ?_⟩
          unfold Zl
          by_cases hs : s ≤ q ∧ q < s + w
          · rw [ite_eq_left hs]
            rcases a4 with a4 | a4 | a4 | ⟨a4 | ⟨-, -, a4, a5⟩, a6⟩
            · have := c3 _ _ _ a4; have := big q hs.1 hs.2; omega
            · exact .inr (.inl a4)
            · exact .inr (.inr (.inl a4))
            · exact .inr (.inr (.inr ⟨a4, a6⟩))
            · exact .inl (by rw [a4, a5])
          · rw [ite_eq_right hs]
            rcases a4 with a4 | a4 | a4 | ⟨a4 | a4, a6⟩
            · exact .inl a4
            · exact .inr (.inl a4)
            · exact .inr (.inr (.inl a4))
            · exact .inr (.inr (.inr ⟨a4, a6⟩))
            · exact absurd ⟨a4.1, a4.2.1⟩ hs
        · unfold Zl at hz; split at hz
          · rename_i hs; cases hz; exact ⟨hy, big q hs.1 hs.2⟩
          · exact hI.mz q a c hz
      have B := sk_run hp hb0 hd N [bd] (Z := Zl Z s w y n) (r := l.length + r) (by simp [serL]; omega) (by simpa [serL] using hv3.2) (by simpa using hbd) (by omega) (by simp [serL]; omega)
        (fun q a k h => by have := hP q a k h; omega) (by rw [show [bd].length + (l.length + r) = n by simp at hnn ⊢; omega]; exact g3)
      obtain ⟨hskb, t3, hJ, hn40', m', hm'⟩ := B
      have e9 : y + 3 + v.ser.length + (serL [bd]).length = y + (Nd.letE s w v bd).ser.length := by simp [serL]; omega
      rw [e9] at hJ hm'
      have g4 : Go z b p d t3 Z P (y + (Nd.letE s w v bd).ser.length) (l.length + r) := by
        refine ⟨⟨hJ.len, hJ.la, fun q hq => ?_, fun q a c hz => ?_, hJ.mp⟩, hn40', m', hm'⟩
        · obtain ⟨a1, a2, a3, a4⟩ := hJ.st q hq
          refine ⟨a1, a2, a3, ?_⟩
          rcases a4 with a4 | a4
          · unfold Zl at a4; split at a4
            · simp only [Option.some.injEq, Prod.mk.injEq] at a4; exact .inr (.inr (.inl (by omega)))
            · exact .inl a4
          · exact .inr a4
        · by_cases hs : s ≤ q ∧ q < s + w
          · have := (hJ.mz q y n (by unfold Zl; rw [ite_eq_left hs])).2
            have h1 := c3 q a c hz; have h2 := (hI.mz q a c hz).1; omega
          · exact hJ.mz q a c (by unfold Zl; rw [ite_eq_right hs]; exact hz)
      obtain ⟨r1, r2⟩ := rest g4
      refine ⟨⟨⟨c1, c2, hskv, ?_⟩, r1⟩, r2⟩
      have := hskb.1; rw [inS_zl] at this; exact this
    · have hn : ∀ s w v bd, e ≠ .letE s w v bd := fun s w v bd h => hlet ⟨s, w, v, bd, h⟩
      obtain ⟨⟨t1, g⟩, k1, k2⟩ := go_node hn hk.1 hk.2 hwe hd (by omega) hn0 hP' hg
      rw [hn1] at g
      obtain ⟨a1, t2, g2⟩ := sk_run hp hb0 hd N (kids e) (r := l.length + r) (by omega) hk.2 (fun c hc => hwe.kid c hc) (by omega) (by omega)
        (fun q a k h => by have := hP q a k h; omega) g
      rw [Nat.add_assoc, ← te] at g2
      obtain ⟨r1, r2⟩ := rest g2
      exact ⟨⟨sk_kids hn k1 k2 a1, r1⟩, r2⟩

/-- **the check of the scopes** -/
theorem w33_ok {z : Buf} {b p d y : Nat} {e : Nd} (hp : p ≤ b) (hb0 : b < 2 ^ 64) (hd : d < 2 ^ 64) (h1 : SerAt z y e.ser) (hw : WA e) (hy : 0 < y) (hb : y + e.ser.length + 10 < 2 ^ 40)
    {m : Nat} (h : w33 m z (u y) 1 (u b) (u p) (u d) bnew = 1) : SkE b d (fun k => k < p) e := by
  have g0 : ∀ q, tA bnew q = 0 := fun q => by simp [tA, bnew]
  have := (sk_run hp hb0 hd _ [e] (Z := fun _ => none) (P := fun _ _ _ => False) (r := 0) (Nat.le_refl _) (by simpa [serL] using h1) (by simpa using hw) hy (by simpa [serL] using hb)
    (fun _ _ _ h => False.elim h) ⟨⟨by simp [bnew], fun k => by simp [tL, bnew]; exact hy, fun q hq => absurd (g0 q) hq, fun _ _ _ h => (by cases h), fun _ _ _ h => False.elim h⟩, by simp, m, h⟩).1.1
  have e : InS p (fun _ => none) = fun k => k < p := by funext k; simp [InS]
  rwa [e] at this
end NanoMain
