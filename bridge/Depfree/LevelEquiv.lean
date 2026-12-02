import Depfree.LevelLeqPf
import ConLeche.Verify.Level

/-! DEPFREE M1: con-leche's `Level.isEquiv` in nk.

`isEquiv l r` = `l == r` (pointer fast path), else `simplify l = simplify r`, else `leq l r && leq r l`
(`leq` = `leqCore defaultFuel (simplify l) (simplify r) 0`). The fast path is verdict-neutral
(`ConLeche.Level.isEquiv_eq_withoutPtr`), so `q17` omits it: it simplifies both nodes into the arena once (`s13`),
compares them structurally (`y9`), and otherwise runs `y12` both ways on the simplified nodes.
Result 1 / 0, or `U` (undetermined: a fuel cut or a size guard). -/

set_option linter.unusedVariables false

-- nk:begin
def q17 (s : Buf) (na x y : UInt64) : UInt64 :=
  let (s1, q1) := s13 s na x;
  let (n1, a) := q1;
  if a == 18446744073709551615 then 18446744073709551615 else
  let (s2, q2) := s13 s1 n1 y;
  let (n2, b) := q2;
  if b == 18446744073709551615 then 18446744073709551615 else
  let c := y9 4294967296 s2 bnew 0 a b;
  if c == 18446744073709551615 then 18446744073709551615 else
  if c == 1 then 1 else
  let u := y12 4294967296 s2 n2 bnew 0 0 a b 9223372036854775808 10000 0;
  if u == 18446744073709551615 then 18446744073709551615 else
  if u == 1 then y12 4294967296 s2 n2 bnew 0 0 b a 9223372036854775808 10000 0 else 0
-- nk:end

namespace Depfree
open ConLeche

/-- `y12` from an empty stack on the task `(i, j, 0, defaultFuel)` decides `leqCore defaultFuel l r 0` -/
theorem y12_leq {nms : List Name} {s : Buf} {na i j : UInt64} {l r : Level}
    (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1)
    (hl : LvIn nms s i.toNat l) (hr : LvIn nms s j.toNat r)
    (hU : y12 4294967296 s na bnew 0 0 i j 9223372036854775808 10000 0 ≠ U) :
    Level.leqCore Level.defaultFuel l r 0 = some (y12 4294967296 s na bnew 0 0 i j 9223372036854775808 10000 0 == 1) :=
  y12_sound (d := 0) 4294967296 ha ha41 (by simp [bnew]) hI hN hl hr (by decide) (by decide) hU

theorem q17_beq {c : UInt64} (h : c ≠ U) : c = 1 ∨ (c == 1) = false := by
  by_cases h1 : c = 1
  · exact .inl h1
  · exact .inr (by simpa using h1)

/-- **`q17` refines `isEquiv`.** Any answer other than `U` is con-leche's verdict. -/
theorem q17_sound {nms : List Name} {s : Buf} {na x y : UInt64} {l r : Level}
    (ha : s.length = 3 * na.toNat) (ha41 : s.length < 2 ^ 41) (hI : Inj nms) (hN : nms.length < 2 ^ 64 - 1)
    (hl : LvIn nms s x.toNat l) (hr : LvIn nms s y.toNat r) (hU : q17 s na x y ≠ U) :
    Level.isEquiv l r = some (q17 s na x y == 1) := by
  rw [Level.isEquiv_eq_withoutPtr]
  revert hU
  simp (config := {etaStruct := .none}) only [q17]
  rcases h1 : s13 s na x with ⟨s1, n1, a⟩
  by_cases u1 : (a == 18446744073709551615) = true
  · simp (config := {etaStruct := .none}) only [u1, ↓reduceIte]; intro h; exact absurd rfl h
  simp (config := {etaStruct := .none}) only [u1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨t1, rfl⟩, hl1, h41, ha1⟩ := s13_ok ha (by omega) hl h1 (fun e => u1 (by rw [e]; rfl))
  rcases h2 : s13 (s ++ t1) n1 y with ⟨s2, n2, b⟩
  by_cases u2 : (b == 18446744073709551615) = true
  · simp (config := {etaStruct := .none}) only [u2, ↓reduceIte]; intro h; exact absurd rfl h
  simp (config := {etaStruct := .none}) only [u2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨t2, rfl⟩, hl2, h41', hb⟩ := s13_ok hl1 (by omega) (hr.mono t1) h2 (fun e => u2 (by rw [e]; rfl))
  have ha2 := ha1.mono t2
  by_cases u3 : (y9 4294967296 (s ++ t1 ++ t2) bnew 0 a b == 18446744073709551615) = true
  · simp (config := {etaStruct := .none}) only [u3, ↓reduceIte]; intro h; exact absurd rfl h
  simp (config := {etaStruct := .none}) only [u3, Bool.false_eq_true, ↓reduceIte]
  have e9 := y9_sound (k := bnew) 4294967296 (by omega) (by simp [bnew]) hI ha2 hb (fun e => u3 (by rw [e]; rfl))
  rw [e9]
  by_cases hs : Level.simplify l = Level.simplify r
  · simp [hs]
  simp (config := {etaStruct := .none}) only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hleq : ∀ (p q : Level), Level.leq p q = Level.leqCore Level.defaultFuel (Level.simplify p) (Level.simplify q) 0 :=
    fun _ _ => rfl
  rw [hleq, hleq]
  by_cases u4 : (y12 4294967296 (s ++ t1 ++ t2) n2 bnew 0 0 a b 9223372036854775808 10000 0 ==
      18446744073709551615) = true
  · simp (config := {etaStruct := .none}) only [u4, ↓reduceIte]; intro h; exact absurd rfl h
  simp (config := {etaStruct := .none}) only [u4, Bool.false_eq_true, ↓reduceIte]
  rw [y12_leq hl2 h41' hI hN ha2 hb (fun e => u4 (by rw [e]; rfl))]
  rcases q17_beq (c := y12 4294967296 (s ++ t1 ++ t2) n2 bnew 0 0 a b 9223372036854775808 10000 0)
    (fun e => u4 (by rw [e]; rfl)) with e1 | e1
  · rw [e1]
    simp (config := {etaStruct := .none}) only [show ((1 : UInt64) == 1) = true by decide, ↓reduceIte]
    intro hU
    exact y12_leq hl2 h41' hI hN hb ha2 hU
  · simp (config := {etaStruct := .none}) only [e1, Bool.false_eq_true, ↓reduceIte]
    intro _; rfl

end Depfree
