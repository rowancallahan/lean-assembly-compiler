/- NAT-TRIAL, step 5: `Int` as one word in two's complement; every operation that can leave -2^63 .. 2^63 - 1 is checked. Nothing here is trusted. -/
import NatLemmas
open ExprSpec NanoMain
namespace NatTrial

/-- the number a word stands for -/
def toI (x : UInt64) : Int := if x.toNat < 9223372036854775808 then (x.toNat : Int) else (x.toNat : Int) - 18446744073709551616
/-- `i` as a value: its word, or, when it does not fit, a value that no word is equal to -/
def eI (i : Int) : V := if (-9223372036854775808 ≤ i) ∧ (i < 9223372036854775808) then .w (UInt64.ofNat (i % 18446744073709551616).toNat) else .l []

theorem toI_ofI {i : Int} (h : (-9223372036854775808 ≤ i) ∧ (i < 9223372036854775808)) : toI (UInt64.ofNat (i % 18446744073709551616).toNat) = i := by
  unfold toI; rw [UInt64.toNat_ofNat']; omega
theorem toI_inj {x y : UInt64} (h : toI x = toI y) : x = y := by
  apply UInt64.toNat_inj.1
  have := x.toNat_lt; have := y.toNat_lt
  unfold toI at h; omega
theorem toI_fits (x : UInt64) : (-9223372036854775808 ≤ toI x) ∧ (toI x < 9223372036854775808) := by
  have := x.toNat_lt; unfold toI; omega
theorem eI_w {x : UInt64} {i : Int} (h : toI x = i) : V.w x = eI i := by
  subst h; unfold eI; rw [ite_eq_left (toI_fits x), toI_inj (toI_ofI (toI_fits x))]
theorem eI_cases (i : Int) : (∃ x : UInt64, toI x = i ∧ eI i = .w x) ∨ (eI i = .l []) := by
  by_cases h : (-9223372036854775808 ≤ i) ∧ (i < 9223372036854775808)
  · exact .inl ⟨_, toI_ofI h, by unfold eI; rw [ite_eq_left h]⟩
  · exact .inr (by unfold eI; rw [ite_eq_right h])

variable {P : Prog} {env : List V}
abbrev lH : X := apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat 9223372036854775808, .app (.c "UInt64.instOfNat" []) (.nat 9223372036854775808)]
abbrev H64 : UInt64 := UInt64.ofNat 9223372036854775808
theorem H_nat : H64.toNat = 9223372036854775808 := rfl

/-! ### tests: signed `<` is unsigned `<` after adding 2^63 -/
theorem bias_lt (x y : UInt64) : decide (x + H64 < y + H64) = decide (toI x < toI y) := by
  have := x.toNat_lt; have := y.toNat_lt
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, H_nat]
  unfold toI; omega
theorem ltI {ls T I a b} {x y : Int} (ha : PEv P env a (eI x)) (hb : PEv P env b (eI y)) :
    PEvB P env (apps (.c "LT.lt" ls) [T, I, binX 1 a lH, binX 1 b lH]) (decide (x < y)) := by
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · rw [← bias_lt]; exact .lt (.bin rfl ha .litU) (.bin rfl hb .litU)
    · exact lt_l2 (l := []) (bin_l1 (by decide) hb)
  · exact lt_l1 (l := []) (bin_l1 (by decide) ha)
theorem eqI {ls ls' B T I a b tr} {x y : Int} (ha : PEv P env a (eI x)) (hb : PEv P env b (eI y)) :
    PEvB P env (apps (.c "Eq" ls) [B, apps (.c "BEq.beq" ls') [T, I, a, b], tr]) (x == y) := by
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h] at ha
  · rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h] at hb
    · have : (toI u == toI w) = (u == w) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨toI_inj, fun h => by rw [h]⟩
      rw [this]; exact .eq ha hb
    · exact eq_l2 hb
  · exact eq_l1 ha

/-- the program has the operations on `Int` -/
structure HasInt (P : Prog) : Prop extends HasLib P where
  nmul : P.lookup "nano_nmul" = some Lib.X_nano_nmul
  iabs : P.lookup "nano_iabs" = some Lib.X_nano_iabs
  ipos : P.lookup "nano_ipos" = some Lib.X_nano_ipos
  imin : P.lookup "nano_imin" = some Lib.X_nano_imin
  iadd : P.lookup "nano_iadd" = some Lib.X_nano_iadd
  isub : P.lookup "nano_isub" = some Lib.X_nano_isub
  imul : P.lookup "nano_imul" = some Lib.X_nano_imul
  idiv : P.lookup "nano_idiv" = some Lib.X_nano_idiv
  imod : P.lookup "nano_imod" = some Lib.X_nano_imod
  itonat : P.lookup "nano_itonat" = some Lib.X_nano_itonat

theorem lt_H {x : UInt64} : decide (x < H64) = decide (0 ≤ toI x) := by
  have := x.toNat_lt
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, H_nat]; unfold toI; omega

/-- `if a < 2^63` = the sign test -/
theorem sgn {ls T T' I d a t e r} {x : UInt64} (ha : PEv P env a (.w x)) (h1 : 0 ≤ toI x → PEv P env t r) (h2 : toI x < 0 → PEv P env e r) :
    PEv P env (apps (.c "ite" ls) [T, apps (.c "LT.lt" [0]) [T', I, a, lH], d, t, e]) r :=
  iteW (.lt ha .litU) (fun hq => h1 (by rw [lt_H] at hq; exact of_decide_eq_true hq))
    fun hq => h2 (by rw [lt_H] at hq; have := of_decide_eq_false hq; omega)

variable {as : List X}
theorem one {e : X} {v : V} (h : PEv P env e v) : PEvL P env [e] [v] := .cons h .nil
theorem two {e e' : X} {v v' : V} (h : PEv P env e v) (h' : PEv P env e' v') : PEvL P env [e, e'] [v, v'] := .cons h (.cons h' .nil)
theorem trapI (H : HasInt P) {e : X} {x : UInt64} {r : V} (h : PEv P env e (.w x)) : PEv P env (apps (.c "nano_trap" []) [e]) r := trap H.push H.trap (one h)

/-- word facts for `omega` -/
macro "wd" : tactic => `(tactic| (simp only [toI, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.lt_iff_toNat_lt, H_nat] at *; omega))

theorem natAbs (H : HasInt P) {x : Int} (hs : PEvL P env as [eI x]) : PEv P env (apps (.c "nano_iabs" []) as) (eN x.natAbs) := by
  refine .call hs H.iabs rfl ?_
  show PEv P [eI x] _ _
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · have := u.toNat_lt
    refine sgn (.bv rfl) (fun h => conv (.bv rfl) (eN_w ?_)) fun h => conv (.bin rfl .litU (.bv rfl)) (eN_w ?_) <;> wd
  · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)

/-- `Int.ofNat n`: below 2^63, or the stop -/
theorem ofNatI (H : HasInt P) {n : Nat} (hs : PEvL P env as [eN n]) : PEv P env (apps (.c "nano_ipos" []) as) (eI (Int.ofNat n)) := by
  refine .call hs H.ipos rfl ?_
  show PEv P [eN n] _ _
  rcases eN_cases n with ⟨u, rfl, h⟩ | h <;> rw [h]
  · have := u.toNat_lt
    refine sgn (.bv rfl) (fun h => conv (.bv rfl) (eI_w ?_)) fun h => trapI H (.bv rfl)
    simp only [Int.ofNat_eq_natCast]; wd
  · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)

/-- `-n` for a number `n`: at least -2^63, or the stop -/
theorem negNatI (H : HasInt P) {n : Nat} (hs : PEvL P env as [eN n]) : PEv P env (apps (.c "nano_imin" []) as) (eI (-(n : Int))) := by
  refine .call hs H.imin rfl ?_
  show PEv P [eN n] _ _
  rcases eN_cases n with ⟨u, rfl, h⟩ | h <;> rw [h]
  · have := u.toNat_lt
    refine iteW (.lt .litU (.bv rfl)) (fun h => trapI H (.bv rfl)) fun h => conv (.bin rfl .litU (.bv rfl)) (eI_w ?_)
    have h := of_decide_eq_false h
    wd
  · exact ite_no fun _ => lt_l2 (l := []) (.bv rfl)

theorem toNatI (H : HasInt P) {x : Int} (hs : PEvL P env as [eI x]) : PEv P env (apps (.c "nano_itonat" []) as) (eN x.toNat) := by
  refine .call hs H.itonat rfl ?_
  show PEv P [eI x] _ _
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · have := u.toNat_lt
    refine sgn (.bv rfl) (fun h => conv (.bv rfl) (eN_w ?_)) fun h => conv .litU (eN_w ?_) <;> wd
  · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)

theorem iadd (H : HasInt P) {x y : Int} (hs : PEvL P env as [eI x, eI y]) : PEv P env (apps (.c "nano_iadd" []) as) (eI (x + y)) := by
  refine .call hs H.iadd rfl ?_
  show PEv P [eI y, eI x] _ _
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
    · have := u.toNat_lt; have := w.toNat_lt

      refine .lt (.bin rfl (.bv rfl) (.bv rfl)) (sgn (.bv rfl)
        (fun h => iteW (.lt (.bin rfl (.bv rfl) .litU) (.bin rfl (.bv rfl) .litU)) (fun _ => trapI H (.bv rfl)) fun hq => .bv (congrArg some (eI_w ?_)))
        fun h => iteW (.lt (.bin rfl (.bv rfl) .litU) (.bin rfl (.bv rfl) .litU)) (fun hq => .bv (congrArg some (eI_w ?_))) fun _ => trapI H (.bv rfl))
      · rw [bias_lt] at hq; have hq := of_decide_eq_false hq; wd
      · rw [bias_lt] at hq; have hq := of_decide_eq_true hq; wd
    · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l2 (l := []) (by decide) (.bv rfl)))
  · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l1 (l := []) (by decide) (.bv rfl)))

theorem isub (H : HasInt P) {x y : Int} (hs : PEvL P env as [eI x, eI y]) : PEv P env (apps (.c "nano_isub" []) as) (eI (x - y)) := by
  refine .call hs H.isub rfl ?_
  show PEv P [eI y, eI x] _ _
  rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
  · rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
    · have := u.toNat_lt; have := w.toNat_lt
      refine .lt (.bin rfl (.bv rfl) (.bv rfl)) (sgn (.bv rfl)
        (fun h => iteW (.lt (.bin rfl (.bv rfl) .litU) (.bin rfl (.bv rfl) .litU)) (fun _ => trapI H (.bv rfl)) fun hq => .bv (congrArg some (eI_w ?_)))
        fun h => iteW (.lt (.bin rfl (.bv rfl) .litU) (.bin rfl (.bv rfl) .litU)) (fun hq => .bv (congrArg some (eI_w ?_))) fun _ => trapI H (.bv rfl))
      · rw [bias_lt] at hq; have hq := of_decide_eq_false hq; wd
      · rw [bias_lt] at hq; have hq := of_decide_eq_true hq; wd
    · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l2 (l := []) (by decide) (.bv rfl)))
  · exact NoEv.any (NoEv.lt (noEv fun _ => bin_l1 (l := []) (by decide) (.bv rfl)))

theorem nat_w {u : UInt64} {n : Nat} (h : u.toNat = n) {e : X} (he : PEv P env e (eN n)) : PEv P env e (.w u) := conv he (eN_w h).symm

theorem imul (H : HasInt P) {x y : Int} (hs : PEvL P env as [eI x, eI y]) : PEv P env (apps (.c "nano_imul" []) as) (eI (x * y)) := by
  refine .call hs H.imul rfl (.lt (nmul H.toHasLib H.nmul (two (natAbs H (one (.bv rfl))) (natAbs H (one (.bv rfl))))) ?_)
  show PEv P [eN (x.natAbs * y.natAbs), eI y, eI x] _ _
  have pos (h : ((x.natAbs * y.natAbs : Nat) : Int) = x * y) (env' : List V) (he : env'[0]? = some (eN (x.natAbs * y.natAbs))) :
      PEv P env' (apps (.c "nano_ipos" []) [.bv 0]) (eI (x * y)) := conv (ofNatI H (one (.bv he))) (congrArg eI h)
  have neg (h : -((x.natAbs * y.natAbs : Nat) : Int) = x * y) (env' : List V) (he : env'[0]? = some (eN (x.natAbs * y.natAbs))) :
      PEv P env' (apps (.c "nano_imin" []) [.bv 0]) (eI (x * y)) := conv (negNatI H (one (.bv he))) (congrArg eI h)
  rcases eI_cases x with ⟨u, hu, h⟩ | h <;> rw [h]
  · rcases eI_cases y with ⟨w, hw, h⟩ | h <;> rw [h]
    · refine sgn (.bv rfl) (fun h1 => sgn (.bv rfl) (fun h2 => pos ?_ _ rfl) fun h2 => neg ?_ _ rfl)
        fun h1 => sgn (.bv rfl) (fun h2 => neg ?_ _ rfl) fun h2 => pos ?_ _ rfl
      all_goals rw [hu] at h1; rw [hw] at h2; rw [Int.natCast_mul]
      · rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2]
      · rw [Int.natAbs_of_nonneg h1, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h2), Int.mul_neg, Int.neg_neg]
      · rw [Int.natAbs_of_nonneg h2, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h1), Int.neg_mul, Int.neg_neg]
      · rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h1), Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h2), Int.neg_mul_neg]
    · exact .ite' (fun _ _ => ite_no fun _ => lt_l1 (l := []) (.bv rfl)) fun _ _ => ite_no fun _ => lt_l1 (l := []) (.bv rfl)
  · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)

/-! ### Lean's `/` and `%` on `Int`: the remainder is never negative -/
theorem div_neg_pos {x y : Int} (hx : x < 0) (hy : y ≠ 0) : x / y = if 0 ≤ y then -(((x.natAbs - 1) / y.natAbs + 1 : Nat) : Int) else (((x.natAbs - 1) / y.natAbs + 1 : Nat) : Int) := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hx
  have key (n : Nat) (hn : 0 < n) : Int.negSucc m / (n : Int) = -((m / n + 1 : Nat) : Int) := by
    rw [Int.negSucc_ediv m (by omega)]; rfl
  by_cases h : 0 ≤ y
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ite_eq_left h, key n (by omega)]; simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
    obtain rfl : y = -(n : Int) := by omega
    rw [ite_eq_right h, Int.ediv_neg, key n (by omega), Int.neg_neg]; simp
theorem mod_abs (x y : Int) : x % y = x % (y.natAbs : Int) := by
  rcases Int.natAbs_eq y with h | h
  · rw [← h]
  · conv => lhs; rw [h]
    rw [Int.emod_neg]
theorem mod_neg {x y : Int} (hx : x < 0) (hy : y ≠ 0) : x % y = ((y.natAbs - 1 - (x.natAbs - 1) % y.natAbs : Nat) : Int) := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hx
  have h0 : 0 < y.natAbs := Int.natAbs_pos.2 hy
  have := Nat.mod_lt m h0
  rw [mod_abs, Int.negSucc_emod m (by omega)]
  simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have e : (m : Int) % (y.natAbs : Int) = ((m % y.natAbs : Nat) : Int) := rfl
  rw [e]; omega

theorem abs_nat (u : UInt64) : (toI u).natAbs = if 0 ≤ toI u then u.toNat else 18446744073709551616 - u.toNat := by
  have := u.toNat_lt
  by_cases h : u.toNat < 9223372036854775808
  · have e : toI u = (u.toNat : Int) := ite_eq_left h
    rw [e, ite_eq_left (by omega)]; omega
  · have e : toI u = (u.toNat : Int) - 18446744073709551616 := ite_eq_right h
    rw [e, ite_eq_right (by omega)]; omega

/-- `0 - a - 1` for a negative `a` -/
theorem pre {u : UInt64} (h : toI u < 0) : (UInt64.ofNat 0 - u - UInt64.ofNat 1).toNat = (toI u).natAbs - 1 := by
  have := u.toNat_lt; rw [abs_nat, ite_eq_right (by omega)]; wd

theorem ne0 {w : UInt64} (h : (w == UInt64.ofNat 0) = false) : toI w ≠ 0 := fun h' => by
  have : w = UInt64.ofNat 0 := toI_inj h'
  rw [this] at h; exact absurd h (by decide)

theorem idiv (H : HasInt P) {x y : Int} (hs : PEvL P env as [eI x, eI y]) : PEv P env (apps (.c "nano_idiv" []) as) (eI (x / y)) := by
  refine .call hs H.idiv rfl ?_
  show PEv P [eI y, eI x] _ _
  rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
  · refine iteW (.eq (.bv rfl) .litU) (fun hq => conv .litU (eI_w ?_)) fun hq => ?_
    · rw [eq_of_beq hq, show toI (UInt64.ofNat 0) = 0 from rfl, Int.ediv_zero]
    have hw := ne0 hq
    rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
    · have hu64 := u.toNat_lt; have hw64 := w.toNat_lt
      refine sgn (.bv rfl) (fun h1 => sgn (.bv rfl) (fun h2 => conv (.bin rfl (.bv rfl) (.bv rfl)) (eI_w ?_))
        fun h2 => conv (.bin rfl .litU (.bin rfl (.bv rfl) (.bin rfl .litU (.bv rfl)))) (eI_w ?_)) fun h1 => ?_
      · have a : toI u = (u.toNat : Int) := by unfold toI at *; omega
        have b : toI w = (w.toNat : Int) := by unfold toI at *; omega
        have : u.toNat / w.toNat ≤ u.toNat := Nat.div_le_self _ _
        have c : toI (u / w) = ((u.toNat / w.toNat : Nat) : Int) := by unfold toI at *; rw [UInt64.toNat_div]; omega
        rw [c, a, b]; rfl
      · have a : toI u = (u.toNat : Int) := by unfold toI at *; omega
        obtain ⟨n, hn⟩ : ∃ n : Nat, n = 18446744073709551616 - w.toNat := ⟨_, rfl⟩
        have b : toI w = -(n : Int) := by unfold toI at *; omega
        have d : (UInt64.ofNat 0 - w).toNat = n := by rw [hn]; wd
        have e : (u / (UInt64.ofNat 0 - w)).toNat = u.toNat / n := by rw [UInt64.toNat_div, d]
        have : u.toNat / n ≤ u.toNat := Nat.div_le_self _ _
        have c : toI (UInt64.ofNat 0 - u / (UInt64.ofNat 0 - w)) = -((u.toNat / n : Nat) : Int) := by
          unfold toI at *; rw [UInt64.toNat_sub, e]; simp only [UInt64.toNat_ofNat'] at *; omega
        rw [c, a, b, Int.ediv_neg]; rfl
      · -- the quotient of a negative number, as a natural number
        obtain ⟨k, hk⟩ : ∃ k : UInt64, k.toNat = (toI w).natAbs := by
          refine ⟨UInt64.ofNat (toI w).natAbs, UInt64.toNat_ofNat_of_lt' ?_⟩
          have := toI_fits w; show _ < 2 ^ 64; omega
        have hab : PEv P [.w w, .w u] (apps (.c "nano_iabs" []) [.bv 0]) (.w k) := nat_w hk (natAbs H (one (conv (.bv rfl) (eI_w rfl))))
        have hq' : ((UInt64.ofNat 0 - u - UInt64.ofNat 1) / k + UInt64.ofNat 1).toNat = ((toI u).natAbs - 1) / (toI w).natAbs + 1 := by
          have : ((toI u).natAbs - 1) / (toI w).natAbs ≤ (toI u).natAbs - 1 := Nat.div_le_self _ _
          have := toI_fits u
          rw [UInt64.toNat_add, UInt64.toNat_div, pre h1, hk, UInt64.toNat_ofNat']
          generalize ((toI u).natAbs - 1) / (toI w).natAbs = c at *; omega
        have hle : ((toI u).natAbs - 1) / (toI w).natAbs + 1 ≤ 9223372036854775808 := by
          have : ((toI u).natAbs - 1) / (toI w).natAbs ≤ (toI u).natAbs - 1 := Nat.div_le_self _ _
          have := toI_fits u; omega
        rw [div_neg_pos h1 hw]
        refine .lt (.bin rfl (.bin rfl (.bin rfl (.bin rfl .litU (.bv rfl)) .litU) hab) .litU) (sgn (.bv rfl) (fun h2 => ?_) fun h2 => ?_)
        · rw [ite_eq_left h2, ← hq'] at *
          refine conv (.bin rfl .litU (.bv rfl)) (eI_w ?_)
          generalize (UInt64.ofNat 0 - u - UInt64.ofNat 1) / k + UInt64.ofNat 1 = q at *
          have := q.toNat_lt
          unfold toI; rw [UInt64.toNat_sub, UInt64.toNat_ofNat']; omega
        · rw [ite_eq_right (Int.not_le.2 h2), ← hq']
          exact ofNatI H (one (conv (.bv rfl) (eN_w rfl)))
    · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)
  · exact ite_no fun _ => eq_l1 (l := []) (.bv rfl)

theorem imod (H : HasInt P) {x y : Int} (hs : PEvL P env as [eI x, eI y]) : PEv P env (apps (.c "nano_imod" []) as) (eI (x % y)) := by
  refine .call hs H.imod rfl ?_
  show PEv P [eI y, eI x] _ _
  rcases eI_cases y with ⟨w, rfl, h⟩ | h <;> rw [h]
  · refine iteW (.eq (.bv rfl) .litU) (fun hq => conv (.bv rfl) ?_) fun hq => ?_
    · rw [eq_of_beq hq, show toI (UInt64.ofNat 0) = 0 from rfl, Int.emod_zero]
    have hw := ne0 hq
    obtain ⟨k, hk⟩ : ∃ k : UInt64, k.toNat = (toI w).natAbs := by
      refine ⟨UInt64.ofNat (toI w).natAbs, UInt64.toNat_ofNat_of_lt' ?_⟩
      have := toI_fits w; show _ < 2 ^ 64; omega
    have hk0 : 0 < (toI w).natAbs := Int.natAbs_pos.2 hw
    have hk1 := toI_fits w
    refine .lt (nat_w hk (natAbs H (one (conv (.bv rfl) (eI_w rfl))))) ?_
    rcases eI_cases x with ⟨u, rfl, h⟩ | h <;> rw [h]
    · have hu64 := u.toNat_lt
      refine sgn (.bv rfl) (fun h1 => conv (.bin rfl (.bv rfl) (.bv rfl)) (eI_w ?_))
        fun h1 => conv (.bin rfl (.bin rfl (.bv rfl) .litU) (.bin rfl (.bin rfl (.bin rfl .litU (.bv rfl)) .litU) (.bv rfl))) (eI_w ?_)
      · have a : toI u = (u.toNat : Int) := by unfold toI at *; omega
        have := Nat.mod_lt u.toNat hk0
        have c : toI (u % k) = ((u.toNat % (toI w).natAbs : Nat) : Int) := by
          rw [show toI (u % k) = if (u % k).toNat < 9223372036854775808 then ((u % k).toNat : Int) else ((u % k).toNat : Int) - 18446744073709551616 from rfl, UInt64.toNat_mod, hk]; omega
        rw [c, mod_abs, a]; rfl
      · rw [mod_neg h1 hw]
        have := Nat.mod_lt ((toI u).natAbs - 1) hk0
        have e : ((UInt64.ofNat 0 - u - UInt64.ofNat 1) % k).toNat = ((toI u).natAbs - 1) % (toI w).natAbs := by rw [UInt64.toNat_mod, pre h1, hk]
        have e' : (k - UInt64.ofNat 1 - (UInt64.ofNat 0 - u - UInt64.ofNat 1) % k).toNat = (toI w).natAbs - 1 - ((toI u).natAbs - 1) % (toI w).natAbs := by
          rw [UInt64.toNat_sub, UInt64.toNat_sub, e, hk, UInt64.toNat_ofNat']; omega
        generalize k - UInt64.ofNat 1 - (UInt64.ofNat 0 - u - UInt64.ofNat 1) % k = z at *
        rw [← e', show toI z = if z.toNat < 9223372036854775808 then (z.toNat : Int) else (z.toNat : Int) - 18446744073709551616 from rfl]; omega
    · exact ite_no fun _ => lt_l1 (l := []) (.bv rfl)
  · exact ite_no fun _ => eq_l1 (l := []) (.bv rfl)

/-! ### for the tool -/
def ltBI (x y : Int) : Bool := decide (x < y)
def eqBI (x y : Int) : Bool := x == y
theorem q_ltI {x y : Int} : ltBI x y = true ↔ x < y := decide_eq_true_iff
theorem q_leI {x y : Int} : ltBI y x = true ↔ ¬ x ≤ y := by unfold ltBI; rw [decide_eq_true_iff]; omega
theorem q_eqI {x y : Int} : eqBI x y = true ↔ x = y := beq_iff_eq
theorem ltI' {a b : X} {x y : Int} (ha : PEv P env a (eI x)) (hb : PEv P env b (eI y)) :
    PEvB P env (apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], binX 1 a lH, binX 1 b lH]) (ltBI x y) := ltI ha hb
theorem eqI' {a b : X} {x y : Int} (ha : PEv P env a (eI x)) (hb : PEv P env b (eI y)) :
    PEvB P env (apps (.c "Eq" [1]) [.c "Bool" [], apps (.c "BEq.beq" [0]) [U, beqInstU, a, b], .c "Bool.true" []]) (eqBI x y) := eqI ha hb
theorem ineg (H : HasInt P) {x : Int} {e e' : X} (h0 : PEv P env e (.w (UInt64.ofNat 0))) (h : PEv P env e' (eI x)) :
    PEv P env (apps (.c "nano_isub" []) [e, e']) (eI (-x)) := conv (isub H (two (conv h0 (eI_w (i := 0) rfl)) h)) (by rw [Int.zero_sub])

end NatTrial
