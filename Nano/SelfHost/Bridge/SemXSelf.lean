/- Nano/SelfHost/Bridge/SemXSelf (G5): E's template semantics with kinds, `svF`, depends on the self entry `fsX k` only
through its values on argument lists headed by the fuel slot (a `SelfOK` step arm passes `LOCAL 0 1` as a self-call's
fuel), and not at all on a node that calls only below `k`. The E-side counterpart of `Main/SemStable`'s
`ev_selfCong` / `loopRun_self`, for the guard-irrelevance step of the failure / capacity bridges. -/
import Nano.SelfHost.Bridge.SemX
import Nano.Main.Sem
namespace Templates
open CallProbe ParSpec NanoMain

theorem setW_zero {env : Env} {s w : Nat} {vs : List UInt64} (hs : 0 < s) : setW env s w vs 0 = env 0 := by
  simp only [setW]; rw [if_neg (by omega)]

/-- a self-call's argument words start with the fuel slot -/
theorem svLF_loc0 (K : SC) (f : Nat → SemDX) (rest : List Nd) (env : Env) (sp : Nat) (H : Hp) {r : List UInt64 × Hp}
    (h : svLF K f (.loc 0 1 :: rest) env sp H = .ok r) : ∃ tl, r.1 = env 0 :: tl := by
  simp only [svLF, svF, pairF, localF, leafF, nilF] at h
  split at h
  · simp only [Except.bind] at h
    cases h2 : svLF K f rest env (sp - 8 * wd K (.loc 0 1)) H with
    | error e => rw [h2] at h; cases h
    | ok r2 => rw [h2] at h; simp at h; subst h; exact ⟨r2.1, by simp⟩
  · cases h

section
variable (K : SC) (k : Nat) {fA fB : Nat → SemDX}

/- **below k**: a node calling only defs below `k` reads no entry from `k` on -/
mutual
theorem svF_lt (ho : ∀ i < k, fA i = fB i) : ∀ e : Nd, callsLt k e = true → svF K fA e = svF K fB e
  | .const _, _ => by simp only [svF]
  | .loc _ _, _ => by simp only [svF]
  | .bin _ a b, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [svF, svF_lt ho a h.1, svF_lt ho b h.2]
  | .ite c a b t e, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [svF, svF_lt ho a h.1.1.1, svF_lt ho b h.1.1.2, svF_lt ho t h.1.2, svF_lt ho e h.2]
  | .letE _ _ v b, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [svF, svF_lt ho v h.1, svF_lt ho b h.2]
  | .pair cs, h => by simp only [callsLt] at h; simp only [svF, svLF_lt ho cs h]
  | .call i as, h => by
    simp only [callsLt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [svF, svLF_lt ho as h.2, ho i h.1]
  | .prim _ as, h => by simp only [callsLt] at h; simp only [svF, svLF_lt ho as h]
  | .loop z s, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [svF, stF_lt ho z h.1, stF_lt ho s h.2]
  | .cont _, _ => by simp only [svF]
theorem stF_lt (ho : ∀ i < k, fA i = fB i) : ∀ e : Nd, callsLt k e = true → stF K fA e = stF K fB e
  | .ite c a b t e, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [stF, svF_lt ho a h.1.1.1, svF_lt ho b h.1.1.2, stF_lt ho t h.1.2, stF_lt ho e h.2]
  | .letE _ _ v b, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [stF, svF_lt ho v h.1, stF_lt ho b h.2]
  | .cont e, h => by simp only [callsLt] at h; simp only [stF, svF_lt ho e h]
  | .const c, h => by simp only [stF, svF_lt ho (.const c) h]
  | .loc s w, h => by simp only [stF, svF_lt ho (.loc s w) h]
  | .bin o a b, h => by simp only [stF, svF_lt ho (.bin o a b) h]
  | .pair cs, h => by simp only [stF, svF_lt ho (.pair cs) h]
  | .call i as, h => by simp only [stF, svF_lt ho (.call i as) h]
  | .prim p as, h => by simp only [stF, svF_lt ho (.prim p as) h]
  | .loop z s, h => by simp only [stF, svF_lt ho (.loop z s) h]
theorem svLF_lt (ho : ∀ i < k, fA i = fB i) : ∀ es : List Nd, callsLtL k es = true → svLF K fA es = svLF K fB es
  | [], _ => by simp only [svLF]
  | c :: cs, h => by
    simp only [callsLtL, Bool.and_eq_true] at h
    simp only [svLF, svF_lt ho c h.1, svLF_lt ho cs h.2]
end

/- **self-entry congruence** on a `selfOkS` node, slot 0 holding `w`: entries agreeing below `k` and on argument lists
headed by `w` give the same template -/
mutual
theorem svF_self (ho : ∀ i < k, fA i = fB i) {w : UInt64}
    (hk : ∀ rest sp H, fA k (w :: rest) sp H = fB k (w :: rest) sp H) :
    ∀ (e : Nd) (env : Env), selfOkS k e = true → env 0 = w → svF K fA e env = svF K fB e env
  | .const _, _, _, _ => by simp only [svF]
  | .loc _ _, _, _, _ => by simp only [svF]
  | .bin _ a b, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true] at h
    funext sp H; simp only [svF, fin2F, pairF, svF_self ho hk a env h.1 h0, svF_self ho hk b env h.2 h0]
  | .ite c a b t e, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true] at h
    rcases hsig : sigS c a b with _ | ⟨s1, s2⟩
    · funext sp H; simp only [svF, hsig, ifF, pairF, svF_self ho hk a env h.1.1.1 h0, svF_self ho hk b env h.1.1.2 h0,
        svF_self ho hk t env h.1.2 h0, svF_self ho hk e env h.2 h0]
    · funext sp H; simp only [svF, hsig, ifF, svF_self ho hk t env h.1.2 h0, svF_self ho hk e env h.2 h0]
  | .letE s _ v b, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true, decide_eq_true_eq] at h
    funext sp H
    simp only [svF, letF, svF_self ho hk v env h.1.2 h0]
    congr 1; funext r
    rw [svF_self ho hk b _ h.2 (by rw [setW_zero h.1.1, h0])]
  | .pair cs, env, h, h0 => by simp only [selfOkS] at h; simp only [svF, svLF_self ho hk cs env h h0]
  | .call i as, env, h, h0 => by
    unfold selfOkS at h
    split at h
    · rename_i hik
      subst i
      split at h
      · rename_i rest
        funext sp H
        simp only [svF, callF]
        rw [svLF_self ho hk (.loc 0 1 :: rest) env (by simp [selfOkSL, selfOkS, h]) h0]
        cases hr : svLF K fB (.loc 0 1 :: rest) env sp H with
        | error e => rfl
        | ok r =>
          obtain ⟨tl, htl⟩ := svLF_loc0 K fB rest env sp H hr
          simp only [Except.bind, htl, h0]; exact hk tl _ _
      · cases h
    · rename_i hik
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      funext sp H; simp only [svF, callF, svLF_self ho hk as env h.2 h0, ho i h.1]
  | .prim _ as, env, h, h0 => by
    simp only [selfOkS] at h
    simp only [svF]
    repeat' split
    all_goals first
      | rfl
      | (funext sp H; simp only [fin1F, fin2F, fin3F, svLF_self ho hk as env h h0])
  | .loop _ _, _, h, _ => by simp [selfOkS] at h
  | .cont _, _, _, _ => by simp only [svF]
theorem stF_self (ho : ∀ i < k, fA i = fB i) {w : UInt64}
    (hk : ∀ rest sp H, fA k (w :: rest) sp H = fB k (w :: rest) sp H) :
    ∀ (e : Nd) (env : Env), selfOkS k e = true → env 0 = w → stF K fA e env = stF K fB e env
  | .ite c a b t e, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true] at h
    rcases hsig : sigS c a b with _ | ⟨s1, s2⟩
    · funext sp H; simp only [stF, hsig, ifTF, pairF, svF_self ho hk a env h.1.1.1 h0, svF_self ho hk b env h.1.1.2 h0,
        stF_self ho hk t env h.1.2 h0, stF_self ho hk e env h.2 h0]
    · funext sp H; simp only [stF, hsig, ifTF, stF_self ho hk t env h.1.2 h0, stF_self ho hk e env h.2 h0]
  | .letE s _ v b, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true, decide_eq_true_eq] at h
    funext sp H
    simp only [stF, letTF, svF_self ho hk v env h.1.2 h0]
    congr 1; funext r
    rw [stF_self ho hk b _ h.2 (by rw [setW_zero h.1.1, h0])]
  | .cont e, env, h, h0 => by
    simp only [selfOkS] at h; funext sp H; simp only [stF, contF, svF_self ho hk e env h h0]
  | .const c, env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.const c) env h h0]
  | .loc s w', env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.loc s w') env h h0]
  | .bin o a b, env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.bin o a b) env h h0]
  | .pair cs, env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.pair cs) env h h0]
  | .call i as, env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.call i as) env h h0]
  | .prim p as, env, h, h0 => by funext sp H; simp only [stF, exitF, svF_self ho hk (.prim p as) env h h0]
  | .loop _ _, _, h, _ => by simp [selfOkS] at h
theorem svLF_self (ho : ∀ i < k, fA i = fB i) {w : UInt64}
    (hk : ∀ rest sp H, fA k (w :: rest) sp H = fB k (w :: rest) sp H) :
    ∀ (es : List Nd) (env : Env), selfOkSL k es = true → env 0 = w → svLF K fA es env = svLF K fB es env
  | [], _, _, _ => by simp only [svLF]
  | c :: cs, env, h, h0 => by
    simp only [selfOkSL, Bool.and_eq_true] at h
    funext sp H
    simp only [svLF, pairF, svF_self ho hk c env h.1 h0, svLF_self ho hk cs env h.2 h0]
end
end

theorem decE_zero_toNat {env : Env} (h : ¬ env 0 = 0) : (decE env 0).toNat = (env 0).toNat - 1 := by
  simp only [decE, if_true]
  have : (env 0).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))
  rw [UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; simp; omega)]
  simp

/-- **the loop**: entries agreeing below `k` and on self-calls of fuel below `N` run a `SelfOK` loop alike from any
fuel slot ≤ `N` -/
theorem loopGoF_self (K : SC) (k p sp : Nat) {fA fB : Nat → SemDX} {z s : Nd} (hz : callsLt k z = true)
    (hs : selfOkS k s = true) (ho : ∀ i < k, fA i = fB i) (N : Nat)
    (hk : ∀ m < N, ∀ rest sp H, fA k (UInt64.ofNat m :: rest) sp H = fB k (UInt64.ofNat m :: rest) sp H) :
    ∀ n env H, (env 0).toNat ≤ N →
      loopGoF p (stF K fA z) (stF K fA s) sp n env H = loopGoF p (stF K fB z) (stF K fB s) sp n env H := by
  intro n
  induction n with
  | zero =>
    intro env H _
    rw [loopGoF, loopGoF, stF_lt K k ho z hz]
  | succ n ih =>
    intro env H hN
    rw [loopGoF, loopGoF]
    split
    · rw [stF_lt K k ho z hz]
    · rename_i h0
      have hd := decE_zero_toNat h0
      have hpos : 0 < (env 0).toNat := by
        rcases Nat.eq_zero_or_pos (env 0).toNat with e | e
        · exact absurd (UInt64.toNat_inj.1 (by simpa using e)) h0
        · exact e
      have hw : decE env 0 = UInt64.ofNat ((env 0).toNat - 1) := by
        rw [← hd]; simp
      rw [stF_self K k ho (w := decE env 0) (fun rest sp' H' => by
        rw [hw]; exact hk _ (by omega) rest sp' H') s (decE env) hs rfl]
      simp only [Except.bind]
      cases hr : stF K fB s (decE env) sp H with
      | error e => rfl
      | ok r =>
        dsimp only
        split
        · rfl
        · rename_i st _
          apply ih
          simp only [setW]; rw [if_neg (by omega)]; omega

#print axioms loopGoF_self
#print axioms svF_self
#print axioms svF_lt
end Templates
