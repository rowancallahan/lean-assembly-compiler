/- Testing/membound/Planted: a PLANTED MISTAKE that has to fail.  With the slope of `copy_space` ten times too small
(`2631 + 4 * n` for `2631 + 40 * n`) the statement is FALSE, and this file proves that it is. -/
import Space

set_option autoImplicit false
namespace MemBound
open Templates CallProbe NanoMain ParSpec

/-- one run that reports "no room" with `u` bytes is a lower bound on `spaceC` -/
theorem space_ge {x : List UInt8} {p : List DefA} (hg : gOf x = some p) (inp : List UInt8) (u : Nat)
    (h32 : 2 ^ 31 + u ≤ 2 ^ 32) (h : RSV (fun _ => none) p inp [] (2 ^ 31) u = .error .room) : u < spaceC x inp := by
  have big : u < thr (fun _ => none) p inp := by
    refine Nat.lt_of_not_le fun le => ?_
    exact no_room (T := []) (hb := 2 ^ 31) (by decide) (Nat.le_refl _) h32 le h
  unfold spaceC; rw [hg]; simp only [Msp]; unfold MspV; omega

/-- a last read that succeeds had room: it checks the stack pointer -/
theorem zero_top (K : SC) (fs : Nat → SemDX) (sp : Nat) (env : Env) (H : Hp) (r : List UInt64 ⊕ List UInt64) (H' : Hp)
    (e : stF K fs (.loc 2 1) env sp H = .ok (r, H')) : H'.top + 8 ≤ sp := by
  simp only [stF, svF, exitF] at e
  unfold localF pairF leafF at e
  by_cases h : H.top + 8 ≤ sp
  · rw [ite_eq_left h] at e
    simp only [Except.bind] at e
    cases e; exact h
  · rw [ite_eq_right h] at e; cases e

theorem loop_below (K : SC) (fs : Nat → SemDX) (SS : SemTX) (sp : Nat)
    (out : ∀ env H vs H', SS env sp H = .ok (.inl vs, H') → False) :
    ∀ (n : Nat) (env : Env) (H H' : Hp) (vs : List UInt64),
      loopGoF 3 (stF K fs (.loc 2 1)) SS sp n env H = .ok (vs, H') → H'.top + 8 ≤ sp := by
  intro n
  induction n with
  | zero =>
    intro env H H' vs e
    unfold loopGoF at e
    split at e
    · cases hz : stF K fs (.loc 2 1) env sp H with
      | error f => rw [hz] at e; cases e
      | ok r =>
        obtain ⟨o, H1⟩ := r
        have := zero_top K fs sp env H o H1 hz
        rw [hz] at e
        cases o with
        | inl v => cases e; exact this
        | inr v => cases e
    · cases e
  | succ n ih =>
    intro env H H' vs e
    unfold loopGoF at e
    split at e
    · cases hz : stF K fs (.loc 2 1) env sp H with
      | error f => rw [hz] at e; cases e
      | ok r =>
        obtain ⟨o, H1⟩ := r
        have := zero_top K fs sp env H o H1 hz
        rw [hz] at e
        cases o with
        | inl v => cases e; exact this
        | inr v => cases e
    · simp only at e
      cases hs : SS (decE env) sp H with
      | error f => rw [hs] at e; cases e
      | ok r =>
        obtain ⟨o, H1⟩ := r
        rw [hs] at e
        cases o with
        | inl v => exact (out _ _ _ _ hs).elim
        | inr v => exact ih _ _ _ _ e

theorem step_inr (K : SC) (fs : Nat → SemDX) (val : Nd) (env : Env) (sp : Nat) (H : Hp) (vs : List UInt64) (H' : Hp)
    (e : stF K fs (pushStep val) env sp H = .ok (.inl vs, H')) : False := by
  simp only [pushStep, stF, svF] at e
  unfold contF at e
  cases h : svLF K fs [.bin 1 (.loc 1 1) (.const 1), .prim 4 [.loc 2 1, val]] env sp H with
  | error f => rw [h] at e; cases e
  | ok r => rw [h] at e; cases e

/-- `copy` on 1024 bytes does not end in 6800 bytes: the list alone needs more -/
theorem copy_too_small (inp : List UInt8) (hlen : inp.length = 1024) (T : Buf) (hb : Nat) (h8 : hb % 8 = 0)
    (h32 : hb + 43560 ≤ 2 ^ 32) (r : List UInt64 × Hp)
    (e : RSV (fun _ => none) (pushProg copyVal) inp T hb 6800 = .ok r) : False := by
  unfold RSV at e
  revert e
  let P := pcOf κC hb (UInt64.ofNat inp.length) (inpW inp) T (fun _ => none)
  let sp := hb + 6800
  have big : sp < 2 ^ 62 := by omega
  show semAtF P (pushProg copyVal) 1 [] sp (startH hb) = .ok r → False
  intro e
  obtain ⟨a, H0, new, g0⟩ := take_new (sp := sp - 16 - 8 * 1 - 8 * 1) h8 (by omega) (by omega)
  have htop : H0.top = hb + 272 := by rw [g0.top]; unfold topAt; omega
  have body : (dA (pushProg copyVal) 1).body = .call 0 [.prim 1 [], .const 0, .prim 5 []] := rfl
  have np : (dA (pushProg copyVal) 1).npw = 0 := rfl
  have ns : (dA (pushProg copyVal) 1).nslots = 0 := rfl
  -- main is its one call
  have main : semAtF P (pushProg copyVal) 1 [] sp (startH hb)
      = semAtF P (pushProg copyVal) 0 [UInt64.ofNat inp.length, 0, a] (sp - 16 - 8 * 3) H0 := by
    rw [semAtF_eq P _ rfl, show depthUD (dA (pushProg copyVal) 1) [] = 0 from rfl, semAtDF, body, np, ns, svF]
    unfold defSF
    rw [ite_eq_left (show (startH hb).top + 16 + 8 * (0 - 0) + 2000 ≤ sp by rw [start_top]; omega)]
    have args : ∀ (K : SC) (fs : Nat → SemDX), K.hb = hb → K.c29 = UInt64.ofNat inp.length →
        svLF K fs [.prim 1 [], .const 0, .prim 5 []] (argEnv 0 []) (sp - 16 - 8 * (0 - 0)) (startH hb)
          = .ok ([UInt64.ofNat inp.length, 0, a], H0) := by
      intro K fs hK c29
      rw [svLF, svLF, svLF, svLF, show wd K (.prim 1 []) = 1 from by rw [wd],
        show wd K (.const 0) = 1 from by rw [wd], show wd K (.prim 5 []) = 1 from by rw [wd]]
      refine pair_ok (a := [UInt64.ofNat inp.length]) (b := [0, a]) (H1 := startH hb) ?_
        (pair_ok (a := [0]) (b := [a]) (H1 := startH hb) ?_ (pair_ok (a := [a]) (b := []) (H1 := H0) ?_ rfl))
      · rw [svF]; unfold primSF; rw [ite_eq_left (.inl rfl), ← c29]; refine leaf_ok ?_; rw [start_top]; omega
      · rw [svF]; refine leaf_ok ?_; rw [start_top]; omega
      · rw [svF]; unfold primSF; rw [ite_eq_right (by omega), ite_eq_left rfl]
        exact bnew_ok (by rw [hK]; exact new)
    unfold callF
    rw [args _ _ rfl rfl]
    rfl
  rw [main] at e
  -- the same call with a large stack gives the same result
  have mo : semAtF P (pushProg copyVal) 0 [UInt64.ofNat inp.length, 0, a] (hb + 43560) H0 = .ok r := by
    rw [← e]
    exact semAtF_mo P _ 0 _ (sp - 16 - 8 * 3) (hb + 43560) H0 (by omega) (by omega) (by rw [e]; intro c; cases c)
  have hl : (UInt64.ofNat inp.length).toNat = inp.length := toNat_of (by omega)
  have cbody : (dA (pushProg copyVal) 0).body = .loop (.loc 2 1) (pushStep copyVal) := rfl
  have cnp : (dA (pushProg copyVal) 0).npw = 3 := rfl
  have cns : (dA (pushProg copyVal) 0).nslots = 3 := rfl
  rw [semAtF_eq P _ rfl, show depthUD (dA (pushProg copyVal) 0) [UInt64.ofNat inp.length, 0, a]
      = inp.length + 1 from by show (UInt64.ofNat inp.length).toNat + 1 = _; rw [hl], semAtDF, cbody, cnp, cns, svF] at e mo
  unfold defSF at e mo
  rw [ite_eq_left (show H0.top + 16 + 8 * (3 - 3) + 2000 ≤ sp - 16 - 8 * 3 by omega)] at e
  rw [ite_eq_left (show H0.top + 16 + 8 * (3 - 3) + 2000 ≤ hb + 43560 by omega)] at mo
  unfold loopF at e mo
  rw [show argEnv 3 [UInt64.ofNat inp.length, 0, a] 0 = UInt64.ofNat inp.length from rfl, hl] at e mo
  -- with the small stack the loop ends below it; with the large one it ends with the list of 1024
  have low := loop_below _ _ _ _ (fun env H vs H' h => step_inr _ _ _ _ _ _ _ _ h) _ _ _ _ _ e
  obtain ⟨vs, H', ok, a', i, g⟩ := push_loop copyVal copy_pure
    (scW P (pushProg copyVal) 0 (fun n => if _h : n < 0 then semAt P (pushProg copyVal) n else dflt)
      (semAtD P (pushProg copyVal) 0 inp.length))
    (fun n => if _h : n < 0 then semAtF P (pushProg copyVal) n else if n = 0 then
      semAtDF P (pushProg copyVal) 0 inp.length else dfltF) hb inp.length (hb + 43560 - 16 - 8 * (3 - 3)) rfl h8 (by omega)
    (by omega) (by omega) (argEnv 3 [UInt64.ofNat inp.length, 0, a]) H0 a g0 rfl rfl
  have eq : (Except.ok (vs, H') : Except Fail _) = Except.ok r := ok.symm.trans mo
  cases eq
  have room := g.room
  have top := g.top
  have i5 : 8 ≤ i := by
    refine Nat.le_of_not_lt fun c => ?_
    have : 2 ^ i ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [cap_eq] at room; omega
  have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) i5
  dsimp only at low
  rw [top] at low
  unfold topAt at low
  omega

/-- **the planted mistake fails** -/
theorem planted_copy : ¬ ∀ inp : List UInt8, inp.length ≤ Proven.Top.maxInput → spaceC copyText inp ≤ 2631 + 4 * inp.length := by
  intro h
  let inp := List.replicate 1024 (0 : UInt8)
  have len : inp.length = 1024 := List.length_replicate
  have small := h inp (by show inp.length ≤ 2 ^ 20; omega)
  have big : 6800 < thr (fun _ => none) (pushProg copyVal) inp := by
    refine Nat.lt_of_not_le fun le => ?_
    have nr := no_room (T := []) (hb := 2 ^ 31) (u := 6800) (by decide) (Nat.le_refl _) (by omega) le
    have big := push_run copyVal copy_pure inp (by omega) [] (2 ^ 31) (by decide) (by omega)
    obtain ⟨r, hr⟩ := big
    refine copy_too_small inp len [] (2 ^ 31) (by decide) (by omega) r ?_
    rw [← hr]; symm
    unfold RSV at nr ⊢
    exact semAtF_mo _ _ _ _ (2 ^ 31 + 6800) (2 ^ 31 + (2600 + 40 * inp.length)) _ (by omega) (by omega) nr
  have large : 6800 < spaceC copyText inp := by
    unfold spaceC; rw [copy_gOf]; simp only [Msp]; unfold MspV; omega
  omega

#print axioms planted_copy
end MemBound
