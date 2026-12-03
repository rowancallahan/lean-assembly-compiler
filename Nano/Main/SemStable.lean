/- Nano/Main/SemStable (G5): STABILITY of the depth-indexed self meaning. For a def satisfying `SelfOK`, `defMeanR … j ps`
does not depend on `j` once `j ≥ depthOf ps` (= fuel + 1): inside the loop's step arm at fuel m+1 slot 0 holds m, every
self-call passes slot 0 as its fuel, so it needs depth m + 1 only. Hence `defMeanX` (what `means` uses) is
`defMeanR` at any sufficient depth. -/
import Nano.Main.SemSelf
namespace NanoMain
open ParSpec

section
variable (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W)))

/-- the self entry `defMeanR` puts into `cx.defs` at depth `j` -/
def selfE (d : DefA) : Nat → List W → Except Stop (List W)
  | 0 => fun _ => .error .cap
  | j + 1 => defMeanR inp κ ms d j

theorem defMeanR_eq (d : DefA) (j : Nat) : defMeanR inp κ ms d j = defMean inp κ (ms ++ [selfE inp κ ms d j]) d := by
  cases j <;> rfl

theorem prim_defs' (A B : List (List W → Except Stop (List W))) (p : Nat) (xs : List W) :
    prim ⟨inp, κ, A⟩ p xs = prim ⟨inp, κ, B⟩ p xs := by
  unfold prim; rfl

theorem setSlots_zero {env env' : List W} {s : Nat} {x : List W} (hs : 0 < s) (h : setSlots env s x = .ok env') :
    env'[0]? = env[0]? := by
  unfold setSlots at h; split at h
  · rename_i hle; cases h
    have hlen : 0 < (env.take s).length := by simp only [List.length_take]; omega
    rw [List.append_assoc, List.getElem?_append_left hlen, List.getElem?_take]; simp [hs]
  · cases h

theorem evL_loc0 (cx : Ctx) {w : UInt64} {env : List W} (h0 : env[0]? = some (.w w)) (rest : List Nd) :
    evL cx (.loc 0 1 :: rest) env = (evL cx rest env).map (.w w :: ·) := by
  have hl : 0 + 1 ≤ env.length := by
    rcases env with _ | ⟨a, env⟩
    · simp at h0
    · simp
  have hv : ev cx (.loc 0 1) env = .ok (.inl [.w w]) := by
    rcases env with _ | ⟨a, env⟩
    · simp at h0
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
      simp only [ev, hl, ite_true, List.drop_zero, List.take_succ_cons, List.take_zero]
  simp only [evL, hv, val]
  rcases evL cx rest env with e | r <;> rfl

theorem selfOkS_call (k i : Nat) (as : List Nd) :
    selfOkS k (.call i as) = if i = k then (match as with | .loc 0 1 :: rest => selfOkSL k rest | _ => false)
      else (decide (i < k) && selfOkSL k as) := by
  by_cases h : ∃ rest, as = .loc 0 1 :: rest
  · obtain ⟨rest, rfl⟩ := h; rw [selfOkS]; rfl
  · rw [selfOkS]
    · split
      · split
        · rename_i rest; exact absurd ⟨rest, rfl⟩ h
        · rfl
      · rfl
    · intro rest hr; exact h ⟨rest, hr⟩

theorem selfArgs {k : Nat} {as : List Nd}
    (h : (match as with | .loc 0 1 :: rest => selfOkSL k rest | _ => false) = true) :
    ∃ rest, as = .loc 0 1 :: rest ∧ selfOkSL k rest = true := by
  match as, h with
  | .loc 0 1 :: rest, h => exact ⟨rest, rfl, h⟩

variable {inp κ ms}

/-- **self-entry congruence**: on a `selfOkS` node, with slot 0 holding the word `w`, two contexts whose self entries agree
on every argument list headed by `w` evaluate alike -/
theorem ev_selfCong {gA gB : List W → Except Stop (List W)} {w : UInt64}
    (H : ∀ rest, gA (.w w :: rest) = gB (.w w :: rest)) :
    (∀ (e : Nd) (env : List W), selfOkS ms.length e = true → env[0]? = some (.w w) →
      ev ⟨inp, κ, ms ++ [gA]⟩ e env = ev ⟨inp, κ, ms ++ [gB]⟩ e env) ∧
    (∀ (es : List Nd) (env : List W), selfOkSL ms.length es = true → env[0]? = some (.w w) →
      evL ⟨inp, κ, ms ++ [gA]⟩ es env = evL ⟨inp, κ, ms ++ [gB]⟩ es env) := by
  constructor
  · intro e; exact go e
  · intro es; exact goL es
where
  go : ∀ (e : Nd) (env : List W), selfOkS ms.length e = true → env[0]? = some (.w w) →
      ev ⟨inp, κ, ms ++ [gA]⟩ e env = ev ⟨inp, κ, ms ++ [gB]⟩ e env
  | .const _, _, _, _ => by simp only [ev]
  | .loc _ _, _, _, _ => by simp only [ev]
  | .bin op a b, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true] at h
    simp only [ev, go a env h.1 h0, go b env h.2 h0]
  | .ite c a b t e, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true] at h
    simp only [ev, go a env h.1.1.1 h0, go b env h.1.1.2 h0, go t env h.1.2 h0, go e env h.2 h0]
  | .letE s wd v b, env, h, h0 => by
    simp only [selfOkS, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ev, go v env h.1.2 h0]
    congr 1; funext x; split
    · rcases hs : setSlots env s x with err | env'
      · rfl
      · exact go b env' h.2 (by rw [setSlots_zero h.1.1 hs, h0])
    · rfl
  | .pair cs, env, h, h0 => by
    simp only [selfOkS] at h
    simp only [ev, goL cs env h h0]
  | .call i as, env, h, h0 => by
    rw [selfOkS_call] at h
    by_cases hi : i = ms.length
    · rw [if_pos hi] at h
      obtain ⟨rest, has, hr⟩ := selfArgs h
      have hasL : selfOkSL ms.length as = true := by rw [has]; simp [selfOkSL, selfOkS, hr]
      simp only [ev, goL as env hasL h0]
      rw [hi, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_zero, has, evL_loc0 _ h0]
      rcases evL ⟨inp, κ, ms ++ [gB]⟩ rest env with err | ys
      · rfl
      · simp only [Except.map, bind, Except.bind]; rw [H]
    · rw [if_neg hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [ev, goL as env h.2 h0, List.getElem?_append_left h.1]
  | .prim p as, env, h, h0 => by
    simp only [selfOkS] at h
    simp only [ev, goL as env h h0, prim_defs' inp κ (ms ++ [gA]) (ms ++ [gB])]
  | .loop _ _, _, h, _ => by simp only [selfOkS] at h; cases h
  | .cont e, env, h, h0 => by
    simp only [selfOkS] at h
    simp only [ev, go e env h h0]
  goL : ∀ (es : List Nd) (env : List W), selfOkSL ms.length es = true → env[0]? = some (.w w) →
      evL ⟨inp, κ, ms ++ [gA]⟩ es env = evL ⟨inp, κ, ms ++ [gB]⟩ es env
  | [], _, _, _ => by simp only [evL]
  | c :: cs, env, h, h0 => by
    simp only [selfOkSL, Bool.and_eq_true] at h
    simp only [evL, go c env h.1 h0, goL cs env h.2 h0]


theorem setSlots_zero0 {env env1 : List W} {v : W} (h : setSlots env 0 [v] = .ok env1) : env1[0]? = some v := by
  unfold setSlots at h; split at h
  · cases h; simp
  · cases h

theorem loopRun_self {gA gB : List W → Except Stop (List W)} {z s : Nd}
    (hz : callsLt ms.length z = true) (hs : selfOkS ms.length s = true) (N : Nat)
    (H : ∀ m < N, ∀ rest, gA (.w (UInt64.ofNat m) :: rest) = gB (.w (UInt64.ofNat m) :: rest)) :
    ∀ m, m ≤ N → ∀ env, loopRun (fun e => ev ⟨inp, κ, ms ++ [gA]⟩ z e) (fun e => ev ⟨inp, κ, ms ++ [gA]⟩ s e) m env =
      loopRun (fun e => ev ⟨inp, κ, ms ++ [gB]⟩ z e) (fun e => ev ⟨inp, κ, ms ++ [gB]⟩ s e) m env
  | 0, _, env => by simp only [loopRun, ev_ext inp κ ms [gA] z env hz, ev_ext inp κ ms [gB] z env hz]
  | m + 1, hm, env => by
    simp only [loopRun]
    cases h1 : setSlots env 0 [.w (UInt64.ofNat m)] with
    | error err => rfl
    | ok env1 =>
      simp only [bind, Except.bind]
      rw [(ev_selfCong (H m (by omega))).1 s env1 hs (setSlots_zero0 h1)]
      cases ev ⟨inp, κ, ms ++ [gB]⟩ s env1 with
      | error err => rfl
      | ok r =>
        cases r with
        | inl v => rfl
        | inr st =>
          simp only
          cases setSlots env1 1 st with
          | error err => rfl
          | ok env2 => exact loopRun_self hz hs N H m (by omega) env2
end

/-- **stability**: for a `SelfOK` def, `defMeanR` at any depth ≥ `depthOf ps` gives the value at `depthOf ps` -/
theorem defMeanR_stable (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    (h : SelfOK ms.length d = true) :
    ∀ (ps : List W) (j : Nat), depthOf ps ≤ j → defMeanR inp κ ms d j ps = defMeanR inp κ ms d (depthOf ps) ps := by
  unfold SelfOK at h
  split at h
  · rename_i z s hb
    simp only [Bool.and_eq_true] at h
    have key : ∀ D, ∀ ps, depthOf ps = D → ∀ j, D ≤ j →
        defMeanR inp κ ms d j ps = defMeanR inp κ ms d D ps := by
      intro D
      induction D using Nat.strongRecOn with
      | _ D ih =>
        intro ps hD j hj
        rw [defMeanR_eq, defMeanR_eq]
        suffices hev : ∀ k : Nat, ev ⟨inp, κ, ms ++ [selfE inp κ ms d j]⟩ d.body (ps ++ List.replicate k (.w 0)) =
            ev ⟨inp, κ, ms ++ [selfE inp κ ms d D]⟩ d.body (ps ++ List.replicate k (.w 0)) by
          funext; simp only [defMean, hev]
        intro k
        rw [hb]
        simp only [ev]
        split
        · rename_i n rest' henv
          rw [loopRun_self h.1 h.2 n.toNat ?_ n.toNat (Nat.le_refl _)]
          intro m hm rest
          rcases ps with _ | ⟨p, ps'⟩
          · -- no parameters: the zero padding has fuel 0, so there is no step
            rcases k with _ | k
            · cases henv
            · simp only [List.nil_append, List.replicate_succ, List.cons.injEq, W.w.injEq] at henv
              rw [← henv.1] at hm; simp at hm
          · simp only [List.cons_append, List.cons.injEq] at henv
            have hpD : D = n.toNat + 1 := by rw [← hD, henv.1]; rfl
            have hm64 : m < 2 ^ 64 := by have := n.toNat_lt; omega
            have hdep : depthOf (.w (UInt64.ofNat m) :: rest) = m + 1 := by
              simp only [depthOf, UInt64.toNat_ofNat_of_lt' hm64]
            obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
            obtain ⟨D1, rfl⟩ : ∃ D1, D = D1 + 1 := ⟨D - 1, by omega⟩
            simp only [selfE]
            rw [ih (m + 1) (by omega) _ hdep j1 (by omega), ih (m + 1) (by omega) _ hdep D1 (by omega)]
        · rfl
    intro ps j hj
    exact key _ ps rfl j hj
  · rename_i hb
    intro ps j _
    rw [defMeanR_noself inp κ ms d h j, defMeanR_noself inp κ ms d h]

theorem defMeanX_eq (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    (h : SelfOK ms.length d = true) (ps : List W) (j : Nat) (hj : depthOf ps ≤ j) :
    defMeanX inp κ ms d ps = defMeanR inp κ ms d j ps := by
  rw [defMeanX, depthD]
  split
  · rw [defMeanR_stable inp κ ms d h ps j hj]
  · rename_i hb
    unfold SelfOK at h
    split at h
    · rename_i z s hz; exact absurd hz (hb z s)
    · rw [defMeanR_noself inp κ ms d h j, defMeanR_noself inp κ ms d h]

#print axioms defMeanR_stable
end NanoMain
