/- Nano/Main/SemSelf (G5): CONSERVATIVITY of the G5 meaning. `Sem` now gives each def its own self entry
(`defMeanX`, `defMeanR`); on programs with no self-call (`callsLt i` for def `i`) it is the pre-G5 meaning `SemOld`
(the old `means` / `Sem`, verbatim). The owner's condition (1) for the trusted-definition change D4 (Testing/notes/archive/G5_DESIGN.md). -/
import Nano.Main.Sem
namespace NanoMain
open ParSpec

section
variable (inp : List UInt8) (κ : Nat) (ms ex : List (List W → Except Stop (List W)))

theorem loopRun_congr {fz fz' fs fs' : List W → Out} (hz : ∀ e, fz e = fz' e) (hs : ∀ e, fs e = fs' e) :
    ∀ n env, loopRun fz fs n env = loopRun fz' fs' n env
  | 0, env => by simp only [loopRun, hz]
  | n + 1, env => by
    simp only [loopRun, hs]
    congr 1; funext env1; congr 1; funext r
    cases r with
    | inl v => rfl
    | inr st => dsimp only; congr 1; funext e2; exact loopRun_congr hz hs n e2

theorem prim_defs (p : Nat) (xs : List W) : prim ⟨inp, κ, ms ++ ex⟩ p xs = prim ⟨inp, κ, ms⟩ p xs := by
  unfold prim; rfl

mutual
theorem ev_ext : ∀ (e : Nd) (env : List W), callsLt ms.length e = true →
    ev ⟨inp, κ, ms ++ ex⟩ e env = ev ⟨inp, κ, ms⟩ e env
  | .const _, _, _ => by simp only [ev]
  | .loc _ _, _, _ => by simp only [ev]
  | .bin op a b, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext a env h.1, ev_ext b env h.2]
  | .ite c a b t e, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext a env h.1.1.1, ev_ext b env h.1.1.2, ev_ext t env h.1.2, ev_ext e env h.2]
  | .letE s w v b, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext v env h.1]
    congr 1; funext x; split
    · congr 1; funext env'; exact ev_ext b env' h.2
    · rfl
  | .pair cs, env, h => by
    simp only [callsLt] at h
    simp only [ev, evL_ext cs env h]
  | .call i as, env, h => by
    simp only [callsLt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ev, evL_ext as env h.2, List.getElem?_append_left h.1]
  | .prim p as, env, h => by
    simp only [callsLt] at h
    simp only [ev, evL_ext as env h, prim_defs]
  | .loop z s, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev]
    split
    · rw [loopRun_congr (fun e => ev_ext z e h.1) (fun e => ev_ext s e h.2)]
    · rfl
  | .cont e, env, h => by
    simp only [callsLt] at h
    simp only [ev, ev_ext e env h]
theorem evL_ext : ∀ (es : List Nd) (env : List W), callsLtL ms.length es = true →
    evL ⟨inp, κ, ms ++ ex⟩ es env = evL ⟨inp, κ, ms⟩ es env
  | [], _, _ => by simp only [evL]
  | c :: cs, env, h => by
    simp only [callsLtL, Bool.and_eq_true] at h
    simp only [evL, ev_ext c env h.1, evL_ext cs env h.2]
end

theorem defMean_ext (d : DefA) (h : callsLt ms.length d.body = true) :
    defMean inp κ (ms ++ ex) d = defMean inp κ ms d := by
  funext ps; simp only [defMean, ev_ext inp κ ms ex d.body _ h]

theorem defMeanR_noself (d : DefA) (h : callsLt ms.length d.body = true) :
    ∀ j, defMeanR inp κ ms d j = defMean inp κ ms d
  | 0 => by rw [defMeanR, defMean_ext inp κ ms _ d h]
  | j + 1 => by rw [defMeanR, defMean_ext inp κ ms _ d h]

theorem defMeanX_noself (d : DefA) (h : callsLt ms.length d.body = true) :
    defMeanX inp κ ms d = defMean inp κ ms d := by
  funext ps; simp only [defMeanX, defMeanR_noself inp κ ms d h]
end

/-! ## the meaning before G5, verbatim, and conservativity -/

/-- `means` before G5 -/
def meansOld (inp : List UInt8) (κ : Nat) : List (List W → Except Stop (List W)) → List DefA →
    List (List W → Except Stop (List W))
  | ms, [] => ms
  | ms, d :: r => meansOld inp κ (ms ++ [defMean inp κ ms d]) r

/-- `Sem` before G5 -/
def SemOld (κ : Nat) (p : List DefA) (inp : List UInt8) : Except Stop (List UInt8) :=
  match (meansOld inp κ [] p).getLast? with
  | some f => match f [] with
    | .ok [.b l] => .ok (l.map UInt64.toUInt8)
    | .ok _ => .error .stuck
    | .error e => .error e
  | none => .error .stuck

theorem means_old (inp : List UInt8) (κ : Nat) : ∀ (p : List DefA) (ms : List (List W → Except Stop (List W))),
    (∀ (i : Nat) (d : DefA), p[i]? = some d → callsLt (ms.length + i) d.body = true) →
    means inp κ ms p = meansOld inp κ ms p
  | [], _, _ => by simp only [means, meansOld]
  | d :: r, ms, h => by
    have h0 := h 0 d rfl
    simp only [Nat.add_zero] at h0
    simp only [means, meansOld, defMeanX_noself inp κ ms d h0]
    exact means_old inp κ r _ fun i d' hi => by
      have := h (i + 1) d' (by simpa using hi)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using this

/-- **conservativity (G5, D4 condition 1)**: on a program whose defs call only earlier defs (no self-call), the G5
meaning is the pre-G5 meaning -/
theorem Sem_old (κ : Nat) (p : List DefA) (inp : List UInt8)
    (h : ∀ (i : Nat) (d : DefA), p[i]? = some d → callsLt i d.body = true) : Sem κ p inp = SemOld κ p inp := by
  unfold Sem SemOld
  rw [means_old inp κ p [] (by simpa using h)]
  rcases (meansOld inp κ [] p).getLast? with _ | f
  · rfl
  · dsimp only; rcases f [] with e | ws
    · rfl
    · rcases ws with _ | ⟨_ | l, _ | _⟩ <;> rfl

#print axioms Sem_old
#print axioms defMeanX_noself
end NanoMain
