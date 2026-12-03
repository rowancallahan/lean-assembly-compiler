import Nano.Main.Sem

namespace NanoMain
open ParSpec

theorem loopRun_congr (fz fz' fs fs' : List W → Out) (hz : ∀ e, fz e = fz' e) (hs : ∀ e, fs e = fs' e) :
    ∀ (n : Nat) (env : List W), loopRun fz fs n env = loopRun fz' fs' n env := by
  have hz' : fz = fz' := funext hz
  have hs' : fs = fs' := funext hs
  subst hz' hs'; intros; rfl

mutual
theorem ev_ext (inp : List UInt8) (κ : Nat) (ms ex : List (List W → Except Stop (List W))) :
    ∀ (e : Nd) (env : List W), callsLt ms.length e = true → ev ⟨inp, κ, ms ++ ex⟩ e env = ev ⟨inp, κ, ms⟩ e env
  | .const _, _, _ => by simp [ev]
  | .loc _ _, _, _ => by simp [ev]
  | .bin op a b, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext inp κ ms ex a env h.1, ev_ext inp κ ms ex b env h.2]
  | .ite c a b t e, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext inp κ ms ex a env h.1.1.1, ev_ext inp κ ms ex b env h.1.1.2,
      ev_ext inp κ ms ex t env h.1.2, ev_ext inp κ ms ex e env h.2]
  | .letE s w v b, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, ev_ext inp κ ms ex v env h.1, fun e => ev_ext inp κ ms ex b e h.2]
  | .pair cs, env, h => by
    simp only [callsLt] at h
    simp only [ev, evL_ext inp κ ms ex cs env h]
  | .call i as, env, h => by
    simp only [callsLt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ev, evL_ext inp κ ms ex as env h.2, List.getElem?_append_left h.1]
  | .prim p as, env, h => by
    simp only [callsLt] at h
    simp only [ev, evL_ext inp κ ms ex as env h]; rfl
  | .loop z s, env, h => by
    simp only [callsLt, Bool.and_eq_true] at h
    simp only [ev, fun e => ev_ext inp κ ms ex z e h.1, fun e => ev_ext inp κ ms ex s e h.2]
  | .cont e, env, h => by
    simp only [callsLt] at h
    simp only [ev, ev_ext inp κ ms ex e env h]
theorem evL_ext (inp : List UInt8) (κ : Nat) (ms ex : List (List W → Except Stop (List W))) :
    ∀ (es : List Nd) (env : List W), callsLtL ms.length es = true → evL ⟨inp, κ, ms ++ ex⟩ es env = evL ⟨inp, κ, ms⟩ es env
  | [], _, _ => by simp [evL]
  | n :: r, env, h => by
    simp only [callsLtL, Bool.and_eq_true] at h
    simp only [evL, ev_ext inp κ ms ex n env h.1, evL_ext inp κ ms ex r env h.2]
end

theorem ev_defs_ext (inp : List UInt8) (κ : Nat) (ms ex : List (List W → Except Stop (List W))) :
    (∀ (e : Nd) (env : List W), callsLt ms.length e = true → ev ⟨inp, κ, ms ++ ex⟩ e env = ev ⟨inp, κ, ms⟩ e env) ∧
    (∀ (es : List Nd) (env : List W), callsLtL ms.length es = true → evL ⟨inp, κ, ms ++ ex⟩ es env = evL ⟨inp, κ, ms⟩ es env) :=
  ⟨ev_ext inp κ ms ex, evL_ext inp κ ms ex⟩

theorem defMean_ext (inp : List UInt8) (κ : Nat) (ms ex : List (List W → Except Stop (List W))) (d : DefA)
    (h : callsLt ms.length d.body = true) : defMean inp κ (ms ++ ex) d = defMean inp κ ms d := by
  funext ps
  simp only [defMean, fun e => ev_ext inp κ ms ex d.body e h]

theorem defMeanR_noself (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    (h : callsLt ms.length d.body = true) (j : Nat) : defMeanR inp κ ms d j = defMean inp κ ms d := by
  cases j <;> simp only [defMeanR, defMean_ext inp κ ms _ d h]

theorem defMeanX_noself (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    (h : callsLt ms.length d.body = true) : defMeanX inp κ ms d = defMean inp κ ms d := by
  funext ps; simp only [defMeanX, defMeanR_noself inp κ ms d h]

def meansOld (inp : List UInt8) (κ : Nat) : List (List W → Except Stop (List W)) → List DefA → List (List W → Except Stop (List W))
  | ms, [] => ms
  | ms, d :: r => meansOld inp κ (ms ++ [defMean inp κ ms d]) r

def SemOld (κ : Nat) (p : List DefA) (inp : List UInt8) : Except Stop (List UInt8) :=
  match (meansOld inp κ [] p).getLast? with
  | some f => match f [] with
    | .ok [.b l] => .ok (l.map UInt64.toUInt8)
    | .ok _ => .error .stuck
    | .error e => .error e
  | none => .error .stuck

theorem means_old (inp : List UInt8) (κ : Nat) : ∀ (p : List DefA) (ms : List (List W → Except Stop (List W))),
    (∀ (i : Nat) (d : DefA), p[i]? = some d → callsLt (ms.length + i) d.body = true) → means inp κ ms p = meansOld inp κ ms p
  | [], _, _ => by simp [means, meansOld]
  | d :: r, ms, h => by
    have h0 := h 0 d rfl
    simp only [means, meansOld, defMeanX_noself inp κ ms d h0]
    apply means_old inp κ r
    intro i d' hi
    have := h (i + 1) d' (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem Sem_old (κ : Nat) (p : List DefA) (inp : List UInt8)
    (h : ∀ (i : Nat) (d : DefA), p[i]? = some d → callsLt i d.body = true) : Sem κ p inp = SemOld κ p inp := by
  unfold Sem SemOld
  rw [means_old inp κ p [] (by simpa using h)]
  rfl

#print axioms Sem_old
#print axioms defMeanX_noself

end NanoMain
