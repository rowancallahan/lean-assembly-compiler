/- Nano/SelfHost/Bridge/MainSelfGuard (G5): the guarded self entries for the failure / capacity bridges. At self-call
depth j + 1 a `SelfOK` loop def, run on arguments of depth ≤ j + 1 (fuel ≤ j), self-calls only with fuel < its own, so
its self entry may be guarded by `depth ≤ j` (else `cap`) on both sides without changing the result: `Sem`'s by
`SemStable.loopRun_self`, E's by `SemXSelf.loopGoF_self`. A def without a loop has no self-call at all. -/
import Nano.Main.SemStable
import Nano.SelfHost.Bridge.SemXSelf
import Nano.SelfHost.Bridge.MainShift4
namespace NanoMain
open Templates ParSpec

/-- `Sem`'s guarded self entry -/
def gS (d : DefA) (j : Nat) (f : List W → Except Stop (List W)) : List W → Except Stop (List W) :=
  fun a => if depthD d a ≤ j then f a else .error .cap

def capF : SemDX := fun _ _ _ => .error .cap

/-- E's guarded self entry -/
def gE (d : DefA) (j : Nat) (g : SemDX) : SemDX := fun ws => if depthUD d ws ≤ j then g ws else capF ws

theorem gE_in {d : DefA} {j : Nat} {g : SemDX} {ws : List UInt64} (h : depthUD d ws ≤ j) : gE d j g ws = g ws := by
  simp only [gE, ite_eq_left h]
theorem gE_out {d : DefA} {j : Nat} {g : SemDX} {ws : List UInt64} (h : ¬ depthUD d ws ≤ j) : gE d j g ws = capF ws := by
  simp only [gE, ite_eq_right h]
theorem oD_gE_in {d : DefA} {j : Nat} {g : SemDX} {ws : List UInt64} (h : depthUD d ws ≤ j) :
    oD (gE d j g) ws = oD g ws := by
  funext sp H; simp only [oD, gE_in h]
theorem oD_gE_out {d : DefA} {j : Nat} {g : SemDX} {ws : List UInt64} (h : ¬ depthUD d ws ≤ j) :
    oD (gE d j g) ws = fun _ _ => none := by
  funext sp H; simp only [oD, gE_out h, capF, toO]
theorem gS_in {d : DefA} {j : Nat} {f : List W → Except Stop (List W)} {a : List W} (h : depthD d a ≤ j) :
    gS d j f a = f a := by
  simp only [gS, ite_eq_left h]
theorem gS_out {d : DefA} {j : Nat} {f : List W → Except Stop (List W)} {a : List W} (h : ¬ depthD d a ≤ j) :
    gS d j f a = .error .cap := by
  simp only [gS, ite_eq_right h]

/-- E's callee family of def k with self entry `X` -/
def fsS (P : Templates.PC) (ds : List DefA) (k : Nat) (X : SemDX) : Nat → SemDX :=
  fun n => if _h : n < k then semAtF P ds n else if n = k then X else dfltF

/-- def k's E template with self entry `X` -/
def bodyX (P : Templates.PC) (ds : List DefA) (k : Nat) (X : SemDX) : SemDX :=
  defSF (dA ds k).npw (dA ds k).nslots (svF (scAt P ds k) (fsS P ds k X) (dA ds k).body)

theorem semAtDF_zero_body (P : Templates.PC) (ds : List DefA) (k : Nat) : semAtDF P ds k 0 = bodyX P ds k dfltF := by
  rw [semAtDF, bodyX]
  congr 2; funext n; simp only [fsS]; split
  · rfl
  · split <;> rfl

theorem semAtDF_succ_body (P : Templates.PC) (ds : List DefA) (k j : Nat) :
    semAtDF P ds k (j + 1) = bodyX P ds k (semAtDF P ds k j) := by
  rw [semAtDF, bodyX]
  exact congrArg (defSF _ _) (svF_fs (scAt P ds k) (fsS P ds k (semAtDF P ds k j))
    (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)).fs (dA ds k).body)

/-- no self-call: the self entry is irrelevant (E) -/
theorem bodyX_noself (P : Templates.PC) (ds : List DefA) (k : Nat) (h : callsLt k (dA ds k).body = true) (X Y : SemDX) :
    bodyX P ds k X = bodyX P ds k Y := by
  unfold bodyX
  rw [svF_lt (scAt P ds k) k (fA := fsS P ds k X) (fB := fsS P ds k Y)
    (fun i hi => by simp only [fsS, dite_eq_left hi]) _ h]

/-- no self-call: the self entry is irrelevant (`Sem`) -/
theorem defMeanR_noself_any (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    (h : callsLt ms.length d.body = true) (j : Nat) (f : List W → Except Stop (List W)) :
    defMeanR inp κ ms d j = defMean inp κ (ms ++ [f]) d := by
  rw [defMeanR_noself inp κ ms d h j, defMean_ext inp κ ms [f] d h]

/-- **guard irrelevance (`Sem`)** -/
theorem defMeanR_guard (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA)
    {z s : Nd} (hb : d.body = .loop z s) (hz : callsLt ms.length z = true) (hs : selfOkS ms.length s = true)
    (j : Nat) (args : List W) (hd : depthOf args ≤ j + 1) :
    defMeanR inp κ ms d (j + 1) args = defMean inp κ (ms ++ [gS d j (defMeanR inp κ ms d j)]) d args := by
  rw [defMeanR]
  unfold defMean
  split
  · congr 1
    rw [hb]
    generalize he : args ++ List.replicate (d.nslots - d.npw) (W.w 0) = env
    have hN : ∀ n rest, env = .w n :: rest → n.toNat ≤ j := by
      intro n rest h; rw [← he] at h
      cases args with
      | nil =>
        cases hr : d.nslots - d.npw with
        | zero => rw [hr] at h; simp at h
        | succ q => rw [hr] at h; simp [List.replicate_succ] at h; rw [← h.1]; simp
      | cons a r => simp at h; rw [h.1] at hd; simp [depthOf] at hd; omega
    simp only [ev]
    cases env with
    | nil => rfl
    | cons x rest =>
      cases x with
      | b l => rfl
      | w n =>
        simp only
        rw [loopRun_self (inp := inp) (κ := κ) (ms := ms) (gA := defMeanR inp κ ms d j)
          (gB := gS d j (defMeanR inp κ ms d j)) hz hs n.toNat (fun m hm rest' => by
          simp only [gS, hb]
          rw [ite_eq_left]
          simp only [depthD, hb, depthOf, UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by
            have := n.toNat_lt; omega)]
          have := hN n rest rfl; omega) n.toNat (Nat.le_refl _) _]
  · rfl

/-- **guard irrelevance (E)** -/
theorem bodyX_guard (P : Templates.PC) (ds : List DefA) (k : Nat) {z s : Nd} (hb : (dA ds k).body = .loop z s)
    (hz : callsLt k z = true) (hs : selfOkS k s = true) (j : Nat) (ws : List UInt64) (hd : depthU ws ≤ j + 1) :
    bodyX P ds k (semAtDF P ds k j) ws = bodyX P ds k (gE (dA ds k) j (semAtDF P ds k j)) ws := by
  funext sp H
  unfold bodyX defSF
  split
  · rw [hb]
    simp only [svF, loopF]
    have hN : (argEnv (dA ds k).npw ws 0).toNat ≤ j := by
      simp only [argEnv]
      split
      · cases ws with
        | nil => simp
        | cons u r => simp [depthU] at hd; simp; omega
      · simp
    apply loopGoF_self (scAt P ds k) k _ _ hz hs (fun i hi => by simp only [fsS, dite_eq_left hi]) _ ?_ _ _ _ (Nat.le_refl _)
    intro m hm rest sp' H'
    simp only [fsS, dite_eq_right (Nat.lt_irrefl k), ite_true, gE]
    rw [ite_eq_left]
    simp only [depthUD, hb, depthU, UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by
      have := (argEnv (dA ds k).npw ws 0).toNat_lt; omega)]
    omega
  · rfl

#print axioms defMeanR_guard
#print axioms bodyX_guard
end NanoMain
