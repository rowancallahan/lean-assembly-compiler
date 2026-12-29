/- Slot and frame helpers for Gen's templates on J.  `slotOff` / `slotAddr`: a local slot's offset from s0 (x8) and
its address; `Frame` / `FrameOK`: the frame holds an environment / is in range; `popSlot`, `popN` (pop w words into
consecutive slots) with their runs `popSlot_run`, `popG_run`, `popN_run`; `setSlots`; `At.sub`; `getD_app_l` / `getD_app_r`.
The value contracts are the safe-run ones of EVSDefs.lean.  There is no IF template here. -/
import Nano.Run.Call

namespace Templates
open CallProbe

theorem At.sub {C pos l} (h : At C pos l) {i} (hi : i < l.length) {x} (hx : l[i]? = some x) : C[pos + i]? = some x := by
  rw [h.at i hi, hx]


/-! ## frames and the environment contract (for LET) -/

/-- slot k of a def with p parameter words: params above s0 (`s0 + 16 + 8(p−1−k)`), locals below (`s0 − 8(k−p+1)`) -/
def slotOff (p k : Nat) : Int := if k < p then 8 * ((p - 1 - k : Nat) : Int) + 16 else -(8 * ((k - p + 1 : Nat) : Int))
def slotAddr (p S0 k : Nat) : Nat := ((S0 : Int) + slotOff p k).toNat

/-- the frame holds `env` in its `nl` slots -/
def Frame (p nl : Nat) (s : St) (env : Nat → UInt64) : Prop :=
  ∀ k, k < nl → s.m (slotAddr p (s.x 8).toNat k) = env k

/-- the frame sits between t6 and the caller's stack: locals above t6, s0 large enough -/
def FrameOK (p nl : Nat) (s : St) : Prop :=
  (s.x 31).toNat + 8 * (nl - p) ≤ (s.x 8).toNat ∧ p ≤ nl ∧ (s.x 8).toNat + 8 * p + 16 < 2 ^ 62

/-- `FrameOK`'s fields by name -/
theorem FrameOK.below {p nl : Nat} {s : St} (h : FrameOK p nl s) : (s.x 31).toNat + 8 * (nl - p) ≤ (s.x 8).toNat := h.1
theorem FrameOK.pnl {p nl : Nat} {s : St} (h : FrameOK p nl s) : p ≤ nl := h.2.1
theorem FrameOK.fit {p nl : Nat} {s : St} (h : FrameOK p nl s) : (s.x 8).toNat + 8 * p + 16 < 2 ^ 62 := h.2.2

theorem slotAddr_ge {p nl S0 T k} (h : T + 8 * (nl - p) ≤ S0) (hp : p ≤ nl) (hk : k < nl) : T ≤ slotAddr p S0 k := by
  unfold slotAddr slotOff; split <;> omega

theorem slotAddr_inj {p nl S0 k k'} (h : 8 * (nl - p) ≤ S0) (hk : k < nl) (hk' : k' < nl)
    (e : slotAddr p S0 k = slotAddr p S0 k') : k = k' := by
  unfold slotAddr slotOff at e; split at e <;> split at e <;> omega

theorem slotAddr_lt {p nl S0 k} (h : 8 * (nl - p) ≤ S0) : slotAddr p S0 k < S0 + 8 * p + 16 := by
  unfold slotAddr slotOff; split <;> omega

/-! ## popping w words into consecutive slots (`g26`: top → slot k0+w−1, …, deepest → slot k0) -/
/-- the word at offset 8d of the stack to slot k -/
def popSlot (p k d : Nat) : List J := [.ld 5 31 (8 * (d : Int)), .sd 5 8 (slotOff p k)]
/-- w words, from offset 8d on; t6 stays -/
def popG (p k0 : Nat) : Nat → Nat → List J
  | _, 0 => []
  | d, w + 1 => popSlot p (k0 + w) d ++ popG p k0 (d + 1) w
/-- all w words, the top one from t0, then t6 moves over them.  t0 holds it because every part of a value has at least one
word (else `TopR` would be lost): proven from the parser's shapes, `Sh.kinds_ne` → `TyL.cons` → `OkL` (NdRun.lean) → `pairX` -/
def popN (p k0 : Nat) : Nat → List J
  | 0 => []
  | w + 1 => .sd 5 8 (slotOff p (k0 + w)) :: (popG p k0 1 w ++ [.addi 31 31 (8 * ((w + 1 : Nat) : Int))])
/-- its length -/
def popL (w : Nat) : Nat := 2 * w

theorem popG_len (p k0 : Nat) : ∀ w d, (popG p k0 d w).length = 2 * w
  | 0, _ => rfl
  | w + 1, d => by simp [popG, popSlot, popG_len p k0 w]; omega
theorem popN_len (p k0 w : Nat) : (popN p k0 w).length = popL w := by
  cases w <;> simp [popN, popL, popG_len]; omega

/-- one word: from offset 8d to slot k (t0 clobbered) -/
theorem popSlot_run {C : List J} {pc p k d : Nat} (s : St) (hS : At C pc (popSlot p k d)) :
    run C 2 (pc, s) = some (pc + 2, ⟨upd s.x 5 (s.m ((s.x 31).toNat + 8 * d)),
      upd s.m (slotAddr p (s.x 8).toNat k) (s.m ((s.x 31).toNat + 8 * d)), s.b, s.ly⟩) := by
  have c0 := hS.at 0 (by simp [popSlot]); have c1 := hS.at 1 (by simp [popSlot])
  simp [popSlot] at c0 c1
  have ea0 : ea (s.x 31) (8 * (d : Int)) = (s.x 31).toNat + 8 * d := by simp only [ea]; omega
  have eaK : ∀ v, ea (upd s.x 5 v 8) (slotOff p k) = slotAddr p (s.x 8).toNat k := by intro v; simp [ea, upd, slotAddr]
  simp [run, step, c0, c1, wr, ea0, eaK, upd_same]

/-- w words from offset 8d on into slots k0 … k0+w−1 -/
theorem popG_run {C : List J} {p k0 : Nat} : ∀ (w d pc : Nat) (s : St), At C pc (popG p k0 d w) →
    (s.x 31).toNat + 8 * (d + w) < 2 ^ 63 →
    (∀ j j', j < w → j' < w → slotAddr p (s.x 8).toNat (k0 + j) = slotAddr p (s.x 8).toNat (k0 + j') → j = j') →
    (∀ j i, j < w → i < d + w → slotAddr p (s.x 8).toNat (k0 + j) ≠ (s.x 31).toNat + 8 * i) →
    ∃ s', run C (2 * w) (pc, s) = some (pc + 2 * w, s') ∧ (∀ r, r ≠ 5 → s'.x r = s.x r) ∧ s'.b = s.b ∧
      (∀ j, j < w → s'.m (slotAddr p (s.x 8).toNat (k0 + j)) = s.m ((s.x 31).toNat + 8 * (d + w - 1 - j))) ∧
      ∀ a, (∀ j, j < w → a ≠ slotAddr p (s.x 8).toNat (k0 + j)) → s'.m a = s.m a
  | 0, d, pc, s, _, _, _, _ => ⟨s, by simp [run], fun _ _ => rfl, rfl, fun j h => absurd h (by omega), fun _ _ => rfl⟩
  | w + 1, d, pc, s, hC, hlt, hinj, hdis => by
    have hC' : At C pc (popSlot p (k0 + w) d ++ popG p k0 (d + 1) w) := hC
    have A2 : At C (pc + 2) (popG p k0 (d + 1) w) := by have := hC'.right; simpa [popSlot] using this
    have r1 := popSlot_run (k := k0 + w) s hC'.left
    generalize hs1 : (⟨upd s.x 5 (s.m ((s.x 31).toNat + 8 * d)), upd s.m (slotAddr p (s.x 8).toNat (k0 + w))
      (s.m ((s.x 31).toNat + 8 * d)), s.b, s.ly⟩ : St) = s1 at r1
    have x1 : ∀ r, r ≠ 5 → s1.x r = s.x r := by intro r h; subst hs1; simp [upd, h]
    have t1 := x1 31 (by decide)
    have x81 := x1 8 (by decide)
    have m1 : ∀ a, s1.m a = if a = slotAddr p (s.x 8).toNat (k0 + w) then s.m ((s.x 31).toNat + 8 * d) else s.m a := by
      intro a; subst hs1; simp [upd]
    obtain ⟨s', r', ex', eb', ms', mo'⟩ := popG_run w (d + 1) (pc + 2) s1 A2 (by rw [t1]; omega)
      (fun j j' hj hj' e => hinj j j' (by omega) (by omega) (by rw [x81] at e; exact e))
      (fun j i hj hi => by rw [x81, t1]; exact hdis j i (by omega) (by omega))
    rw [x81] at ms' mo'
    refine ⟨s', ?_, fun r h => (ex' r h).trans (x1 r h), ?_, ?_, ?_⟩
    · rw [show 2 * (w + 1) = 2 + 2 * w by omega, run_add r1, r']; congr 2; omega
    · rw [eb']; subst hs1; rfl
    · intro j hj
      by_cases hjw : j = w
      · subst hjw
        rw [mo' _ (fun j' hj' e => by have := hinj j j' (by omega) (by omega) e; omega), m1, ite_eq_left rfl]
        congr 2; omega
      · rw [ms' j (by omega), t1, m1, ite_eq_right (hdis w _ (by omega) (by omega)).symm]
        congr 2; omega
    · intro a ha
      rw [mo' a (fun j hj => ha j (by omega)), m1, ite_eq_right (ha w (by omega))]

theorem run_none {C : List J} : ∀ {k l : Nat} {a : Nat × St}, run C k a = none → run C (k + l) a = none
  | 0, _, _, h => by simp [run] at h
  | k + 1, l, a, h => by
    rw [show k + 1 + l = k + l + 1 by omega]; simp only [run] at h ⊢
    cases e : step C a with
    | none => rfl
    | some c => rw [e] at h; exact run_none h

/-- the last instruction: t6 moves over the w words -/
theorem popA_run {C : List J} {pc w : Nat} (s : St) (hC : At C pc [.addi 31 31 (8 * (w : Int))]) :
    run C 1 (pc, s) = some (pc + 1, ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat + 8 * w)), s.m, s.b, s.ly⟩) := by
  have c0 := hC.at 0 (by simp); simp at c0
  have e : ea (s.x 31) (8 * (w : Int)) = (s.x 31).toNat + 8 * w := by simp only [ea]; omega
  simp [run, step, c0, wr, e]

/-- the top word from t0 to its slot -/
theorem popT0_run {C : List J} {pc p k : Nat} (s : St) (c0 : C[pc]? = some (.sd 5 8 (slotOff p k))) :
    run C 1 (pc, s) = some (pc + 1, ⟨s.x, upd s.m (slotAddr p (s.x 8).toNat k) (s.x 5), s.b, s.ly⟩) := by
  simp [run, step, c0, ea, slotAddr]

/-- **pop w words into slots k0 … k0+w−1** (word at t6 + 8i goes to slot k0 + w − 1 − i; t0 holds the top one) -/
theorem popN_run {C : List J} {p k0 : Nat} (w pc : Nat) (s : St) (hC : At C pc (popN p k0 w)) (hlt : (s.x 31).toNat + 8 * w < 2 ^ 63)
    (h5 : 0 < w → s.x 5 = s.m (s.x 31).toNat)
    (hinj : ∀ j j', j < w → j' < w → slotAddr p (s.x 8).toNat (k0 + j) = slotAddr p (s.x 8).toNat (k0 + j') → j = j')
    (hdis : ∀ j i, j < w → i < w → slotAddr p (s.x 8).toNat (k0 + j) ≠ (s.x 31).toNat + 8 * i) :
    ∃ s', run C (popL w) (pc, s) = some (pc + popL w, s') ∧ (s'.x 31).toNat = (s.x 31).toNat + 8 * w ∧
      s'.x 8 = s.x 8 ∧ (∀ r, r ≠ 5 → r ≠ 31 → s'.x r = s.x r) ∧ s'.b = s.b ∧
      (∀ j, j < w → s'.m (slotAddr p (s.x 8).toNat (k0 + j)) = s.m ((s.x 31).toNat + 8 * (w - 1 - j))) ∧
      ∀ a, (∀ j, j < w → a ≠ slotAddr p (s.x 8).toNat (k0 + j)) → s'.m a = s.m a := by
  rcases w with _ | w
  · exact ⟨s, by simp [run, popL], by simp, rfl, fun _ _ _ => rfl, rfl, fun j h => absurd h (by omega), fun _ _ => rfl⟩
  have r0 := popT0_run s (At.head hC)
  have hG := (At.cons_tail hC)
  obtain ⟨s1, r1, x1, b1, ms, mo⟩ := popG_run w 1 (pc + 1)
    ⟨s.x, upd s.m (slotAddr p (s.x 8).toNat (k0 + w)) (s.x 5), s.b, s.ly⟩ hG.left (by show (s.x 31).toNat + _ < _; omega)
    (fun j j' hj hj' => hinj j j' (by omega) (by omega)) (fun j i hj hi => hdis j i (by omega) (by omega))
  simp only at x1 b1 ms mo
  have t1 := x1 31 (by decide)
  have r2 := popA_run (w := w + 1) s1 (by have := hG.right; rwa [popG_len] at this)
  refine ⟨⟨upd s1.x 31 (UInt64.ofNat ((s1.x 31).toNat + 8 * (w + 1))), s1.m, s1.b, s1.ly⟩, by
    rw [popL, show 2 * (w + 1) = 1 + (2 * w + 1) by omega, run_add r0, run_add r1, r2]; congr 2; omega, ?_, ?_, ?_, b1, ?_, ?_⟩
  · simp only [upd_same, t1, UInt64.toNat_ofNat']; omega
  · simp only [upd_other _ _ (show (8 : Nat) ≠ 31 by decide)]; exact x1 8 (by decide)
  · intro r h5 h31; simp only [upd_other _ _ h31]; exact x1 r h5
  · intro j hj; simp only []
    by_cases hjw : j = w
    · subst hjw
      rw [mo _ (fun j' hj' e => by have := hinj j j' (by omega) (by omega) e; omega), upd_same, h5 (by omega)]; simp
    · rw [ms j (by omega), upd_other _ _ (hdis w _ (by omega) (by omega)).symm]; congr 2; omega
  · intro a ha; simp only []; rw [mo a (fun j hj => ha j (by omega)), upd_other _ _ (ha w (by omega))]

/-! ## multi-word values (PAIR, LET of width w, CONTINUE's state) -/

theorem getD_app_l (a b : List UInt64) (i : Nat) (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r (a b : List UInt64) (i : Nat) (h : a.length ≤ i) : (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- slots k0, k0+1, … get the words of `vs` -/
def setSlots (env : Nat → UInt64) (k0 : Nat) (vs : List UInt64) : Nat → UInt64 :=
  fun k => if k0 ≤ k ∧ k < k0 + vs.length then vs.getD (k - k0) 0 else env k

end Templates
