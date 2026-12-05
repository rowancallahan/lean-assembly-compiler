/- `Implements1` (ONE resource bound, `Spec/Implements1.lean`) for: `List.take k`, `List.map (· + 1)`,
the byte sum (as a 64-bit word), both sorts (insertion sort `sortCode`: `space n = 0`; merge sort
`msortCode`: `space n = n + 71`).  `take`/`map`/`sum` are new `Mach.BStmt` programs compiled by the
middle layer (`compBF`, no slots: `space n = 15`, the frame cell that saves `gp` plus alignment); the
sorts reuse their region-form theorems (`sortCode_ok_m`, `msortCode_ok_m`, both through the middle layer). -/
import Apc.Src.ArrEx
import Nano.Base.Compiler.BLang
import Spec.Encode

set_option linter.unusedVariables false

namespace Proven.Mach.Riscv

open Proven (ult_ne toNat_inc toNat_ofNat_lt map_take_set setWidth_setWidth8)

theorem BExec.loop_inv {c : Mach.BExp} {b : Mach.BStmt} (I Q : Mach.BState → Prop) (μ : Mach.BState → Nat)
    (hstep : ∀ σ, I σ → c.denote σ.env ≠ 0 → ∃ σ₁, Mach.BExec b σ σ₁ ∧ I σ₁ ∧ μ σ₁ < μ σ)
    (hexit : ∀ σ, I σ → c.denote σ.env = 0 → Q σ) : ∀ σ, I σ → ∃ σ', Mach.BExec (.loop c b) σ σ' ∧ Q σ' := by
  intro σ
  induction h : μ σ using Nat.strongRecOn generalizing σ with
  | ind n ih =>
    intro hI
    by_cases hc : c.denote σ.env = 0
    · exact ⟨σ, .loopF hc, hexit σ hI hc⟩
    · obtain ⟨σ₁, hb, hI₁, hlt⟩ := hstep σ hI hc
      obtain ⟨σ', hl, hQ⟩ := ih _ (h ▸ hlt) σ₁ rfl hI₁
      exact ⟨σ', .loopT hc hb hl, hQ⟩

theorem BExec.assign' {v : Nat} {e : Mach.BExp} {σ σ' : Mach.BState}
    (h : σ' = ⟨σ.env.set v (e.denote σ.env), σ.heap, σ.wheap⟩) : Mach.BExec (.assign v e) σ σ' := h ▸ .assign

/-! ## `(xs.take K).map f` into the output block -/

/-- `v4 := min K v1; v5 := 0; while v5 < v4 { v6 := in[v5]; out[v5] := g; v5 := v5 + 1 }` (`K` may not
read `v4`, `v5`; `g` reads the byte in `v6`) -/
def mapK (K g : Mach.BExp) : Mach.BStmt :=
  .seq (.assign 4 (.ite (.bin .ult K (.var 1)) K (.var 1)))
  (.seq (.assign 5 (.const 0))
   (.loop (.bin .ult (.var 5) (.var 4))
     (.seq (.load 6 0 (.var 5)) (.seq (.store 1 (.var 5) g) (.assign 5 (.bin .add (.var 5) (.const 1)))))))

theorem mapK_exec (K g : Mach.BExp) (f : BitVec 8 → BitVec 8)
    (hg : ∀ (env : Mach.BEnv) (x : BitVec 8), env 6 = x.setWidth 64 → (g.denote env).setWidth 8 = f x)
    (σ : Mach.BState) (xs out : List (BitVec 8)) (hh : σ.heap = [xs, out])
    (h1 : σ.env 1 = BitVec.ofNat 64 xs.length) (hn : xs.length < 2 ^ 64)
    (hout : min (K.denote σ.env).toNat xs.length ≤ out.length) :
    ∃ σ', Mach.BExec (mapK K g) σ σ' ∧
      σ'.heap = [xs, (xs.take (K.denote σ.env).toNat).map f ++ out.drop (min (K.denote σ.env).toNat xs.length)] ∧
      (σ'.env 4).toNat = min (K.denote σ.env).toNat xs.length ∧ σ'.env 1 = σ.env 1 := by
  let m := min (K.denote σ.env).toNat xs.length
  let v4 := (Mach.BExp.ite (.bin .ult K (.var 1)) K (.var 1)).denote σ.env
  have hm : v4.toNat = m := by
    simp only [v4, m, Mach.BExp.denote, Op.eval, h1]
    by_cases hlt : K.denote σ.env < BitVec.ofNat 64 xs.length
    · rw [if_pos hlt]; simp only [BitVec.lt_def, toNat_ofNat_lt hn] at hlt; simp; omega
    · rw [if_neg hlt]; simp only [BitVec.lt_def, toNat_ofNat_lt hn] at hlt; simp; omega
  obtain ⟨σ₁, hl, hq⟩ := BExec.loop_inv (c := .bin .ult (.var 5) (.var 4))
    (b := .seq (.load 6 0 (.var 5)) (.seq (.store 1 (.var 5) g) (.assign 5 (.bin .add (.var 5) (.const 1)))))
    (fun τ => τ.heap = [xs, (xs.take (τ.env 5).toNat).map f ++ out.drop (τ.env 5).toNat] ∧
      (τ.env 4).toNat = m ∧ (τ.env 5).toNat ≤ m ∧ τ.env 1 = σ.env 1)
    (fun τ => τ.heap = [xs, (xs.take m).map f ++ out.drop m] ∧ (τ.env 4).toNat = m ∧ τ.env 1 = σ.env 1)
    (fun τ => m - (τ.env 5).toNat)
    (fun ⟨env, heap, wheap⟩ ⟨hh, h4, hle, he1⟩ hc => by
      dsimp only at hh h4 hle he1; subst hh
      simp only [Mach.BExp.denote, ult_ne, h4] at hc
      have hx : (env 5).toNat < xs.length := by omega
      have ho : (env 5).toNat < out.length := by omega
      have e5 := toNat_inc (show (env 5).toNat < m by omega) (show m < 2 ^ 64 by omega)
      refine ⟨_, .seq (.load (by simp) (by simp; exact hx))
        (.seq (.store (by simp) (by simp [Mach.BEnv.set, Mach.BExp.denote]; omega)) .assign), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [Mach.BEnv.set, Mach.BExp.denote, Op.eval]
      all_goals simp only [show (5 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide,
        show (4 : Nat) ≠ 6 by decide, if_false, if_true]
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_succ, List.set_cons_zero]
        rw [hg _ xs[(env 5).toNat] (by simp [Mach.BEnv.set]), map_take_set f hx ho, e5]
      · exact h4
      · rw [e5]; omega
      · exact he1
      · rw [e5]; omega)
    (fun ⟨env, heap, wheap⟩ ⟨hh, h4, hle, he1⟩ hc => by
      dsimp only at hh h4 hle he1 ⊢
      have : ¬ (env 5).toNat < m := fun hlt => (ult_ne (a := env 5) (b := env 4)).2 (by rw [h4]; exact hlt) hc
      exact ⟨by rw [hh, show (env 5).toNat = m by omega], h4, he1⟩)
    ⟨(σ.env.set 4 v4).set 5 0, σ.heap, σ.wheap⟩
    ⟨by simpa [Mach.BEnv.set] using hh, by simpa [Mach.BEnv.set] using hm, by simp [Mach.BEnv.set],
      by simp [Mach.BEnv.set]⟩
  refine ⟨σ₁, .seq (BExec.assign' rfl) (.seq (BExec.assign' rfl) hl), ?_⟩
  have : xs.take m = xs.take (K.denote σ.env).toNat := by
    simp only [m]; by_cases hle : (K.denote σ.env).toNat ≤ xs.length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le (by omega)]
  exact ⟨by rw [hq.1, this], hq.2.1, hq.2.2⟩

/-! ## The byte sum, stored as 8 little-endian bytes -/

def sumLoop : Mach.BStmt :=
  .loop (.bin .ult (.var 5) (.var 1))
    (.seq (.load 6 0 (.var 5)) (.seq (.assign 4 (.bin .add (.var 4) (.var 6)))
      (.assign 5 (.bin .add (.var 5) (.const 1)))))

/-- `out[j] := v4 >> 8 j` for `j < 8` -/
def store8 : Nat → Mach.BStmt
  | 0 => .store 1 (.const 0) (.var 4)
  | j + 1 => .seq (store8 j) (.store 1 (.const (BitVec.ofNat 64 (j + 1)))
      (.bin .lshr (.var 4) (.const (BitVec.ofNat 64 (8 * (j + 1))))))

/-- `v4 := 0; v5 := 0; while v5 < v1 { v6 := in[v5]; v4 := v4 + v6; v5 := v5 + 1 }; out[0..8) := v4` -/
def sumP : Mach.BStmt := .seq (.assign 4 (.const 0)) (.seq (.assign 5 (.const 0)) (.seq sumLoop (store8 7)))

theorem byteJ (w : BitVec 64) (j : Nat) (hj : j < 8) :
    (Op.eval .lshr w (BitVec.ofNat 64 (8 * j))).setWidth 8 = BitVec.ofNat 8 (w.toNat / 256 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  have : 8 * j % 2 ^ 64 % 64 = 8 * j := by omega
  simp only [Op.eval, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, this,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem u8 (k : Nat) : (UInt8.ofNat (k % 256)).toBitVec = BitVec.ofNat 8 k := by
  apply BitVec.eq_of_toNat_eq; simp

theorem enc64 (w : BitVec 64) :
    (Proven.enc w).map (·.toBitVec) = (List.range 8).map fun j => BitVec.ofNat 8 (w.toNat / 256 ^ j) := by
  show (leN 8 w.toNat).map _ = _
  simp only [leN, List.range, List.range.loop, Nat.div_div_eq_div_mul, List.map, u8]
  simp

/-- the stores: the first `j + 1` output bytes are the bytes of `v4` -/
theorem store8_exec (w : BitVec 64) : ∀ (j : Nat), j < 8 → ∀ (σ : Mach.BState) (xs out : List (BitVec 8)),
    σ.heap = [xs, out] → σ.env 4 = w → j < out.length → σ.env 3 = σ.env 3 →
    ∃ out', Mach.BExec (store8 j) σ ⟨σ.env, [xs, out'], σ.wheap⟩ ∧ out'.length = out.length ∧
      (∀ i (hi : i ≤ j), out'[i]? = some (BitVec.ofNat 8 (w.toNat / 256 ^ i))) ∧
      ∀ i, j < i → out'[i]? = out[i]?
  | 0, _, σ, xs, out, hh, h4, hl, _ => by
    refine ⟨out.set 0 (w.setWidth 8), ?_, by simp, fun i hi => ?_, fun i hi => List.getElem?_set_ne (by omega)⟩
    · have := Mach.BExec.store (b := 1) (i := .const 0) (e := .var 4) (σ := σ) (by simp [hh])
        (by simp [hh, Mach.BExp.denote]; omega)
      simp only [hh, Mach.BExp.denote, h4] at this
      exact this
    · obtain rfl : i = 0 := by omega
      rw [List.getElem?_set_self (by omega)]; congr 1
      apply BitVec.eq_of_toNat_eq; simp
  | j + 1, hj, σ, xs, out, hh, h4, hl, _ => by
    obtain ⟨out₁, he, hl₁, hb, hu⟩ := store8_exec w j (by omega) σ xs out hh h4 (by omega) rfl
    refine ⟨out₁.set (j + 1) ((Op.eval .lshr w (BitVec.ofNat 64 (8 * (j + 1)))).setWidth 8), .seq he ?_,
      by simp [hl₁], fun i hi => ?_, fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact hu i (by omega)⟩
    · have := Mach.BExec.store (b := 1) (i := .const (BitVec.ofNat 64 (j + 1)))
        (e := .bin .lshr (.var 4) (.const (BitVec.ofNat 64 (8 * (j + 1))))) (σ := ⟨σ.env, [xs, out₁], σ.wheap⟩)
        (by simp) (by simp [Mach.BExp.denote]; omega)
      simp only [Mach.BExp.denote, h4] at this
      rw [show (BitVec.ofNat 64 (j + 1)).toNat = j + 1 by simp; omega] at this
      exact this
    · by_cases hij : i = j + 1
      · subst hij; rw [List.getElem?_set_self (by omega), byteJ w _ hj]
      · rw [List.getElem?_set_ne (Ne.symm hij)]; exact hb i (by omega)

def sumBytesU (xs : List UInt8) : BitVec 64 := xs.foldl (fun acc x => acc + x.toBitVec.setWidth 64) 0

theorem sumBytesU_eq (xs : List UInt8) : sumBytesU xs = sumBytes (xs.map (·.toBitVec)) := by
  unfold sumBytesU sumBytes; rw [List.foldl_map]

theorem sumP_exec (σ : Mach.BState) (xs out : List (BitVec 8)) (hh : σ.heap = [xs, out])
    (h1 : σ.env 1 = BitVec.ofNat 64 xs.length) (hn : xs.length < 2 ^ 64) (hl : 8 ≤ out.length) :
    ∃ σ' out', Mach.BExec sumP σ σ' ∧ σ'.heap = [xs, out'] ∧
      out'.take 8 = (List.range 8).map (fun j => BitVec.ofNat 8 ((sumBytes xs).toNat / 256 ^ j)) ∧
      out'.drop 8 = out.drop 8 := by
  obtain ⟨σ₁, hlp, hq⟩ := BExec.loop_inv (c := .bin .ult (.var 5) (.var 1))
    (b := .seq (.load 6 0 (.var 5)) (.seq (.assign 4 (.bin .add (.var 4) (.var 6)))
      (.assign 5 (.bin .add (.var 5) (.const 1)))))
    (fun τ => τ.heap = [xs, out] ∧ τ.env 1 = BitVec.ofNat 64 xs.length ∧ (τ.env 5).toNat ≤ xs.length ∧
      τ.env 4 = sumBytes (xs.take (τ.env 5).toNat))
    (fun τ => τ.heap = [xs, out] ∧ τ.env 4 = sumBytes xs)
    (fun τ => xs.length - (τ.env 5).toNat)
    (fun ⟨env, heap, wheap⟩ ⟨hh, h1, hle, hs⟩ hc => by
      dsimp only at hh h1 hle hs; subst hh
      simp only [Mach.BExp.denote, ult_ne, h1, toNat_ofNat_lt hn] at hc
      refine ⟨_, .seq (.load (by simp) (by simp; exact hc)) (.seq .assign .assign), ?_⟩
      have e5 := toNat_inc hc hn
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [Mach.BEnv.set, Mach.BExp.denote, Op.eval]
      all_goals simp only [show (5 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 5 by decide,
        show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 6 by decide,
        show (5 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 5 by decide, if_false, if_true]
      · exact h1
      · rw [e5]; omega
      · rw [e5, sumBytes_take_succ hc, hs]; rfl
      · rw [e5]; omega)
    (fun ⟨env, heap, wheap⟩ ⟨hh, h1, hle, hs⟩ hc => by
      dsimp only at hh h1 hle hs ⊢
      have : ¬ (env 5).toNat < xs.length := fun hlt =>
        (ult_ne (a := env 5) (b := env 1)).2 (by rw [h1, toNat_ofNat_lt hn]; exact hlt) hc
      refine ⟨hh, ?_⟩
      rw [hs, List.take_of_length_le (by omega)])
    ⟨(σ.env.set 4 0).set 5 0, σ.heap, σ.wheap⟩
    ⟨hh, by simpa [Mach.BEnv.set] using h1, by simp [Mach.BEnv.set], by simp [Mach.BEnv.set, sumBytes]⟩
  obtain ⟨out', hst, hl', hb, hu⟩ := store8_exec (sumBytes xs) 7 (by omega) σ₁ xs out hq.1 hq.2 (by omega) rfl
  refine ⟨_, out', .seq (BExec.assign' rfl) (.seq (BExec.assign' rfl) (.seq hlp hst)), rfl, ?_,
    List.ext_getElem? fun i => by rw [List.getElem?_drop, List.getElem?_drop]; exact hu _ (by omega)⟩
  apply List.ext_getElem? ; intro i
  by_cases hi : i < 8
  · rw [List.getElem?_take_of_lt hi, hb i (by omega), List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end Proven.Mach.Riscv
