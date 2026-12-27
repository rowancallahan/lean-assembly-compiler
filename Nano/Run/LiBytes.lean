/- The byte-wise constant load `liT8`: `addi d x0 v` if v < 2048, else `addi d x0 0` then 8 × (`slli d d 8`, `addi d d byte`) from the top
byte. Gen emits `liT` (Expr.lean, 11-bit pieces) now; this form is what the atom `li` of the native ARM translator (JArm's `e34`) still
recognises, so only the ARM files use it. -/
import Nano.Run.Expr
namespace CallProbe

def liJ (d : Nat) (v : Nat) (j : Nat) : List J := [.slli d d 8, .addi d d (((v / 2 ^ (56 - 8 * j)) % 256 : Nat) : Int)]
def liB (d v : Nat) : Nat → List J
  | 0 => []
  | k + 1 => liB d v k ++ liJ d v k
def liT8 (d : Nat) (v : UInt64) : List J :=
  if v.toNat < 2048 then [.addi d 0 (v.toNat : Int)] else .addi d 0 0 :: liB d v.toNat 8

theorem liB_len (d v) : ∀ k, (liB d v k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [liB, liJ, liB_len d v k]; omega
theorem liT8_len_small (d v) (h : v.toNat < 2048) : (liT8 d v).length = 1 := by simp [liT8, h]
theorem liT8_len_big (d v) (h : ¬ v.toNat < 2048) : (liT8 d v).length = 17 := by simp [liT8, h, liB_len]

theorem liB_prefix (d v : Nat) : ∀ n k, k ≤ n → ∃ l, liB d v n = liB d v k ++ l
  | 0, k, h => ⟨[], by rw [show k = 0 by omega]; simp [liB]⟩
  | n + 1, k, h => by
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · obtain ⟨l, hl⟩ := liB_prefix d v n k (by omega); exact ⟨l ++ liJ d v n, by simp [liB, hl]⟩
    · exact ⟨[], by rw [show k = n + 1 by omega]; simp⟩

theorem liB_at {C pc d v n k} (h : At C pc (liB d v n)) (hk : k ≤ n) : At C pc (liB d v k) := by
  obtain ⟨l, hl⟩ := liB_prefix d v n k hk; rw [hl] at h; exact h.left

/-- the loop of the big case: after `1 + 2j` instructions, d holds the top j bytes -/
theorem li8_loop {C pc d} {v : UInt64} (s : St) (hd : d ≠ 0) (hx0 : s.x 0 = 0) (hv : ¬ v.toNat < 2048)
    (hC : At C pc (liT8 d v)) :
    ∀ j, j ≤ 8 → ∃ sj, run C (1 + 2 * j) (pc, s) = some (pc + 1 + 2 * j, sj) ∧
      sj.x = upd s.x d (UInt64.ofNat (v.toNat / 2 ^ (64 - 8 * j))) ∧ sj.m = s.m ∧ sj.b = s.b
  | 0, _ => by
      have h0 := hC.at 0 (by simp [liT8_len_big d v hv])
      simp [liT8, hv] at h0
      refine ⟨⟨upd s.x d 0, s.m, s.b, s.ly⟩, ?_, ?_, rfl, rfl⟩
      · simp [run, step, h0, wr, hd, ea, hx0]
      · have : v.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt v.toNat_lt
        simp [this]
  | j + 1, hj => by
      obtain ⟨sj, hr, hx, hm, hbb⟩ := li8_loop s hd hx0 hv hC j (by omega)
      have hww : sj.ly = s.ly := (run_star hr).w
      have hC' : At C pc (.addi d 0 0 :: liB d v.toNat 8) := by simpa [liT8, hv] using hC
      have hT : At C (pc + 1) (liB d v.toNat 8) := hC'.cons_tail
      have hA := liB_at hT (show j + 1 ≤ 8 by omega)
      have h0 : C[pc + 1 + 2 * j]? = some (.slli d d 8) := by
        have := hA.at (2 * j) (by simp [liB_len] <;> omega); simp [liB, liJ, liB_len] at this; exact this
      have h1 : C[pc + 1 + 2 * j + 1]? = some (.addi d d (((v.toNat / 2 ^ (56 - 8 * j)) % 256 : Nat) : Int)) := by
        have := hA.at (2 * j + 1) (by simp [liB_len] <;> omega)
        simp [liB, liJ, liB_len] at this; rw [← Nat.add_assoc] at this; exact this
      have hj7 : j ≤ 7 := by omega
      have hP : 2 ^ (64 - 8 * j) = 2 ^ (56 - 8 * j) * 256 := by
        rw [show 64 - 8 * j = (56 - 8 * j) + 8 by omega, Nat.pow_add]
      have hP2 : 2 ^ (64 - 8 * (j + 1)) = 2 ^ (56 - 8 * j) := by congr 1; omega
      obtain ⟨A, hA'⟩ : ∃ A, A = v.toNat / 2 ^ (64 - 8 * j) := ⟨_, rfl⟩
      rw [← hA'] at hx
      have hApos : 0 < 2 ^ (56 - 8 * j) := Nat.two_pow_pos _
      have hAlt : A < 2 ^ (8 * j) := by
        rw [hA', Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have := v.toNat_lt
        calc v.toNat < 2 ^ 64 := this
          _ = 2 ^ (8 * j) * 2 ^ (64 - 8 * j) := by rw [← Nat.pow_add]; congr 1; omega
      have hA56 : A < 2 ^ 56 := Nat.lt_of_lt_of_le hAlt (Nat.pow_le_pow_right (by decide) (by omega))
      have hdiv : v.toNat / 2 ^ (56 - 8 * j) = A * 256 + (v.toNat / 2 ^ (56 - 8 * j)) % 256 := by
        rw [hA', hP, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (v.toNat / 2 ^ (56 - 8 * j)) 256
        omega
      have hb : (v.toNat / 2 ^ (56 - 8 * j)) % 256 < 256 := Nat.mod_lt _ (by decide)
      have hshift : (UInt64.ofNat A <<< Nat.toUInt64 8) = UInt64.ofNat (A * 256) := by
        apply UInt64.toNat.inj
        simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hxd : sj.x d = UInt64.ofNat A := by rw [hx, upd_same]
      have hT : v.toNat / 2 ^ (64 - 8 * (j + 1)) = A * 256 + (v.toNat / 2 ^ (56 - 8 * j)) % 256 := by
        rw [hP2]; exact hdiv
      generalize (v.toNat / 2 ^ (56 - 8 * j)) % 256 = b at h1 hb hT
      have e256 : UInt64.ofNat A * 256 = UInt64.ofNat (A * 256) := by
        apply UInt64.toNat.inj; simp [UInt64.toNat_mul]
      have t : (UInt64.ofNat (A * 256)).toNat = A * 256 := by simp; omega
      have eb : ea (UInt64.ofNat (A * 256)) (b : Int) = A * 256 + b := by simp only [ea, t]; omega
      have eb2 : UInt64.ofNat (ea (UInt64.ofNat (A * 256)) (b : Int)) = UInt64.ofNat (A * 256 + b) := by rw [eb]
      refine ⟨⟨upd s.x d (UInt64.ofNat (A * 256 + b)), s.m, s.b, s.ly⟩, ?_, ?_, rfl, rfl⟩
      · rw [show 1 + 2 * (j + 1) = (1 + 2 * j) + 2 by omega, run_add hr]
        simp only [run, step, h0, h1, wr, ite_eq_right hd, Option.bind_some, hxd, hm, hshift, show pc + 1 + 2 * j + 1 + 1 = pc + 1 + 2 * (j + 1) by omega]
        rw [upd_same, eb2]
        congr 3
        all_goals try exact hww
        funext i
        by_cases h : i = d <;> simp [upd, h, hx]
      · rw [hT]

theorem li8_run {C pc d} {v : UInt64} (s : St) (hd : d ≠ 0) (hx0 : s.x 0 = 0) (hC : At C pc (liT8 d v)) :
    ∃ s', run C (liT8 d v).length (pc, s) = some (pc + (liT8 d v).length, s') ∧ s'.x = upd s.x d v ∧ s'.m = s.m ∧ s'.b = s.b := by
  by_cases hv : v.toNat < 2048
  · have h0 := hC.at 0 (by simp [liT8_len_small d v hv])
    simp [liT8, hv] at h0
    refine ⟨⟨upd s.x d v, s.m, s.b, s.ly⟩, ?_, rfl, rfl, rfl⟩
    rw [liT8_len_small d v hv]
    simp [run, step, h0, wr, hd, ea, hx0]
  · obtain ⟨s', hr, hx, hm, hbb⟩ := li8_loop s hd hx0 hv hC 8 (by omega)
    refine ⟨s', ?_, ?_, hm, hbb⟩
    · rw [liT8_len_big d v hv]; simpa using hr
    · rw [hx]; simp

end CallProbe
