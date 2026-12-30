/- GEN'S WORD BUFFER AND ITS BYTES, for every translator that starts from the buffer `e70` (the native AArch64
translator, the x86-64 translator).  Target-neutral.
* L8: `g42` (Gen's top function) is `g40` (the byte output) of `e70` (Gen's word buffer, `bnew` on reject), and
  `e70`'s buffer has fewer than 2^18 words (the argument of `gen_ok`, Nano/Codegen/GenTop.lean, redone on `e70`);
* `g40_le4`: `g40` writes the words' little-endian bytes; `g40_ne`, `g40_first`: it emits bytes on a non-empty buffer;
* `e72_all`: the word-size check `e72` (every word below 2^32). -/
import Nano.Codegen.JArmTop
import Nano.Codegen.GenTop
import Nano.Run.JBits
namespace NanoMain
open C CallProbe GenRef

theorem g40_nil (n : Nat) (c : List UInt8) : C.g40 n c bnew 0 [] = [] := by
  cases n with
  | zero => rfl
  | succ n => rw [C.g40, ite_eq_right (by decide)]

/-- (L8a) `g42` = the byte output of `e70` -/
theorem g42_e70 (c : List UInt8) (x : Buf) (u : UInt64) : C.g42 c x u = C.g40 16777216 c (C.e70 x u) 0 [] := by
  unfold C.g42 C.e70
  by_cases hbig : 2147483647 < bsize x
  · rw [ite_eq_left hbig, ite_eq_left hbig, g40_nil]
  rw [ite_eq_right hbig, ite_eq_right hbig]
  by_cases h0 : (bget x 0 == 2) = true
  · rw [ite_eq_left h0, ite_eq_left h0]
    generalize g53 x = p
    obtain ⟨x2, w⟩ := p
    dsimp only
    by_cases hw : (w == 0) = true
    · rw [ite_eq_left hw, ite_eq_left hw, g40_nil]
    rw [ite_eq_right hw, ite_eq_right hw]
    generalize g39 16777216 x2 _ (g34 bnew u) bnew bnew bnew = R
    obtain ⟨r1, o1⟩ := R
    dsimp only
    by_cases he : (bget r1 4 == 1) = true
    · rw [ite_eq_left he, ite_eq_left he, g40_nil]
    rw [ite_eq_right he, ite_eq_right he]
    by_cases hz : 16777215 < bsize o1
    · rw [ite_eq_left hz, ite_eq_left hz, g40_nil]
    rw [ite_eq_right hz, ite_eq_right hz]
    by_cases hz2 : 262143 < bsize o1
    · rw [ite_eq_left hz2, ite_eq_left hz2, g40_nil]
    rw [ite_eq_right hz2, ite_eq_right hz2]
  · rw [ite_eq_right h0, ite_eq_right h0, g40_nil]

/-- (L8b) `e70`'s word buffer is short (list length, not just `bsize`) -/
theorem e70_len (x : Buf) (u : UInt64) (hX : x.length < 2 ^ 31) (hu : (g34 bnew u).length < 2 ^ 24) : (C.e70 x u).length < 2 ^ 18 := by
  unfold C.e70
  by_cases hbig : 2147483647 < bsize x
  · rw [ite_eq_left hbig]; decide
  rw [ite_eq_right hbig]
  by_cases h0 : ¬ (bget x 0 == 2) = true
  · rw [ite_eq_right h0]; decide
  rw [Classical.not_not] at h0
  rw [ite_eq_left h0]
  have hx := g53_x x
  generalize g53 x = p at hx ⊢
  obtain ⟨x2, w⟩ := p
  simp only at hx; subst x2
  dsimp only
  by_cases hw : (w == 0) = true
  · rw [ite_eq_left hw]; decide
  rw [ite_eq_right hw]
  let s0 : GS := ⟨x, g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u,
    g34 bnew u, bnew, bnew, bnew⟩
  have hG : g39 16777216 x s0.r (g34 bnew u) bnew bnew bnew = G 16777216 s0 := rfl
  rw [hG]
  generalize hN : G 16777216 s0 = R
  obtain ⟨r1, o1⟩ := R
  dsimp only
  by_cases he : (bget r1 4 == 1) = true
  · rw [ite_eq_left he]; decide
  rw [ite_eq_right he]
  by_cases hz : 16777215 < bsize o1
  · rw [ite_eq_left hz]; decide
  rw [ite_eq_right hz]
  by_cases hz2 : 262143 < bsize o1
  · rw [ite_eq_left hz2]; decide
  rw [ite_eq_right hz2]
  have hx1 : 1 ≤ x.length := by
    have : bget x 0 = 2 := by simpa using h0
    rcases x with _ | ⟨a, x⟩
    · simp [bget] at this
    · simp
  have hB0 : Bnd x u s0 := {
    x := rfl
    rl := rfl
    r4 := by simp [s0, bget, g83, bpush, bnew]
    r5 := by simp [s0, bget, g83, bpush, bnew]
    r6 := rfl
    r8 := rfl
    r9 := rfl
    kl := by simp [s0, bnew]
    fl := by simp [s0, bnew]
    ol := hu
    tl := by simp [s0, bnew] }
  have hrun := prog_run x u hX x.length s0 1 (by omega) hB0 rfl hx1 (by simp [s0, bnew]) 16777216
    (by rw [hN]; simpa using he) (by rw [hN]; exact hz)
  obtain ⟨m, hm, s', ⟨hs, i', hD, hB', hr0', hi', hn, hc⟩, hE⟩ := hrun
  subst hi'
  rw [hN] at hE
  rcases Nat.eq_zero_or_pos (16777216 - m) with hz0 | hpos
  · exfalso; rw [hz0] at hE; unfold G at hE; rw [g39] at hE
    apply he; have := congrArg Prod.fst hE; simp only at this; rw [this, g16_err _ hB'.rl]; rfl
  rw [show 16777216 - m = (16777216 - m - 1) + 1 by omega, G_stop hB' hr0'] at hE
  have hok : bget (g56 s'.r s'.o s'.t).1 4 ≠ 1 := by rw [← hE]; simpa using he
  obtain ⟨a1, a2, a3, a4⟩ := g56_res _ _ _ hB'.rl hB'.r5 hB'.r4 (bsize_ok _ hB'.ol) hok
  have e1 : o1 = startW (bset s'.o 0 (g13 0 0 (bsize s'.o))) (bget s'.t (bsize s'.t - 1)) := by
    rw [← a4]; have := congrArg Prod.snd hE; simpa using this
  have hl : o1.length = s'.o.length + 33 := by
    rw [e1]; simp [startW, stT, stH, g83, bpush, BufL.length_bset]
  have := hB'.ol
  rw [bsize_u, UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by omega)] at hz2
  simp at hz2; omega

theorem g40_le4 (c : List UInt8) (ws : List UInt64) (hl : ws.length < 2 ^ 64) :
    ∀ n i (o : List UInt8), ws.length ≤ i + n → i ≤ ws.length →
      C.g40 n c ws (UInt64.ofNat i) o = o ++ (ws.drop i).flatMap JBits.le4
  | 0, i, o, h1, h2 => by
    rw [List.drop_of_length_le (by omega)]; simp [C.g40]
  | n + 1, i, o, h1, h2 => by
    simp only [C.g40, bsize, bget]
    have hi : (UInt64.ofNat i).toNat = i := by simp; omega
    by_cases h : i < ws.length
    · have : UInt64.ofNat i < ws.length.toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, hi]; simp; omega
      have e1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
        apply UInt64.toNat_inj.1; simp; all_goals omega
      simp only [this, ↓reduceIte] -- 4.34.1: `simp only [bsize]` leaves bsize in the Decidable instance, so `rw [ite_eq_left]` misses
      rw [e1, g40_le4 c ws hl n (i + 1) _ (by omega) (by omega), hi]
      simp [put, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rw [List.drop_eq_getElem_cons h, List.flatMap_cons]; rfl
    · have : ¬ UInt64.ofNat i < ws.length.toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, hi]; simp; omega
      simp only [this, ↓reduceIte]; rw [List.drop_of_length_le (by omega)]; simp

/-- `g40` never drops what it has emitted -/
theorem g40_ne (c : List UInt8) (w : Buf) : ∀ (n : Nat) (i : UInt64) (o : List UInt8), o ≠ [] → C.g40 n c w i o ≠ []
  | 0, i, o, h => by rw [C.g40]; exact h
  | n + 1, i, o, h => by
    rw [C.g40]
    by_cases hi : i < bsize w
    · rw [ite_eq_left hi]
      exact g40_ne c w n _ _ (by simp [put])
    · rw [ite_eq_right hi]; exact h

/-- `g40` on a buffer of non-zero size emits bytes (its first iteration runs; no bound on the list length) -/
theorem g40_first (c : List UInt8) (w : Buf) (n : Nat) (h : bsize w ≠ 0) : C.g40 (n + 1) c w 0 [] ≠ [] := by
  have h0 : (0 : UInt64) < bsize w := by
    rw [UInt64.lt_iff_toNat_lt]
    have : (bsize w).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 e)
    exact Nat.pos_of_ne_zero this
  rw [C.g40, ite_eq_left h0]
  exact g40_ne c w n _ _ (by simp [put])

/-- the word-size check: every word from `i` on is below 2^32 -/
theorem e72_all : ∀ (k : Nat) (w : Buf) (i : Nat), w.length < 2 ^ 64 → C.e72 k w i.toUInt64 ≠ 0 →
    ∀ p, i ≤ p → p < w.length → (w.getD p 0).toNat < 2 ^ 32
  | 0, _, _, _, h, _, _, _ => absurd rfl h
  | k + 1, w, i, hw, h, p, hip, hp => by
    have hi : i.toUInt64 < bsize w := by rw [GenRef.bsize_u]; exact (U64.toU_lt _ _ (by omega) (by omega)).2 (by omega)
    simp only [C.e72] at h
    rw [ite_eq_left hi] at h
    by_cases hb : 4294967295 < bget w i.toUInt64
    · rw [ite_eq_left hb] at h; exact absurd rfl h
    · rw [ite_eq_right hb, U64.toU_succ _ (by omega)] at h
      rcases Nat.eq_or_lt_of_le hip with rfl | hlt
      · have : ¬ (4294967295 : UInt64).toNat < (bget w i.toUInt64).toNat := fun h' => hb (UInt64.lt_iff_toNat_lt.2 h')
        have e : bget w i.toUInt64 = w.getD i 0 := by unfold bget; rw [U64.toU_toNat _ (by omega)]
        rw [e] at this
        have h32 : (4294967295 : UInt64).toNat = 4294967295 := by decide
        omega
      · exact e72_all k w (i + 1) hw h p (by omega) hp

end NanoMain
