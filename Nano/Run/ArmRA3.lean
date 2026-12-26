/- rv2arm as a Lean function on bytes (`rv2arm`: the `rv2arm.sh` chunk loop around `RA.m`) and its correctness on
Gen's words (`rv2arm_ok`): reading words back (`w_eq`), the validation loop (`c1_all`), the emission loop (`l0_eq`),
one chunk (`m_eq`), the chunks concatenated (`chunks`). -/
import Nano.Run.ArmRA2
set_option linter.unusedSimpArgs false
namespace ArmRA
open CallProbe ArmEnc SimW JBits

theorem getD_flat4 : ∀ (ws : List UInt64) (i k : Nat), i < ws.length → k < 4 →
    (ws.flatMap le4).getD (4 * i + k) 0 = (le4 ws[i]!).getD k 0
  | [], _, _, h, _ => by simp at h
  | w :: ws, 0, k, _, hk => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [le4_len]; exact hk)]; simp [List.getD_eq_getElem?_getD]
  | w :: ws, i + 1, k, h, hk => by
    simp only [List.flatMap_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [le4_len]; omega), le4_len,
      show 4 * (i + 1) + k - 4 = 4 * i + k by omega, ← List.getD_eq_getElem?_getD,
      getD_flat4 ws i k (by simp at h; omega) hk]
    simp

theorem w_eq (hdr : List UInt8) (hh : hdr.length = 4) (ws : List UInt64) (i : Nat) (hi : i < ws.length)
    (hl : ws.length < 2 ^ 60) (hv : ws[i].toNat < 2 ^ 32) : RA.w (hdr ++ ws.flatMap le4) i.toUInt64 = ws[i] := by
  have e : ∀ (c : UInt64) k, c.toNat = 4 + k → k < 4 →
      _root_.rd (hdr ++ ws.flatMap le4) (4 * i.toUInt64 + c) = ((le4 ws[i]).getD k 0).toUInt64 := by
    intro c k hc hk
    unfold _root_.rd
    have : (4 * i.toUInt64 + c).toNat = 4 + (4 * i + k) := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, U64.toU_toNat _ (by omega), hc]; simp; omega
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hh, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD, getD_flat4 ws i k hi hk]
    simp [hi]
  unfold RA.w
  rw [e 4 0 rfl (by omega), e 5 1 rfl (by omega), e 6 2 rfl (by omega), e 7 3 rfl (by omega)]
  exact word_back _ hv

theorem ltU {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (a.toUInt64 < b.toUInt64) = (a < b) := by
  apply propext; rw [UInt64.lt_iff_toNat_lt, U64.toU_toNat _ ha, U64.toU_toNat _ hb]

theorem c1_all (x : List UInt8) (n : Nat) (hn : n < 2 ^ 63) : ∀ fuel i, i ≤ n → n ≤ i + fuel →
    (RA.c1 fuel x i.toUInt64 n.toUInt64 = 1 ↔
      ∀ k, i ≤ k → k < n → RA.c0 (RA.w x k.toUInt64) k.toUInt64 n.toUInt64 = 1)
  | 0, i, _, h => by simp only [RA.c1, true_iff]; intro k h1 h2; omega
  | fuel + 1, i, h0, h => by
    simp only [RA.c1]
    by_cases hi : i < n
    · rw [ite_eq_left (by rw [ltU (by omega) (by omega)]; exact hi), U64.toU_succ _ (by omega)]
      by_cases hc : RA.c0 (RA.w x i.toUInt64) i.toUInt64 n.toUInt64 = 1
      · rw [ite_eq_left (by rw [hc]; rfl), c1_all x n hn fuel (i + 1) (by omega) (by omega)]
        constructor
        · intro H k h1 h2; by_cases e : k = i
          · subst e; exact hc
          · exact H k (by omega) h2
        · intro H k h1 h2; exact H k (by omega) h2
      · rw [ite_eq_right (by intro e; exact hc (beq_iff_eq.1 e))]
        constructor
        · intro e; exact absurd e (by decide)
        · intro H; exact absurd (H i (Nat.le_refl _) hi) hc
    · rw [ite_eq_right (by rw [ltU (by omega) (by omega)]; exact hi)]
      simp only [true_iff]; intro k h1 h2; omega

theorem l0_eq (x : List UInt8) (n : UInt64) (e : Nat) (he : e < 2 ^ 63) (F : Nat → List UInt8) :
    ∀ fuel i (o : List UInt8), i ≤ e → e ≤ i + fuel →
    (∀ k, i ≤ k → k < e → ∀ o', RA.t0 x o' (RA.w x k.toUInt64) = o' ++ F k) →
    RA.l0 fuel x i.toUInt64 e.toUInt64 n o = o ++ (List.range' i (e - i)).flatMap F
  | 0, i, o, _, h, _ => by
    simp only [RA.l0]; rw [show e - i = 0 by omega]; simp
  | fuel + 1, i, o, h0, h, H => by
    simp only [RA.l0]
    by_cases hi : i < e
    · rw [ite_eq_left (by rw [ltU (by omega) (by omega)]; exact hi), U64.toU_succ _ (by omega), H i (Nat.le_refl _) hi,
        l0_eq x n e he F fuel (i + 1) _ (by omega) (by omega) (fun k h1 h2 => H k (by omega) h2)]
      rw [show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]
    · rw [ite_eq_right (by rw [ltU (by omega) (by omega)]; exact hi), show e - i = 0 by omega]; simp

/-- the bytes of J instruction `j`'s block -/
def bytesJ (j : J) : List UInt8 := (blockJ j).flatMap fun W => le4 W.toUInt64

/-- chunk `c` of rv2arm on Gen's words `ws` (the header `le4 c`, then the code) -/
theorem m_eq (c : Nat) (hc : c < 2 ^ 18) (ws : List UInt64) (hn : ws.length < 2 ^ 18)
    (hw : ∀ k (h : k < ws.length), ws[k].toNat < 2 ^ 32) (F : Nat → List UInt8)
    (hcn : c * 32000 ≤ ws.length)
    (hF : ∀ k (h : k < ws.length), RA.c0 ws[k] k.toUInt64 ws.length.toUInt64 = 1 →
      ∀ o, RA.t0 (le4 c.toUInt64 ++ ws.flatMap le4) o ws[k] = o ++ F k) :
    RA.m (le4 c.toUInt64 ++ ws.flatMap le4) =
      if ∀ k (h : k < ws.length), RA.c0 ws[k] k.toUInt64 ws.length.toUInt64 = 1 then
        (List.range' (c * 32000) (min ((c + 1) * 32000) ws.length - c * 32000)).flatMap F
      else [] := by
  generalize hx : le4 c.toUInt64 ++ ws.flatMap le4 = x
  have hxl : x.length = 4 + 4 * ws.length := by rw [← hx, List.length_append, flat_len]; rfl
  have hwx : ∀ k (h : k < ws.length), RA.w x k.toUInt64 = ws[k] := fun k h => by
    rw [← hx]; exact w_eq _ rfl ws k h (by omega) (hw k h)
  have hlen : len x = (4 + 4 * ws.length).toUInt64 := by unfold len; rw [hxl]
  have hhd : (_root_.rd x 0 ||| (_root_.rd x 1 <<< 8) ||| (_root_.rd x 2 <<< 16) ||| (_root_.rd x 3 <<< 24)) = c.toUInt64 := by
    have hb : ∀ (u : UInt64) k, u.toNat = k → k < 4 → _root_.rd x u = ((le4 c.toUInt64).getD k 0).toUInt64 := by
      intro u k hu hk; unfold _root_.rd; rw [hu, ← hx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [le4_len]; exact hk)]
    rw [hb 0 0 rfl (by omega), hb 1 1 rfl (by omega), hb 2 2 rfl (by omega), hb 3 3 rfl (by omega)]
    exact word_back c.toUInt64 (by rw [U64.toU_toNat _ (by omega)]; omega)
  unfold RA.m RA.l1
  rw [hlen, hhd, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by omega)]; simp),
    ite_eq_left (by apply beq_iff_eq.2; apply u64; wnorm; omega),
    show ((4 + 4 * ws.length).toUInt64 - 4) >>> 2 = ws.length.toUInt64 from
      u64 (by wnorm; rw [UInt64.toNat_sub, UInt64.toNat_ofNat']; simp; omega)]
  simp only []
  have hs : c.toUInt64 * RA.z0 = (c * 32000).toUInt64 :=
    u64 (by rw [UInt64.toNat_mul, U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)]; simp [RA.z0]; omega)
  have he : (if (c * 32000).toUInt64 + RA.z0 < ws.length.toUInt64 then (c * 32000).toUInt64 + RA.z0
      else ws.length.toUInt64) = (min ((c + 1) * 32000) ws.length).toUInt64 := by
    have e1 : (c * 32000).toUInt64 + RA.z0 = ((c + 1) * 32000).toUInt64 :=
      u64 (by rw [UInt64.toNat_add, U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)]; simp [RA.z0]; omega)
    rw [e1]; simp only [ltU (show (c + 1) * 32000 < 2 ^ 64 by omega) (show ws.length < 2 ^ 64 by omega)]
    split
    · congr 1; omega
    · congr 1; omega
  rw [hs, he]
  have hc1 := c1_all x ws.length (by omega) (len' x) 0 (by omega) (by unfold len'; omega)
  by_cases hV : ∀ k (h : k < ws.length), RA.c0 ws[k] k.toUInt64 ws.length.toUInt64 = 1
  · rw [ite_eq_left hV, ite_eq_left (by
      apply beq_iff_eq.2; apply hc1.2; intro k _ h2; rw [hwx k h2]; exact hV k h2)]
    rw [l0_eq x _ _ (by omega) F (len' x) (c * 32000) [] (by omega) (by unfold len'; omega)
      (fun k _ h2 o' => by rw [hwx k (by omega), ← hx]; exact hF k (by omega) (hV k (by omega)) o'), List.nil_append]
  · rw [ite_eq_right hV, ite_eq_right]
    intro e; apply hV; intro k h
    have := (hc1.1 (beq_iff_eq.1 e)) k (by omega) h
    rwa [hwx k h] at this
theorem chunks (F : Nat → List UInt8) (n : Nat) : ∀ K, (List.range K).flatMap (fun c =>
    (List.range' (c * 32000) (min ((c + 1) * 32000) n - c * 32000)).flatMap F) =
    (List.range' 0 (min (K * 32000) n)).flatMap F
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, chunks F n K, List.flatMap_singleton, ← List.flatMap_append]
    congr 1
    by_cases h : K * 32000 ≤ n
    · rw [show min (K * 32000) n = K * 32000 by omega]
      have := List.range'_append_1 (s := 0) (m := K * 32000) (n := min ((K + 1) * 32000) n - K * 32000)
      rw [Nat.zero_add] at this; rw [this]; congr 1; omega
    · rw [show min ((K + 1) * 32000) n - K * 32000 = 0 by omega, show min ((K + 1) * 32000) n = min (K * 32000) n by omega]
      simp

theorem fm_congr {α : Type} {f g : α → List UInt8} : ∀ (L : List α), (∀ x ∈ L, f x = g x) → L.flatMap f = L.flatMap g
  | [], _ => rfl
  | a :: L, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), fm_congr L (fun x hx => h x (by simp [hx]))]

theorem range_flat {α : Type} (G : α → List UInt8) (d : α) : ∀ (L : List α) (s : Nat),
    (List.range' s L.length).flatMap (fun k => G (L.getD (k - s) d)) = L.flatMap G
  | [], s => by simp
  | a :: L, s => by
    rw [List.length_cons, List.range'_succ, List.flatMap_cons, List.flatMap_cons, Nat.sub_self]
    congr 1
    rw [← range_flat G d L (s + 1)]
    apply fm_congr; intro k hk
    rw [List.mem_range'_1] at hk
    rw [show k - s = (k - (s + 1)) + 1 by omega]; rfl

/-- **the rv2arm translator as a Lean function on bytes** (`rv2arm.sh`: one `RA.m` run per chunk of 32000 RV words,
with the chunk index as a 4-byte header, concatenated) -/
def rv2arm (code : List UInt8) : List UInt8 :=
  (List.range ((code.length / 4 + 31999) / 32000)).flatMap fun c => RA.m (le4 c.toUInt64 ++ code)

/-- **rv2arm on Gen's words**: when it emits anything, it emits every instruction's block, and the program is
`progOK` (rv2arm's validation, `armOK` at every index) -/
theorem rv2arm_ok (Cj : List J) (hn : Cj.length < 2 ^ 18) (hJ : ∀ j ∈ Cj, JOK j)
    (hne : rv2arm ((Cj.map encG).flatMap le4) ≠ []) :
    rv2arm ((Cj.map encG).flatMap le4) = Cj.flatMap bytesJ ∧ progOK Cj = true := by
  have hJk : ∀ k (h : k < Cj.length), JOK Cj[k] := fun k h => hJ _ (List.getElem_mem h)
  have hw : ∀ k (h : k < (Cj.map encG).length), (Cj.map encG)[k].toNat < 2 ^ 32 := fun k h => by
    rw [List.getElem_map]; exact encG_lt _ (hJk k (by simpa using h)).1
  have hl : ((Cj.map encG).flatMap le4).length / 4 = Cj.length := by rw [flat_len]; simp
  let F : Nat → List UInt8 := fun k => bytesJ (Cj.getD k (.jalr 0 0))
  have hF : ∀ c : Nat, ∀ k (h : k < (Cj.map encG).length), RA.c0 (Cj.map encG)[k] k.toUInt64 (Cj.map encG).length.toUInt64 = 1 →
      ∀ o, RA.t0 (le4 c.toUInt64 ++ (Cj.map encG).flatMap le4) o (Cj.map encG)[k] = o ++ F k := by
    intro c k h hc o
    have hk : k < Cj.length := by simpa using h
    rw [List.getElem_map] at hc ⊢
    simp only [List.length_map] at hc
    have hok := c0_ok _ (hJk k hk) k Cj.length hk (by omega) hc
    rw [t0_ok _ _ _ _ _ (hJk k hk) hok]
    simp only [emit, F, bytesJ, blockJ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  unfold rv2arm at hne ⊢
  rw [hl] at hne ⊢
  have hm : ∀ c, c < (Cj.length + 31999) / 32000 → RA.m (le4 c.toUInt64 ++ (Cj.map encG).flatMap le4) =
      if ∀ k (h : k < (Cj.map encG).length), RA.c0 (Cj.map encG)[k] k.toUInt64 (Cj.map encG).length.toUInt64 = 1 then
        (List.range' (c * 32000) (min ((c + 1) * 32000) (Cj.map encG).length - c * 32000)).flatMap F
      else [] := fun c hc =>
    m_eq c (by omega) _ (by simp; omega) hw F (by simp; omega) (hF c)
  rw [fm_congr _ (fun c hc => hm c (List.mem_range.1 hc))] at hne ⊢
  by_cases hV : ∀ k (h : k < (Cj.map encG).length), RA.c0 (Cj.map encG)[k] k.toUInt64 (Cj.map encG).length.toUInt64 = 1
  · rw [fm_congr _ (fun c _ => ite_eq_left hV)]
    simp only [List.length_map]
    rw [chunks F Cj.length, show min ((Cj.length + 31999) / 32000 * 32000) Cj.length = Cj.length by omega]
    refine ⟨?_, ?_⟩
    · have := range_flat bytesJ (.jalr 0 0) Cj 0
      simp only [Nat.sub_zero] at this; exact this
    · unfold progOK; rw [List.all_eq_true]; intro i hi
      rw [List.mem_range] at hi
      rw [List.getElem?_eq_getElem hi]
      have hc := hV i (by simpa using hi)
      rw [List.getElem_map] at hc; simp only [List.length_map] at hc
      exact c0_ok _ (hJk i hi) i Cj.length hi (by omega) hc
  · rw [fm_congr _ (fun c _ => ite_eq_right hV)] at hne; simp at hne
end ArmRA
