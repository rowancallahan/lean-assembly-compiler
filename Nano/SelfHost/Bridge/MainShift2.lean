/- Nano/SelfHost/Bridge/MainShift2: shift invariance, layer 2 — the prim closings.  Handles are shifted by `δ`
(8-aligned, at most 2^32), heap cells are shifted, data words agree. -/
import Nano.SelfHost.Bridge.MainShift1

namespace NanoMain
open Templates

/-- related optional results -/
def OptR {α : Type} (R : α → α → Prop) (δ hb : Nat) (H : Hp) (o o' : Option (α × Hp)) : Prop :=
  (o = none ∧ o' = none) ∨ ∃ a a' H1 H1', o = some (a, H1) ∧ o' = some (a', H1') ∧ R a a' ∧ HR δ hb H1 H1' ∧
    Bnd hb H1 ∧ H.top ≤ H1.top

theorem ofO_out {α : Type} {R : α → α → Prop} {δ hb : Nat} {H : Hp} {o o' : Option (α × Hp)} (f : Fail)
    (h : OptR R δ hb H o o') : OutR R δ hb H (ofO f o) (ofO f o') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, a', H1, H1', rfl, rfl, h1, h2, h3, h4⟩
  · exact rfl
  · exact ⟨h1, h2, h3, h4⟩

section
variable {δ hb : Nat}

theorem hread_sh {H H' : Hp} (hH : HR δ hb H H') (a : Nat) : hread (hb + δ) H' (a + δ) = hread hb H a := by
  unfold hread
  by_cases h : hb ≤ a ∧ a < H.top
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by rw [hH.1]; omega⟩, hH.2 a h.1]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨by omega, by rw [hH.1] at h'; omega⟩)]

theorem bsize_sh : Sim1 δ hb .b .w (fun a sp H => ofO .stuck (bsizeF hb a sp H))
    (fun a sp H => ofO .stuck (bsizeF (hb + δ) a sp H)) := by
  intro a a' sp sp' H H' ha hH hB hS
  refine ofO_out _ ?_
  simp only [bsizeF]
  simp only [WR] at ha
  rw [ha, hread_sh hH]
  cases hread hb H a.toNat with
  | none => exact .inl ⟨rfl, rfl⟩
  | some l => exact .inr ⟨l, l, H, H', rfl, rfl, rfl, hH, hB, Nat.le_refl _⟩

theorem rd_sh (c29 : UInt64) (inp : Nat → UInt64) : Sim1 δ hb .w .w (fun a sp H => ofO .stuck (rdF1 c29 inp a sp H))
    (fun a sp H => ofO .stuck (rdF1 c29 inp a sp H)) := by
  intro a a' sp sp' H H' ha hH hB hS
  simp only [WR] at ha; subst ha
  exact ⟨rfl, hH, hB, Nat.le_refl _⟩

theorem alu_sh (op : Nat) : Sim2 δ hb .w .w .w (fun a b sp H => ofO .stuck (Templates.aluF2 op a b sp H))
    (fun a b sp H => ofO .stuck (Templates.aluF2 op a b sp H)) := by
  intro a a' b b' sp sp' H H' ha hb' hH hB hS
  simp only [WR] at ha hb'; subst ha hb'
  exact ⟨rfl, hH, hB, Nat.le_refl _⟩

theorem bget_sh (hδ : δ ≤ 2 ^ 32) : Sim2 δ hb .b .w .w (fun a b sp H => ofO .stuck (bgetF hb a b sp H))
    (fun a b sp H => ofO .stuck (bgetF (hb + δ) a b sp H)) := by
  intro a a' i i' sp sp' H H' ha hi hH hB hS
  refine ofO_out _ ?_
  simp only [WR] at ha hi; subst i'
  simp only [bgetF]
  rw [ha, hread_sh hH]
  cases hl : hread hb H a.toNat with
  | none => exact .inl ⟨rfl, rfl⟩
  | some l =>
    simp only [Option.bind_some]
    split
    · have e : a.toNat + δ + 16 + 8 * i.toNat = a.toNat + 16 + 8 * i.toNat + δ := by omega
      rw [e, hread_sh hH]
      by_cases h1 : a.toNat + 16 + 8 * i.toNat < 2 ^ 62
      · by_cases h2 : a.toNat + 16 + 8 * i.toNat + δ < 2 ^ 62
        · rw [ite_eq_left h1, ite_eq_left h2]
          cases hread hb H (a.toNat + 16 + 8 * i.toNat) with
          | none => exact .inl ⟨rfl, rfl⟩
          | some w => exact .inr ⟨w, w, H, H', rfl, rfl, rfl, hH, hB, Nat.le_refl _⟩
        · rw [ite_eq_left h1, ite_eq_right h2]
          have : hread hb H (a.toNat + 16 + 8 * i.toNat) = none := by
            unfold hread; rw [ite_eq_right (by unfold Bnd at hB; omega)]
          rw [this]; exact .inl ⟨rfl, rfl⟩
      · rw [ite_eq_right h1, ite_eq_right (by omega)]; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨0, 0, H, H', rfl, rfl, rfl, hH, hB, Nat.le_refl _⟩

theorem bufInfo_sh (hδ8 : δ % 8 = 0) {H H' : Hp} (hH : HR δ hb H H') {a a' : UInt64} (ha : a'.toNat = a.toNat + δ) :
    bufInfo (hb + δ) H' a' = bufInfo hb H a := by
  unfold bufInfo
  rw [ha]
  by_cases h : hb ≤ a.toNat ∧ a.toNat % 8 = 0
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, hread_sh hH, show a.toNat + δ + 8 = a.toNat + 8 + δ by omega,
      hread_sh hH, hH.1]
    congr 1; funext l; congr 1; funext c
    by_cases h2 : l.toNat ≤ c.toNat ∧ a.toNat + 16 + 8 * c.toNat ≤ H.top
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h' => h2 ⟨h'.1, by omega⟩)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨by omega, by omega⟩)]

theorem bufInfo_top {H : Hp} {a l c : UInt64} (h : bufInfo hb H a = some (l, c)) :
    hb ≤ a.toNat ∧ l.toNat ≤ c.toNat ∧ a.toNat + 16 + 8 * c.toNat ≤ H.top := by
  obtain ⟨h1, -, -, h4, h5⟩ := bufInfo_spec h; exact ⟨h1, h4, h5⟩

theorem bpush_sh (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) : Sim2 δ hb .b .w .b (bpushFF hb) (bpushFF (hb + δ)) := by
  intro a a' v v' sp sp' H H' ha hv hH hB hS
  simp only [WR] at ha hv; subst hv
  unfold bpushFF
  rw [bufInfo_sh hδ8 hH ha]
  cases hbi : bufInfo hb H a with
  | none => exact rfl
  | some lc =>
    obtain ⟨l, c⟩ := lc
    obtain ⟨b1, b2, b3⟩ := bufInfo_top hbi
    simp only
    split
    · rename_i hlt
      refine ofO_out _ ?_
      simp only [bpushF, hbi, Option.bind_some]
      rw [bufInfo_sh hδ8 hH ha, hbi]; simp only [Option.bind_some]
      have hB0 := hB; unfold Bnd at hB0
      rw [ite_eq_left ⟨hlt, by omega⟩, ite_eq_left ⟨hlt, by rw [ha]; omega⟩]
      refine .inr ⟨_, _, _, _, rfl, rfl, ha, ⟨hH.1, fun x hx => ?_⟩, hB, Nat.le_refl _⟩
      simp only [ha]
      by_cases e1 : x = a.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e1]
      · rw [ite_eq_right (by omega), ite_eq_right e1]
        by_cases e2 : x = a.toNat + 16 + 8 * l.toNat
        · rw [ite_eq_left (by omega), ite_eq_left e2]
        · rw [ite_eq_right (by omega), ite_eq_right e2, hH.2 x hx]
    · exact rfl

theorem bset_sh (hδ8 : δ % 8 = 0) (hδ : δ ≤ 2 ^ 32) : Sim3 δ hb .b .w .w .b (fun a b c sp H => ofO .stuck (bsetF hb a b c sp H))
    (fun a b c sp H => ofO .stuck (bsetF (hb + δ) a b c sp H)) := by
  intro a a' i i' v v' sp sp' H H' ha hi hv hH hB hS
  simp only [WR] at ha hi hv; subst i' v'
  refine ofO_out _ ?_
  simp only [bsetF]
  rw [bufInfo_sh hδ8 hH ha]
  cases hbi : bufInfo hb H a with
  | none => exact .inl ⟨rfl, rfl⟩
  | some lc =>
    obtain ⟨l, c⟩ := lc
    obtain ⟨b1, b2, b3⟩ := bufInfo_top hbi
    have hB0 := hB; unfold Bnd at hB0
    simp only [Option.bind_some]
    split
    · rename_i hlt
      rw [ite_eq_left (by omega), ite_eq_left (by rw [ha]; omega)]
      refine .inr ⟨_, _, _, _, rfl, rfl, ha, ⟨hH.1, fun x hx => ?_⟩, hB, Nat.le_refl _⟩
      simp only [ha]
      by_cases e2 : x = a.toNat + 16 + 8 * i.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e2]
      · rw [ite_eq_right (by omega), ite_eq_right e2, hH.2 x hx]
    · exact .inr ⟨a, a', H, H', rfl, rfl, ha, hH, hB, Nat.le_refl _⟩

theorem hread_top {H H' : Hp} (hH : HR δ hb H H') (hB : Bnd hb H) (d : Nat) : hread (hb + δ) H' (H'.top - d) = hread hb H (H.top - d) := by
  obtain ⟨b1, b2, b3⟩ := hB
  by_cases h : d ≤ H.top
  · rw [show H'.top - d = H.top - d + δ by rw [hH.1]; omega, hread_sh hH]
  · unfold hread; rw [ite_eq_right (by rw [hH.1]; omega), ite_eq_right (by omega)]

theorem down_sh {H H' : Hp} (hH : HR δ hb H H') (hB : Bnd hb H) : DownOk (hb + δ) H' ↔ DownOk hb H := by
  unfold DownOk; rw [hread_top hH hB, show H'.top - (hb + δ) = H.top - hb by rw [hH.1]; omega]

theorem newS_sh (i : Nat) (hδ : δ ≤ 2 ^ 32) {sp sp' : Nat} {H H' : Hp} (hH : HR δ hb H H') (hB : Bnd hb H) (h8 : 8 ≤ H.top) (hS : SpR δ H sp sp') :
    OptR (WR δ .b) δ hb H (newS hb i sp H) (newS (hb + δ) i sp' H') := by
  have hB0 := hB; unfold Bnd at hB0
  have hr := room_iff (c := 8 * (capOf i + 2) + 8) hH.1 hS
  unfold newS
  by_cases h : H.top + 8 * (capOf i + 2) + 8 ≤ sp ∧ sp < 2 ^ 62
  · have hlive : sp' = sp + δ ∧ sp ≤ 2 ^ 32 := by
      rcases hS with h' | ⟨h1, -⟩
      · exact h'
      · omega
    rw [ite_eq_left h, ite_eq_left ⟨by have := hr.1 (by omega); omega, by omega⟩]
    refine .inr ⟨_, _, _, _, rfl, rfl, by simp only [WR, UInt64.toNat_ofNat', hH.1]; omega,
      ⟨by show H'.top + 8 * (capOf i + 2) = H.top + 8 * (capOf i + 2) + δ; rw [hH.1]; omega, fun x hx => ?_⟩,
      ⟨hB0.1, by show hb ≤ H.top + 8 * (capOf i + 2); omega, by show H.top + 8 * (capOf i + 2) ≤ 2 ^ 32; omega⟩, by show H.top ≤ H.top + 8 * (capOf i + 2); omega⟩
    simp only [hH.1, show (x + δ = H.top + δ - 8) = (x = H.top - 8) from propext (by omega), show (x + δ = H.top + δ) = (x = H.top) from propext (by omega),
      show (x + δ = H.top + δ + 8 * (capOf i + 1)) = (x = H.top + 8 * (capOf i + 1)) from propext (by omega), show (x + δ < H.top + δ) = (x < H.top) from propext (by omega),
      show H.top + δ + 8 * (capOf i + 2) - (hb + δ) = H.top + 8 * (capOf i + 2) - hb by omega, hH.2 x hx]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨by have := hr.2 (by omega); omega, by
      rcases hS with h'' | ⟨h1, h2⟩
      · omega
      · omega⟩)]
    exact .inl ⟨rfl, rfl⟩

theorem takeS_sh (i : Nat) (hδ : δ ≤ 2 ^ 32) {sp sp' : Nat} {H H' : Hp} (hH : HR δ hb H H') (hB : Bnd hb H) (hS : SpR δ H sp sp') :
    OptR (WR δ .b) δ hb H (takeS hb i sp H) (takeS (hb + δ) i sp' H') := by
  have hB0 := hB; unfold Bnd at hB0
  unfold takeS
  by_cases hD : DownOk hb H
  · have h8 : 8 ≤ H.top := by have := hread_lt hD; omega
    rw [ite_eq_left hD, ite_eq_left ((down_sh hH hB).2 hD), show hb + δ + 8 * i = hb + 8 * i + δ by omega, hread_sh hH]
    cases h1 : hread hb H (hb + 8 * i) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some d =>
      simp only [Option.bind_some]
      by_cases hd : d = 0
      · rw [ite_eq_left hd, ite_eq_left hd]; exact newS_sh i hδ hH hB h8 hS
      · rw [ite_eq_right hd, ite_eq_right hd]
        have hr := room_iff (c := 8) hH.1 hS
        by_cases h : H.top + 8 ≤ sp
        · rw [ite_eq_left h, ite_eq_left (hr.1 h), show hb + δ + d.toNat = hb + d.toNat + δ by omega, hread_sh hH]
          cases h2 : hread hb H (hb + d.toNat) with
          | none => exact .inl ⟨rfl, rfl⟩
          | some n =>
            have hl2 := hread_lt h2
            refine .inr ⟨_, _, _, _, rfl, rfl, by simp only [WR, UInt64.toNat_ofNat']; omega, ⟨hH.1, fun x hx => ?_⟩, hB, Nat.le_refl _⟩
            simp only [show (x + δ = hb + d.toNat + δ) = (x = hb + d.toNat) from propext (by omega),
              show (x + δ = hb + 8 * i + δ) = (x = hb + 8 * i) from propext (by omega), hH.2 x hx]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hr.2 h'))]; exact .inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hD, ite_eq_right (fun h => hD ((down_sh hH hB).1 h))]; exact .inl ⟨rfl, rfl⟩

theorem take_sh (i : Nat) (hδ : δ ≤ 2 ^ 32) {RE : Env → Env → Prop} : Sim δ hb RE (WR δ .b) (fun _ => takeF hb i) (fun _ => takeF (hb + δ) i) := by
  intro env env' sp sp' H H' he hH hB hS
  have T := ofO_out .room (takeS_sh i hδ hH hB hS)
  show OutR (WR δ .b) δ hb H (takeF hb i sp H) (takeF (hb + δ) i sp' H')
  unfold takeF
  by_cases hD : DownOk hb H
  · rw [ite_eq_left hD, ite_eq_left ((down_sh hH hB).2 hD), show hb + δ + 8 * i = hb + 8 * i + δ by omega, hread_sh hH]
    cases hread hb H (hb + 8 * i) with
    | none => exact rfl
    | some d =>
      simp only [ofO, Except.bind]
      split
      · exact T
      · rw [show hb + δ + d.toNat = hb + d.toNat + δ by omega, hread_sh hH]
        cases hread hb H (hb + d.toNat) with
        | none => exact rfl
        | some n => exact T
  · rw [ite_eq_right hD, ite_eq_right (fun h => hD ((down_sh hH hB).1 h))]; exact rfl

/-- **a block is given back across the shift** -/
theorem giveS_sh {H H' : Hp} {b b' : UInt64} (hH : HR δ hb H H') (hB : Bnd hb H) (ha : b'.toNat = b.toNat + δ) :
    (giveS hb b H = none ∧ giveS (hb + δ) b' H' = none) ∨ ∃ H1 H1', giveS hb b H = some H1 ∧ giveS (hb + δ) b' H' = some H1' ∧ HR δ hb H1 H1' ∧ H1.top = H.top := by
  unfold giveS
  by_cases hD : DownOk hb H
  · rw [ite_eq_left hD, ite_eq_left ((down_sh hH hB).2 hD), show b'.toNat + 8 = b.toNat + 8 + δ by omega, hread_sh hH]
    cases hread hb H (b.toNat + 8) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some c =>
      simp only [Option.bind_some]
      cases sizeFrom nSizes 0 c.toNat with
      | none => exact .inl ⟨rfl, rfl⟩
      | some i =>
        simp only [Option.bind_some]; rw [show hb + δ + 8 * i = hb + 8 * i + δ by omega, hread_sh hH]
        cases hread hb H (hb + 8 * i) with
        | none => exact .inl ⟨rfl, rfl⟩
        | some d =>
          refine .inr ⟨_, _, rfl, rfl, ⟨hH.1, fun x hx => ?_⟩, rfl⟩
          simp only [ha, show (x + δ = hb + 8 * i + δ) = (x = hb + 8 * i) from propext (by omega), show (x + δ = b.toNat + δ) = (x = b.toNat) from propext (by omega),
            show b.toNat + δ - (hb + δ) = b.toNat - hb by omega, hH.2 x hx]
  · rw [ite_eq_right hD, ite_eq_right (fun h => hD ((down_sh hH hB).1 h))]; exact .inl ⟨rfl, rfl⟩

/-- **`free` across the shift**: links are distances from the heap's start, so both runs write the same words -/
theorem free_sh (hδ8 : δ % 8 = 0) {RE : Env → Env → Prop} {j : Nat} (hR : ∀ env env', RE env env' → WR δ .b (env j) (env' j)) :
    Sim δ hb RE (LR δ [.w]) (fun env sp H => ofO .stuck (freeS hb j env sp H)) (fun env sp H => ofO .stuck (freeS (hb + δ) j env sp H)) := by
  intro env env' sp sp' H H' he hH hB hS
  have ha : (env' j).toNat = (env j).toNat + δ := hR env env' he
  refine ofO_out _ ?_
  simp only [freeS]
  rw [bufInfo_sh hδ8 hH ha]
  cases hbi : bufInfo hb H (env j) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some lc =>
    obtain ⟨b1, b2, b3⟩ := bufInfo_top (l := lc.1) (c := lc.2) hbi
    have ht := hH.1
    simp only [Option.bind_some]
    rcases giveS_sh hH hB ha with ⟨e, e'⟩ | ⟨H1, H1', e, e', h1, h2⟩
    · rw [e, e']; exact .inl ⟨rfl, rfl⟩
    · rw [e, e']; exact .inr ⟨[0], [0], _, _, rfl, rfl, ⟨rfl, trivial⟩, h1, by unfold Bnd at hB ⊢; rw [h2]; exact hB, by rw [h2]; exact Nat.le_refl _⟩

end

end NanoMain
