/- Nano/SelfHost/Bridge/PushOk: **the push on the heap relation**.  `AHeap.push`: the result is the block of `l ++ [v]`; it is the list's old block, or one that was in nobody's use, and then the old one
is free; every other list is as before.  `AHeap.push_fail`: only a list of the largest size, or missing memory, stops it.  `AHeap.push_room`: how much memory is enough. -/
import Nano.SelfHost.Bridge.AllocOk
namespace NanoMain
open Templates
section
variable {hb κ : Nat} {H H' : Hp} {σ : AH} {L : Nat → List Nat} {l : List UInt64}

/-- the copy holds the same list; only the new block's own cells change -/
theorem copy_ok {a b : UInt64} {c r : Nat} {x : List UInt64} (h : BufR hb r H b l) (hn : BufR hb c H a x) (hl : l.length = r) (hc : r ≤ c)
    (hap : a.toNat + 16 + 8 * c ≤ b.toNat ∨ b.toNat + 16 + 8 * r ≤ a.toNat) :
    BufR hb c (copyH a.toNat b.toNat r H) a l ∧ ∀ y, ¬ WrBuf c a y → (copyH a.toNat b.toNat r H).m y = H.m y := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := hn
  refine ⟨⟨n1, n2, n3, n4, by omega, n6, ?_, ?_, fun i hi => ?_⟩, fun y hy => ?_⟩
  · simp only [copyH, ite_true, hl]
  · simp only [copyH]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact n8
  · simp only [copyH]; rw [ite_eq_right (by omega), ite_eq_left (by omega), show a.toNat + 16 + 8 * i - a.toNat + b.toNat = b.toNat + 16 + 8 * i by omega]; exact h9 i hi
  · simp only [WrBuf, InBuf] at hy; simp only [copyH]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem upd_upd (a : Nat) (x y : Blk) : upd (upd σ a x) a y = upd σ a y := by funext b; unfold upd; split <;> rfl
theorem rel_upd {a b : Nat} (h : a ≠ b) (x : Blk) : rel (upd σ b x) a = upd (rel σ a) b x := by
  funext c; unfold rel upd; by_cases e : c = a
  · subst e; simp [h]
  · simp [e]

/-- **a full list moves**: `a` was in nobody's use and holds the list now, `b` is free, the rest is as before -/
theorem grow_ok (h : FreeL hb κ H σ L) {b a : UInt64} {sp i : Nat} (hb' : σ b.toNat = some (lay64.blk l)) (hl : l.length = capOf i) (hi : i + 1 < nSizes)
    (hr : NanoMain.room H b.toNat = capOf i) (ht : takeS hb (i + 1) sp H = some (a, H')) :
    σ a.toNat = none ∧ a.toNat ≠ b.toNat ∧ ∃ H2, moveS hb b (capOf i) (capOf (i + 1)) a H' = some (a, H2) ∧ AHeap hb κ H2 (upd (rel σ b.toNat) a.toNat l) ∧
      NanoMain.room H2 a.toNat = capOf (i + 1) := by
  have hκ : κ = maxRoom := (h.heap.1 _ _ hb').2.at.1.1
  obtain ⟨t1, t2, t3, ⟨ra, t4⟩, F1⟩ := take_ok h hi ⟨hκ, _, hi, rfl⟩ ht
  have hne : a.toNat ≠ b.toNat := fun e => by rw [e, hb'] at t1; cases t1
  have hcs := capOf_succ i; have hcl := capOf_lt hi
  have s1 : upd σ a.toNat .empty b.toNat = some (lay64.blk l) := by simp only [upd, Ne.symm hne, ite_false]; exact hb'
  have s2 : upd σ a.toNat .empty a.toNat = some .empty := by simp only [upd, ite_true]
  have B1 := (F1.heap.1 _ _ s1).2.at.2
  have A1 := (F1.heap.1 _ _ s2).2.at.2
  simp only [UInt64.ofNat_toNat] at B1 A1
  have rb : NanoMain.room H' b.toNat = capOf i := (t4 _ (by simp [hb'])).trans hr
  rw [rb] at B1; rw [ra] at A1
  have B1 : BufR hb (capOf i) H' b l := B1
  have hap := F1.heap.2 a.toNat b.toNat hne (by simp [s2]) (by simp [s1])
  have ua := F1.used a.toNat (by simp [s2])
  simp only [ApartB, ra, rb] at hap ua
  obtain ⟨c1, c2⟩ := copy_ok B1 A1 hl (by omega) hap
  have hlow := F1.low
  have F2 := write_ok (x' := lay64.blk l) (H' := copyH a.toNat b.toNat (capOf i) H') F1 s2 (by rw [UInt64.ofNat_toNat]; exact ⟨_, ⟨hκ, _, hi, rfl⟩, c1⟩) rfl (by rw [ra, UInt64.ofNat_toNat]; exact c2)
  rw [upd_upd] at F2
  obtain ⟨H3, j, g1, g2, g3, F3⟩ := give_ok F2 (b := b) (by simp only [upd, Ne.symm hne, ite_false]; simp [hb'])
  rw [rel_upd (Ne.symm hne)] at F3
  refine ⟨t1, hne, H3, ?_, ⟨_, F3⟩, ?_⟩
  · unfold moveS
    have q := B1.2.2.2.2.2.2.1; rw [hl] at q
    rw [ite_eq_left ⟨⟨ua.1, A1.2.1, by omega, hap, by have := capOf_pos i; omega, by unfold capOf; omega⟩, hread_of B1.1 (by have := B1.2.2.1; omega) q⟩, g1]; rfl
  · rw [g3 _ (by simp [upd])]
    unfold NanoMain.room; rw [c2 _ (by simp only [WrBuf]; omega)]; exact ra

namespace AHeap
/-- the two numbers in the block of a list -/
theorem info (h : AHeap hb κ H σ) {b : UInt64} (hb' : σ b.toNat = some (lay64.blk l)) :
    κ = maxRoom ∧ ∃ i, i < nSizes ∧ NanoMain.room H b.toNat = capOf i ∧ l.length ≤ capOf i ∧ BufR hb (capOf i) H b l := by
  obtain ⟨⟨h1, i, hi, h2⟩, h3⟩ := (h.buf hb').at
  rw [h2] at h3; exact ⟨h1, i, hi, h2, h3.2.2.2.2.1, h3⟩

theorem maxRoom_iff {i : Nat} (hi : i < nSizes) : maxRoom ≤ capOf i ↔ ¬ i + 1 < nSizes := by
  constructor
  · intro h q; have := capOf_mono (show i < nSizes - 1 by omega); unfold maxRoom at h; omega
  · intro h; rw [show i = nSizes - 1 by omega]; exact Nat.le_refl _

/-- **the push** -/
theorem push (h : AHeap hb κ H σ) {b a v : UInt64} {sp : Nat} (hb' : σ b.toNat = some (lay64.blk l)) (e : bpushF hb b v sp H = some (a, H')) :
    l.length < κ ∧ (a = b ∨ σ a.toNat = none) ∧ AHeap hb κ H' (upd (rel σ b.toNat) a.toNat (l ++ [v])) := by
  obtain ⟨hκ, i, hi, hr, hl, B⟩ := h.info hb'
  have hcl := capOf_lt hi
  have k1 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat (capOf i)).toNat = capOf i := toNat_ofNat_lt (by omega)
  have hm := maxRoom_iff hi
  simp only [bpushF, B.info, Option.bind_some, k1, k2] at e
  split at e
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨p1, p2⟩ := B.push hlt v
    have hle : capOf i ≤ κ := RoomOk.le ⟨hκ, i, hi, rfl⟩
    refine ⟨by omega, .inl rfl, ?_⟩
    have := h.writeL hb' (H' := (putS b (UInt64.ofNat l.length) v H).2) ⟨_, ⟨hκ, i, hi, rfl⟩, p1⟩ rfl (by rw [hr]; exact p2)
    rwa [show upd σ b.toNat (l ++ [v]) = upd (rel σ b.toNat) b.toNat (l ++ [v]) by funext c; unfold upd rel; split <;> rfl] at this
  · split at e
    · cases e
    rename_i hlt hrm
    have hi1 : i + 1 < nSizes := by omega
    simp only [growS, size_ok hi, Option.bind_some, hi1, ite_true, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨⟨a', H2⟩, ⟨⟨a1, H1⟩, ht, hmv⟩, e⟩ := e
    obtain ⟨L, F⟩ := h
    obtain ⟨g1, g2, H3, g3, g4, g5⟩ := grow_ok F hb' (by omega) hi1 hr ht
    rw [g3] at hmv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have s3 : upd (rel σ b.toNat) a1.toNat l a1.toNat = some (lay64.blk l) := by simp [upd]
    obtain ⟨-, j, hj, r3, -, B3⟩ := g4.info s3
    rw [← r3, g5] at B3
    have hcs := capOf_succ i; have hcp := capOf_pos i
    have hle : capOf (i + 1) ≤ κ := RoomOk.le ⟨hκ, _, hi1, rfl⟩
    obtain ⟨p1, p2⟩ := B3.push (by omega) v
    refine ⟨by omega, .inr g1, ?_⟩
    have := g4.writeL s3 (H' := (putS a1 (UInt64.ofNat l.length) v H3).2) ⟨_, ⟨hκ, _, hi1, rfl⟩, p1⟩ rfl (by rw [g5]; exact p2)
    rwa [upd_upd] at this

/-- **only two things stop a push**: the list has the largest size, or there is no memory -/
theorem push_fail (h : AHeap hb κ H σ) {b v : UInt64} {sp : Nat} (hb' : σ b.toNat = some (lay64.blk l)) {f : Fail} (e : bpushFF hb b v sp H = .error f) :
    f = .room ∨ (f = .cap ∧ l.length = κ) := by
  obtain ⟨hκ, i, hi, hr, hl, B⟩ := h.info hb'
  have hcl := capOf_lt hi
  have k1 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat (capOf i)).toNat = capOf i := toNat_ofNat_lt (by omega)
  have hm := maxRoom_iff hi
  simp only [bpushFF, B.info, ofO, Except.bind, k1, k2] at e
  split at e
  · cases e
  split at e
  · rename_i hlt hrm; cases e
    have hle : capOf i ≤ κ := RoomOk.le ⟨hκ, i, hi, rfl⟩
    exact .inr ⟨rfl, by omega⟩
  rename_i hlt hrm
  have hi1 : i + 1 < nSizes := by omega
  refine .inl ?_
  cases ht : takeF hb (i + 1) sp H with
  | error f' =>
    simp only [growF, size_ok hi, ofO, Except.bind, hi1, ite_true, ht, Except.map] at e
    cases e; exact h.take_fail hi1 ht
  | ok r =>
    obtain ⟨L, F⟩ := h
    obtain ⟨-, -, H3, g3, -, -⟩ := grow_ok F hb' (by omega) hi1 hr (a := r.1) (H' := r.2) (by rw [← takeF_ok, ht]; rfl)
    simp only [growF, size_ok hi, ofO, Except.bind, hi1, ite_true, ht, g3, Except.map] at e
    cases e

/-- a list of the largest size cannot grow -/
theorem push_cap (h : AHeap hb κ H σ) {b : UInt64} (hb' : σ b.toNat = some (lay64.blk l)) (hl : κ ≤ l.length) (v : UInt64) (sp : Nat) : bpushFF hb b v sp H = .error .cap := by
  obtain ⟨hκ, i, hi, hr, hl', B⟩ := h.info hb'
  have hcl := capOf_lt hi
  have k1 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat (capOf i)).toNat = capOf i := toNat_ofNat_lt (by omega)
  have hle : capOf i ≤ κ := RoomOk.le ⟨hκ, i, hi, rfl⟩
  simp only [bpushFF, B.info, ofO, Except.bind, k1, k2]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- **how much memory is enough**: a block for twice the numbers, and 24 bytes -/
theorem push_room (h : AHeap hb κ H σ) {b v : UInt64} {sp : Nat} (hb' : σ b.toNat = some (lay64.blk l)) (hl : l.length < κ) (h1 : H.top + 8 * (2 * l.length + 2) + 2000 ≤ sp) (h2 : sp < 2 ^ 62) :
    ∃ r, bpushF hb b v sp H = some r := by
  obtain ⟨hκ, i, hi, hr, hl', B⟩ := h.info hb'
  have hcl := capOf_lt hi
  have k1 : (UInt64.ofNat l.length).toNat = l.length := toNat_ofNat_lt (by omega)
  have k2 : (UInt64.ofNat (capOf i)).toNat = capOf i := toNat_ofNat_lt (by omega)
  have hm := maxRoom_iff hi
  simp only [bpushF, B.info, Option.bind_some, k1, k2]
  split
  · exact ⟨_, rfl⟩
  rename_i hlt
  have hi1 : i + 1 < nSizes := by rcases Nat.lt_or_ge (i + 1) nSizes with q | q
                                  · exact q
                                  · have := hm.2 (by omega); omega
  have hcs := capOf_succ i
  obtain ⟨⟨a, H1⟩, ht⟩ := h.room (i := i + 1) hi1 (by omega) h2
  obtain ⟨L, F⟩ := h
  obtain ⟨-, -, H3, g3, -, -⟩ := grow_ok F hb' (by omega) hi1 hr ht
  rw [ite_eq_right (by omega)]
  simp only [growS, size_ok hi, Option.bind_some, hi1, ite_true, ht, g3, Option.map_some]
  exact ⟨_, rfl⟩
end AHeap
end
end NanoMain
