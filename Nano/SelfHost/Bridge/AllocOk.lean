/- Nano/SelfHost/Bridge/AllocOk: the one interface of the allocator.  `FreeL hb κ H σ L`: the blocks in use are those of `σ`, the blocks `L i` are free and of size `i`, and
all lie apart.  `take_ok`: a block taken was in nobody's use, is empty, and nothing in use has changed.  `give_ok`: a block given back is free, and nothing
else has changed.  `take_room`: only a lack of room can stop `takeS`.  `write_ok`: a write into a block in use.  `start_ok`: the empty heap.  `AHeap`: the same without naming the free blocks; this is what the bridge uses. -/
import Nano.SelfHost.Bridge.SemX
import Nano.SelfHost.Bridge.HeapRel
namespace NanoMain
open Templates

/-- the list of free blocks of size `i` that the link `c` leads to -/
def Chain (hb i top : Nat) (m : Nat → Option UInt64) : Option UInt64 → List Nat → Prop
  | c, [] => c = some 0
  | c, a :: l => c = some (UInt64.ofNat (a - hb)) ∧ hb + 8 * nSizes ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * capOf i ≤ top - 8 ∧ m (a + 8) = some (UInt64.ofNat (capOf i)) ∧
      Chain hb i top m (m a) l

/-- the blocks in use without `a` -/
def rel (σ : AH) (a : Nat) : AH := fun x => if x = a then none else σ x

/-- `L` with another list for size `i` -/
def updL (L : Nat → List Nat) (i : Nat) (l : List Nat) : Nat → List Nat := fun j => if j = i then l else L j

/-- the heap with its free blocks -/
structure FreeL (hb κ : Nat) (H : Hp) (σ : AH) (L : Nat → List Nat) : Prop where
  heap : Blocks hb κ H σ
  low : 0 < hb ∧ hb % 8 = 0 ∧ hb + 8 * nSizes + 8 ≤ H.top
  hi : H.top < 2 ^ 62
  al : H.top % 8 = 0
  down : H.m (H.top - 8) = some (UInt64.ofNat (H.top - hb))
  used : ∀ a, (σ a).isSome → hb + 8 * nSizes ≤ a ∧ a + 16 + 8 * room H a ≤ H.top - 8
  chain : ∀ i, i < nSizes → Chain hb i H.top H.m (H.m (hb + 8 * i)) (L i)
  apart : ∀ a i b, (σ a).isSome → i < nSizes → b ∈ L i → ApartB H a b
  pw : ∀ i, i < nSizes → (L i).Pairwise (ApartB H)
  two : ∀ i j a b, i < nSizes → j < nSizes → i ≠ j → a ∈ L i → b ∈ L j → ApartB H a b

theorem chain_mem {hb i top : Nat} {m : Nat → Option UInt64} : ∀ {l : List Nat} {c : Option UInt64}, Chain hb i top m c l → ∀ a ∈ l,
    hb + 8 * nSizes ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * capOf i ≤ top - 8 ∧ m (a + 8) = some (UInt64.ofNat (capOf i))
  | [], _, _, _, h => by cases h
  | b :: l, _, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact chain_mem h.2.2.2.2.2 a ha

/-- links and rooms of the list unchanged, the top not lower: the list unchanged -/
theorem chain_frame {hb i top top' : Nat} {m m' : Nat → Option UInt64} (ht : top ≤ top') : ∀ {l : List Nat} {c : Option UInt64}, Chain hb i top m c l →
    (∀ a ∈ l, m' a = m a ∧ m' (a + 8) = m (a + 8)) → Chain hb i top' m' c l
  | [], _, h, _ => h
  | b :: l, _, h, hm => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have e := hm b (by simp)
    refine ⟨h1, h2, h3, by omega, by rw [e.2]; exact h5, ?_⟩
    rw [e.1]; exact chain_frame ht h6 fun a ha => hm a (by simp [ha])

theorem room_of {H : Hp} {a i : Nat} (hi : i < nSizes) (h : H.m (a + 8) = some (UInt64.ofNat (capOf i))) : room H a = capOf i := by
  have := capOf_lt hi
  simp only [room, h, Option.getD_some]; exact toNat_ofNat_lt (by omega)
theorem room_eq {H H' : Hp} {a : Nat} (h : H'.m (a + 8) = H.m (a + 8)) : room H' a = room H a := by unfold room; rw [h]
theorem ApartB.frame {H H' : Hp} {a b : Nat} (h : ApartB H a b) (ha : room H' a = room H a) (hb : room H' b = room H b) : ApartB H' a b := by
  unfold ApartB; rw [ha, hb]; exact h
theorem ApartB.symm {H : Hp} {a b : Nat} (h : ApartB H a b) : ApartB H b a := Or.symm h

section
variable {hb κ : Nat} {H H' : Hp} {σ : AH} {L : Nat → List Nat}
/-- what is known of a free block -/
theorem FreeL.free (h : FreeL hb κ H σ L) {i a : Nat} (hi : i < nSizes) (ha : a ∈ L i) :
    hb + 8 * nSizes ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * capOf i ≤ H.top - 8 ∧ room H a = capOf i := by
  obtain ⟨h1, h2, h3, h4⟩ := chain_mem (h.chain i hi) a ha; exact ⟨h1, h2, h3, room_of hi h4⟩

theorem FreeL.downOk (h : FreeL hb κ H σ L) : DownOk hb H := by
  have := h.low
  simp [DownOk, hread, show hb ≤ H.top - 8 by omega, show H.top - 8 < H.top by omega, h.down]
theorem FreeL.read_head (h : FreeL hb κ H σ L) {i : Nat} (hi : i < nSizes) : hread hb H (hb + 8 * i) = H.m (hb + 8 * i) := by
  have := h.low; simp [hread, show hb + 8 * i < H.top by omega]

/-- blocks in use after a change that spares them: the same blocks -/
theorem aheap_frame (hA : Blocks hb κ H σ) (ht : H.top ≤ H'.top)
    (hm : ∀ a x, (σ a).isSome → a ≤ x → x < a + 16 + 8 * room H a → H'.m x = H.m x) : Blocks hb κ H' σ := by
  have hR : ∀ a, (σ a).isSome → room H' a = room H a := fun a ha => room_eq (hm a _ ha (by omega) (by omega))
  refine ⟨fun a la ha => ?_, fun a b hab h1 h2 => (hA.2 a b hab h1 h2).frame (hR a h1) (hR b h2)⟩
  obtain ⟨h1, h2⟩ := hA.1 a la ha
  refine ⟨h1, blkAt_frame h2 ht fun x hx => ?_⟩
  simp only [InBuf, toNat_ofNat_lt h1] at hx
  exact hm a x (by simp [ha]) hx.1 hx.2

/-- one more block in use, apart from the others -/
theorem aheap_add (hA : Blocks hb κ H σ) {a : Nat} (ha : a < 2 ^ 64) (hB : BlkAt hb κ H (UInt64.ofNat a) .empty) (hap : ∀ b, (σ b).isSome → ApartB H b a) :
    Blocks hb κ H (upd σ a .empty) := by
  have e : ∀ b, (upd σ a .empty b).isSome → b ≠ a → (σ b).isSome := fun b h1 h2 => by simpa only [upd, h2, ite_false] using h1
  refine ⟨fun b lb hb' => ?_, fun b c hbc h1 h2 => ?_⟩
  · by_cases hc : b = a
    · subst hc; simp only [upd, ite_true, Option.some.injEq] at hb'; subst hb'; exact ⟨ha, hB⟩
    · exact hA.1 b lb (by simpa only [upd, hc, ite_false] using hb')
  · by_cases hc : b = a
    · rw [hc]; exact (hap c (e c h2 (by omega))).symm
    · by_cases hd : c = a
      · rw [hd]; exact hap b (e b h1 hc)
      · exact hA.2 b c hbc (e b h1 hc) (e c h2 hd)

theorem upd_some {a b : Nat} {x : Blk} (h : (upd σ a x b).isSome) : b = a ∨ (σ b).isSome := by
  by_cases e : b = a
  · exact .inl e
  · exact .inr (by simpa only [upd, e, ite_false] using h)

/-- **give**: block `b` was in use; it is free now, every other block in use is as before -/
theorem give_ok (h : FreeL hb κ H σ L) {b : UInt64} (hσ : (σ b.toNat).isSome) :
    ∃ H' i, giveS hb b H = some H' ∧ H'.top = H.top ∧ (∀ a, (σ a).isSome → room H' a = room H a) ∧ FreeL hb κ H' (rel σ b.toNat) (updL L i (b.toNat :: L i)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hσ
  have hB := (h.heap.1 _ x hx).2
  simp only [UInt64.ofNat_toNat] at hB
  obtain ⟨⟨-, i, hi, q⟩, hB⟩ := hB.at
  have hu := h.used _ hσ
  rw [q] at hB hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hB
  have hlow := h.low; have hhi := h.hi
  obtain ⟨d, hd⟩ : ∃ d, H.m (hb + 8 * i) = some d := by
    have := h.chain i hi; cases e : L i with
    | nil => rw [e] at this; exact ⟨0, this⟩
    | cons a l => rw [e] at this; exact ⟨_, this.1⟩
  have d1 := h.downOk
  have hc : hread hb H (b.toNat + 8) = some (UInt64.ofNat (capOf i)) := hread_of (by omega) (by omega) b8
  have hci := capOf_lt hi
  let H' : Hp := ⟨H.top, fun a => if a = hb + 8 * i then some (UInt64.ofNat (b.toNat - hb)) else if a = b.toNat then some d else H.m a⟩
  have hm : ∀ y, y ≠ hb + 8 * i → y ≠ b.toNat → H'.m y = H.m y := fun y h1 h2 => by simp only [H', h1, h2, ite_false]
  refine ⟨H', i, ?_, rfl, ?_⟩
  · simp only [giveS, d1, ite_true, Option.bind_some, hc, toNat_ofNat_lt (show capOf i < 2 ^ 64 by omega), size_ok hi, h.read_head hi, hd, Option.map_some, H']
  have ab : ∀ a, (σ a).isSome → a ≠ b.toNat → ApartB H a b.toNat := fun a ha hne => h.heap.2 a _ hne ha hσ
  have rU : ∀ a, (σ a).isSome → room H' a = room H a := fun a ha => room_eq (hm _ (by have := h.used a ha; omega) (by
    by_cases e : a = b.toNat
    · omega
    · have := ab a ha e; simp only [ApartB] at this; omega))
  have rL : ∀ j a, j < nSizes → a ∈ L j → room H' a = room H a := fun j a hj ha => room_eq (hm _ (by have := h.free hj ha; omega) (by
    have := h.apart _ j a hσ hj ha; simp only [ApartB] at this; omega))
  have hne : ∀ a, (rel σ b.toNat a).isSome → a ≠ b.toNat ∧ (σ a).isSome := by
    intro a ha; unfold rel at ha; split at ha
    · cases ha
    · exact ⟨by assumption, ha⟩
  have hsub : Blocks hb κ H (rel σ b.toNat) := by
    refine ⟨fun a la ha => h.heap.1 a la ?_, fun a c hac h1 h2 => h.heap.2 a c hac (hne a h1).2 (hne c h2).2⟩
    unfold rel at ha; split at ha
    · cases ha
    · exact ha
  have cf : ∀ j (l : List Nat), j < nSizes → (∀ a ∈ l, a ∈ L j) → ∀ a ∈ l, H'.m a = H.m a ∧ H'.m (a + 8) = H.m (a + 8) := fun j l hj hl a ha => by
    have m1 := h.free hj (hl a ha)
    have m2 := h.apart _ j a hσ hj (hl a ha); simp only [ApartB] at m2
    exact ⟨hm _ (by omega) (by omega), hm _ (by omega) (by omega)⟩
  have mL : ∀ j a, a ∈ updL L i (b.toNat :: L i) j → (j = i ∧ a = b.toNat) ∨ a ∈ L j := fun j a ha => by
    unfold updL at ha; split at ha
    · rename_i e; subst e; rcases List.mem_cons.1 ha with q | q
      · exact .inl ⟨rfl, q⟩
      · exact .inr q
    · exact .inr ha
  refine ⟨rU, aheap_frame hsub (Nat.le_refl _) fun a y ha h1 h2 => ?_, hlow, hhi, h.al, ?_, fun a ha => by rw [rU a (hne a ha).2]; exact h.used a (hne a ha).2,
    fun j hj => ?_, fun a j c ha hj hc => ?_, fun j hj => ?_, fun j k a c hj hk hjk ha hc => ?_⟩
  · obtain ⟨n1, n2⟩ := hne a ha
    have := h.used a n2
    have := ab a n2 n1; simp only [ApartB] at this
    exact hm _ (by omega) (by omega)
  · show H'.m (H.top - 8) = some (UInt64.ofNat (H.top - hb))
    exact (hm _ (by omega) (by omega)).trans h.down
  · by_cases e : j = i
    · subst e
      simp only [updL, ite_true]
      refine ⟨by simp only [H', ite_true], hu.1, b2, hu.2, (hm _ (by omega) (by omega)).trans b8, ?_⟩
      rw [show H'.m b.toNat = some d by simp only [H', show b.toNat ≠ hb + 8 * j by omega, ite_false, ite_true]]
      exact chain_frame (Nat.le_refl _) (hd ▸ h.chain j hj) (cf j _ hj fun _ q => q)
    · simp only [updL, e, ite_false]
      rw [hm (hb + 8 * j) (by omega) (by omega)]
      exact chain_frame (Nat.le_refl _) (h.chain j hj) (cf j _ hj fun _ q => q)
  · obtain ⟨n1, n2⟩ := hne a ha
    rcases mL j c hc with ⟨-, rfl⟩ | hc
    · exact (ab a n2 n1).frame (rU a n2) (rU _ hσ)
    · exact (h.apart a j c n2 hj hc).frame (rU a n2) (rL j c hj hc)
  · have old := (h.pw j hj).imp_of_mem fun ha hb q => ApartB.frame (H' := H') q (rL j _ hj ha) (rL j _ hj hb)
    unfold updL; split
    · rename_i e; subst e; exact List.pairwise_cons.2 ⟨fun a ha => (h.apart _ j a hσ hj ha).frame (rU _ hσ) (rL j a hj ha), old⟩
    · exact old
  · rcases mL j a ha with ⟨e1, rfl⟩ | ha <;> rcases mL k c hc with ⟨e2, rfl⟩ | hc
    · omega
    · exact (h.apart _ k c hσ hk hc).frame (rU _ hσ) (rL k c hk hc)
    · exact ((h.apart _ j a hσ hj ha).frame (rU _ hσ) (rL j a hj ha)).symm
    · exact (h.two j k a c hj hk hjk ha hc).frame (rL j a hj ha) (rL k c hk hc)

/-- **a new block at the top**: it was in nobody's use, is empty now, and every block in use is as before -/
theorem new_ok (h : FreeL hb κ H σ L) {i sp : Nat} (hi : i < nSizes) (hr : RoomOk κ (capOf i)) {a : UInt64} (ht : newS hb i sp H = some (a, H')) :
    σ a.toNat = none ∧ H.top ≤ H'.top ∧ H'.top + 8 ≤ sp ∧ (room H' a.toNat = capOf i ∧ ∀ b, (σ b).isSome → room H' b = room H b) ∧ FreeL hb κ H' (upd σ a.toNat .empty) L := by
  have hlow := h.low; have hhi := h.hi; have hal := h.al
  have hci := capOf_lt hi
  unfold newS at ht; split at ht
  · rename_i c
    simp only [Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, hH⟩ := ht
    have ht : H'.top = H.top + 8 * (capOf i + 2) := by rw [← hH]
    have hm : ∀ y, H'.m y = if y = H.top - 8 then some 0 else if y = H.top then some (UInt64.ofNat (capOf i)) else if y = H.top + 8 * (capOf i + 1) then
        some (UInt64.ofNat (H.top + 8 * (capOf i + 2) - hb)) else if y < H.top then H.m y else none := fun y => by rw [← hH]
    clear hH
    have hs : ∀ y, y < H.top - 8 → H'.m y = H.m y := fun y hy => by
      rw [hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have ea : (UInt64.ofNat (H.top - 8)).toNat = H.top - 8 := toNat_ofNat_lt (by omega)
    rw [ea]
    have m1 : H'.m (H.top - 8 + 8) = some (UInt64.ofNat (capOf i)) := by
      rw [show H.top - 8 + 8 = H.top by omega, hm, ite_eq_right (by omega), ite_eq_left rfl]
    have rN := room_of hi m1
    have rU : ∀ a, (σ a).isSome → room H' a = room H a := fun a ha => room_eq (hs _ (by have := h.used a ha; omega))
    have rL : ∀ j a, j < nSizes → a ∈ L j → room H' a = room H a := fun j a hj ha => room_eq (hs _ (by have := h.free hj ha; omega))
    refine ⟨?_, by omega, by omega, ⟨rN, rU⟩, aheap_add (aheap_frame h.heap (by omega) fun a y ha h1 h2 => hs _ (by have := h.used a ha; omega)) (by omega) ⟨_, hr, ?_⟩ fun b hb' => .inl ?_,
      ⟨hlow.1, hlow.2.1, by omega⟩, by omega, by omega, ?_, fun b hb' => ?_, fun j hj => ?_, fun b j d hb' hj hd => ?_, fun j hj => (h.pw j hj).imp_of_mem fun ha hb q =>
        q.frame (rL j _ hj ha) (rL j _ hj hb), fun j k b d hj hk hjk hb' hd => (h.two j k b d hj hk hjk hb' hd).frame (rL j b hj hb') (rL k d hk hd)⟩
    · cases e : σ (H.top - 8) with
      | none => rfl
      | some x => have := h.used (H.top - 8) (by simp [e]); omega
    · unfold BlkR; rw [ea]
      exact ⟨by omega, by omega, by omega, by omega, Nat.zero_le _, by omega, by rw [hm, ite_eq_left rfl]; rfl, m1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [rU b hb']; exact (h.used b hb').2
    · rw [ht, hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rcases upd_some hb' with rfl | hb'
      · rw [rN]; omega
      · rw [rU b hb']; have := h.used b hb'; omega
    · rw [hs _ (by omega)]
      exact chain_frame (by omega) (h.chain j hj) fun d hd => by have := h.free hj hd; exact ⟨hs _ (by omega), hs _ (by omega)⟩
    · rcases upd_some hb' with rfl | hb'
      · refine .inr ?_; rw [rL j d hj hd]; have := h.free hj hd; omega
      · exact (h.apart b j d hb' hj hd).frame (rU b hb') (rL j d hj hd)
  · cases ht

/-- **take**: the block was in nobody's use, is empty now, and every block in use is as before -/
theorem take_ok (h : FreeL hb κ H σ L) {i sp : Nat} (hi : i < nSizes) (hr : RoomOk κ (capOf i)) {a : UInt64} (ht : takeS hb i sp H = some (a, H')) :
    σ a.toNat = none ∧ H.top ≤ H'.top ∧ H'.top + 8 ≤ sp ∧ (room H' a.toNat = capOf i ∧ ∀ b, (σ b).isSome → room H' b = room H b) ∧ FreeL hb κ H' (upd σ a.toNat .empty) (updL L i (L i).tail) := by
  have hlow := h.low; have hhi := h.hi; have hal := h.al
  have hci := capOf_lt hi
  have d1 := h.downOk
  have hc := h.chain i hi
  simp only [takeS, d1, ite_true, h.read_head hi] at ht
  cases eL : L i with
  | nil =>
    rw [eL] at hc; simp only [Chain] at hc
    simp only [hc, Option.bind_some, ite_true] at ht
    have e : updL L i ([] : List Nat).tail = L := by funext j; unfold updL; split
                                                     · rename_i e; rw [e, eL]; rfl
                                                     · rfl
    rw [e]; exact new_ok h hi hr ht
  | cons b l =>
    rw [eL] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have hb1 : b ∈ L i := by rw [eL]; simp
    have hbl : ∀ c, c ∈ l → c ∈ L i := fun c hc => by rw [eL]; simp [hc]
    have e : (UInt64.ofNat (b - hb)).toNat = b - hb := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (b - hb) ≠ 0 := fun h0 => by rw [h0] at e; simp at e; unfold nSizes at c2; omega
    simp only [c1, Option.bind_some, hn, ite_false, e, show hb + (b - hb) = b by omega] at ht
    split at ht
    · rename_i hsp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ht
      obtain ⟨n, hn', rfl, hH⟩ := ht
      have hmb : H.m b = some n := by simpa only [hread, show hb ≤ b ∧ b < H.top by omega, and_self, ite_true] using hn'
      have ht : H'.top = H.top := by rw [← hH]
      have hm : ∀ y, y ≠ b → y ≠ hb + 8 * i → H'.m y = H.m y := fun y h1 h2 => by rw [← hH]; simp only [h1, h2, ite_false]
      have mb : H'.m b = some 0 := by rw [← hH]; simp only [ite_true]
      have mi : H'.m (hb + 8 * i) = some n := by rw [← hH]; simp only [show hb + 8 * i ≠ b by omega, ite_false, ite_true]
      clear hH
      have ea : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt (by omega)
      rw [ea]
      have kb := room_of hi c5
      have rB : room H' b = room H b := room_eq (hm _ (by omega) (by omega))
      have hap : ∀ x, (σ x).isSome → ApartB H x b := fun x hx => h.apart x i b hx hi hb1
      have rU : ∀ x, (σ x).isSome → room H' x = room H x := fun x hx => room_eq (hm _ (by have := hap x hx; simp only [ApartB] at this; omega) (by have := h.used x hx; omega))
      -- the other free blocks
      have ot : ∀ j c, j < nSizes → c ∈ updL L i l j → c ∈ L j ∧ ApartB H b c := fun j c hj hc => by
        unfold updL at hc; split at hc
        · rename_i e; subst e; have := h.pw j hj; rw [eL] at this; exact ⟨hbl c hc, (List.pairwise_cons.1 this).1 c hc⟩
        · rename_i e; exact ⟨hc, h.two i j b c hi hj (fun q => e q.symm) hb1 hc⟩
      have rL : ∀ j c, j < nSizes → c ∈ updL L i l j → room H' c = room H c := fun j c hj hc => by
        obtain ⟨q1, q2⟩ := ot j c hj hc
        exact room_eq (hm _ (by simp only [ApartB] at q2; omega) (by have := h.free hj q1; omega))
      have cf : ∀ j (l' : List Nat), j < nSizes → (∀ c ∈ l', c ∈ updL L i l j) → ∀ c ∈ l', H'.m c = H.m c ∧ H'.m (c + 8) = H.m (c + 8) := fun j l' hj hl c hc => by
        obtain ⟨q1, q2⟩ := ot j c hj (hl c hc)
        have m1 := h.free hj q1; simp only [ApartB] at q2
        exact ⟨hm _ (by omega) (by omega), hm _ (by omega) (by omega)⟩
      refine ⟨?_, by omega, by omega, ⟨rB.trans kb, rU⟩, aheap_add (aheap_frame h.heap (by omega) fun x y hx h1 h2 => ?_) (by omega) ⟨_, hr, ?_⟩ fun x hx => (hap x hx).frame (rU x hx) rB,
        ⟨hlow.1, hlow.2.1, by omega⟩, by omega, by omega, ?_, fun x hx => ?_, fun j hj => ?_, fun x j c hx hj hc => ?_, fun j hj => ?_, fun j k x c hj hk hjk hx hc => ?_⟩
      · cases e : σ b with
        | none => rfl
        | some x => have := hap b (by simp [e]); simp only [ApartB] at this; omega
      · have m1 := h.used x hx; have m2 := hap x hx; simp only [ApartB] at m2
        exact hm _ (by omega) (by omega)
      · unfold BlkR; rw [ea]
        exact ⟨by omega, by omega, by omega, by omega, Nat.zero_le _, by omega, mb, (hm _ (by omega) (by omega)).trans c5, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · rw [ht, hm _ (by omega) (by omega)]; exact h.down
      · rcases upd_some hx with rfl | hx
        · rw [rB, kb]; omega
        · rw [rU x hx]; have := h.used x hx; omega
      · by_cases q : j = i
        · subst q; rw [mi, ← hmb]
          have : updL L j (b :: l).tail j = l := by simp [updL]
          rw [this]; exact chain_frame (by omega) c6 (cf j l hj fun c hc => by simp [updL, hc])
        · rw [hm _ (by omega) (by omega)]
          have : updL L i (b :: l).tail j = L j := by simp [updL, q]
          rw [this]; exact chain_frame (by omega) (h.chain j hj) (cf j _ hj fun c hc => by simp [updL, q, hc])
      · obtain ⟨q1, q2⟩ := ot j c hj hc
        rcases upd_some hx with rfl | hx
        · exact q2.frame rB (rL j c hj hc)
        · exact (h.apart x j c hx hj q1).frame (rU x hx) (rL j c hj hc)
      · have old : (updL L i l j).Pairwise (ApartB H) := by
          unfold updL; split
          · rename_i e; subst e; have := h.pw j hj; rw [eL] at this; exact (List.pairwise_cons.1 this).2
          · exact h.pw j hj
        exact old.imp_of_mem fun ha hb q => q.frame (rL j _ hj ha) (rL j _ hj hb)
      · exact (h.two j k x c hj hk hjk (ot j x hj hx).1 (ot k c hk hc).1).frame (rL j x hj hx) (rL k c hk hc)
    · cases ht

/-- only a lack of room stops `takeS` -/
theorem take_room (h : FreeL hb κ H σ L) {i sp : Nat} (hi : i < nSizes) (h1 : H.top + 8 * (capOf i + 2) + 2000 ≤ sp) (h2 : sp < 2 ^ 62) :
    ∃ r, takeS hb i sp H = some r := by
  have hlow := h.low; have hhi := h.hi
  have d1 := h.downOk
  have hc := h.chain i hi
  simp only [takeS, d1, ite_true, h.read_head hi]
  cases eL : L i with
  | nil => rw [eL] at hc; simp only [Chain] at hc; simp only [hc, Option.bind_some, ite_true, newS]; exact ⟨_, ite_eq_left ⟨h1, h2⟩⟩
  | cons a l =>
    rw [eL] at hc; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have e : (UInt64.ofNat (a - hb)).toNat = a - hb := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (a - hb) ≠ 0 := fun h0 => by rw [h0] at e; simp at e; unfold nSizes at c2; omega
    obtain ⟨n, hn'⟩ : ∃ n, H.m a = some n := by
      cases l with
      | nil => exact ⟨0, c6⟩
      | cons => exact ⟨_, c6.1⟩
    have hr : hread hb H a = some n := hread_of (by omega) (by omega) hn'
    simp only [c1, Option.bind_some, hn, ite_false, e, show hb + (a - hb) = a by omega, show H.top + 8 ≤ sp by omega, ite_true, hr, Option.map_some]
    exact ⟨_, rfl⟩

/-- **a write into a block in use** (BPUSH, BSET) leaves the free blocks as they are -/
theorem write_ok (h : FreeL hb κ H σ L) {a : Nat} {x x' : Blk} (ha : σ a = some x) (hB : BlkAt hb κ H' (UInt64.ofNat a) x') (ht : H'.top = H.top)
    (hm : ∀ y, ¬ WrBuf (room H a) (UInt64.ofNat a) y → H'.m y = H.m y) : FreeL hb κ H' (upd σ a x') L := by
  have ha' : (σ a).isSome := by simp [ha]
  have ea : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt (h.heap.1 a x ha).1
  have hu := h.used a ha'
  have hlow := h.low
  have e : ∀ b, (upd σ a x' b).isSome → (σ b).isSome := fun b h1 => (upd_some h1).elim (fun q => q ▸ ha') id
  have rU : ∀ b, (σ b).isSome → room H' b = room H b := fun b hb' => room_eq (hm _ (by
    simp only [WrBuf, InBuf, ea]
    by_cases q : b = a
    · omega
    · have := h.heap.2 b a q hb' ha'; simp only [ApartB] at this; omega))
  have rL : ∀ j c, j < nSizes → c ∈ L j → room H' c = room H c := fun j c hj hc => room_eq (hm _ (by
    have := h.apart a j c ha' hj hc; simp only [ApartB] at this; simp only [WrBuf, InBuf, ea]; omega))
  refine ⟨aheap_update h.heap ha hB ht hm, ht ▸ h.low, ht ▸ h.hi, ht ▸ h.al, ?_, fun b hb' => by rw [ht, rU b (e b hb')]; exact h.used b (e b hb'), fun j hj => ?_,
    fun b j c hb' hj hc => (h.apart b j c (e b hb') hj hc).frame (rU b (e b hb')) (rL j c hj hc),
    fun j hj => (h.pw j hj).imp_of_mem fun ha hb q => q.frame (rL j _ hj ha) (rL j _ hj hb),
    fun j k b c hj hk hjk hb' hc => (h.two j k b c hj hk hjk hb' hc).frame (rL j b hj hb') (rL k c hk hc)⟩
  · rw [ht, hm _ (by simp only [WrBuf, InBuf, ea]; omega)]; exact h.down
  · rw [hm _ (by simp only [WrBuf, InBuf, ea]; omega)]
    refine chain_frame (by omega) (h.chain j hj) fun c hc => ?_
    have m1 := h.apart a j c ha' hj hc
    simp only [ApartB] at m1
    exact ⟨hm _ (by simp only [WrBuf, InBuf, ea]; omega), hm _ (by simp only [WrBuf, InBuf, ea]; omega)⟩
end

/-- **the start**: every list of free blocks is empty, and there is no block -/
theorem start_ok {hb κ : Nat} (h1 : 0 < hb) (h2 : hb + 8 * nSizes + 8 < 2 ^ 62) (h4 : hb % 8 = 0) : FreeL hb κ (startH hb) (fun _ => none) (fun _ => []) := by
  refine ⟨⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, ⟨h1, h4, Nat.le_refl _⟩, h2, by simp only [startH]; omega, ?_, fun _ h => (by cases h), fun i hi => ?_,
    fun _ _ _ h => (by cases h), fun _ _ => List.Pairwise.nil, fun _ _ _ _ _ _ _ h => (by cases h)⟩
  · simp only [startH, show hb + 8 * nSizes + 8 - 8 = hb + 8 * nSizes by omega, ite_true, show hb + 8 * nSizes + 8 - hb = 8 * nSizes + 8 by omega]
  · simp only [Chain, startH]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-! ## the interface without the lists -/
/-- **the heap relation of the bridge**: the blocks in use are those of `σ`, and the heap's lists hold free blocks only -/
def AHeap (hb κ : Nat) (H : Hp) (σ : AH) : Prop := ∃ L, FreeL hb κ H σ L

/-- a new list's block is one of nano's blocks -/
def IniOk (κ : Nat) : Prop := RoomOk κ (capOf iniSize)
theorem IniOk.eq {κ : Nat} (h : IniOk κ) : κ = maxRoom := h.1
theorem ini_lt : iniSize < nSizes := by decide
/-- nano's largest list -/
theorem ini_C : IniOk 268435456 := ⟨rfl, 0, by decide, rfl⟩

namespace AHeap
variable {hb κ : Nat} {H H' : Hp} {σ : AH}

/-- the block of an address in use -/
theorem blk (h : AHeap hb κ H σ) {a : UInt64} {b : Blk} (ha : σ a.toNat = some b) : BlkAt hb κ H a b := by
  obtain ⟨_, h⟩ := h; have := (h.heap.1 _ _ ha).2; rwa [UInt64.ofNat_toNat] at this
/-- .. if it is a list's -/
theorem buf (h : AHeap hb κ H σ) {a : UInt64} {x : List UInt64} (ha : σ a.toNat = some (lay64.blk x)) : BufAt hb κ H a x := h.blk ha

theorem top (h : AHeap hb κ H σ) : H.top % 8 = 0 ∧ hb ≤ H.top := by obtain ⟨_, h⟩ := h; have := h.low; exact ⟨h.al, by omega⟩

theorem write (h : AHeap hb κ H σ) {a : UInt64} {x x' : Blk} (ha : σ a.toNat = some x) (hB : BlkAt hb κ H' a x') (ht : H'.top = H.top)
    (hm : ∀ y, ¬ WrBuf (room H a.toNat) a y → H'.m y = H.m y) : AHeap hb κ H' (upd σ a.toNat x') := by
  obtain ⟨L, h⟩ := h; exact ⟨L, write_ok h ha (by rwa [UInt64.ofNat_toNat]) ht (by rwa [UInt64.ofNat_toNat])⟩
/-- .. where a list becomes another one -/
theorem writeL (h : AHeap hb κ H σ) {a : UInt64} {x x' : List UInt64} (ha : σ a.toNat = some (lay64.blk x)) (hB : BufAt hb κ H' a x') (ht : H'.top = H.top)
    (hm : ∀ y, ¬ WrBuf (room H a.toNat) a y → H'.m y = H.m y) : AHeap hb κ H' (upd σ a.toNat x') := h.write ha hB ht hm

theorem take (h : AHeap hb κ H σ) {i sp : Nat} (hi : i < nSizes) (hr : RoomOk κ (capOf i)) {a : UInt64} (ht : takeS hb i sp H = some (a, H')) :
    σ a.toNat = none ∧ AHeap hb κ H' (upd σ a.toNat .empty) := by
  obtain ⟨_, h⟩ := h; obtain ⟨h1, -, -, -, h2⟩ := take_ok h hi hr ht; exact ⟨h1, _, h2⟩

theorem give (h : AHeap hb κ H σ) {b : UInt64} (hσ : (σ b.toNat).isSome) : ∃ H', giveS hb b H = some H' ∧ AHeap hb κ H' (rel σ b.toNat) := by
  obtain ⟨_, h⟩ := h; obtain ⟨H', _, h1, -, -, h2⟩ := give_ok h hσ; exact ⟨H', h1, _, h2⟩

theorem room (h : AHeap hb κ H σ) {i sp : Nat} (hi : i < nSizes) (h1 : H.top + 8 * (capOf i + 2) + 2000 ≤ sp) (h2 : sp < 2 ^ 62) : ∃ r, takeS hb i sp H = some r := by
  obtain ⟨_, h⟩ := h; exact take_room h hi h1 h2

/-- the lists are never found broken: `bnew` stops for lack of room only -/
theorem take_fail (h : AHeap hb κ H σ) {i sp : Nat} (hi : i < nSizes) {f : Fail} (e : takeF hb i sp H = .error f) : f = .room := by
  obtain ⟨L, h⟩ := h
  have hc := h.chain i hi; have hlow := h.low; have hhi := h.hi
  have d1 := h.downOk
  have last : ∀ {o : Option (UInt64 × Hp)}, ofO Fail.room o = .error f → f = .room := fun {o} e => by cases o <;> cases e; rfl
  simp only [takeF, d1, ite_true, h.read_head hi, ofO, Except.bind] at e
  cases eL : L i with
  | nil => rw [eL] at hc; simp only [Chain] at hc; simp only [hc, ite_true] at e; exact last e
  | cons a l =>
    rw [eL] at hc; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have e' : (UInt64.ofNat (a - hb)).toNat = a - hb := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (a - hb) ≠ 0 := fun h0 => by rw [h0] at e'; simp at e'; unfold nSizes at c2; omega
    obtain ⟨n, hn'⟩ : ∃ n, H.m a = some n := by
      cases l with
      | nil => exact ⟨0, c6⟩
      | cons => exact ⟨_, c6.1⟩
    have hr : hread hb H a = some n := hread_of (by omega) (by omega) hn'
    simp only [c1, hn, ite_false, e', show hb + (a - hb) = a by omega, hr] at e
    exact last e

theorem start (h1 : 0 < hb) (h2 : hb + 8 * nSizes + 8 < 2 ^ 62) (h4 : hb % 8 = 0) : AHeap hb κ (startH hb) (fun _ => none) := ⟨_, start_ok h1 h2 h4⟩
end AHeap

/-! ## the assumptions can be met: take, write, give back, take again; blocks of size 0, the heap from byte 16 on -/
/-- block a holds [7] -/
def exW (a : Nat) (H : Hp) : Hp := ⟨H.top, fun y => if y = a then some 1 else if y = a + 16 then some 7 else H.m y⟩

/-- the run itself: the block at 232 is taken, given back and taken again; the top stays -/
theorem ex_eval : ((takeS 16 0 4096 (startH 16)).bind fun r => (giveS 16 r.1 (exW r.1.toNat r.2)).bind fun H3 => (takeS 16 0 4096 H3).map fun q =>
    (r.1, r.2.top, r.2.m 240, q.1, q.2.top)) = some (232, 288, some 4, 232, 288) := by decide +kernel

/-- every theorem of the interface used once, on concrete heaps: the block that was given back is the one taken next, it is empty, and the top stays -/
theorem ex_run : ∃ H1 H3 H4, takeS 16 0 4096 (startH 16) = some (232, H1) ∧ giveS 16 232 (exW 232 H1) = some H3 ∧ takeS 16 0 4096 H3 = some (232, H4) ∧ H4.top = H1.top ∧
    AHeap 16 maxRoom (exW 232 H1) (upd (upd (fun _ => none) 232 .empty) 232 (lay64.blk [7])) ∧ AHeap 16 maxRoom H4 (upd (rel (upd (upd (fun _ => none) 232 .empty) 232 (lay64.blk [7])) 232) 232 .empty) := by
  have hr : RoomOk maxRoom (capOf 0) := ⟨rfl, 0, by decide, rfl⟩
  have s0 : AHeap 16 maxRoom (startH 16) (fun _ => none) := AHeap.start (by decide) (by decide) (by decide)
  have E := ex_eval
  obtain ⟨⟨a, H1⟩, t1, E⟩ := Option.bind_eq_some_iff.1 E
  obtain ⟨H3, g, E⟩ := Option.bind_eq_some_iff.1 E
  obtain ⟨⟨c, H4⟩, t2, E⟩ := Option.map_eq_some_iff.1 E
  simp only [Prod.mk.injEq] at E
  obtain ⟨rfl, tp, m1, rfl, tp4⟩ := E
  obtain ⟨-, f1⟩ := s0.take (by decide) hr t1
  have hrm : NanoMain.room H1 (232 : UInt64).toNat = 4 := by show NanoMain.room H1 232 = 4; simp [NanoMain.room, m1]
  have f2 : AHeap 16 maxRoom (exW 232 H1) (upd (upd (fun _ => none) 232 .empty) 232 (lay64.blk [7])) := by
    refine f1.write (a := 232) (x := .empty) (by simp [upd]) ⟨4, hr, by decide, by decide, ?_, by decide, by decide, by decide, rfl, ?_, ?_⟩ rfl ?_
    · show 232 + 16 + 8 * 4 ≤ H1.top; omega
    · exact m1
    · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl
    · intro y hy; rw [hrm] at hy; simp only [WrBuf, InBuf, show (232 : UInt64).toNat = 232 from rfl] at hy
      simp only [exW, show y ≠ 232 by omega, show y ≠ 232 + 16 by omega, ite_false]
  obtain ⟨H3', g', f3⟩ := f2.give (b := 232) (by simp [upd])
  have : H3' = H3 := Option.some.inj (g'.symm.trans g)
  subst this
  exact ⟨H1, H3', H4, t1, g', t2, tp4.trans tp.symm, f2, (f3.take (by decide) hr t2).2⟩
end NanoMain
