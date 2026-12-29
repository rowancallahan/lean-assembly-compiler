/- Nano/SelfHost/Bridge/AllocOk: the one interface of the allocator.  `FreeL hb κ H σ l`: the blocks in use are those of `σ`, the blocks `l` are free, and
all lie apart.  `take_ok`: a block taken was in nobody's use, is empty, and nothing in use has changed.  `give_ok`: a block given back is free, and nothing
else has changed.  `take_room`: only a lack of room can stop `takeS`.  `write_ok`: a write into a block in use.  `start_ok`: the empty heap.  `AHeap`: the same without naming the free blocks; this is what the bridge uses. -/
import Nano.SelfHost.Bridge.SemX
import Nano.SelfHost.Bridge.HeapRel
namespace NanoMain
open Templates

/-- two blocks lie apart -/
def ApartB (κ a b : Nat) : Prop := a + 16 + 8 * κ ≤ b ∨ b + 16 + 8 * κ ≤ a

/-- the list of free blocks that the link `c` leads to -/
def Chain (hb κ top : Nat) (m : Nat → Option UInt64) : Option UInt64 → List Nat → Prop
  | c, [] => c = some 0
  | c, a :: l => c = some (UInt64.ofNat (top - a)) ∧ hb ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * κ ≤ top - 8 ∧ m (a + 8) = some (UInt64.ofNat κ) ∧
      Chain hb κ top m (m a) l

/-- the blocks in use without `a` -/
def rel (σ : AH) (a : Nat) : AH := fun x => if x = a then none else σ x

/-- the heap with its free blocks -/
structure FreeL (hb κ : Nat) (H : Hp) (σ : AH) (l : List Nat) : Prop where
  heap : Blocks hb κ H σ
  low : 0 < hb ∧ hb + 8 ≤ H.top
  hi : H.top < 2 ^ 62
  cap : κ < 2 ^ 40
  al : H.top % 8 = 0
  used : ∀ a, (σ a).isSome → a + 16 + 8 * κ ≤ H.top - 8
  chain : Chain hb κ H.top H.m (H.m (H.top - 8)) l
  apart : ∀ a b, (σ a).isSome → b ∈ l → ApartB κ a b
  pw : l.Pairwise (ApartB κ)

theorem chain_mem {hb κ top : Nat} {m : Nat → Option UInt64} : ∀ {l : List Nat} {c : Option UInt64}, Chain hb κ top m c l → ∀ a ∈ l,
    hb ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * κ ≤ top - 8
  | [], _, _, _, h => by cases h
  | b :: l, _, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact chain_mem h.2.2.2.2.2 a ha

/-- links and capacities of the list unchanged: the list unchanged -/
theorem chain_frame {hb κ top : Nat} {m m' : Nat → Option UInt64} : ∀ {l : List Nat} {c : Option UInt64}, Chain hb κ top m c l →
    (∀ a ∈ l, m' a = m a ∧ m' (a + 8) = m (a + 8)) → Chain hb κ top m' c l
  | [], _, h, _ => h
  | b :: l, _, h, hm => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have e := hm b (by simp)
    refine ⟨h1, h2, h3, h4, by rw [e.2]; exact h5, ?_⟩
    rw [e.1]; exact chain_frame h6 fun a ha => hm a (by simp [ha])

section
variable {hb κ : Nat} {H H' : Hp} {σ : AH} {l : List Nat}

theorem FreeL.head (h : FreeL hb κ H σ l) : hread hb H (H.top - 8) = H.m (H.top - 8) := by
  have := h.low; simp [hread, show hb ≤ H.top - 8 by omega, show H.top - 8 < H.top by omega]

/-- blocks in use after a change that spares them: the same blocks -/
theorem aheap_frame (hA : Blocks hb κ H σ) (ht : H.top ≤ H'.top)
    (hm : ∀ a x, (σ a).isSome → a ≤ x → x < a + 16 + 8 * κ → H'.m x = H.m x) : Blocks hb κ H' σ := by
  refine ⟨fun a la ha => ?_, hA.2⟩
  obtain ⟨h1, h2⟩ := hA.1 a la ha
  refine ⟨h1, bufAt_frame h2 ht fun x hx => ?_⟩
  simp only [InBuf, toNat_ofNat_lt h1] at hx
  exact hm a x (by simp [ha]) hx.1 hx.2

/-- **give**: block `a` was in use; it is free now, every other block in use is as before -/
theorem give_ok (h : FreeL hb κ H σ l) {b : UInt64} (hσ : (σ b.toNat).isSome) :
    ∃ H', giveS hb b H = some H' ∧ H'.top = H.top ∧ FreeL hb κ H' (rel σ b.toNat) (b.toNat :: l) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hσ
  have hB := (h.heap.1 _ x hx).2
  simp only [UInt64.ofNat_toNat] at hB
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hB
  have hu := h.used _ hσ
  have hlow := h.low
  obtain ⟨d, hd⟩ : ∃ d, H.m (H.top - 8) = some d := by
    have := h.chain; cases l with
    | nil => exact ⟨0, this⟩
    | cons a l => exact ⟨_, this.1⟩
  refine ⟨⟨H.top, fun a => if a = H.top - 8 then some (UInt64.ofNat (H.top - b.toNat)) else if a = b.toNat then some d else H.m a⟩,
    by simp only [giveS, h.head, hd, Option.map_some], rfl, ?_⟩
  have hne : ∀ a, (rel σ b.toNat a).isSome → a ≠ b.toNat ∧ (σ a).isSome := by
    intro a ha; unfold rel at ha; split at ha
    · cases ha
    · exact ⟨by assumption, ha⟩
  have hsub : Blocks hb κ H (rel σ b.toNat) := by
    refine ⟨fun a la ha => h.heap.1 a la ?_, fun a c hac h1 h2 => h.heap.2 a c hac (hne a h1).2 (hne c h2).2⟩
    unfold rel at ha; split at ha
    · cases ha
    · exact ha
  refine ⟨aheap_frame hsub (Nat.le_refl _) fun a y ha h1 h2 => ?_, hlow, h.hi, h.cap, h.al, fun a ha => h.used a (hne a ha).2, ?_, fun a c ha hc => ?_, ?_⟩
  · obtain ⟨n1, n2⟩ := hne a ha
    have := h.used a n2
    have := h.heap.2 a b.toNat n1 n2 hσ
    simp only [show y ≠ H.top - 8 by omega, show y ≠ b.toNat by omega, ite_false]
  · refine ⟨by simp only [ite_true], b1, b2, hu, ?_, ?_⟩
    · simp only [show b.toNat + 8 ≠ H.top - 8 by omega, show b.toNat + 8 ≠ b.toNat by omega, ite_false]; exact b8
    · simp only [show b.toNat ≠ H.top - 8 by omega, ite_false, ite_true]
      refine chain_frame (hd ▸ h.chain) fun a ha => ?_
      have m1 := chain_mem h.chain a ha
      have m2 := h.apart _ a hσ ha
      simp only [ApartB] at m2
      exact ⟨by simp only [show a ≠ H.top - 8 by omega, show a ≠ b.toNat by omega, ite_false],
        by simp only [show a + 8 ≠ H.top - 8 by omega, show a + 8 ≠ b.toNat by omega, ite_false]⟩
  · obtain ⟨n1, n2⟩ := hne a ha
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.heap.2 a _ n1 n2 hσ
    · exact h.apart a c n2 hc
  · exact List.pairwise_cons.2 ⟨fun a ha => h.apart _ a hσ ha, h.pw⟩

/-- only a lack of room stops `takeS` -/
theorem take_room (h : FreeL hb κ H σ l) {sp : Nat} (h1 : H.top + 8 * (κ + 2) + 8 ≤ sp) (h2 : sp < 2 ^ 62) :
    ∃ r, takeS hb κ sp H = some r := by
  have hc := h.chain
  have hlow := h.low
  have hhi := h.hi
  cases l with
  | nil => simp only [Chain] at hc; exact ⟨_, by simp only [takeS, h.head, hc, Option.bind_some, ite_true]; rw [ite_eq_left ⟨h1, h2, h.cap⟩]⟩
  | cons a l =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have e : (UInt64.ofNat (H.top - a)).toNat = H.top - a := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (H.top - a) ≠ 0 := fun h0 => by rw [h0] at e; simp at e; omega
    obtain ⟨n, hn'⟩ : ∃ n, H.m a = some n := by
      cases l with
      | nil => exact ⟨0, c6⟩
      | cons => exact ⟨_, c6.1⟩
    have hr : hread hb H a = some n := hread_of c2 (by omega) hn'
    exact ⟨_, by simp only [takeS, h.head, c1, Option.bind_some, hn, ite_false, e, show H.top + 8 ≤ sp by omega, ite_true,
      show H.top - (H.top - a) = a by omega, hr, Option.map_some]; rfl⟩

/-- one more block in use, apart from the others -/
theorem aheap_add (hA : Blocks hb κ H σ) {a : UInt64} (hB : BufAt hb κ H a []) (hap : ∀ b, (σ b).isSome → ApartB κ b a.toNat) :
    Blocks hb κ H (upd σ a.toNat []) := by
  have e : ∀ b, (upd σ a.toNat [] b).isSome → b ≠ a.toNat → (σ b).isSome := fun b h1 h2 => by simpa only [upd, h2, ite_false] using h1
  refine ⟨fun b lb hb' => ?_, fun b c hbc h1 h2 => ?_⟩
  · by_cases hc : b = a.toNat
    · subst hc; simp only [upd, ite_true, Option.some.injEq] at hb'; subst hb'; exact ⟨a.toNat_lt, by simpa using hB⟩
    · exact hA.1 b lb (by simpa only [upd, hc, ite_false] using hb')
  · by_cases hc : b = a.toNat
    · have := hap c (e c h2 (by omega)); simp only [ApartB] at this; omega
    · by_cases hd : c = a.toNat
      · have := hap b (e b h1 hc); simp only [ApartB] at this; omega
      · exact hA.2 b c hbc (e b h1 hc) (e c h2 hd)

/-- **take**: the block was in nobody's use, is empty now, and every block in use is as before -/
theorem take_ok (h : FreeL hb κ H σ l) {sp : Nat} {a : UInt64} (ht : takeS hb κ sp H = some (a, H')) :
    σ a.toNat = none ∧ H.top ≤ H'.top ∧ H'.top + 8 ≤ sp ∧ FreeL hb κ H' (upd σ a.toNat []) l.tail := by
  have hc := h.chain
  have hlow := h.low
  have hhi := h.hi
  have hal := h.al
  have upE : ∀ b, (upd σ a.toNat [] b).isSome → b = a.toNat ∨ (σ b).isSome := fun b h1 => by
    by_cases hb' : b = a.toNat
    · exact .inl hb'
    · exact .inr (by simpa only [upd, hb', ite_false] using h1)
  cases l with
  | nil =>
    simp only [Chain] at hc
    simp only [takeS, h.head, hc, Option.bind_some, ite_true] at ht
    split at ht
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have ea : (UInt64.ofNat (H.top - 8)).toNat = H.top - 8 := toNat_ofNat_lt (by omega)
      rw [ea] at upE ⊢
      have hap : ∀ b, (σ b).isSome → ApartB κ b (H.top - 8) := fun b hb' => .inl (h.used b hb')
      have hno : σ (H.top - 8) = none := by
        cases e : σ (H.top - 8) with
        | none => rfl
        | some x => have := h.used (H.top - 8) (by simp [e]); omega
      refine ⟨hno, by simp only; omega, hr.1, ?_, by simp only; omega, by simp only; omega, h.cap, by simp only; omega, fun b hb' => ?_, ?_,
        fun _ _ _ hb' => (by cases hb'), List.Pairwise.nil⟩
      · have := aheap_add (H := _) (aheap_frame (H' := ⟨H.top + 8 * (κ + 2), fun a =>
          if a = H.top - 8 then some 0 else if a = H.top then some (UInt64.ofNat κ) else if a = H.top + 8 * (κ + 1) then some 0
          else if a < H.top then H.m a else none⟩) h.heap (by simp only; omega) fun b y hb' h1 h2 => by
            have := h.used b hb'
            simp only [show y ≠ H.top - 8 by omega, show y ≠ H.top by omega, show y ≠ H.top + 8 * (κ + 1) by omega, show y < H.top by omega, ite_false, ite_true])
          (a := UInt64.ofNat (H.top - 8)) ⟨by omega, by omega, by simp only; omega, by omega, by simp, hr.2.2, by simp [ea],
            by simp only [ea, show H.top - 8 + 8 = H.top by omega, show H.top ≠ H.top - 8 by omega, ite_false, ite_true], fun i hi => by simp at hi⟩
          (by rw [ea]; exact hap)
        rwa [ea] at this
      · rcases upE b hb' with rfl | hb'
        · simp only; omega
        · have := h.used b hb'; simp only; omega
      · simp only [Chain, List.tail_nil, show H.top + 8 * (κ + 2) - 8 = H.top + 8 * (κ + 1) by omega, show H.top + 8 * (κ + 1) ≠ H.top - 8 by omega,
          show H.top + 8 * (κ + 1) ≠ H.top by omega, ite_false, ite_true]
    · cases ht
  | cons b l =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have e : (UInt64.ofNat (H.top - b)).toNat = H.top - b := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (H.top - b) ≠ 0 := fun h0 => by rw [h0] at e; simp at e; omega
    simp only [takeS, h.head, c1, Option.bind_some, hn, ite_false, e, show H.top - (H.top - b) = b by omega] at ht
    split at ht
    · rename_i hr
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ht
      obtain ⟨n, hn', rfl, rfl⟩ := ht
      have ea : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt (by omega)
      rw [ea] at upE ⊢
      have hmb : H.m b = some n := by simpa only [hread, show hb ≤ b ∧ b < H.top by omega, and_self, ite_true] using hn'
      have hap : ∀ x, (σ x).isSome → ApartB κ x b := fun x hx => h.apart x b hx (by simp)
      have hno : σ b = none := by
        cases e : σ b with
        | none => rfl
        | some x => have := hap b (by simp [e]); simp only [ApartB] at this; omega
      refine ⟨hno, Nat.le_refl _, hr, ?_, hlow, hhi, h.cap, hal, fun x hx => ?_, ?_, fun x y hx hy => ?_, (List.pairwise_cons.1 h.pw).2⟩
      · have := aheap_add (H := _) (aheap_frame (H' := ⟨H.top, fun a =>
          if a = b then some 0 else if a = H.top - 8 then some n else H.m a⟩) h.heap (Nat.le_refl _) fun x y hx h1 h2 => by
            have m1 := h.used x hx; have m2 := hap x hx
            simp only [ApartB] at m2
            simp only [show y ≠ H.top - 8 by omega, show y ≠ b by omega, ite_false])
          (a := UInt64.ofNat b) ⟨by omega, by omega, by simp only; omega, by omega, by simp, h.cap,
            by simp only [ea, show b ≠ H.top - 8 by omega, ite_false, ite_true]; rfl,
            by simp only [ea, show b + 8 ≠ H.top - 8 by omega, show b + 8 ≠ b by omega, ite_false]; exact c5, fun i hi => by simp at hi⟩
          (by rw [ea]; exact hap)
        rwa [ea] at this
      · rcases upE x hx with rfl | hx
        · exact c4
        · exact h.used x hx
      · simp only [List.tail_cons, show H.top - 8 ≠ b by omega, ite_false, ite_true]
        refine chain_frame (hmb ▸ c6) fun x hx => ?_
        have m1 := chain_mem c6 x hx
        have m2 := (List.pairwise_cons.1 h.pw).1 x hx
        simp only [ApartB] at m2
        exact ⟨by simp only [show x ≠ H.top - 8 by omega, show x ≠ b by omega, ite_false],
          by simp only [show x + 8 ≠ H.top - 8 by omega, show x + 8 ≠ b by omega, ite_false]⟩
      · rcases upE x hx with rfl | hx
        · exact (List.pairwise_cons.1 h.pw).1 y hy
        · exact h.apart x y hx (by simp [show y ∈ l from hy])
    · cases ht
/-- **a write into a block in use** (BPUSH, BSET) leaves the free blocks as they are -/
theorem write_ok (h : FreeL hb κ H σ l) {a : Nat} {x x' : List UInt64} (ha : σ a = some x) (hB : BufAt hb κ H' (UInt64.ofNat a) x') (ht : H'.top = H.top)
    (hm : ∀ y, ¬ InBuf κ (UInt64.ofNat a) y → H'.m y = H.m y) : FreeL hb κ H' (upd σ a x') l := by
  have ha' : (σ a).isSome := by simp [ha]
  have ea : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt (h.heap.1 a x ha).1
  have hu := h.used a ha'
  have e : ∀ b, (upd σ a x' b).isSome → (σ b).isSome := fun b h1 => by
    by_cases hc : b = a
    · exact hc ▸ ha'
    · simpa only [upd, hc, ite_false] using h1
  refine ⟨aheap_update h.heap ha hB ht hm, ht ▸ h.low, ht ▸ h.hi, h.cap, ht ▸ h.al, fun b hb' => ht ▸ h.used b (e b hb'), ?_,
    fun b c hb' hc => h.apart b c (e b hb') hc, h.pw⟩
  rw [ht, hm _ (by simp only [InBuf, ea]; omega)]
  refine chain_frame h.chain fun c hc => ?_
  have m1 := h.apart a c ha' hc
  simp only [ApartB] at m1
  exact ⟨hm _ (by simp only [InBuf, ea]; omega), hm _ (by simp only [InBuf, ea]; omega)⟩

/-- **the start**: one word, the empty list, and no block -/
theorem start_ok (h1 : 0 < hb ∧ hb + 8 ≤ H.top) (h2 : H.top < 2 ^ 62) (h3 : κ < 2 ^ 40) (h4 : H.top % 8 = 0) (h5 : H.m (H.top - 8) = some 0) :
    FreeL hb κ H (fun _ => none) [] :=
  ⟨⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, h1, h2, h3, h4, fun _ h => (by cases h), h5, fun _ _ h => (by cases h), List.Pairwise.nil⟩
end

/-! ## the interface without the list -/
/-- **the heap relation of the bridge**: the blocks in use are those of `σ`, and the heap's list holds free blocks only -/
def AHeap (hb κ : Nat) (H : Hp) (σ : AH) : Prop := ∃ l, FreeL hb κ H σ l

namespace AHeap
variable {hb κ : Nat} {H H' : Hp} {σ : AH}

theorem buf (h : AHeap hb κ H σ) {a : UInt64} {x : List UInt64} (ha : σ a.toNat = some x) : BufAt hb κ H a x := by
  obtain ⟨_, h⟩ := h; have := (h.heap.1 _ _ ha).2; rwa [UInt64.ofNat_toNat] at this

theorem top (h : AHeap hb κ H σ) : H.top % 8 = 0 ∧ hb ≤ H.top := by obtain ⟨_, h⟩ := h; have := h.low; exact ⟨h.al, by omega⟩

theorem write (h : AHeap hb κ H σ) {a : UInt64} {x x' : List UInt64} (ha : σ a.toNat = some x) (hB : BufAt hb κ H' a x') (ht : H'.top = H.top)
    (hm : ∀ y, ¬ InBuf κ a y → H'.m y = H.m y) : AHeap hb κ H' (upd σ a.toNat x') := by
  obtain ⟨l, h⟩ := h; exact ⟨l, write_ok h ha (by rwa [UInt64.ofNat_toNat]) ht (by rwa [UInt64.ofNat_toNat])⟩

theorem take (h : AHeap hb κ H σ) {sp : Nat} {a : UInt64} (ht : takeS hb κ sp H = some (a, H')) :
    σ a.toNat = none ∧ AHeap hb κ H' (upd σ a.toNat []) := by
  obtain ⟨_, h⟩ := h; obtain ⟨h1, -, -, h2⟩ := take_ok h ht; exact ⟨h1, _, h2⟩

theorem give (h : AHeap hb κ H σ) {b : UInt64} (hσ : (σ b.toNat).isSome) : ∃ H', giveS hb b H = some H' ∧ AHeap hb κ H' (rel σ b.toNat) := by
  obtain ⟨_, h⟩ := h; obtain ⟨H', h1, -, h2⟩ := give_ok h hσ; exact ⟨H', h1, _, h2⟩

theorem room (h : AHeap hb κ H σ) {sp : Nat} (h1 : H.top + 8 * (κ + 2) + 8 ≤ sp) (h2 : sp < 2 ^ 62) : ∃ r, takeS hb κ sp H = some r := by
  obtain ⟨_, h⟩ := h; exact take_room h h1 h2

/-- the list is never found broken: `bnew` stops for lack of room only -/
theorem take_fail (h : AHeap hb κ H σ) {sp : Nat} {f : Fail} (e : takeF hb κ sp H = .error f) : f = .room := by
  obtain ⟨l, h⟩ := h
  have hc := h.chain; have hlow := h.low; have hhi := h.hi
  have last : ∀ {o : Option (UInt64 × Hp)}, ofO Fail.room o = .error f → f = .room := fun {o} e => by cases o <;> cases e; rfl
  cases l with
  | nil => simp only [Chain] at hc; simp only [takeF, h.head, hc, ofO, Except.bind, ite_true] at e; exact last e
  | cons a l =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have e' : (UInt64.ofNat (H.top - a)).toNat = H.top - a := toNat_ofNat_lt (by omega)
    have hn : UInt64.ofNat (H.top - a) ≠ 0 := fun h0 => by rw [h0] at e'; simp at e'; omega
    obtain ⟨n, hn'⟩ : ∃ n, H.m a = some n := by
      cases l with
      | nil => exact ⟨0, c6⟩
      | cons => exact ⟨_, c6.1⟩
    have hr : hread hb H a = some n := hread_of c2 (by omega) hn'
    simp only [takeF, h.head, c1, ofO, Except.bind, hn, ite_false, e', show H.top - (H.top - a) = a by omega, hr] at e
    exact last e

theorem start (h1 : 0 < hb) (h2 : hb + 8 < 2 ^ 62) (h3 : κ < 2 ^ 40) (h4 : hb % 8 = 0) : AHeap hb κ (startH hb) (fun _ => none) :=
  ⟨[], start_ok ⟨h1, Nat.le_refl _⟩ h2 h3 (by show (hb + 8) % 8 = 0; omega) (by simp [startH])⟩
end AHeap

/-! ## the assumptions can be met: take, write, give back, take again; blocks for two words, the heap from byte 16 on -/
def exH : Hp := ⟨24, fun a => if a = 16 then some 0 else none⟩
/-- block 16 holds [7] -/
def exW (H : Hp) : Hp := ⟨H.top, fun a => if a = 16 then some 1 else if a = 32 then some 7 else H.m a⟩

theorem ex_start : FreeL 16 2 exH (fun _ => none) [] := start_ok (by decide) (by decide) (by decide) (by decide) rfl

/-- every theorem of the interface used once, on concrete heaps: the block that was given back is the one taken next, it is empty, and the top stays -/
theorem ex_run : ∃ H1 H3 H4, takeS 16 2 4096 exH = some (16, H1) ∧ giveS 16 16 (exW H1) = some H3 ∧ takeS 16 2 4096 H3 = some (16, H4) ∧ H4.top = H1.top ∧
    FreeL 16 2 (exW H1) (upd (upd (fun _ => none) 16 []) 16 [7]) [] ∧ FreeL 16 2 H3 (rel (upd (upd (fun _ => none) 16 []) 16 [7]) 16) [16] ∧
    FreeL 16 2 H4 (upd (rel (upd (upd (fun _ => none) 16 []) 16 [7]) 16) 16 []) [] := by
  obtain ⟨⟨a, H1⟩, t1⟩ := take_room ex_start (sp := 4096) (by decide) (by decide)
  have ha : a = 16 ∧ H1.top = 56 ∧ H1.m 16 = some 0 ∧ H1.m 24 = some 2 := by cases t1; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, tp, m0, m1⟩ := ha
  obtain ⟨-, -, -, f1⟩ := take_ok ex_start t1
  have f2 : FreeL 16 2 (exW H1) (upd (upd (fun _ => none) 16 []) 16 [7]) [] := by
    refine write_ok f1 (a := 16) (x := []) (by simp [upd]) ⟨by decide, by decide, by simp [exW, tp], by decide, by decide, by decide, rfl, ?_, ?_⟩ rfl ?_
    · simpa [exW] using m1
    · intro i hi; simp at hi; subst hi; rfl
    · intro y hy; simp only [InBuf] at hy
      have : ((UInt64.ofNat 16).toNat) = 16 := rfl
      simp only [exW, show y ≠ 16 by omega, show y ≠ 32 by omega, ite_false]
  obtain ⟨H3, g, gt, f3⟩ := give_ok f2 (b := 16) (by simp [upd])
  have gt' : H3.top = 56 := gt.trans tp
  obtain ⟨⟨c, H4⟩, t2⟩ := take_room f3 (sp := 4096) (by rw [gt']; decide) (by decide)
  have hc : c = 16 ∧ H4.top = 56 := by
    obtain ⟨h, -, -, -, -, h6⟩ := f3.chain
    have h7 : H3.m 16 = some 0 := h6
    rw [gt'] at h
    obtain ⟨H4', e, e2⟩ := takeS_reuse (hb := 16) (κ := 2) (sp := 4096) (H := H3) (d := 40) (n := 0) (by simpa [hread, gt'] using h) (by decide)
      (by rw [gt']; decide) (by rw [gt']; simp [hread, gt', h7])
    rw [gt'] at e e2; rw [t2] at e; cases e; exact ⟨rfl, e2⟩
  obtain ⟨rfl, tp4⟩ := hc
  exact ⟨H1, H3, H4, t1, g, t2, by rw [tp4, tp], f2, f3, (take_ok f3 t2).2.2.2⟩
end NanoMain
