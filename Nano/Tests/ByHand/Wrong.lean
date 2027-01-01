/- Nano/Tests/ByHand/Wrong: three routines with a memory mistake each: a write past the end, a use after the block was given back, two names for one block.  None can become an entry
of a table: the field `does` asks for a proof of `Does ..`, and here is the proof that there is none.  Each theorem says which part of `Does` is false. -/
import Nano.Main.ByHandRules
namespace NanoMain.ByHandWrong
open ParSpec Templates

/-- there is a memory with one list, [5], and no free block -/
theorem one_list : ∃ (σ : AH) (H : Hp) (a : UInt64), AHeap 16 κC H σ ∧ σ a.toNat = some (lay64.blk [5]) ∧ (DownOk 16 H ∧ hread 16 H 16 = some 0) ∧ H.top < 2 ^ 25 ∧ a.toNat = 232 ∧ room H a.toNat = 4 := by
  have κ : κC = 268435456 := rfl
  have c0 : capOf iniSize = 4 := by decide
  have h0 := AHeap.start (hb := 16) (κ := κC) (by decide) (by decide) (by decide)
  have d0 : DownOk 16 (startH 16) := by decide +kernel
  have e0 : hread 16 (startH 16) (16 + 8 * iniSize) = some 0 := by decide +kernel
  have t0 : (startH 16).top = 240 := by decide
  obtain ⟨r, ht⟩ : ∃ r, newS 16 iniSize (2 ^ 40) (startH 16) = some r := ⟨_, ite_eq_left ⟨by omega, by decide⟩⟩
  have hT : takeS 16 iniSize (2 ^ 40) (startH 16) = some (r.1, r.2) := by unfold takeS; rw [ite_eq_left d0, e0, Option.bind_some, ite_eq_left rfl, ht]
  obtain ⟨-, h1⟩ := h0.take ini_lt ini_C hT
  have r1 : r.1.toNat = 232 := by unfold newS at ht; rw [ite_eq_left ⟨by omega, by decide⟩] at ht; cases ht; rw [t0]; decide
  have r2 : r.2.top = 288 := by unfold newS at ht; rw [ite_eq_left ⟨by omega, by decide⟩] at ht; cases ht; simp only; omega
  have m16 : r.2.m 16 = some 0 := by
    unfold newS at ht; rw [ite_eq_left ⟨by omega, by decide⟩] at ht; cases ht; simp only [t0, c0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; decide +kernel
  have mt : r.2.m 280 = some (UInt64.ofNat (r.2.top - 16)) := by
    unfold newS at ht; rw [ite_eq_left ⟨by omega, by decide⟩] at ht; cases ht; simp [t0, c0]
  have s1 : NanoMain.upd (fun _ => none) r.1.toNat .empty r.1.toNat = some (lay64.blk []) := by simp [NanoMain.upd, blk64_nil]
  have hr : room r.2 r.1.toNat = 4 := by
    have m8 : r.2.m 240 = some 4 := by
      unfold newS at ht; rw [ite_eq_left ⟨by omega, by decide⟩] at ht; cases ht; simp only [t0, c0]; decide
    unfold room; rw [r1, m8]; rfl
  obtain ⟨B, m⟩ := (h1.buf s1).at.2.push (by rw [hr]; decide) 5
  generalize hH : (putS r.1 (UInt64.ofNat ([] : List UInt64).length) 5 r.2).2 = H2 at B m
  have t : H2.top = r.2.top := by rw [← hH]; rfl
  have far : ∀ c, (c < 232 ∨ 280 ≤ c) → H2.m c = r.2.m c := fun c hc => m c (by rw [hr]; unfold WrBuf InBuf; rw [r1]; omega)
  refine ⟨_, H2, r.1, h1.writeL s1 ⟨_, (h1.buf s1).at.1, B⟩ t m, by simp [NanoMain.upd], ⟨?_, ?_⟩, by rw [t]; omega, r1, (room_write m).trans hr⟩
  · unfold DownOk; rw [t]; unfold hread; rw [ite_eq_left (by omega), far _ (by omega), show r.2.top - 8 = 280 by omega, mt]
  · unfold hread; rw [ite_eq_left (by omega), far _ (by omega), m16]

/-! ## 1. a write past the end

    def set7 (b : Buf) (i : UInt64) : Buf := bset b i 7        -- does nothing if b has no number i

The routine writes to b + 16 + 8 i and does not compare i with the length. -/
def d1 : DefA := ⟨0, 2, 2, 0, 1, .prim 8 [.loc 0 1, .loc 1 1, .const 7]⟩
def run1 (hb : Nat) (ws : List UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [a, i] => ofO .stuck ((hput hb H (a.toNat + 16 + 8 * i.toNat) 7).map fun H' => ([a], H'))
  | _ => .error .stuck
theorem still1 : Still run1 := by
  intro hb ws H r h; unfold run1 at h; split at h
  · obtain ⟨H', h1, rfl⟩ := Option.map_eq_some_iff.1 (ok_ofO h); exact hput_top h1
  · cases h
/-- what remains to be proved is `a + 16 + 8 i < H.top` for every i -/
theorem past_the_end (inp : List UInt8) : ¬ ∀ hb, Does hb [.b, .w] [1, 0] [1] (defMeanX inp κC [] d1) ((noStack run1 still1).run hb) := by
  intro h
  obtain ⟨σ, H, a, hA, ha, -, ht, ea, -⟩ := one_list
  obtain ⟨N, hN⟩ := h 16 σ [.b [5], .w 1099511627776] [a, 1099511627776] H hA hA.top.1 hA.top.2 rfl
    ⟨rfl, rfl, fun j x u h1 h2 => by
      match j with
      | 0 => cases h1; cases h2; exact ha
      | 1 => cases h1; cases h2; rfl
      | j + 2 => simp at h1, fun j x h1 h2 => by
      match j with
      | 0 => simp at h1
      | 1 => cases h2; exact ⟨_, rfl⟩
      | j + 2 => simp at h1, fun j j' l l' u u' ne h1 h2 h3 _ _ => by
      match j, j' with
      | 0, 0 => exact absurd rfl ne
      | 0, 1 => simp at h3
      | 0, j' + 2 => simp at h3
      | 1, _ => simp at h1
      | j + 2, _ => simp at h1⟩
  have e : (noStack run1 still1).run 16 [a, 1099511627776] H.top H = .error .stuck := by
    simp only [noStack, run1]; rw [ite_eq_right (Nat.lt_irrefl _)]
    have : hput 16 H (a.toNat + 16 + 8 * (1099511627776 : UInt64).toNat) 7 = none := ite_eq_right (by rw [show (1099511627776 : UInt64).toNat = 1099511627776 by decide]; omega)
    rw [this]; rfl
  rcases hN H.top with ⟨q, -⟩ | ⟨_, _, _, _, -, q, -⟩ | ⟨-, q⟩ <;> rw [e] at q <;> cases q

/-! ## 2. a use after the block was given back

    def set1 (b : Buf) : Buf := bset b 0 1

The routine writes the number, gives the block back and returns it. -/
def d2 : DefA := ⟨0, 1, 1, 0, 1, .prim 8 [.loc 0 1, .const 0, .const 1]⟩
def run2 (hb : Nat) (ws : List UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [a] => ofO .stuck ((hput hb H (a.toNat + 16) 1).bind fun H1 => (giveS hb a H1).map fun H' => ([a], H'))
  | _ => .error .stuck
theorem still2 : Still run2 := by
  intro hb ws H r h; unfold run2 at h; split at h
  · obtain ⟨H1, h1, h⟩ := Option.bind_eq_some_iff.1 (ok_ofO h); obtain ⟨H', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (keep_give h2).trans (hput_top h1)
  · cases h
theorem args1 {σ : AH} {a : UInt64} {l : List UInt64} (ha : σ a.toNat = some (lay64.blk l)) : ArgsR σ [1] [.b l] [a] :=
  ⟨rfl, rfl, fun j x u h1 h2 => by
    match j with
    | 0 => cases h1; cases h2; exact ha
    | j + 1 => simp at h1, fun j x h1 _ => by
    match j with
    | 0 => simp at h1
    | j + 1 => simp at h1, fun j j' l l' u u' ne _ h2 h3 _ _ => by
    match j, j' with
    | 0, 0 => exact absurd rfl ne
    | 0, j' + 1 => simp at h3
    | j + 1, _ => simp at h2⟩
/-- what remains to be proved is that the block still holds the list [1]; but its first word, the length, is now the link to the next free block -/
theorem use_after_free (inp : List UInt8) : ¬ ∀ hb, Does hb [.b] [1] [1] (defMeanX inp κC [] d2) ((noStack run2 still2).run hb) := by
  intro h
  obtain ⟨σ, H, a, hA, ha, h0, ht, ea, hr⟩ := one_list
  obtain ⟨N, hN⟩ := h 16 σ [.b [5]] [a] H hA hA.top.1 hA.top.2 rfl (args1 ha)
  have hB := (hA.buf ha).at.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hR, -⟩ := (hA.buf ha).at.2
  rw [hr] at hB hR
  have hT := hread_lt h0.1
  have e : ∃ H', (noStack run2 still2).run 16 [a] H.top H = .ok ([a], H') ∧ H'.m a.toNat = some 0 := by
    let H1 : Hp := ⟨H.top, fun c => if c = a.toNat + 16 then some 1 else H.m c⟩
    have rd : ∀ c, c ≠ a.toNat + 16 → hread 16 H1 c = hread 16 H c := fun c hc => by simp only [hread, H1, hc, ite_false]
    obtain ⟨H', g1, g2⟩ : ∃ H', giveS 16 a H1 = some H' ∧ H'.m a.toNat = some 0 := by
      have q1 : DownOk 16 H1 := (rd _ (by show H.top - 8 ≠ _; omega)).trans h0.1
      have q2 : hread 16 H1 (a.toNat + 8) = some (UInt64.ofNat 4) := (rd _ (by omega)).trans (by unfold hread; rw [ite_eq_left (by omega), hR])
      have q3 : sizeFrom nSizes 0 (UInt64.ofNat 4).toNat = some 0 := by decide +kernel
      have q4 : hread 16 H1 (16 + 8 * 0) = some 0 := (rd _ (by omega)).trans h0.2
      refine ⟨_, by unfold giveS; rw [ite_eq_left q1, q2, Option.bind_some, q3, Option.bind_some, q4]; rfl, ?_⟩
      exact (ite_eq_right (by omega)).trans (ite_eq_left rfl)
    refine ⟨H', ?_, g2⟩
    simp only [noStack, run2]; rw [ite_eq_right (Nat.lt_irrefl _)]
    rw [show hput 16 H (a.toNat + 16) 1 = some ⟨H.top, fun c => if c = a.toNat + 16 then some 1 else H.m c⟩ from ite_eq_left (by omega), Option.bind_some, g1]; rfl
  obtain ⟨H', e, hm⟩ := e
  have mean : defMeanX inp κC [] d2 [.b [5]] = .ok [.b [1]] := by
    simp [defMeanX, depthD, d2, defMeanR, defMean, ev, evL, prim, val, bind, Except.bind, pure, Except.pure]
  rcases hN H.top with ⟨q, -⟩ | ⟨res, rs, H1, σ', q1, q, L⟩ | ⟨-, q⟩ <;> rw [e] at q <;> cases q
  rw [mean] at q1; cases q1
  have hr := (L.results 0 1 _ _ rfl rfl rfl).1
  have := (L.heap.buf hr).at.2.2.2.2.2.2.2.1
  rw [hm] at this; exact absurd this (by decide)

/-! ## 3. two names for one block

    def two (b : Buf) : Buf × Buf := (b, bpush bnew (bget b 0))

For a list of one number both results are the same list, so the routine returns b twice. -/
def d3 : DefA := ⟨0, 1, 1, 0, 2, .pair [.loc 0 1, .prim 9 [.prim 5 [], .prim 7 [.loc 0 1, .const 0]]]⟩
def run3 (_ : Nat) (ws : List UInt64) (H : Hp) : Except Fail (List UInt64 × Hp) :=
  match ws with
  | [a] => .ok ([a, a], H)
  | _ => .error .stuck
theorem still3 : Still run3 := by
  intro hb ws H r h; unfold run3 at h; split at h <;> cases h; rfl
/-- what remains to be proved is `a ≠ a`: a caller that writes to one of the results must not change the other -/
theorem two_names (inp : List UInt8) : ¬ ∀ hb, Does hb [.b] [1] [1, 1] (defMeanX inp κC [] d3) ((noStack run3 still3).run hb) := by
  intro h
  obtain ⟨σ, H, a, hA, ha, -, -, -, -⟩ := one_list
  obtain ⟨N, hN⟩ := h 16 σ [.b [5]] [a] H hA hA.top.1 hA.top.2 rfl (args1 ha)
  have e : (noStack run3 still3).run 16 [a] H.top H = .ok ([a, a], H) := ite_eq_right (Nat.lt_irrefl _)
  have mean : defMeanX inp κC [] d3 [.b [5]] = .ok [.b [5], .b [5]] := by
    simp [defMeanX, depthD, d3, defMeanR, defMean, ev, evL, prim, push, val, bind, Except.bind, pure, Except.pure, κC]
  rcases hN H.top with ⟨q, -⟩ | ⟨res, rs, H1, σ', q1, q, L⟩ | ⟨-, q⟩ <;> rw [e] at q <;> cases q
  rw [mean] at q1; cases q1
  exact L.own 0 1 _ _ a a (by decide) rfl rfl rfl rfl rfl rfl rfl
end NanoMain.ByHandWrong
