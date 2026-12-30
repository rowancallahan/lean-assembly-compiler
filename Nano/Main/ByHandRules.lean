/- Nano/Main/ByHandRules: **how to prove what a routine does to memory** (`ByHand.does`, `ByHand.place`).  A routine that needs no stack beside its arguments is written with `noStack` from
reads (`hread`), writes (`hput`) and the allocator (`takeS`, `giveS`: AllocOk.lean); there is one rule for each of them. -/
import Nano.Main.ByHand
import Nano.Run.HandRules
namespace NanoMain
open ParSpec Templates

/-- a write into the heap: none outside of it -/
def hput (hb : Nat) (H : Hp) (a : Nat) (v : UInt64) : Option Hp := if hb ≤ a ∧ a < H.top then some ⟨H.top, fun c => if c = a then some v else H.m c⟩ else none

/-- a routine that needs no stack beside its arguments -/
def noStack (f : Nat → List UInt64 → Hp → Except Fail (List UInt64 × Hp)) : HandRun where
  run hb xs sp H := if sp < H.top then .error .room else f hb xs H
  low hb xs sp H h := ite_eq_left h
  mo hb xs sp sp' H h1 h2 h3 := by
    by_cases h : sp < H.top
    · exact absurd (ite_eq_left h) h3
    · simp only; rw [ite_eq_right h, ite_eq_right (by omega)]

/-- .. does what the def says, if it does so when the stack does not lie in the heap -/
theorem noStack_does {f : Nat → List UInt64 → Hp → Except Fail (List UInt64 × Hp)} {hb : Nat} {Pk : List Kd} {P R : List Nat} {m : List W → Except Stop (List W)}
    (h : ∀ σ args ws H, AHeap hb κC H σ → H.top % 8 = 0 → hb ≤ H.top → kOf args = Pk → ArgsR σ P args ws →
      (∃ res rs H' σ', m args = .ok res ∧ f hb ws H = .ok (rs, H') ∧ Left hb P R σ args ws res rs H' σ') ∨ (m args = .error .cap ∧ f hb ws H = .error .cap)) :
    Does hb Pk P R m ((noStack f).run hb) := by
  intro σ args ws H a1 a2 a3 a4 a5
  refine ⟨0, fun sp => ?_⟩
  by_cases hs : sp < H.top
  · exact .inl ⟨ite_eq_left hs, .inl hs⟩
  · have e : (noStack f).run hb ws sp H = f hb ws H := ite_eq_right hs
    rw [e]; exact .inr (h σ args ws H a1 a2 a3 a4 a5)

/-- .. and does the same wherever the heap lies -/
theorem noStack_place {f : Nat → List UInt64 → Hp → Except Fail (List UInt64 × Hp)} {δ hb : Nat} {ps rs : List Kd}
    (h : ∀ args args' H H', LR δ ps args args' → HR δ hb H H' → Bnd hb H → OutR (LR δ rs) δ hb H (f hb args H) (f (hb + δ) args' H')) :
    SimD δ hb ps rs ((noStack f).run hb) ((noStack f).run (hb + δ)) := by
  intro args args' sp sp' H H' h1 h2 h3 h4
  have := room_iff (c := 0) h2.1 h4
  simp only [noStack]
  by_cases hs : sp < H.top
  · rw [ite_eq_left hs, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right hs, ite_eq_right (by omega)]; exact h args args' H H' h1 h2 h3

/-- a write at shifted places -/
theorem hput_sh {δ hb : Nat} {H H' : Hp} (hH : HR δ hb H H') (a : Nat) (v : UInt64) :
    (hput hb H a v = none ∧ hput (hb + δ) H' (a + δ) v = none) ∨ ∃ H1 H1', hput hb H a v = some H1 ∧ hput (hb + δ) H' (a + δ) v = some H1' ∧ HR δ hb H1 H1' ∧ H1.top = H.top := by
  unfold hput
  by_cases h : hb ≤ a ∧ a < H.top
  · refine .inr ⟨_, _, ite_eq_left h, ite_eq_left ⟨by omega, by rw [hH.1]; omega⟩, ⟨hH.1, fun c hc => ?_⟩, rfl⟩
    simp only
    by_cases e : c = a
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega)]; exact hH.2 c hc
  · exact .inl ⟨ite_eq_right h, ite_eq_right (fun h' => h ⟨by omega, by rw [hH.1] at h'; omega⟩)⟩

theorem hput_some {hb : Nat} {H H' : Hp} {a : Nat} {v : UInt64} (h : hput hb H a v = some H') : (hb ≤ a ∧ a < H.top) ∧ H' = ⟨H.top, fun c => if c = a then some v else H.m c⟩ := by
  unfold hput at h; split at h
  · rename_i c; cases h; exact ⟨c, rfl⟩
  · cases h
/-- while every block has the largest room (`RoomOk`): the list and that room -/
theorem BufAt.flat {hb κ : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κ H a l) : room H a.toNat = κ ∧ BufR hb κ H a l :=
  ⟨h.at.1.all, by have := h.at.2; rwa [h.at.1.all] at this⟩
/-- the length of a list -/
theorem read_len {hb : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κC H a l) : hread hb H a.toNat = some (UInt64.ofNat l.length) ∧ (UInt64.ofNat l.length).toNat = l.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h.at.2
  exact ⟨hread_of h1 (by omega) h7, toNat_ofNat_lt (by omega)⟩
/-- the i-th number of a list -/
theorem read_at {hb : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κC H a l) {i : Nat} (hi : i < l.length) : hread hb H (a.toNat + 16 + 8 * i) = some l[i] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.at.2
  exact hread_of (by omega) (by omega) (h9 i hi)
/-- a new i-th number -/
theorem write_at {hb : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κC H a l) {i : Nat} (hi : i < l.length) (v : UInt64) :
    ∃ H', hput hb H (a.toNat + 16 + 8 * i) v = some H' ∧ BufAt hb κC H' a (l.set i v) ∧ H'.top = H.top ∧ ∀ c, ¬ WrBuf κC a c → H'.m c = H.m c := by
  have h0 := h.flat.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.at.2
  rw [h0] at *
  refine ⟨_, ite_eq_left ⟨by omega, by omega⟩, ⟨κC, rfl, h1, h2, h3, h4, by simpa using h5, h6, ?_, ?_, fun j hj => ?_⟩, rfl, fun c hc => ?_⟩
  · simp only; rw [ite_eq_right (by omega), List.length_set]; exact h7
  · simp only; rw [ite_eq_right (by omega)]; exact h8
  · simp only [List.length_set] at hj; simp only [List.getElem_set]
    by_cases e : i = j
    · subst e; simp
    · rw [ite_eq_right (by omega), ite_eq_right e]; exact h9 j hj
  · simp only [WrBuf, InBuf] at hc; simp only; rw [ite_eq_right (by omega)]

/-- arguments that are words are the same in both runs -/
theorem LR.words {δ : Nat} : ∀ {n : Nat} {l l' : List UInt64}, LR δ (List.replicate n .w) l l' → l' = l ∧ l.length = n
  | 0, [], [], _ => ⟨rfl, rfl⟩
  | n + 1, a :: l, a' :: l', h => by
    obtain ⟨h1, h2⟩ : a' = a ∧ LR δ (List.replicate n .w) l l' := h
    have := LR.words h2; exact ⟨by rw [h1, this.1], by simp [this.2]⟩
  | 0, _ :: _, _, h | 0, [], _ :: _, h | _ + 1, [], _, h | _ + 1, _ :: _, [], h => by simp [LR, List.replicate] at h

/-! ## a routine with a block of its own -/

/-- a routine that takes a block `t` at its start; `f` = the rest, which needs no stack -/
def withBlock (f : Nat → List UInt64 → UInt64 → Hp → Except Fail (List UInt64 × Hp)) : HandRun where
  run hb xs sp H := if sp < H.top then .error .room else (takeF hb κC sp H).bind fun r => f hb xs r.1 r.2
  low hb xs sp H h := ite_eq_left h
  mo hb xs sp sp' H h1 h2 h3 := by
    by_cases h : sp < H.top
    · exact absurd (ite_eq_left h) h3
    · simp only at h3 ⊢; rw [ite_eq_right h] at h3 ⊢; rw [ite_eq_right (by omega)]
      rw [takeF_mo hb κC sp sp' H h1 h2 fun e => h3 (by rw [e]; rfl)]

theorem takeF_err {hb sp : Nat} {H : Hp} {fl : Fail} (h : takeF hb κC sp H = .error fl) : fl = .stuck ∨ fl = .room := by
  revert h; simp only [takeF, ofO]
  cases hread hb H (H.top - 8) with
  | none => intro q; cases q; exact .inl rfl
  | some d =>
    simp only [Except.bind]; split
    · cases takeS hb κC sp H <;> intro q <;> cases q; exact .inr rfl
    · cases hread hb H (H.top - d.toNat) with
      | none => intro q; cases q; exact .inl rfl
      | some n => cases takeS hb κC sp H <;> intro q <;> cases q; exact .inr rfl

/-- .. does what the def says, if `f` does so with an empty list `t` that nobody else has.  What it leaves (`Left`) speaks of the lists before `t` was taken: `t` must
have been given back or be the result -/
theorem withBlock_does {f : Nat → List UInt64 → UInt64 → Hp → Except Fail (List UInt64 × Hp)} {hb : Nat} {Pk : List Kd} {P R : List Nat} {m : List W → Except Stop (List W)}
    (h : ∀ σ args ws t H, σ t.toNat = none → AHeap hb κC H (NanoMain.upd σ t.toNat []) → kOf args = Pk → ArgsR σ P args ws →
      (∃ res rs H' σ', m args = .ok res ∧ f hb ws t H = .ok (rs, H') ∧ Left hb P R σ args ws res rs H' σ') ∨ (m args = .error .cap ∧ f hb ws t H = .error .cap)) :
    Does hb Pk P R m ((withBlock f).run hb) := by
  intro σ args ws H a1 a2 a3 a4 a5
  refine ⟨8 * (κC + 2) + 8, fun sp => ?_⟩
  by_cases hs : sp < H.top
  · exact .inl ⟨ite_eq_left hs, .inl (by omega)⟩
  · have e : (withBlock f).run hb ws sp H = (takeF hb κC sp H).bind fun r => f hb ws r.1 r.2 := ite_eq_right hs
    rw [e]
    cases ht : takeF hb κC sp H with
    | error fl =>
      cases a1.take_fail ht
      refine .inl ⟨rfl, ?_⟩
      by_cases q1 : sp < H.top + (8 * (κC + 2) + 8)
      · exact .inl q1
      by_cases q2 : 2 ^ 62 ≤ sp
      · exact .inr q2
      obtain ⟨r, hr⟩ := a1.room (sp := sp) (by omega) (by omega)
      rw [← takeF_ok, ht] at hr; cases hr
    | ok r =>
      have hr : takeS hb κC sp H = some (r.1, r.2) := by rw [← takeF_ok, ht]; rfl
      obtain ⟨n1, n2⟩ := a1.take hr
      exact .inr (h σ args ws r.1 r.2 n1 n2 a4 a5)

theorem withBlock_place {f : Nat → List UInt64 → UInt64 → Hp → Except Fail (List UInt64 × Hp)} {δ hb : Nat} {ps rs : List Kd} (hδ : δ ≤ 2 ^ 32)
    (h : ∀ args args' t t' H H', LR δ ps args args' → t'.toNat = t.toNat + δ → HR δ hb H H' → Bnd hb H → OutR (LR δ rs) δ hb H (f hb args t H) (f (hb + δ) args' t' H')) :
    SimD δ hb ps rs ((withBlock f).run hb) ((withBlock f).run (hb + δ)) := by
  intro args args' sp sp' H H' h1 h2 h3 h4
  have := room_iff (c := 0) h2.1 h4
  simp only [withBlock]
  by_cases hs : sp < H.top
  · rw [ite_eq_left hs, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right hs, ite_eq_right (by omega)]
    have T := take_sh (RE := fun _ _ => True) (hb := hb) κC hδ (fun _ => 0) (fun _ => 0) sp sp' H H' trivial h2 h3 h4
    refine bind_sim T fun t t' H1 H1' t1 t2 t3 t4 => ?_
    have F := h args args' t t' H1 H1' h1 t1 t2 t3
    revert F; simp only
    cases f hb args t H1 <;> cases f (hb + δ) args' t' H1' <;> intro F
    · exact F
    · exact F
    · exact F
    · exact ⟨F.1, F.2.1, F.2.2.1, Nat.le_trans t4 F.2.2.2⟩

/-- a write into the unused part of a block changes no list -/
theorem write_free {hb : Nat} {H : Hp} {a : UInt64} {l : List UInt64} (h : BufAt hb κC H a l) {i : Nat} (hi : l.length ≤ i ∧ i < κC) (v : UInt64) :
    ∃ H', hput hb H (a.toNat + 16 + 8 * i) v = some H' ∧ BufAt hb κC H' a l ∧ H'.top = H.top ∧ H'.m (a.toNat + 16 + 8 * i) = some v ∧
      ∀ c, c ≠ a.toNat + 16 + 8 * i → H'.m c = H.m c := by
  have h0 := h.flat.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.at.2
  rw [h0] at *
  refine ⟨_, ite_eq_left ⟨by omega, by omega⟩, ⟨κC, rfl, h1, h2, h3, h4, h5, h6, ?_, ?_, fun j hj => ?_⟩, rfl, ite_eq_left rfl, fun c hc => ite_eq_right hc⟩
  · simp only; rw [ite_eq_right (by omega)]; exact h7
  · simp only; rw [ite_eq_right (by omega)]; exact h8
  · simp only; rw [ite_eq_right (by omega)]; exact h9 j hj

/-- giving back at shifted places -/
theorem give_sh {δ hb : Nat} {H H' : Hp} {b b' : UInt64} (hH : HR δ hb H H') (hB : Bnd hb H) (hb' : b'.toNat = b.toNat + δ) :
    (giveS hb b H = none ∧ giveS (hb + δ) b' H' = none) ∨ ∃ H1 H1', giveS hb b H = some H1 ∧ giveS (hb + δ) b' H' = some H1' ∧ HR δ hb H1 H1' ∧ H1.top = H.top := by
  simp only [giveS, hread_top hH hB]
  cases h : hread hb H (H.top - 8) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some d =>
    have hl := hread_lt h
    have h0 := hB.1
    have ht := hH.1
    refine .inr ⟨_, _, rfl, rfl, ⟨ht, fun x hx => ?_⟩, rfl⟩
    simp only [hb', ht]
    by_cases e1 : x = H.top - 8
    · rw [ite_eq_left (by omega), ite_eq_left e1, show H.top + δ - (b.toNat + δ) = H.top - b.toNat by omega]
    · rw [ite_eq_right (by omega), ite_eq_right e1]
      by_cases e2 : x = b.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e2]
      · rw [ite_eq_right (by omega), ite_eq_right e2, hH.2 x hx]
end NanoMain
