-- SPDX-License-Identifier: GPL-2.0-only
import Claim
/-! # Can the claim fail? Two things that `Leads` says of one machine must be true of one and the same run
`Leads` says what is so whatever the firmware answers. If the firmware had no answer at all, it would say nothing. So here: the single steps, and that there is a next one -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {G G1 G2 : List Screen → Prop} {Q Q1 Q2 : World → Prop}
/-- one step: one instruction, one answer of the firmware, or one run of a program -/
inductive One (F : Firm) (P : Progs) : World → World → Prop
  | through {i rest c c' s t} : exec [i] c = .through c' → One F P ⟨i :: rest, c, s, t⟩ ⟨rest, c', s, t⟩
  | goes {i rest c c' s t n} : exec [i] c = .goes n c' → isPlace n → One F P ⟨i :: rest, c, s, t⟩ ⟨behind n, c', s, t⟩
  | back {l c s t r n} : c.reg r = place n → isPlace n → One F P ⟨.jr r :: l, c, s, t⟩ ⟨behind n, c, s, t⟩
  | gate {l c s t r n c' s'} : c.reg r = F.gate → c.reg 15 = place n → isPlace n → Reply F c s (if c.reg 0 = F.fn 96 then s :: t else t).length c' s' → One F P ⟨.jr r :: l, c, s, t⟩ ⟨behind n, c', s', if c.reg 0 = F.fn 96 then s :: t else t⟩
  | run {l c s t r n o k c'} : k < MANY → c.reg r = P.at' k → n ≤ 1048576 → c.reg 6 = UInt64.ofNat n → c.reg 8 = UInt64.ofNat o → (o = Code.W + 0x200000 ∨ o = REC) → Ran P k n o c c' → One F P ⟨.jr r :: l, c, s, t⟩ ⟨behind Code.back, c', s, t⟩
/-- the addresses of the gate, of the programs and of our labels are all different; and **the firmware has an answer to everything that the base may ask** -/
structure Clear (F : Firm) (P : Progs) : Prop where
  gate : ∀ n, isPlace n → place n ≠ F.gate
  run : ∀ k < MANY, P.at' k ≠ F.gate ∧ ∀ n, isPlace n → place n ≠ P.at' k
  one : ∀ j < MANY, ∀ k < MANY, P.at' j = P.at' k → j = k
  answers : ∀ c s k, Asks F c → ∃ c' s', Reply F c s k c' s'
  short : ∀ k x l, P.sem k x = some l → l.length ≤ 2097152
/-- `Leads`, step by step: there is always a next one, and all that can come lead on -/
inductive Fine (F : Firm) (P : Progs) (G : List Screen → Prop) (Q : World → Prop) : World → Prop
  | here {w} : Q w → Fine F P G Q w
  | step {w} : (∃ w', One F P w w') → (∀ w', One F P w w' → G w.seen → G w'.seen) → (∀ w', One F P w w' → Fine F P G Q w') → Fine F P G Q w
theorem Fine.next {w} (e : ∃ w', One F P w w') (h : ∀ w', One F P w w' → (G w.seen → G w'.seen) ∧ Fine F P G Q w') : Fine F P G Q w := .step e (fun w' o => (h w' o).1) fun w' o => (h w' o).2
/-- **two such promises about one machine meet**: there is a run to a state that is the end of the one or of the other, with all that both say of the screens at the waits before -/
theorem meet {w} (f : Fine F P G1 Q1 w) : Fine F P G2 Q2 w → G1 w.seen → G2 w.seen → ∃ w', (Q1 w' ∨ Q2 w') ∧ (G1 w'.seen ∧ G2 w'.seen) := by
  induction f with
  | here q => exact fun _ a b => ⟨_, .inl q, a, b⟩
  | step e h _ ih =>
    intro g a b; cases g with
    | here q => exact ⟨_, .inr q, a, b⟩
    | step _ h' k => obtain ⟨w', o⟩ := e; exact ih w' o (k w' o) (h w' o a) (h' w' o b)
/-! ## `Leads` is so -/
theorem un (a : Nat) (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := Nat.mod_eq_of_lt h
theorem places_differ : ((labels (places START prog)).map (·.2)).Nodup := by decide +kernel
theorem places_small : ∀ e ∈ labels (places START prog), START ≤ e.2 ∧ e.2 < TABLE := by decide +kernel
theorem look_in {n a : Nat} : ∀ {L : List (Nat × Nat)}, L.lookup n = some a → (n, a) ∈ L := by
  intro L; induction L with
  | nil => intro h; cases h
  | cons e L ih => intro h; obtain ⟨x, y⟩ := e; rw [List.lookup_cons] at h; split at h
                   · next q => cases h; rw [eq_of_beq q]; exact .head _
                   · exact .tail _ (ih h)
theorem nodup_one : ∀ {L : List (Nat × Nat)} {n m a : Nat}, (L.map (·.2)).Nodup → (n, a) ∈ L → (m, a) ∈ L → n = m := by
  intro L; induction L with
  | nil => intro n m a _ h; cases h
  | cons e L ih =>
    intro n m a d h k; rw [List.map_cons, List.nodup_cons] at d
    rcases List.mem_cons.1 h with rfl | h' <;> rcases List.mem_cons.1 k with k' | k'
    · cases k'; rfl
    · exact absurd (List.mem_map_of_mem (f := (·.2)) k') d.1
    · subst k'; exact absurd (List.mem_map_of_mem (f := (·.2)) h') d.1
    · exact ih d.2 h' k'
theorem place_is {n} (h : isPlace n) : ∃ a, (n, a) ∈ labels (places START prog) ∧ place n = UInt64.ofNat a := by
  unfold isPlace at h; obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h; exact ⟨a, look_in e, by unfold place; rw [e]; rfl⟩
theorem place_one {n m} (hn : isPlace n) (hm : isPlace m) (e : place n = place m) : n = m := by
  obtain ⟨a, a1, a2⟩ := place_is hn; obtain ⟨b, b1, b2⟩ := place_is hm
  have x := (places_small _ a1).2; have y := (places_small _ b1).2; have z : TABLE < 2 ^ 64 := by decide
  rw [a2, b2] at e; have := congrArg UInt64.toNat e; rw [un _ (Nat.lt_trans x z), un _ (Nat.lt_trans y z)] at this; subst this; exact nodup_one places_differ a1 b1
theorem exec_cons (i : Ins) (l : List Ins) (c : Cpu) : exec (i :: l) c = match exec [i] c with | .through c' => exec l c' | .goes n c' => .goes n c' | .far r _ c' => .far r l c' | .bad => .bad := by
  cases i <;> simp only [exec] <;> (repeat' split) <;> simp_all
theorem far_is {i l c r c'} (h : exec [i] c = .far r l c') : i = .jr r ∧ c' = c := by
  cases i <;> simp only [exec] at h <;> (repeat' split at h) <;> cases h <;> exact ⟨rfl, rfl⟩
/-- what is wanted behind a piece of code: `Does` for `Fine` -/
def Then (F : Firm) (P : Progs) (G : List Screen → Prop) (Q : World → Prop) (rest : List Ins) (s : Screen) (t : List Screen) : Out → Prop
  | .through c' => Fine F P G Q ⟨rest, c', s, t⟩
  | .goes n c' => isPlace n ∧ Fine F P G Q ⟨behind n, c', s, t⟩
  | .far r l' c' => Fine F P G Q ⟨.jr r :: (l' ++ rest), c', s, t⟩
  | .bad => False
theorem fine_code : ∀ (l : List Ins) {rest c s t}, Then F P G Q rest s t (exec l c) → Fine F P G Q ⟨l ++ rest, c, s, t⟩ := by
  intro l; induction l with
  | nil => exact fun h => h
  | cons i l ih =>
    intro rest c s t h; rw [exec_cons] at h; rw [List.cons_append]
    cases e : exec [i] c with
    | through c1 =>
      rw [e] at h; refine .next ⟨_, .through e⟩ fun w' o => ?_
      cases o with
      | through e' => cases e.symm.trans e'; exact ⟨id, ih h⟩
      | goes e' => cases e.symm.trans e'
      | _ => cases e
    | goes n c1 =>
      rw [e] at h; refine .next ⟨_, .goes e h.1⟩ fun w' o => ?_
      cases o with
      | through e' => cases e.symm.trans e'
      | goes e' => cases e.symm.trans e'; exact ⟨id, h.2⟩
      | _ => cases e
    | far r l' c1 => rw [e] at h; obtain ⟨rfl, rfl⟩ := far_is e; exact h
    | bad => rw [e] at h; exact h.elim
theorem small_eq {a b : Nat} (e : UInt64.ofNat a = UInt64.ofNat b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by have := congrArg UInt64.toNat e; rwa [un _ ha, un _ hb] at this
/-- **what `Leads` says is so step by step** -/
theorem fine (C : Clear F P) {w} (L : Leads F P G Q w) : Fine F P G Q w := by
  induction L with
  | here q => exact .here q
  | @through l _ _ _ _ _ e _ ih => exact fine_code l (by rw [e]; exact ih)
  | @goes l _ _ _ _ _ _ e pl _ ih => exact fine_code l (by rw [e]; exact ⟨pl, ih⟩)
  | @far l _ _ _ _ _ _ _ e _ ih => exact fine_code l (by rw [e]; exact ih)
  | back e pl _ ih =>
    refine .next ⟨_, .back e pl⟩ fun w' o => ?_
    cases o with
    | through e' => cases e'
    | goes e' => cases e'
    | back e' pl' => cases place_one pl pl' (e.symm.trans e'); exact ⟨id, ih⟩
    | gate e' => exact absurd (e.symm.trans e') (C.gate _ pl)
    | run hk e' => exact absurd (e.symm.trans e') ((C.run _ hk).2 _ pl)
  | @gate l c s t r n e e15 pl g q _ ih =>
    obtain ⟨c1, s1, R⟩ := C.answers c s (if c.reg 0 = F.fn 96 then s :: t else t).length q
    refine .next ⟨_, .gate e e15 pl R⟩ fun w' o => ?_
    cases o with
    | through e' => cases e'
    | goes e' => cases e'
    | back e' pl' => exact absurd (e'.symm.trans e) (C.gate _ pl')
    | gate _ e15' pl' R' =>
      cases place_one pl pl' (e15.symm.trans e15'); refine ⟨fun h => ?_, ih _ _ R'⟩
      dsimp only at h ⊢; split; exact g ‹_›; exact h
    | run hk e' => exact absurd (e'.symm.trans e) (C.run _ hk).1
  | @run l c s t r n o k hk e hn _ e6 _ _ e8 ho _ _ ih =>
    refine .next ?_ fun w' o => ?_
    · have : ∃ c', Ran P k n o c c' := by
        unfold Ran; cases h : P.sem k (slice c.mem Code.W n) with
        | none => exact ⟨⟨fun _ => 0xFFFFFFFFFFFFFFFF, none, c.mem⟩, rfl, .inl rfl⟩
        | some l => exact ⟨⟨fun i => if i = 7 then (if l = [] then 1 else 0) else UInt64.ofNat l.length, none, write c.mem o l⟩, C.short _ _ _ h, rfl, rfl, rfl⟩
      obtain ⟨c', R⟩ := this; exact ⟨_, .run hk e hn e6 e8 ho R⟩
    · cases o with
      | through e' => cases e'
      | goes e' => cases e'
      | back e' pl' => exact absurd (e'.symm.trans e) ((C.run _ hk).2 _ pl')
      | gate e' => exact absurd (e.symm.trans e') (C.run _ hk).1
      | run hk' e' hn' e6' e8' ho' R =>
        cases C.one _ hk _ hk' (e.symm.trans e'); cases small_eq (e6.symm.trans e6') (Nat.lt_of_le_of_lt hn (by decide)) (Nat.lt_of_le_of_lt hn' (by decide))
        have small : ∀ o, o = Code.W + 0x200000 ∨ o = REC → o < 2 ^ 64 := fun o h => by rcases h with rfl | rfl <;> decide
        cases small_eq (e8.symm.trans e8') (small _ ho) (small _ ho'); exact ⟨id, ih _ R⟩
/-- the same for two `Leads` -/
theorem both (C : Clear F P) {w} (L1 : Leads F P G1 Q1 w) (L2 : Leads F P G2 Q2 w) (g1 : G1 w.seen) (g2 : G2 w.seen) : ∃ w', (Q1 w' ∨ Q2 w') ∧ (G1 w'.seen ∧ G2 w'.seen) := meet (fine C L1) (fine C L2) g1 g2
end Asm
