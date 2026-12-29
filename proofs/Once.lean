-- SPDX-License-Identifier: GPL-2.0-only
import ProgramOnce
import Entries
import Volumes
/-! # nano/once.lean says whether a name stands exactly once among the entries of a directory -/
namespace Once
open Fat Dir
def has (name e : List UInt8) : Bool := listed e ∧ e.take 11 = name
theorem alike_eq (x : List UInt8) (hx : x.length < 2 ^ 42) (n : Nat) : ∀ (a b : List UInt8) (i j : UInt64), a.length = n → b.length = n → At x i.toNat a → At x j.toNat b → (alike n x i j == 1) = decide (a = b) := by
  induction n with
  | zero => intro a b i j ha hb _ _; rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]; rfl
  | succ n ih =>
    intro a b i j ha hb h h'
    cases a with | nil => simp at ha | cons c a => cases b with | nil => simp at hb | cons d b =>
      obtain ⟨h1, _, h3⟩ := Entries.head x hx h; obtain ⟨g1, _, g3⟩ := Entries.head x hx h'
      rw [alike, h1, g1]; by_cases q : c = d
      · subst q; rw [if_pos (by simp), ih a b _ _ (by simpa using ha) (by simpa using hb) h3 g3]; simp
      · rw [if_neg (by simp only [beq_iff_eq, u8c]; exact q)]; simp [q]
theorem count_eq (x : List UInt8) (hx : x.length < 2 ^ 42) (name : List UInt8) (hn : name.length = 11) (h0 : At x 0 name) (es : List (List UInt8)) : ∀ (n : Nat) (p k : UInt64), (∀ e ∈ es, e.length = 32) → At x p.toNat es.flatten → p.toNat + 32 * es.length = x.length → es.length < n → k.toNat + es.length < 2 ^ 40 →
    (count n x p k).toNat = k.toNat + (es.filter (has name)).length := by
  have lx : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  induction es with
  | nil =>
    intro n p k _ _ hp hc _
    cases n with
    | zero => simp at hc
    | succ n => rw [count, if_neg (by rw [lt', lx]; simp at hp; omega)]; simp
  | cons e es ih =>
    intro n p k hl ha hp hc hk
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at hp hc hk
      have he := hl e (by simp)
      have fl := Step.flat_len id 32 es (fun a h => hl a (by simp [h])); rw [List.flatMap_id] at fl
      have b := ha.1; rw [List.flatten_cons, List.length_append, he, fl] at b
      have a1 : At x p.toNat e := by have := ha.sub 0 32 (by simp [he]); rw [List.flatten_cons, List.drop_zero, List.take_left' he] at this; exact this
      have a2 : At x (p + 32).toNat es.flatten := by
        have := ha.sub 32 (32 * es.length) (by simp [he, fl]); rw [List.flatten_cons, List.drop_left' he, List.take_of_length_le (by omega)] at this
        rw [ad _ _ (by simp; omega)]; exact this
      have p32 : (p + 32).toNat = p.toNat + 32 := by rw [ad _ _ (by simp; omega)]; rfl
      have r0 := a1.byte hx 0 (by rw [he]; decide); rw [UInt64.add_zero] at r0
      have r11 := a1.byte hx 11 (by rw [he]; decide); simp only [UInt64.reduceToNat] at r0 r11
      have al := alike_eq x hx 11 (e.take 11) name p 0 (by simp; omega) hn (by have := a1.sub 0 11 (by omega); simpa using this) h0
      have q5 : ((e.getD 0 0).toUInt64 != 0xE5) = decide (e.getD 0 0 ≠ 0xE5) := by rw [bne, show (0xE5 : UInt64) = (0xE5 : UInt8).toUInt64 from rfl, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, u8c]
      have test : (rd x p != 0xE5 && rd x (p + 11) &&& 8 == 0 && alike 11 x p 0 == 1) = has name e := by
        rw [r0, r11, bit8, al, q5]; unfold has Dir.listed; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [count, if_pos (by rw [lt', lx]; omega), test, List.filter_cons]
      cases has name e with
      | true =>
        have k1 : (k + 1).toNat = k.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
        rw [if_pos rfl, if_pos rfl, ih n _ _ (fun a h => hl a (by simp [h])) a2 (by omega) (by omega) (by omega), k1, List.length_cons]; omega
      | false => rw [if_neg (by simp), if_neg (by simp), ih n _ _ (fun a h => hl a (by simp [h])) a2 (by omega) (by omega) (by omega)]
/-- **once or not**, for all entries -/
theorem m_eq (name : List UInt8) (hn : name.length = 11) (es : List (List UInt8)) (hl : ∀ e ∈ es, e.length = 32) (hs : es.length < 2 ^ 30) : m (name ++ es.flatten) = [if (es.filter (has name)).length = 1 then 1 else 0] := by
  have fl := Step.flat_len id 32 es hl; rw [List.flatMap_id] at fl
  have lx : (name ++ es.flatten).length = 11 + 32 * es.length := by rw [List.length_append, hn, fl]
  have c := count_eq (name ++ es.flatten) (by omega) name hn ⟨by simp, by simp⟩ es (len' (name ++ es.flatten)) 11 0 hl ⟨by rw [lx, fl]; simp, by rw [show (11 : UInt64).toNat = 11 from rfl, List.drop_left' hn, List.take_length]⟩ (by rw [lx]; rfl) (by simp only [len', lx]; omega) (by simp; omega)
  have : (count (len' (name ++ es.flatten)) (name ++ es.flatten) 11 0 == 1) = decide ((es.filter (has name)).length = 1) := by
    rw [eq', c]; simp
  unfold m; rw [this]; by_cases q : (es.filter (has name)).length = 1 <;> simp [q, put]
/-- The loop of start/find.h over the names of a path, as defined here: `dir` for the names before it, then `once`. `rounds`: how often `dir` may be started. -/
def loop (D : Nat → List UInt8) (rounds : Nat) (l : List (List UInt8)) : Bool := (List.range l.length).all fun i =>
  match Dir.around D (l.take i) rounds [] with | some (some es) => m (l.getD i [] ++ es) = [1] | _ => false
/-- **the loop is `once` of the specification**, on every disk -/
theorem loop_eq (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (l : List (List UInt8)) (hp : ∀ a ∈ l, a.length = 11) (hl : l.length < 256) : loop D (total D + 2) l = Volumes.once D l := by
  unfold loop Volumes.once; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [Dir.dir_shows D hD (l.take i) (fun a h => hp a (List.mem_of_mem_take h)) (by simp; omega)]
  have hn : (l.getD i []).length = 11 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hp _ (List.getElem_mem _)
  cases h : inside D (l.take i) with
  | none => simp
  | some es =>
    obtain ⟨h1, h2⟩ := Entries.inside_ok D hD _ es h
    simp only [Option.map_some, m_eq _ hn es h1 h2, decide_eq_true_eq, Option.some.injEq]
    have : (fun e => decide (Dir.listed e = true ∧ e.take 11 = l.getD i [])) = has (l.getD i []) := rfl
    rw [this]; by_cases q : (es.filter (has (l.getD i []))).length = 1 <;> simp [q]
end Once
