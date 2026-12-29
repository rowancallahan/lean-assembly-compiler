-- SPDX-License-Identifier: GPL-2.0-only
import ProgramList
import Dir
import Picture
import Drawn
/-! # nano/list.lean makes the text of the entries of a directory, as `tell` says -/
namespace Entries
open Fat Dir
/-! ## A line -/
theorem nib : ∀ b : UInt8, (hexd (b.toUInt64 >>> 4)).toUInt8 = hex (b.toNat / 16) ∧ (hexd (b.toUInt64 &&& 15)).toUInt8 = hex (b.toNat % 16) := allBytes (by decide +kernel)
theorem self : ∀ b : UInt8, (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127) && (b.toUInt64 != 46) && (b.toUInt64 != 47) && (b.toUInt64 != 92) && (decide (b.toUInt64 < 97) || decide (122 < b.toUInt64))) = decide (32 < b ∧ b < 127 ∧ b ≠ 46 ∧ b ≠ 47 ∧ b ≠ 92 ∧ ¬(97 ≤ b ∧ b ≤ 122)) := allBytes (by decide +kernel)
theorem chr_eq (x : List UInt8) (b : UInt8) (o : List UInt8) : chr x b.toUInt64 o = o ++ byteText b := by
  unfold chr byteText; rw [self]; simp only [decide_eq_true_eq]
  split
  · simp [put]
  · simp only [put, (nib b).1, (nib b).2]; simp [show txt "\\x" = [92, 120] by decide]
theorem trim_nil : trim [] = [] := rfl
theorem trim_cons (d : UInt8) (a : List UInt8) : trim (d :: a) = if trim a = [] ∧ d = 32 then [] else d :: trim a := by
  unfold trim; rw [List.reverse_cons, List.dropWhile_append]
  by_cases h : a.reverse.dropWhile (· == 32) = []
  · by_cases q : d = 32 <;> simp [h, q]
  · simp [h]
theorem trim_pre (a : List UInt8) : trim a = a.take (trim a).length ∧ (trim a).length ≤ a.length := by
  induction a with
  | nil => simp [trim_nil]
  | cons d a ih =>
    rw [trim_cons]; split
    · simp
    · simp only [List.length_cons, List.take_succ_cons]; exact ⟨by rw [← ih.1], by omega⟩
section
variable (x : List UInt8) (hx : x.length < 2 ^ 42)
include hx
theorem head {p : UInt64} {d : UInt8} {a : List UInt8} (h : At x p.toNat (d :: a)) : rd x p = d.toUInt64 ∧ (p + 1).toNat = p.toNat + 1 ∧ At x (p + 1).toNat a := by
  have b := h.1; simp only [List.length_cons] at b
  have e : (p + 1).toNat = p.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
  have r := h.byte hx 0 (by simp); rw [UInt64.add_zero] at r
  have t := h.sub 1 a.length (by simp; omega)
  rw [List.drop_succ_cons, List.drop_zero, List.take_length] at t
  exact ⟨r, e, by rw [e]; exact t⟩
theorem nam_eq (a : List UInt8) : ∀ (n : Nat) (i e : UInt64) (o : List UInt8), At x i.toNat a → e.toNat = i.toNat + a.length → a.length ≤ n → nam n x i e o = o ++ a.flatMap byteText := by
  induction a with
  | nil => intro n i e o _ h _; have : ¬ i < e := by rw [lt', h]; simp
           cases n <;> simp [nam, this]
  | cons d a ih =>
    intro n i e o h he hn
    obtain ⟨h1, h2, h3⟩ := head x hx h
    simp only [List.length_cons] at he hn
    cases n with
    | zero => omega
    | succ n => rw [nam, if_pos (by rw [lt']; omega), h1, chr_eq, ih n _ e _ h3 (by omega) (by omega)]; simp
theorem las_eq (a : List UInt8) : ∀ (n : Nat) (i e t : UInt64), At x i.toNat a → e.toNat = i.toNat + a.length → a.length ≤ n → (las n x i e t).toNat = if trim a = [] then t.toNat else i.toNat + (trim a).length := by
  induction a with
  | nil => intro n i e t _ h _; have : ¬ i < e := by rw [lt', h]; simp
           cases n <;> simp [las, this, trim_nil]
  | cons d a ih =>
    intro n i e t h he hn
    obtain ⟨h1, h2, h3⟩ := head x hx h
    simp only [List.length_cons] at he hn
    cases n with
    | zero => omega
    | succ n =>
      rw [las, if_pos (by rw [lt']; omega), h1, ih n _ e _ h3 (by omega) (by omega), trim_cons]
      have q : (d.toUInt64 == 32) = decide (d = 32) := by rw [Bool.eq_iff_iff, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      rw [q]
      by_cases k : trim a = [] <;> by_cases k2 : d = 32 <;> simp [k, k2, h2] <;> omega
theorem full_eq (p : UInt64) (e o : List UInt8) (he : e.length = 32) (h : At x p.toNat e) : full x p o = o ++ nameText e := by
  have b := h.1; rw [he] at b
  have p8 : (p + 8).toNat = p.toNat + 8 := by rw [ad _ _ (by simp; omega)]; rfl
  have p11 : (p + 11).toNat = p.toNat + 11 := by rw [ad _ _ (by simp; omega)]; rfl
  have a1 : At x p.toNat (e.take 8) := by have := h.sub 0 8 (by omega); simpa using this
  have a2 : At x (p + 8).toNat ((e.drop 8).take 3) := by have := h.sub 8 3 (by omega); rwa [← p8] at this
  have l1 : (e.take 8).length = 8 := by simp; omega
  have l2 : ((e.drop 8).take 3).length = 3 := by simp; omega
  have part : ∀ (q : UInt64) (a : List UInt8), At x q.toNat a → At x q.toNat (trim a) := fun q a k => by
    have := k.sub 0 (trim a).length (by have := (trim_pre a).2; omega)
    rw [List.drop_zero, ← (trim_pre a).1] at this; simpa using this
  have e1 := las_eq x hx _ 8 p (p + 8) p a1 (by rw [l1, p8]) (by omega)
  have e2 := las_eq x hx _ 3 (p + 8) (p + 11) (p + 8) a2 (by rw [l2, p8, p11]) (by omega)
  have t1 := (trim_pre (e.take 8)).2; have t2 := (trim_pre ((e.drop 8).take 3)).2
  unfold full nameText; dsimp only
  rw [nam_eq x hx _ 8 p _ o (part p _ a1) (by rw [e1]; split <;> simp_all) (by omega)]
  by_cases k : trim ((e.drop 8).take 3) = []
  · rw [if_neg (by rw [lt', e2, if_pos k]; omega), if_pos k, List.append_nil]
  · have : 0 < (trim ((e.drop 8).take 3)).length := List.length_pos_iff.2 k
    rw [if_pos (by rw [lt', e2, if_neg k]; omega), if_neg k, nam_eq x hx _ 3 _ _ _ (part _ _ a2) (by rw [e2, if_neg k]) (by omega)]; simp [put]
end
/-! ## What the text tells -/
theorem byteText_eq : ∀ b : UInt8, byteText b ≠ [] ∧ ∀ c ∈ byteText b, 32 < c ∧ c < 127 ∧ c ≠ 46 ∧ c ≠ 47 := allBytes (by decide +kernel)
theorem name_visible (e : List UInt8) : ∀ c ∈ nameText e, 32 < c ∧ c < 127 := by
  intro c hc; unfold nameText at hc; dsimp only at hc
  have part : ∀ l : Text, c ∈ l.flatMap byteText → 32 < c ∧ c < 127 := fun l h => by obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h; have := (byteText_eq b).2 c h; exact ⟨this.1, this.2.1⟩
  rcases List.mem_append.1 hc with h | h
  · exact part _ h
  · split at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact part _ h
/-- **A line for each entry:** whatever bytes a name has, its line has one newline, the last byte, and otherwise only visible characters and spaces. -/
theorem line_visible (more : Bool) (e : List UInt8) : ∃ t, lineOf more e = t ++ [10] ∧ ∀ c ∈ t, 32 ≤ c ∧ c < 127 := by
  refine ⟨_, rfl, fun c hc => ?_⟩
  have nm : c ∈ nameText e → 32 ≤ c ∧ c < 127 := fun h => ⟨UInt8.le_of_lt (name_visible e c h).1, (name_visible e c h).2⟩
  rcases List.mem_append.1 hc with hc | hc
  · split at hc
    · simp only [List.mem_append] at hc; rcases hc with (h | h) | h
      · exact (by decide : ∀ c ∈ txt "dir ", 32 ≤ c ∧ c < 127) c h
      · exact nm h
      · exact (by decide : ∀ c ∈ txt "/", 32 ≤ c ∧ c < 127) c h
    · simp only [List.mem_append] at hc; rcases hc with (h | h) | h
      · have := digits_small _ c h; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
      · exact (by decide : ∀ c ∈ txt " ", 32 ≤ c ∧ c < 127) c h
      · exact nm h
  · split at hc
    · exact (by decide : ∀ c ∈ txt " long name", 32 ≤ c ∧ c < 127) c hc
    · simp at hc
/-! ## The entries -/
theorem lit_eq (n : Nat) : ∀ (x : List UInt8) (s : UInt64) (o : List UInt8), lit n x s o = o ++ Step.letters n s := by
  induction n with
  | zero => intro x s o; simp [lit, Step.letters]
  | succ n ih => intro x s o; rw [lit, Step.letters]; simp only [beq_iff_eq]; split
                 · simp
                 · rw [ih]; simp [put]
theorem and1 (a : UInt64) : (a &&& 1).toNat = a.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 1
theorem and255 (a : UInt64) : (a &&& 255).toNat = a.toNat % 256 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 8
theorem sum_step (s b : UInt8) : ((s.toUInt64 >>> 1) + (s.toUInt64 &&& 1) * 128 + b.toUInt64) &&& 255 = (s / 2 + s % 2 * 128 + b).toUInt64 := by
  apply UInt64.toNat_inj.1; rw [and255]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, and1, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_div, UInt8.toNat_mod, UInt64.reduceToNat, UInt8.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  have := s.toNat_lt; have := b.toNat_lt; omega
section
variable (x : List UInt8) (hx : x.length < 2 ^ 42)
include hx
theorem sum_eq (n : Nat) : ∀ (p : UInt64) (a : List UInt8) (s : UInt8), a.length = n → At x p.toNat a → sum n x p s.toUInt64 = (a.foldl (fun s b => s / 2 + s % 2 * 128 + b) s).toUInt64 := by
  induction n with
  | zero => intro p a s h _; have : a = [] := List.eq_nil_of_length_eq_zero h
            subst this; rfl
  | succ n ih =>
    intro p a s h ha
    cases a with
    | nil => simp at h
    | cons b a => obtain ⟨h1, _, h3⟩ := head x hx ha; rw [sum, h1, sum_step, ih _ a _ (by simpa using h) h3]; rfl
theorem l4_same (p : UInt64) (e : List UInt8) (he : e.length = 32) (h : At x p.toNat e) : (l4 x (p + 28)).toNat = le e 28 4 := by
  have b := h.1; rw [he] at b
  have p28 : (p + 28).toNat = p.toNat + 28 := by rw [ad _ _ (by simp; omega)]; rfl
  have a1 : p + 28 + 1 = p + 29 := by rw [UInt64.add_assoc]; rfl
  have a2 : p + 28 + 2 = p + 30 := by rw [UInt64.add_assoc]; rfl
  have a3 : p + 28 + 3 = p + 31 := by rw [UInt64.add_assoc]; rfl
  have r0 := h.rd hx 28 (by rw [he]; decide); have r1 := h.rd hx 29 (by rw [he]; decide); have r2 := h.rd hx 30 (by rw [he]; decide); have r3 := h.rd hx 31 (by rw [he]; decide)
  have b0 := rd_lt x (p + 28); have b1 := rd_lt x (p + 29); have b2 := rd_lt x (p + 30); have b3 := rd_lt x (p + 31)
  unfold l4; rw [a1, a2, a3]; simp only [le, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reduceAdd] at *
  rw [← r0, ← r1, ← r2, ← r3]; omega
theorem ent_eq (p : UInt64) (e o : List UInt8) (he : e.length = 32) (h : At x p.toNat e) (y : UInt64) : ent x p y o = o ++ lineOf (y == 1) e := by
  have r11 := h.byte hx 11 (by rw [he]; decide); simp only [UInt64.reduceToNat] at r11
  have r28 := l4_same x hx p e he h
  have w1 : Step.letters 8 0x20726964 = txt "dir " := by decide +kernel
  have w2 : Step.letters 8 0x6e20676e6f6c20 ++ Step.letters 8 0x656d61 = txt " long name" := by decide +kernel
  have w3 : txt " " = [32] ∧ txt "/" = [47] := by decide
  have q : (if (rd x (p + 11) &&& 16 == 0) = true then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47) = o ++ (if isDir e then txt "dir " ++ nameText e ++ txt "/" else digits (le e 28 4) ++ txt " " ++ nameText e) := by
    rw [r11, bit16]
    by_cases c16 : e.getD 11 0 &&& 16 = 0
    · rw [if_pos (by simpa using c16), if_neg (fun k : isDir e => k c16), full_eq x hx p e _ he h, dec20, r28, w3.1]; simp [put]
    · rw [if_neg (by simpa using c16), if_pos (show isDir e from c16), full_eq x hx p e _ he h, lit_eq, w1, w3.2]; simp [put]
  unfold ent; dsimp only; rw [q, lineOf]
  by_cases c : (y == 1) = true
  · rw [if_pos c, if_pos c, lit_eq, lit_eq, ← w2]; simp [put]
  · rw [if_neg c, if_neg c]; simp [put]
theorem bit15 : ∀ k : UInt8, (k.toUInt64 &&& 63 == 15) = decide (k &&& 63 = 15) := allBytes (by decide +kernel)
theorem go_eq (es : List (List UInt8)) : ∀ (n : Nat) (p h u : UInt64) (k : UInt8) (o : List UInt8), (∀ e ∈ es, e.length = 32) → At x p.toNat es.flatten → p.toNat + 32 * es.length = x.length → es.length < n → h.toNat + u.toNat + es.length < 2 ^ 40 →
    go n x p h k.toUInt64 u o = o ++ tell h.toNat k u.toNat es := by
  have lx : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have z : (0 : UInt8).toUInt64 = 0 := rfl
  induction es with
  | nil =>
    intro n p h u k o _ _ hp hn hb
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_nil] at hp hb
      have s0 : (u + h).toNat = u.toNat + h.toNat := ad _ _ (by omega)
      rw [go, if_neg (by rw [lt', lx]; omega), tell]
      have : (u + h == 0) = decide (u.toNat + h.toNat = 0) := by rw [eq', s0]; rfl
      rw [this]; by_cases q : u.toNat + h.toNat = 0
      · rw [if_pos (by simpa using q), if_pos q]; simp
      · rw [if_neg (by simpa using q), if_neg q, lit_eq, lit_eq, lit_eq, lit_eq, lit_eq, dec20, s0,
          show txt " pieces of long names belong to nothing" = Step.letters 8 0x2073656365697020 ++ (Step.letters 8 0x20676e6f6c20666f ++ (Step.letters 8 0x65622073656d616e ++ (Step.letters 8 0x206f7420676e6f6c ++ Step.letters 8 0x676e6968746f6e))) by decide +kernel]
        simp [put]
  | cons e es ih =>
    intro n p h u k o hl ha hp hn hb
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at hp hn hb
      have he := hl e (by simp)
      have fl := Step.flat_len id 32 es (fun a h => hl a (by simp [h])); rw [List.flatMap_id] at fl
      have b := ha.1; rw [List.flatten_cons, List.length_append, he, fl] at b
      have a1 : At x p.toNat e := by have := ha.sub 0 32 (by simp [he]); rw [List.flatten_cons, List.drop_zero, List.take_left' he] at this; exact this
      have a2 : At x (p + 32).toNat es.flatten := by
        have := ha.sub 32 (32 * es.length) (by simp [he, fl]); rw [List.flatten_cons, List.drop_left' he, List.take_of_length_le (by omega)] at this
        rw [ad _ _ (by simp; omega)]; exact this
      have p32 : (p + 32).toNat = p.toNat + 32 := by rw [ad _ _ (by simp; omega)]; rfl
      have next := fun h' u' k' o' hb' => ih n (p + 32) h' u' k' o' (fun a h => hl a (by simp [h])) a2 (by rw [p32]; omega) (by omega) hb'
      have r0 := a1.byte hx 0 (by rw [he]; decide); rw [UInt64.add_zero] at r0
      have r11 := a1.byte hx 11 (by rw [he]; decide); have r13 := a1.byte hx 13 (by rw [he]; decide)
      simp only [UInt64.reduceToNat] at r0 r11 r13
      have n0 : (e.take 11).length = 11 := by simp; omega
      have sm := sum_eq x hx 11 p (e.take 11) 0 n0 (by have := a1.sub 0 11 (by omega); simpa using this)
      rw [z] at sm
      have s0 : (u + h).toNat = u.toNat + h.toNat := ad _ _ (by omega)
      have s1 : (h + 1).toNat = h.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
      have h0 : (h == 0) = decide (h.toNat = 0) := by rw [eq']; rfl
      have same : ∀ a b : UInt8, (a.toUInt64 == b.toUInt64) = decide (a = b) := fun a b => by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      have q5 := same (e.getD 0 0) 0xE5; rw [show (0xE5 : UInt8).toUInt64 = 0xE5 from rfl] at q5
      rw [go, if_pos (by rw [lt', lx]; omega), r0, r11, r13, bit15 x hx, bit8, q5, sm, same, same, h0, bne, h0, tell]
      by_cases c5 : e.getD 0 0 = 0xE5
      · rw [if_pos (by simpa using c5), if_pos c5]; have := next 0 (u + h) 0 o (by rw [s0]; simp; omega); rw [z, s0] at this; exact this
      rw [if_neg (by simpa using c5), if_neg c5]
      by_cases cp : e.getD 11 0 &&& 63 = 15
      · rw [if_pos (by simpa using cp), if_pos (show piece e = true by simpa [piece] using cp)]
        by_cases y : h.toNat = 0 ∨ e.getD 13 0 = k
        · rw [if_pos (by simpa using y), if_pos y, next (h + 1) u _ o (by rw [s1]; omega), s1]
        · rw [if_neg (by simpa using y), if_neg y, next 1 (u + h) _ o (by rw [s0]; simp; omega), s0]; rfl
      rw [if_neg (by simpa using cp), if_neg (show ¬piece e = true by simpa [piece] using cp)]
      by_cases c8 : e.getD 11 0 &&& 8 = 0
      · rw [if_pos (by simpa using c8), if_pos (show Dir.listed e = true by simpa [Dir.listed] using ⟨c5, c8⟩)]
        by_cases y : h.toNat ≠ 0 ∧ sumOf (e.take 11) = k
        · rw [if_pos (by simpa [sumOf] using y), if_pos y]; have := next 0 u 0 (ent x p 1 o) (by simp; omega); rw [z] at this; rw [this, ent_eq x hx p e o he a1]; simp
        · rw [if_neg (by simpa [sumOf] using y), if_neg y]; have := next 0 (u + h) 0 (ent x p 0 o) (by rw [s0]; simp; omega); rw [z] at this; rw [this, ent_eq x hx p e o he a1, s0]; simp
      · rw [if_neg (by simpa using c8), if_neg (show ¬Dir.listed e = true by simpa [Dir.listed] using fun _ => c8)]; have := next 0 (u + h) 0 o (by rw [s0]; simp; omega); rw [z, s0] at this; exact this
end
/-- **The text of a directory**, for all entries -/
theorem m_eq (es : List (List UInt8)) (hl : ∀ e ∈ es, e.length = 32) (hn : es.length < 2 ^ 30) : m es.flatten = tell 0 0 0 es := by
  have fl := Step.flat_len id 32 es hl; rw [List.flatMap_id] at fl
  cases es with
  | nil => rfl
  | cons e es =>
    unfold m; rw [show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl]
    have := go_eq (e :: es).flatten (by omega) (e :: es) (len' (e :: es).flatten) 0 0 0 0 [] hl ⟨by simp, by rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, List.take_length]⟩ (by rw [fl]; simp) (by simp only [len', fl, List.length_cons]; omega) (by simp at hn ⊢; omega)
    exact this
/-- every line of `tell`: a listed entry has one -/
theorem tell_has (es : List (List UInt8)) (e : List UInt8) (he : e ∈ es) (h : listed e = true) : ∀ n k lost, ∃ b, lineOf b e <:+: tell n k lost es := by
  have q : e.getD 0 0 ≠ 0xE5 ∧ e.getD 11 0 &&& 8 = 0 := by simpa [Dir.listed] using h
  have np : piece e = false := by
    have : ∀ a : UInt8, a &&& 8 = 0 → decide (a &&& 63 = 15) = false := fun a => (allBytes (P := fun a => a &&& 8 = 0 → decide (a &&& 63 = 15) = false) (by decide +kernel)) a
    exact this _ q.2
  induction es with
  | nil => simp at he
  | cons a es ih =>
    intro n k lost; rw [tell]
    rcases List.mem_cons.1 he with rfl | he
    · rw [if_neg q.1, if_neg (by simp [np]), if_pos h]; split
      · exact ⟨true, (List.prefix_append _ _).isInfix⟩
      · exact ⟨false, (List.prefix_append _ _).isInfix⟩
    · have ih := ih he
      have cons : ∀ (l : Text) n k lost, ∃ b, lineOf b e <:+: l ++ tell n k lost es := fun l n k lost => by obtain ⟨b, i⟩ := ih n k lost; exact ⟨b, i.trans (List.suffix_append _ _).isInfix⟩
      split
      · exact ih _ _ _
      · split
        · split <;> exact ih _ _ _
        · split
          · split <;> exact cons _ _ _ _
          · exact ih _ _ _
/-- the entries of a directory: 32 bytes each, not too many -/
theorem inside_ok (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (es : List (List UInt8)) (h : inside D path = some es) : (∀ e ∈ es, e.length = 32) ∧ es.length < 2 ^ 30 := by
  unfold inside at h
  obtain ⟨V, h1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
  have pv : V.per ≤ 128 := by obtain ⟨e, m, _⟩ := vol_some _ V h1; rw [e]; dsimp only; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega
  have cl : ∀ c, (∀ e ∈ clusterEntries D V c, e.length = 32) ∧ (clusterEntries D V c).length ≤ 2048 := by
    intro c; constructor
    · intro e he; obtain ⟨s, _, he⟩ := List.mem_flatMap.1 he; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hi; simp [hD]; omega
    · have : ∀ l : List Nat, (l.flatMap fun s => entries (D s)).length = 16 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [entries]; omega
      unfold clusterEntries; rw [this]; simp; omega
  have go : ∀ (n c : Nat) (es : List (List UInt8)), all D V n c = some es → (∀ e ∈ es, e.length = 32) ∧ es.length ≤ 2048 * n := by
    intro n; induction n with
    | zero => intro c es h; simp [all] at h
    | succ n ih =>
      intro c es h; rw [all] at h; dsimp only at h
      have t1 : ∀ e ∈ (clusterEntries D V c).takeWhile (·.getD 0 0 != 0), e.length = 32 := fun e he => (cl c).1 e ((List.takeWhile_sublist _).subset he)
      have t2 : ((clusterEntries D V c).takeWhile (·.getD 0 0 != 0)).length ≤ 2048 := Nat.le_trans (List.takeWhile_sublist _).length_le (cl c).2
      split at h
      · split at h
        · cases h; exact ⟨t1, by omega⟩
        · obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨g1, g2⟩ := ih _ r g
          exact ⟨fun e he => by rcases List.mem_append.1 he with he | he; exact t1 e he; exact g1 e he, by rw [List.length_append]; omega⟩
      · simp at h
  obtain ⟨g1, g2⟩ := go _ _ _ h; exact ⟨g1, by omega⟩
/-- **`dir` and `list` together give the directory as `listing` says**, on every disk, also a damaged one. -/
theorem listing_shows (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256) :
    (Dir.around D path (total D + 2) []).map (·.map m) = some (listing D path) := by
  rw [Dir.dir_shows D hD path hp hl]; unfold listing
  cases h : inside D path with
  | none => rfl
  | some es => obtain ⟨h1, h2⟩ := inside_ok D hD path es h; simp only [Option.map_some, m_eq es h1 h2]
end Entries
