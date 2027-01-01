/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The program that nano compiles decides as `decideCall` does. So it keeps the promise. -/
import Box.Program
import Box.Proof
namespace Box

def le8 (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]
def words (l : List UInt64) : List UInt8 := l.flatMap le8
def pairs (l : List Range) : List UInt64 := l.flatMap fun r => [r.first, r.count]

/-- what the adapter writes for the program -/
def encode (u : Setup) (c : Call) : List UInt8 :=
  words ([u.start, u.length, u.blocks, u.read.length.toUInt64, u.write.length.toUInt64,
    c.number, c.a0, c.a1, c.a2] ++ pairs u.read ++ pairs u.write)
/-- what the adapter reads from the program's output -/
def decode (o : List UInt8) : Act :=
  let k := w8 o 0
  if k = 1 then .print (w8 o 8) (w8 o 16) else if k = 2 then .read (w8 o 8) (w8 o 16)
  else if k = 3 then .write (w8 o 8) (w8 o 16) else if k = 4 then .stop else .answer (w8 o 8)
def nanoDecide : Decide := fun u c => decode (m (encode u c))

theorem words_length (l : List UInt64) : (words l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [words, le8] at ih ⊢; omega

theorem bytes_back (v : UInt64) :
    v.toUInt8.toUInt64 + ((v >>> 8).toUInt8.toUInt64 <<< 8) + ((v >>> 16).toUInt8.toUInt64 <<< 16) +
    ((v >>> 24).toUInt8.toUInt64 <<< 24) + ((v >>> 32).toUInt8.toUInt64 <<< 32) +
    ((v >>> 40).toUInt8.toUInt64 <<< 40) + ((v >>> 48).toUInt8.toUInt64 <<< 48) +
    ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.toNat_inj.1
  have := v.toNat_lt
  simp [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem w8_at (pre post : List UInt8) (v p : UInt64) (hp : p.toNat = pre.length)
    (small : pre.length + 8 < 2 ^ 64) : w8 (pre ++ le8 v ++ post) p = v := by
  have at_ : ∀ (j : UInt64) (h : j.toNat < 8), rd (pre ++ le8 v ++ post) (p + j) =
      ((le8 v)[j.toNat]'(by simpa [le8] using h)).toUInt64 := by
    intro j h
    have e : (p + j).toNat = pre.length + j.toNat := by rw [UInt64.toNat_add]; omega
    unfold rd
    rw [e, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [le8] using h), List.getElem?_eq_getElem]
    rfl
  have z : rd (pre ++ le8 v ++ post) p = v.toUInt8.toUInt64 := by
    have := at_ 0 (by decide)
    simpa [le8] using this
  unfold w8
  rw [z, at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide), at_ 4 (by decide),
    at_ 5 (by decide), at_ 6 (by decide), at_ 7 (by decide)]
  exact bytes_back v

theorem w8_word (l : List UInt64) (i : Nat) (p v : UInt64) (h : l[i]? = some v)
    (hp : p.toNat = 8 * i) (small : 8 * l.length + 8 < 2 ^ 64) : w8 (words l) p = v := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.1 h
  have split : l = l.take i ++ v :: l.drop (i + 1) := by
    rw [← hv, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have e : words l = words (l.take i) ++ le8 v ++ words (l.drop (i + 1)) := by
    conv => lhs; rw [split]
    simp [words]
  rw [e]
  apply w8_at
  · rw [words_length, List.length_take]; omega
  · rw [words_length, List.length_take]; omega

theorem pairs_length (l : List Range) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs] at ih ⊢; omega

theorem has_eq (ws : List UInt64) (small : 8 * ws.length + 8 < 2 ^ 64) (b : UInt64) :
    ∀ (l : List Range) (n : Nat) (pre post : List UInt64) (p k : UInt64),
    ws = pre ++ pairs l ++ post → p.toNat = 8 * pre.length → k.toNat = l.length → l.length ≤ n →
    has n (words ws) p k b = if allowed l b then 1 else 0 := by
  intro l
  induction l with
  | nil =>
    intro n pre post p k _ _ hk _
    have : k = 0 := UInt64.toNat_inj.1 hk
    subst this
    cases n <;> simp [has, allowed]
  | cons r l ih =>
    intro n pre post p k e hp hk hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have len : ws.length = pre.length + (2 * l.length + 2) + post.length := by
        rw [e]; simp [pairs_length]; omega
      have f : w8 (words ws) p = r.first :=
        w8_word _ pre.length _ _ (by rw [e]; simp [pairs]) hp small
      have p8_ : (p + 8).toNat = 8 * (pre.length + 1) := by
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have c : w8 (words ws) (p + 8) = r.count :=
        w8_word _ (pre.length + 1) _ _ (by rw [e]; simp [pairs]) p8_ small
      have k0 : ¬ k = 0 := fun h => by rw [h] at hk; simp at hk
      have k1 : (k - 1).toNat = l.length := by
        have q : (1 : UInt64) ≤ k := by
          rw [UInt64.le_iff_toNat_le, hk]; simp
        rw [UInt64.toNat_sub_of_le _ _ q, hk]; simp
      have p16 : (p + 16).toNat = 8 * (pre ++ [r.first, r.count]).length := by
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; simp; omega
      have rest := ih n (pre ++ [r.first, r.count]) post _ _ (by rw [e]; simp [pairs]) p16 k1
        (by simpa using hn)
      simp only [has, beq_iff_eq, k0, ite_false, f, c, allowed, Bool.and_eq_true,
        decide_eq_true_eq]
      split
      · rfl
      · exact rest

theorem p8_eq (x o : List UInt8) (v : UInt64) : p8 x o v = o ++ le8 v := by
  simp [p8, put, le8]
theorem out_eq (x : List UInt8) (k p q : UInt64) : out x k p q = words [k, p, q] := by
  simp [out, p8_eq, words]

theorem decode_out (x : List UInt8) (k p q : UInt64) : decode (out x k p q) =
    if k = 1 then .print p q else if k = 2 then .read p q else if k = 3 then .write p q
    else if k = 4 then .stop else .answer p := by
  have a : w8 (words [k, p, q]) 0 = k := w8_word _ 0 _ _ rfl rfl (by simp)
  have b : w8 (words [k, p, q]) 8 = p := w8_word _ 1 _ _ rfl rfl (by simp)
  have c : w8 (words [k, p, q]) 16 = q := w8_word _ 2 _ _ rfl rfl (by simp)
  simp only [decode, out_eq, a, b, c]

/-- The compiled program's source decides as the promise was proved for. -/
theorem nano_decides (u : Setup) (c : Call) (few : u.read.length + u.write.length < 2 ^ 32) :
    nanoDecide u c = decideCall u c := by
  let ws := [u.start, u.length, u.blocks, u.read.length.toUInt64, u.write.length.toUInt64,
    c.number, c.a0, c.a1, c.a2] ++ pairs u.read ++ pairs u.write
  have len : ws.length = 9 + 2 * u.read.length + 2 * u.write.length := by
    simp [ws, pairs_length]; omega
  have small : 8 * ws.length + 8 < 2 ^ 64 := by omega
  have x : encode u c = words ws := rfl
  have word : ∀ i (p v : UInt64), ws[i]? = some v → p.toNat = 8 * i → w8 (words ws) p = v :=
    fun i p v h hp => w8_word ws i p v h hp small
  have w0 := word 0 0 u.start rfl rfl
  have w1 := word 1 8 u.length rfl rfl
  have w2 := word 2 16 u.blocks rfl rfl
  have w3 := word 3 24 u.read.length.toUInt64 rfl rfl
  have w4 := word 4 32 u.write.length.toUInt64 rfl rfl
  have w5 := word 5 40 c.number rfl rfl
  have w6 := word 6 48 c.a0 rfl rfl
  have w7 := word 7 56 c.a1 rfl rfl
  have w9 := word 8 64 c.a2 rfl rfl
  have nr : (u.read.length.toUInt64).toNat = u.read.length := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have nw : (u.write.length.toUInt64).toNat = u.write.length := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have fuel : (words ws).length = 8 * ws.length := words_length _
  have hr : has (len' (words ws)) (words ws) 72 u.read.length.toUInt64 c.a0 =
      if allowed u.read c.a0 then 1 else 0 :=
    has_eq ws small _ u.read _ (ws.take 9) (pairs u.write) _ _ (by simp [ws]) (by simp [ws]) nr
      (by unfold len'; omega)
  have off : (72 + u.read.length.toUInt64 * 16).toNat = 8 * (ws.take 9 ++ pairs u.read).length := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, nr]; simp [ws, pairs_length]; omega
  have hw : has (len' (words ws)) (words ws) (72 + u.read.length.toUInt64 * 16)
      u.write.length.toUInt64 c.a0 = if allowed u.write c.a0 then 1 else 0 :=
    has_eq ws small _ u.write _ (ws.take 9 ++ pairs u.read) [] _ _ (by simp [ws]) off nw
      (by unfold len'; omega)
  have ins : ∀ a n, _root_.inside (words ws) a n = if Box.inside u a n then 1 else 0 := by
    intro a n
    simp only [_root_.inside, Box.inside, w0, w1, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split <;> simp
  have blk_ : ∀ (p k kind : UInt64) (l : List Range) (act : UInt64 → UInt64 → Act),
      has (len' (words ws)) (words ws) p k c.a0 = (if allowed l c.a0 then 1 else 0) →
      (∀ a b, decode (out (words ws) kind a b) = act a b) →
      decode (blk (words ws) p k kind) = block u c l act := by
    intro p k kind l act h d
    have e : ∀ n : UInt64, decode (out (words ws) 0 n 0) = .answer n := fun n => by
      rw [decode_out]; rfl
    simp only [blk, block, w0, w2, w6, w7, h, ins, errno]
    split
    · exact e _
    cases allowed l c.a0 <;> simp [e]
    cases Box.inside u c.a1 512 <;> simp [e, d]
  have e : ∀ n : UInt64, decode (out (words ws) 0 n 0) = .answer n := fun n => by
    rw [decode_out]; rfl
  unfold nanoDecide
  rw [x]
  simp only [m, decideCall, w3, w4, w5, w6, w7, w9, w0, beq_iff_eq, bne_iff_ne, ins, errno]
  split
  · rw [decode_out]; rfl
  split
  · split
    · exact e _
    split
    · exact e _
    cases Box.inside u c.a1 c.a2 <;> simp [e]
    rw [decode_out]; rfl
  split
  · exact blk_ _ _ _ _ _ hr (fun a b => by rw [decode_out]; rfl)
  split
  · exact blk_ _ _ _ _ _ hw (fun a b => by rw [decode_out]; rfl)
  exact e _

/-- THE PROMISE holds for the program's decision, with fewer than 2^32 ranges. -/
theorem nano_plays {R S} (a : Adapter R S) (v : Driver) (u : Setup)
    (few : u.read.length + u.write.length < 2 ^ 32) (sys : Nat → S) (w : World R) (n : Nat) :
    play a v nanoDecide u sys w n = play a v decideCall u sys w n := by
  have e : ∀ c, nanoDecide u c = decideCall u c := fun c => nano_decides u c few
  induction n with
  | zero => simp only [play]
  | succ n ih =>
    have f : nanoDecide u = decideCall u := funext e
    rw [play, play, ih, f]

/-- IT SERVES too. -/
theorem nano_serves (u : Setup) (c : Call) (few : u.read.length + u.write.length < 2 ^ 32)
    {R S} (a : Adapter R S) (v : Driver) (t : Nat) (w : World R) :
    perform a v t w (nanoDecide u c) = perform a v t w (decideCall u c) := by
  rw [nano_decides u c few]

end Box
