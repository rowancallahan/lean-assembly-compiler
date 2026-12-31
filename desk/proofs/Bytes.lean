-- SPDX-License-Identifier: GPL-2.0-only
import Num
import ProgramStep
/-! # What the loops of the programs do with the bytes of a tree -/
namespace Desk
theorem node_at {x p k w s} (h : At x p (node k w s)) (hk : k < 256) (hw : w < 256) (hs : s < 65536) : at' x p = k ∧ (at' x (p + 1) = w ∧ two x (p + 2) = s) := by
  have h0 := h.get 0 (by rw [node_len]; decide); have h1 := h.get 1 (by rw [node_len]; decide); have h2 := h.get 2 (by rw [node_len]; decide); have h3 := h.get 3 (by rw [node_len]; decide)
  simp [node] at h0 h1 h2 h3; unfold two; rw [h0, h1, h2, show p + 2 + 1 = p + 3 from rfl, h3]; omega
/-- a layout with two halves -/
theorem halves_at {x p k} {l r : Tree} (h : At x p (node k 0 0 ++ l.bytes ++ r.bytes)) (hk : k < 256) : at' x p = k ∧ (At x (p + 4) l.bytes ∧ At x (p + 4 + 4 * l.nodes) r.bytes) := by
  have a := h.right; rw [List.length_append, node_len, bytes_len, ← Nat.add_assoc] at a; exact ⟨(node_at h.left.left hk (by decide) (by decide)).1, h.left.right, a⟩
theorem skip_eq (x : List UInt8) (t : Tree) : ∀ n p, At x p t.bytes → t.nodes ≤ n → p + 4 * t.nodes < 4294967296 → skip n x (u p) = u (p + 4 * t.nodes) := by
  have two : ∀ (l r : Tree) (k : Nat), 0 < k → k < 256 → (∀ n p, At x p l.bytes → l.nodes ≤ n → p + 4 * l.nodes < 4294967296 → skip n x (u p) = u (p + 4 * l.nodes)) → (∀ n p, At x p r.bytes → r.nodes ≤ n → p + 4 * r.nodes < 4294967296 → skip n x (u p) = u (p + 4 * r.nodes)) →
      ∀ n p, At x p (node k 0 0 ++ l.bytes ++ r.bytes) → l.nodes + r.nodes + 1 ≤ n → p + 4 * (l.nodes + r.nodes + 1) < 4294967296 → skip n x (u p) = u (p + 4 * (l.nodes + r.nodes + 1)) := by
    intro l r k k0 hk hl hr n p h hn hp; obtain ⟨a, b, c⟩ := halves_at h hk
    cases n with
    | zero => omega
    | succ n =>
      rw [skip, rd_u x (by unfold BIG; omega), a, show (0 : UInt64) = u 0 from rfl, u_beq (by unfold BIG; omega) (by decide), if_neg (by simp; omega), show (4 : UInt64) = u 4 from rfl, u_add, hl n _ b (by omega) (by omega), hr n _ c (by omega) (by omega)]; congr 1; omega
  induction t with
  | pane q =>
    intro n p h hn hp; cases n with
    | zero => simp [Tree.nodes] at hn
    | succ n =>
      have a : at' x p = 0 := by have := h.get 0 (by rw [Tree.bytes, node_len]; decide); simpa [Tree.bytes, node] using this
      simp only [Tree.nodes] at hp; rw [skip, rd_u x (by unfold BIG; omega), a, if_pos (by decide), show (4 : UInt64) = u 4 from rfl, u_add]; rfl
  | beside l r hl hr => exact two l r 1 (by decide) (by decide) hl hr
  | above l r hl hr => exact two l r 2 (by decide) (by decide) hl hr
/-- where pane `f` is; and if it is behind this tree, the search goes on behind it -/
theorem spot_go (x : List UInt8) (t : Tree) : ∀ n p f, At x p t.bytes → t.nodes ≤ n → p + 4 * t.nodes < 4294967296 → f < 4294967296 →
    spot n x (u p) (u f) = if f < t.count then u (p + t.off f) else spot (n - t.nodes) x (u (p + 4 * t.nodes)) (u (f - t.count)) := by
  have two : ∀ (l r : Tree) (k : Nat), 0 < k → k < 256 →
      (∀ n p f, At x p l.bytes → l.nodes ≤ n → p + 4 * l.nodes < 4294967296 → f < 4294967296 → spot n x (u p) (u f) = if f < l.count then u (p + l.off f) else spot (n - l.nodes) x (u (p + 4 * l.nodes)) (u (f - l.count))) →
      (∀ n p f, At x p r.bytes → r.nodes ≤ n → p + 4 * r.nodes < 4294967296 → f < 4294967296 → spot n x (u p) (u f) = if f < r.count then u (p + r.off f) else spot (n - r.nodes) x (u (p + 4 * r.nodes)) (u (f - r.count))) →
      ∀ n p f, At x p (node k 0 0 ++ l.bytes ++ r.bytes) → l.nodes + r.nodes + 1 ≤ n → p + 4 * (l.nodes + r.nodes + 1) < 4294967296 → f < 4294967296 →
      spot n x (u p) (u f) = if f < l.count + r.count then u (p + if f < l.count then 4 + l.off f else 4 + 4 * l.nodes + r.off (f - l.count)) else spot (n - (l.nodes + r.nodes + 1)) x (u (p + 4 * (l.nodes + r.nodes + 1))) (u (f - (l.count + r.count))) := by
    intro l r k k0 hk hl hr n p f h hn hp hf; obtain ⟨a, b, c⟩ := halves_at h hk
    cases n with
    | zero => omega
    | succ n =>
      rw [spot, rd_u x (by unfold BIG; omega), a, show (0 : UInt64) = u 0 from rfl, show (u k != u 0) = true by rw [bne, u_beq (by unfold BIG; omega) (by decide)]; simp; omega, if_pos rfl, show (4 : UInt64) = u 4 from rfl, u_add, hl n _ f b (by omega) (by omega) hf]
      by_cases c1 : f < l.count
      · rw [if_pos c1, if_pos (by omega), if_pos c1]; congr 1; omega
      · rw [if_neg c1, hr _ _ _ c (by omega) (by omega) (by omega)]
        by_cases c2 : f < l.count + r.count
        · rw [if_pos (by omega), if_pos c2, if_neg c1]; congr 1; omega
        · rw [if_neg (by omega), if_neg c2, show n - l.nodes - r.nodes = n + 1 - (l.nodes + r.nodes + 1) by omega, show p + 4 + 4 * l.nodes + 4 * r.nodes = p + 4 * (l.nodes + r.nodes + 1) by omega, Nat.sub_sub]
  induction t with
  | pane q =>
    intro n p f h hn hp hf; cases n with
    | zero => simp [Tree.nodes] at hn
    | succ n =>
      have a : at' x p = 0 := by have := h.get 0 (by rw [Tree.bytes, node_len]; decide); simpa [Tree.bytes, node] using this
      simp only [Tree.nodes] at hp ⊢
      rw [spot, rd_u x (by unfold BIG; omega), a, if_neg (by decide), show (0 : UInt64) = u 0 from rfl, u_beq (by unfold BIG; omega) (by decide), show (Tree.pane q).count = 1 from rfl]
      by_cases c : f = 0
      · rw [if_pos (by simpa using c), if_pos (by omega)]; rfl
      · rw [if_neg (by simpa using c), if_neg (by omega), show (4 : UInt64) = u 4 from rfl, show (1 : UInt64) = u 1 from rfl, u_add, u_sub (by unfold BIG; omega) (by omega)]; rfl
  | beside l r hl hr => intro n p f h hn hp hf; rw [count_beside]; exact two l r 1 (by decide) (by decide) hl hr n p f h hn hp hf
  | above l r hl hr => intro n p f h hn hp hf; rw [count_above]; exact two l r 2 (by decide) (by decide) hl hr n p f h hn hp hf
theorem spot_eq {x : List UInt8} {t : Tree} {n p f : Nat} (h : At x p t.bytes) (hn : t.nodes ≤ n) (hp : p + 4 * t.nodes < 4294967296) (hf : f < t.count) : spot n x (u p) (u f) = u (p + t.off f) := by
  have := nodes_count t; rw [spot_go x t n p f h hn hp (by omega), if_pos hf]
open Step in
theorem cpy_eq (x : List UInt8) : ∀ n p e o, p ≤ e → e - p ≤ n → e < BIG → cpy n x (u p) (u e) o = o ++ slice x p (e - p) := by
  intro n; induction n with
  | zero => intro p e o h1 h2 _; rw [cpy, show e - p = 0 by omega, slice_zero, List.append_nil]
  | succ n ih =>
    intro p e o h1 h2 h3; rw [cpy]; simp only [u_lt (Nat.lt_of_le_of_lt h1 h3) h3]
    by_cases c : p < e
    · rw [if_pos c, show (1 : UInt64) = u 1 from rfl, u_add, ih _ _ _ (by omega) (by omega) h3, show e - p = (e - (p + 1)) + 1 by omega, slice_succ, put, rd]
      rw [u_nat (by omega)]; simp
    · rw [if_neg c, show e - p = 0 by omega, slice_zero, List.append_nil]
theorem step_node (x : List UInt8) (k w s : Nat) (o : List UInt8) (hk : k < BIG) (hw : w < BIG) (hs : s < BIG) : Step.node x (u k) (u w) (u s) o = o ++ node k w s := by
  simp only [Step.node, put, u_shr8 hs, u_byte k hk, u_byte w hw, u_byte s hs, u_byte (s / 256) (by unfold BIG at *; omega), node]; simp
open Step in
theorem zeros_eq (x : List UInt8) : ∀ n e o, e ≤ n → e < BIG → zeros n x (u e) o = o ++ List.replicate e 0 := by
  intro n; induction n with
  | zero => intro e o h _; obtain rfl : e = 0 := by omega
            simp [zeros]
  | succ n ih =>
    intro e o h hb; rw [zeros, show (0 : UInt64) = u 0 from rfl]; simp only [u_lt (show 0 < BIG by decide) hb]
    by_cases c : 0 < e
    · rw [if_pos c, show (1 : UInt64) = u 1 from rfl, u_sub hb (by omega), ih _ _ (by omega) (by omega), put, show (u 0).toUInt8 = 0 from rfl, List.append_assoc]; congr 1
      rw [show e = (e - 1) + 1 by omega, List.replicate_succ]; rfl
    · rw [if_neg c, show e = 0 by omega]; simp
/-- the first 32 bytes of a state -/
def front (time : List UInt8) (f : Nat) : List UInt8 := time ++ f.toUInt8 :: List.replicate 15 0
theorem head_eq (x : List UInt8) (f : Nat) (hf : f < BIG) : Step.head x (u f) = front (slice x 128 16) f := by
  rw [Step.head, show (128 : UInt64) = u 128 from rfl, show (144 : UInt64) = u 144 from rfl, show (15 : UInt64) = u 15 from rfl, cpy_eq x 16 128 144 [] (by decide) (by decide) (by decide), zeros_eq x 15 15 _ (by decide) (by decide), put, u_byte f hf]; simp [front]
/-- the size of the pane at a place -/
theorem room_eq (x : List UInt8) (t : Tree) : ∀ n p r i, At x p t.bytes → t.nodes ≤ n → p + 4 * t.nodes < 4294967296 → t.nodes ≤ 31 → i < t.count → r.w < 65536 → r.h < 65536 →
    ∃ q, (t.rects r)[i]? = some q ∧ (Step.room n x (u p) (u r.w) (u r.h) (u (p + t.off i)) = u (q.w * 65536 + q.h) ∧ (q.w ≤ r.w ∧ q.h ≤ r.h)) := by
  have start : ∀ (l r : Tree) (k n p W H T : Nat), 0 < k → k < 256 → At x p (node k 0 0 ++ l.bytes ++ r.bytes) → l.nodes + r.nodes + 1 ≤ 31 → p + 4 * (l.nodes + r.nodes + 1) < 4294967296 → W < 65536 → H < 65536 → T < 4294967296 →
      Step.room (n + 1) x (u p) (u W) (u H) (u T) = if k = 1 then (if T < p + 4 + 4 * l.nodes then Step.room n x (u (p + 4)) (u (W / 2)) (u H) (u T) else Step.room n x (u (p + 4 + 4 * l.nodes)) (u (W - W / 2)) (u H) (u T))
        else if T < p + 4 + 4 * l.nodes then Step.room n x (u (p + 4)) (u W) (u (H / 2)) (u T) else Step.room n x (u (p + 4 + 4 * l.nodes)) (u W) (u (H - H / 2)) (u T) := by
    intro l r k n p W H T k0 hk h hn hp hW hH hT; obtain ⟨a, b, c⟩ := halves_at h hk
    rw [Step.room, rd_u x (by unfold BIG; omega), a, show (0 : UInt64) = u 0 from rfl, u_beq (by unfold BIG; omega) (by decide), if_neg (by simp; omega)]
    simp only [show (4 : UInt64) = u 4 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega)]
    simp only [u_lt (show T < BIG by unfold BIG; omega) (show p + 4 + 4 * l.nodes < BIG by unfold BIG; omega)]; rw [u_beq (by unfold BIG; omega) (by decide), u_div (by unfold BIG; omega) (by decide), u_div (by unfold BIG; omega) (by decide), u_sub (by unfold BIG; omega) (by omega), u_sub (by unfold BIG; omega) (by omega)]; simp only [decide_eq_true_eq]
  induction t with
  | pane q =>
    intro n p r i h hn hp _ hi hw hh; have hi : i < 1 := hi; obtain rfl : i = 0 := by omega
    cases n with
    | zero => simp [Tree.nodes] at hn
    | succ n =>
      have a : at' x p = 0 := by have := h.get 0 (by rw [Tree.bytes, node_len]; decide); simpa [Tree.bytes, node] using this
      refine ⟨r, rfl, ?_, Nat.le_refl _, Nat.le_refl _⟩
      simp only [Tree.nodes] at hp; rw [Step.room, rd_u x (by unfold BIG; omega), a, if_pos (by decide), show (65536 : UInt64) = u 65536 from rfl, u_mul, u_add]
  | beside l q hl hq =>
    intro n p r i h hn hp h31 hi hw hh; simp only [Tree.nodes] at hn hp h31; rw [count_beside] at hi; obtain ⟨_, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      have := off_lt (.beside l q) i (by rw [count_beside]; exact hi); simp only [Tree.nodes] at this
      rw [start l q 1 n p _ _ _ (by decide) (by decide) h h31 hp hw hh (by omega), if_pos rfl, Tree.rects, Tree.off]
      by_cases k : i < l.count
      · have := off_lt l i k
        obtain ⟨z, z1, z2, z3⟩ := hl n (p + 4) ⟨r.x, r.y, r.w / 2, r.h⟩ i b (by omega) (by omega) (by omega) k (by dsimp only; omega) hh
        refine ⟨z, by rw [List.getElem?_append_left (by rw [rects_count]; exact k), z1], ?_, by dsimp only at z3; omega⟩
        rw [if_pos k, if_pos (by omega), ← z2]; congr 2; omega
      · have := off_lt q (i - l.count) (by omega)
        obtain ⟨z, z1, z2, z3⟩ := hq n (p + 4 + 4 * l.nodes) ⟨r.x + r.w / 2, r.y, r.w - r.w / 2, r.h⟩ (i - l.count) c (by omega) (by omega) (by omega) (by omega) (by dsimp only; omega) hh
        refine ⟨z, by rw [List.getElem?_append_right (by rw [rects_count]; omega), rects_count, z1], ?_, by dsimp only at z3; omega⟩
        rw [if_neg k, if_neg (by omega), ← z2]; congr 2; omega
  | above l q hl hq =>
    intro n p r i h hn hp h31 hi hw hh; simp only [Tree.nodes] at hn hp h31; rw [count_above] at hi; obtain ⟨_, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      have := off_lt (.above l q) i (by rw [count_above]; exact hi); simp only [Tree.nodes] at this
      rw [start l q 2 n p _ _ _ (by decide) (by decide) h h31 hp hw hh (by omega), if_neg (by decide), Tree.rects, Tree.off]
      by_cases k : i < l.count
      · have := off_lt l i k
        obtain ⟨z, z1, z2, z3⟩ := hl n (p + 4) ⟨r.x, r.y, r.w, r.h / 2⟩ i b (by omega) (by omega) (by omega) k hw (by dsimp only; omega)
        refine ⟨z, by rw [List.getElem?_append_left (by rw [rects_count]; exact k), z1], ?_, by dsimp only at z3; omega⟩
        rw [if_pos k, if_pos (by omega), ← z2]; congr 2; omega
      · have := off_lt q (i - l.count) (by omega)
        obtain ⟨z, z1, z2, z3⟩ := hq n (p + 4 + 4 * l.nodes) ⟨r.x, r.y + r.h / 2, r.w, r.h - r.h / 2⟩ (i - l.count) c (by omega) (by omega) (by omega) (by omega) hw (by dsimp only; omega)
        refine ⟨z, by rw [List.getElem?_append_right (by rw [rects_count]; omega), rects_count, z1], ?_, by dsimp only at z3; omega⟩
        rw [if_neg k, if_neg (by omega), ← z2]; congr 2; omega
/-- a tree without one pane -/
theorem shut_eq (x : List UInt8) (t : Tree) : ∀ n p i o, At x p t.bytes → t.nodes ≤ n → p + 4 * t.nodes < 4294967296 → t.nodes ≤ 31 → i < t.count → 1 < t.count → Step.shut n x (u p) (u (p + t.off i)) o = o ++ (t.close i).bytes := by
  have two : ∀ (l r : Tree) (k : Nat), 0 < k → k < 256 →
      (∀ n p i o, At x p l.bytes → l.nodes ≤ n → p + 4 * l.nodes < 4294967296 → l.nodes ≤ 31 → i < l.count → 1 < l.count → Step.shut n x (u p) (u (p + l.off i)) o = o ++ (l.close i).bytes) →
      (∀ n p i o, At x p r.bytes → r.nodes ≤ n → p + 4 * r.nodes < 4294967296 → r.nodes ≤ 31 → i < r.count → 1 < r.count → Step.shut n x (u p) (u (p + r.off i)) o = o ++ (r.close i).bytes) →
      ∀ n p i o, At x p (node k 0 0 ++ l.bytes ++ r.bytes) → l.nodes + r.nodes + 1 ≤ n → p + 4 * (l.nodes + r.nodes + 1) < 4294967296 → l.nodes + r.nodes + 1 ≤ 31 → i < l.count + r.count →
      Step.shut n x (u p) (u (p + if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count))) o =
        o ++ if l.count = 1 ∧ i = 0 then r.bytes else if r.count = 1 ∧ i = l.count then l.bytes else if i < l.count then node k 0 0 ++ (l.close i).bytes ++ r.bytes else node k 0 0 ++ l.bytes ++ (r.close (i - l.count)).bytes := by
    intro l r k k0 hk hl hr n p i o h hn hp h31 hi; obtain ⟨a, b, c⟩ := halves_at h hk; have pl := count_pos l; have pr := count_pos r; have nl := nodes_count l; have nr := nodes_count r
    cases n with
    | zero => omega
    | succ n =>
      have T : (if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count)) + 4 ≤ 4 + 4 * l.nodes + 4 * r.nodes := by
        split
        · have := off_lt l i (by assumption); omega
        · have := off_lt r (i - l.count) (by omega); omega
      rw [Step.shut]; simp only [show (4 : UInt64) = u 4 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega), skip_eq x r 31 _ c (by omega) (by omega)]
      have sr : slice x (p + 4 + 4 * l.nodes) (4 * r.nodes) = r.bytes := by have := c; unfold At at this; rwa [bytes_len] at this
      have sl : slice x (p + 4) (4 * l.nodes) = l.bytes := by have := b; unfold At at this; rwa [bytes_len] at this
      have s0 : slice x p 4 = node k 0 0 := h.left.left
      rw [u_beq (by unfold BIG; omega) (by unfold BIG; omega), u_beq (by unfold BIG; omega) (by unfold BIG; omega)]; simp only [decide_eq_true_eq, u_lt (show p + (if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count)) < BIG by unfold BIG; omega) (show p + 4 + 4 * l.nodes < BIG by unfold BIG; omega)]
      rw [cpy_eq x 124 _ _ _ (by omega) (by omega) (by unfold BIG; omega), cpy_eq x 124 _ _ _ (by omega) (by omega) (by unfold BIG; omega), cpy_eq x 124 _ _ _ (by omega) (by omega) (by unfold BIG; omega), cpy_eq x 124 _ _ _ (by omega) (by omega) (by unfold BIG; omega), cpy_eq x 4 _ _ _ (by omega) (by omega) (by unfold BIG; omega)]
      rw [show p + 4 + 4 * l.nodes + 4 * r.nodes - (p + 4 + 4 * l.nodes) = 4 * r.nodes by omega, show p + 4 + 4 * l.nodes - (p + 4) = 4 * l.nodes by omega, show p + 4 - p = 4 by omega, show p + 4 + 4 * l.nodes - p = 4 + 4 * l.nodes by omega, slice_add, sr, sl, s0]
      by_cases k1 : i < l.count
      · have z := off_zero l i k1; have y := off_lt l i k1; simp only [if_pos k1]
        by_cases c1 : l.count = 1 ∧ i = 0
        · rw [if_pos (by have := z.2 c1; omega), if_pos c1]
        · rw [if_neg (by omega), if_neg c1, if_neg (by omega), if_neg (show ¬(r.count = 1 ∧ i = l.count) by omega), if_pos (by omega), show p + (4 + l.off i) = p + 4 + l.off i by omega, hl n _ i _ b (by omega) (by omega) (by omega) k1 (by omega)]; simp only [List.append_assoc]
      · have z := off_zero r (i - l.count) (by omega); have y := off_lt r (i - l.count) (by omega); simp only [if_neg k1]
        rw [if_neg (by omega), if_neg (show ¬(l.count = 1 ∧ i = 0) by omega)]
        by_cases c2 : r.count = 1 ∧ i = l.count
        · rw [if_pos (by have := z.2 ⟨c2.1, by omega⟩; omega), if_pos c2]
        · rw [if_neg (by omega), if_neg c2, if_neg (by omega), show p + (4 + 4 * l.nodes + r.off (i - l.count)) = p + 4 + 4 * l.nodes + r.off (i - l.count) by omega, hr n _ _ _ c (by omega) (by omega) (by omega) (by omega) (by omega)]; simp only [List.append_assoc]
  induction t with
  | pane q => intro n p i o _ _ _ _ _ h; exact absurd h (Nat.lt_irrefl 1)
  | beside l r hl hr => intro n p i o h hn hp h31 hi _; rw [count_beside] at hi; rw [Tree.off, two l r 1 (by decide) (by decide) hl hr n p i o h hn hp h31 hi, Tree.close]; congr 1; (repeat' split) <;> rfl
  | above l r hl hr => intro n p i o h hn hp h31 hi _; rw [count_above] at hi; rw [Tree.off, two l r 2 (by decide) (by decide) hl hr n p i o h hn hp h31 hi, Tree.close]; congr 1; (repeat' split) <;> rfl
end Desk
