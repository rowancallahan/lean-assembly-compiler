-- SPDX-License-Identifier: GPL-2.0-only
import ProgramTree
import Layout
/-! # Numbers of 64 bits as natural numbers, and pieces of the input -/
namespace Desk
abbrev u (n : Nat) : UInt64 := UInt64.ofNat n
def BIG : Nat := 2 ^ 64
theorem u_add (a b : Nat) : u a + u b = u (a + b) := (UInt64.ofNat_add a b).symm
theorem u_mul (a b : Nat) : u a * u b = u (a * b) := (UInt64.ofNat_mul a b).symm
theorem u_nat {a : Nat} (h : a < BIG) : (u a).toNat = a := by simp only [u, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
theorem nat_u (a : UInt64) : u a.toNat = a := UInt64.ofNat_toNat
theorem nat_big (a : UInt64) : a.toNat < BIG := a.toNat_lt
theorem u_lt {a b : Nat} (ha : a < BIG) (hb : b < BIG) : (u a < u b) = (a < b) := by rw [UInt64.lt_iff_toNat_lt, u_nat ha, u_nat hb]
theorem u_le {a b : Nat} (ha : a < BIG) (hb : b < BIG) : (u a ≤ u b) = (a ≤ b) := by rw [UInt64.le_iff_toNat_le, u_nat ha, u_nat hb]
theorem u_inj {a b : Nat} (ha : a < BIG) (hb : b < BIG) : (u a = u b) = (a = b) := propext ⟨fun h => by have := congrArg UInt64.toNat h; rwa [u_nat ha, u_nat hb] at this, fun h => by rw [h]⟩
theorem u_beq {a b : Nat} (ha : a < BIG) (hb : b < BIG) : (u a == u b) = decide (a = b) := by rw [Bool.eq_iff_iff, beq_iff_eq, u_inj ha hb, decide_eq_true_eq]
theorem u_sub {a b : Nat} (ha : a < BIG) (h : b ≤ a) : u a - u b = u (a - b) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [u_le (by omega) ha]; exact h), u_nat ha, u_nat (by omega), u_nat (by omega)]
theorem u_div {a b : Nat} (ha : a < BIG) (hb : b < BIG) : u a / u b = u (a / b) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_div, u_nat ha, u_nat hb, u_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha)]
theorem u_mod {a b : Nat} (ha : a < BIG) (hb : b < BIG) : u a % u b = u (a % b) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_mod, u_nat ha, u_nat hb, u_nat (Nat.lt_of_le_of_lt (Nat.mod_le ..) ha)]
theorem u_byte (a : Nat) (h : a < BIG) : (u a).toUInt8 = a.toUInt8 := by
  apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, u_nat h]; simp [Nat.toUInt8]
theorem u_shr8 {a : Nat} (h : a < BIG) : u a >>> 8 = u (a / 256) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, u_nat h, u_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h)]; simp [Nat.shiftRight_eq_div_pow]
theorem byte_u (b : UInt8) : b.toUInt64 = u b.toNat := by apply UInt64.toNat_inj.1; rw [u_nat (Nat.lt_trans b.toNat_lt (by decide))]; simp

/-- byte `p` of the input; 0 behind its end -/
def at' (x : List UInt8) (p : Nat) : Nat := (x.getD p 0).toNat
theorem at_lt (x : List UInt8) (p : Nat) : at' x p < 256 := (x.getD p 0).toNat_lt
theorem rd_u (x : List UInt8) {p : Nat} (h : p < BIG) : rd x (u p) = u (at' x p) := by unfold rd at'; rw [u_nat h, byte_u]
def two (x : List UInt8) (p : Nat) : Nat := at' x p + at' x (p + 1) * 256
def four (x : List UInt8) (p : Nat) : Nat := two x p + two x (p + 2) * 65536
theorem two_lt (x p) : two x p < 65536 := by have := at_lt x p; have := at_lt x (p + 1); unfold two; omega
theorem four_lt (x p) : four x p < 4294967296 := by have := two_lt x p; have := two_lt x (p + 2); unfold four; omega
theorem l2_u (x : List UInt8) {p : Nat} (h : p < BIG - 4) : l2 x (u p) = u (two x p) := by
  unfold l2 two; rw [show (1 : UInt64) = u 1 from rfl, show (256 : UInt64) = u 256 from rfl, u_add, rd_u x (by unfold BIG at *; omega), rd_u x (by unfold BIG at *; omega), u_mul, u_add]
theorem l4_u (x : List UInt8) {p : Nat} (h : p < BIG - 8) : l4 x (u p) = u (four x p) := by
  unfold l4 four; rw [show (2 : UInt64) = u 2 from rfl, show (65536 : UInt64) = u 65536 from rfl, u_add, l2_u x (by unfold BIG at *; omega), l2_u x (by unfold BIG at *; omega), u_mul, u_add]

/-- `n` bytes of the input from `p` on -/
def slice (x : List UInt8) (p n : Nat) : List UInt8 := (List.range' p n).map (x.getD · 0)
theorem slice_len (x p n) : (slice x p n).length = n := by simp [slice]
theorem slice_add (x : List UInt8) (p n m : Nat) : slice x p (n + m) = slice x p n ++ slice x (p + n) m := by simp only [slice, ← List.map_append]; rw [List.range'_append_1]
theorem slice_zero (x p) : slice x p 0 = [] := rfl
theorem slice_succ (x : List UInt8) (p n : Nat) : slice x p (n + 1) = x.getD p 0 :: slice x (p + 1) n := by simp [slice, List.range'_succ]
theorem slice_get (x : List UInt8) (p n i : Nat) (h : i < n) : (slice x p n).getD i 0 = x.getD (p + i) 0 := by
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' h]
/-- these bytes stand at `p` -/
def At (x : List UInt8) (p : Nat) (l : List UInt8) : Prop := slice x p l.length = l
theorem At.left {x p l r} (h : At x p (l ++ r)) : At x p l := by unfold At at *; rw [List.length_append, slice_add] at h; exact (List.append_inj h (slice_len ..)).1
theorem At.right {x p l r} (h : At x p (l ++ r)) : At x (p + l.length) r := by unfold At at *; rw [List.length_append, slice_add] at h; exact (List.append_inj h (slice_len ..)).2
theorem At.get {x p l} (h : At x p l) (i : Nat) (hi : i < l.length) : at' x (p + i) = (l.getD i 0).toNat := by unfold at'; rw [← slice_get x p l.length i hi, h]
/-- a piece of what stands there -/
theorem At.take {x p l} (h : At x p l) (n : Nat) (hn : n ≤ l.length) : slice x p n = l.take n := by
  have : slice x p l.length = slice x p n ++ slice x (p + n) (l.length - n) := by rw [← slice_add]; congr 1; omega
  rw [h] at this; rw [this, List.take_left' (slice_len ..)]
theorem At.drop {x p l} (h : At x p l) (n m : Nat) (hn : n ≤ l.length) (hm : m = l.length - n) : slice x (p + n) m = l.drop n := by
  subst hm; have : slice x p l.length = slice x p n ++ slice x (p + n) (l.length - n) := by rw [← slice_add]; congr 1; omega
  rw [h] at this; have := congrArg (List.drop n) this; rw [List.drop_left' (slice_len ..)] at this; exact this.symm

/-! ## The tree in bytes -/
namespace Tree
def nodes : Tree → Nat
  | pane _ => 1 | beside l r | above l r => l.nodes + r.nodes + 1
/-- how many bytes stand before pane `i` -/
def off : Tree → Nat → Nat
  | pane _, _ => 0
  | beside l r, i | above l r, i => if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count)
end Tree
theorem count_beside (l r : Tree) : (Tree.beside l r).count = l.count + r.count := by simp [Tree.count, Tree.panes]
theorem count_above (l r : Tree) : (Tree.above l r).count = l.count + r.count := by simp [Tree.count, Tree.panes]
theorem nodes_count (t : Tree) : t.nodes + 1 = 2 * t.count := by
  induction t with | pane p => rfl | beside l r hl hr => rw [count_beside, Tree.nodes]; omega | above l r hl hr => rw [count_above, Tree.nodes]; omega
theorem node_len (k w s) : (node k w s).length = 4 := rfl
theorem bytes_len (t : Tree) : t.bytes.length = 4 * t.nodes := by
  induction t with | pane p => rfl | beside l r hl hr => simp only [Tree.bytes, List.length_append, node_len, hl, hr, Tree.nodes]; omega | above l r hl hr => simp only [Tree.bytes, List.length_append, node_len, hl, hr, Tree.nodes]; omega
theorem off_lt (t : Tree) : ∀ i, i < t.count → t.off i + 4 ≤ 4 * t.nodes := by
  induction t with
  | pane p => intro i _; simp [Tree.off, Tree.nodes]
  | beside l r hl hr => intro i h; rw [count_beside] at h; rw [Tree.off, Tree.nodes]; split
                        · have := hl i (by assumption); omega
                        · have := hr (i - l.count) (by omega); omega
  | above l r hl hr => intro i h; rw [count_above] at h; rw [Tree.off, Tree.nodes]; split
                       · have := hl i (by assumption); omega
                       · have := hr (i - l.count) (by omega); omega
theorem off_zero (t : Tree) (i : Nat) (h : i < t.count) : t.off i = 0 ↔ (t.count = 1 ∧ i = 0) := by
  cases t with
  | pane p => have : i < 1 := h; exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => rfl⟩
  | beside l r => have := count_pos l; have := count_pos r; rw [count_beside, Tree.off]; split <;> omega
  | above l r => have := count_pos l; have := count_pos r; rw [count_above, Tree.off]; split <;> omega
/-- 4 bytes at `a` are changed to `m` -/
def put4 (l : List UInt8) (a : Nat) (m : List UInt8) : List UInt8 := l.take a ++ m ++ l.drop (a + 4)
theorem put4_left (l r m a) (h : a + 4 ≤ l.length) : put4 (l ++ r) a m = put4 l a m ++ r := by
  unfold put4; rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]; simp only [List.append_assoc]
theorem put4_right (l r m a) : put4 (l ++ r) (l.length + a) m = l ++ put4 r a m := by
  unfold put4; rw [List.take_append, List.drop_append, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp [Nat.add_assoc]
/-- **a change of pane `i` is a change of its 4 bytes** -/
theorem change_bytes (f : Pane → Tree) (t : Tree) : ∀ i, i < t.count → (t.change f i).bytes = put4 t.bytes (t.off i) (f (t.panes.getD i list)).bytes := by
  have two : ∀ (l r : Tree) (d : List UInt8), d.length = 4 → (∀ i, i < l.count → (l.change f i).bytes = put4 l.bytes (l.off i) (f (l.panes.getD i list)).bytes) → (∀ i, i < r.count → (r.change f i).bytes = put4 r.bytes (r.off i) (f (r.panes.getD i list)).bytes) →
      ∀ i, i < l.count + r.count → (if i < l.count then d ++ (l.change f i).bytes ++ r.bytes else d ++ l.bytes ++ (r.change f (i - l.count)).bytes) =
        put4 (d ++ l.bytes ++ r.bytes) (if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count)) (f ((l.panes ++ r.panes).getD i list)).bytes := by
    intro l r d hd hl hr i hi
    by_cases c : i < l.count
    · have := off_lt l i c
      rw [if_pos c, if_pos c, hl i c, put4_left _ _ _ _ (by simp only [List.length_append, bytes_len, hd]; omega), ← hd, put4_right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < l.panes.length from c)]
    · have e : 4 + 4 * l.nodes = (d ++ l.bytes).length := by simp only [List.length_append, bytes_len, hd]
      rw [if_neg c, if_neg c, hr _ (by omega), e, put4_right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show l.panes.length ≤ i by unfold Tree.count at c; omega)]; rfl
  induction t with
  | pane p => intro i hi; have : i < 1 := hi; obtain rfl : i = 0 := by omega
              simp [Tree.change, Tree.panes, Tree.off, put4, Tree.bytes, node]
  | beside l r hl hr => intro i hi; rw [count_beside] at hi; have := two l r (node 1 0 0) rfl hl hr i hi; rw [Tree.change, Tree.off, Tree.panes, Tree.bytes, ← this]; split <;> rfl
  | above l r hl hr => intro i hi; rw [count_above] at hi; have := two l r (node 2 0 0) rfl hl hr i hi; rw [Tree.change, Tree.off, Tree.panes, Tree.bytes, ← this]; split <;> rfl
theorem change_same (t : Tree) : ∀ i, t.change Tree.pane i = t := by
  induction t with | pane p => intro i; rfl | beside l r hl hr => intro i; rw [Tree.change]; split <;> simp [hl, hr] | above l r hl hr => intro i; rw [Tree.change]; split <;> simp [hl, hr]
theorem put4_len (l m : List UInt8) (a : Nat) (hm : m.length = 4) (h : a + 4 ≤ l.length) : (put4 l a m).length = l.length := by simp [put4, hm]; omega
theorem put4_get (l m : List UInt8) (a i : Nat) (hm : m.length = 4) (h : a + 4 ≤ l.length) : (put4 l a m).getD i 0 = if a ≤ i ∧ i < a + 4 then m.getD (i - a) 0 else l.getD i 0 := by
  unfold put4; simp only [List.getD_eq_getElem?_getD]
  by_cases c1 : i < a
  · rw [if_neg (by omega), List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c1]
  · by_cases c2 : i < a + 4
    · rw [if_pos (by omega), List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]; congr 2; simp; omega
    · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 2; simp [hm]; omega
/-- the bytes of pane `i` -/
theorem pane_bytes (t : Tree) (i : Nat) (h : i < t.count) : ∀ j < 4, t.bytes.getD (t.off i + j) 0 = (node 0 (t.panes.getD i list).what (t.panes.getD i list).pos).getD j 0 := by
  intro j hj; have := change_bytes Tree.pane t i h; rw [change_same] at this
  rw [this, put4_get _ _ _ _ rfl (by have := off_lt t i h; rw [bytes_len]; exact this), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
theorem change_nodes (g : Pane → Pane) (t : Tree) : ∀ i, (t.change (fun p => .pane (g p)) i).nodes = t.nodes ∧ (t.change (fun p => .pane (g p)) i).count = t.count := by
  have key : ∀ i, (t.change (fun p => .pane (g p)) i).nodes = t.nodes := by
    induction t with | pane p => intro i; rfl | beside l r hl hr => intro i; rw [Tree.change]; split <;> simp [Tree.nodes, hl, hr] | above l r hl hr => intro i; rw [Tree.change]; split <;> simp [Tree.nodes, hl, hr]
  intro i; refine ⟨key i, ?_⟩; have := key i; have := nodes_count t; have := nodes_count (t.change (fun p => .pane (g p)) i); omega
theorem change_off (g : Pane → Pane) (t : Tree) : ∀ i j, (t.change (fun p => .pane (g p)) i).off j = t.off j := by
  induction t with
  | pane p => intro i j; rfl
  | beside l r hl hr => intro i j; rw [Tree.change]; split <;> simp [Tree.off, hl, hr, (change_nodes g l _).1, (change_nodes g l _).2]
  | above l r hl hr => intro i j; rw [Tree.change]; split <;> simp [Tree.off, hl, hr, (change_nodes g l _).1, (change_nodes g l _).2]
/-- the first pane stands before the second one -/
theorem off_mono (t : Tree) : ∀ i j, i < j → j < t.count → t.off i + 4 ≤ t.off j := by
  have two : ∀ (l r : Tree), (∀ i j, i < j → j < l.count → l.off i + 4 ≤ l.off j) → (∀ i j, i < j → j < r.count → r.off i + 4 ≤ r.off j) → ∀ i j, i < j → j < l.count + r.count →
      (if i < l.count then 4 + l.off i else 4 + 4 * l.nodes + r.off (i - l.count)) + 4 ≤ if j < l.count then 4 + l.off j else 4 + 4 * l.nodes + r.off (j - l.count) := by
    intro l r hl hr i j h1 h2; split <;> split
    · have := hl i j h1 (by assumption); omega
    · have := off_lt l i (by assumption); omega
    · omega
    · have := hr (i - l.count) (j - l.count) (by omega) (by omega); omega
  induction t with
  | pane p => intro i j _ h; have : j < 1 := h; omega
  | beside l r hl hr => intro i j h1 h2; rw [count_beside] at h2; exact two l r hl hr i j h1 h2
  | above l r hl hr => intro i j h1 h2; rw [count_above] at h2; exact two l r hl hr i j h1 h2
end Desk
