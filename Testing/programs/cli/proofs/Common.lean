/-! What the proofs of all tools need: an index loop over the input sees the bytes in order. -/
theorem u8 (b : UInt8) : b.toUInt64.toUInt8 = b := by simp
theorem idx (n k : Nat) (i : UInt64) (h : i.toNat + (n + 1) = k) (hk : k < 2 ^ 64) : (i + 1).toNat + n = k := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem suc (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) (hx : x.length < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem rd_at (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) : rd x i = x[i.toNat].toUInt64 := by
  unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem drop_at (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) (hx : x.length < 2 ^ 64) :
    x.drop i.toNat = x[i.toNat] :: x.drop (i + 1).toNat := by
  rw [suc x i h hx]; exact List.drop_eq_getElem_cons h
theorem len_nat (x : List UInt8) (hx : x.length < 2 ^ 64) : (len x).toNat = x.length := by
  unfold len; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem lt_len (x : List UInt8) (i : UInt64) (hx : x.length < 2 ^ 64) : i < len x ↔ i.toNat < x.length := by
  rw [UInt64.lt_iff_toNat_lt, len_nat x hx]
theorem u64_eq (a b : UInt8) : (a.toUInt64 = b.toUInt64) ↔ a = b := ⟨fun e => by have := congrArg UInt64.toUInt8 e; rwa [u8, u8] at this, fun e => by rw [e]⟩
/-- The lines of a text; `l` is the part of the current line already read. A last line without a newline counts if it is not empty. -/
def linesOf (l : List UInt8) : List UInt8 → List (List UInt8)
  | [] => if l = [] then [] else [l]
  | b :: t => if b = 10 then l :: linesOf [] t else linesOf (l ++ [b]) t
theorem pred_nat (k : UInt64) (h : ¬ k = 0) : (k - 1).toNat = k.toNat - 1 ∧ 0 < k.toNat := by
  have h0 : 0 < k.toNat := Nat.pos_of_ne_zero fun q => h (UInt64.toNat_inj.1 q)
  exact ⟨UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.2 h0), h0⟩
/-- a statement about one byte is checked for the 256 bytes -/
theorem allBytes {P : UInt8 → Prop} (h : ∀ k : Fin 256, P (UInt8.ofFin k)) (b : UInt8) : P b := h b.toFin
theorem filter_flat {A B : Type} (p : A → Bool) (f : A → List B) (r : A) (t : List A) : ((r :: t).filter p).flatMap f = ([r].filter p).flatMap f ++ (t.filter p).flatMap f := by
  rw [← List.flatMap_append, ← List.filter_append]; rfl
