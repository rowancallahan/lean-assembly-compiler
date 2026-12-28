def space (b : UInt8) : UInt8 := if b = 0 then 32 else b
theorem spc_eq (b : UInt8) : (spc b.toUInt64).toUInt8 = space b := by
  have h : ∀ k : Fin 256, (spc (UInt8.ofFin k).toUInt64).toUInt8 = space (UInt8.ofFin k) := by decide
  exact h b.toFin
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length + 1 < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat ≤ x.length → x.length ≤ i.toNat + n → go n x i o = o ++ ((x.drop i.toNat).dropLast).map space := by
  induction n with
  | zero => intro i o _ h; rw [go, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i o h0 h
    have hx' : x.length < 2 ^ 64 := by omega
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [go]
    by_cases hi : i.toNat + 1 < x.length
    · have hd : x.drop (i + 1).toNat ≠ [] := by rw [e]; intro q; have := List.drop_eq_nil_iff.1 q; omega
      rw [if_pos ((lt_len x _ hx').2 (by omega)), ih _ _ (by omega) (by omega), rd_at x i (by omega), drop_at x i (by omega) hx', put, spc_eq, List.append_assoc, List.dropLast_cons_of_ne_nil hd]; rfl
    · rw [if_neg (fun h' => hi (by have := (lt_len x _ hx').1 h'; omega))]
      have : (x.drop i.toNat).dropLast = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
      rw [this, List.map_nil, List.append_nil]
/-- the words with a space between them -/
def join : List (List UInt8) → List UInt8
  | [] => []
  | [w] => w
  | w :: v :: l => w ++ 32 :: join (v :: l)
theorem space_word (w : List UInt8) (h : 0 ∉ w) : w.map space = w := by
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id w)
  exact if_neg fun (e : b = 0) => h (e ▸ hb)
theorem block (l : List (List UInt8)) (h : ∀ w ∈ l, 0 ∉ w) : ((l.flatMap (· ++ [0])).dropLast).map space = join l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have hw := space_word w (h w (by simp)); have hl := ih fun v hv => h v (by simp [hv])
    cases l with
    | nil => simp [join, hw]
    | cons v l =>
      have hn : (v :: l).flatMap (· ++ [0]) ≠ [] := by simp
      rw [List.flatMap_cons, List.append_assoc, List.dropLast_append_of_ne_nil (by simp), List.singleton_append, List.dropLast_cons_of_ne_nil hn, List.map_append, List.map_cons, hl, hw, join]; rfl
/-- `echo` prints its words with one space between them and a newline. (The input block is each word followed by a 0 byte.) -/
theorem echo_join (l : List (List UInt8)) (h : ∀ w ∈ l, 0 ∉ w) (hx : (l.flatMap (· ++ [0])).length + 1 < 2 ^ 64) : m (l.flatMap (· ++ [0])) = join l ++ [10] := by
  rw [m, go_eq _ _ hx 0 [] (by simp) (by simp [len']), ← block l h]; simp [put]
