-- uses: Num Place Blocks Words
/-! ## How a program in ring 3 can get out: Intel SDM volume 3 -/
/-- a gate, 7.14.1: where it leads, code segment, stack from the task state's list (0: none), kind (14: interrupts off on entry), from which ring on `int` may use it -/
structure Gate where (place selector ist kind ring : Nat) (present : Bool)
  deriving DecidableEq
def gateAt (mem : Nat → UInt8) (idt n : Nat) : Gate :=
  let a := word mem (idt + 16 * n); let b := word mem (idt + 16 * n + 8)
  ⟨a % 2 ^ 16 + a / 2 ^ 48 * 2 ^ 16 + b % 2 ^ 32 * 2 ^ 32, a / 2 ^ 16 % 2 ^ 16, a / 2 ^ 32 % 8, a / 2 ^ 40 % 32, a / 2 ^ 45 % 4, bit 47 a⟩
/-- `int n` in ring 3, also `int3` and `into`: where it goes on, `none`: general protection (7.12.1.1). The table has 256 gates -/
def call (mem : Nat → UInt8) (idt n : Nat) : Option Nat :=
  let g := gateAt mem idt n; if n < 256 ∧ g.present ∧ (g.kind = 14 ∨ g.kind = 15) ∧ g.ring = 3 then some g.place else none
/-- a far jump, call or return in ring 3 to a selector, 6.8: the ring afterwards, `none`: general protection. `limit` is the last byte of the table. There is no local table (bit 2). A call gate counts as ring 0 -/
def far (mem : Nat → UInt8) (gdt limit sel : Nat) : Option Nat :=
  let d := word mem (gdt + sel / 8 * 8); let ring := d / 2 ^ 45 % 4
  if sel / 4 % 2 = 1 ∨ sel / 8 = 0 ∨ limit < sel / 8 * 8 + 7 ∨ bit 47 d = false then none
  else if bit 44 d then (if bit 43 d ∧ (bit 42 d ∨ ring = 3) then some 3 else none)
  else if d / 2 ^ 40 % 16 = 12 ∧ ring = 3 then some 0 else none
/-- 9.7: ring 3 may use port n if the list of ports, inside the limit, has a 0 there (and IOPL is 0) -/
def port (mem : Nat → UInt8) (tss limit n : Nat) : Prop := let k := (mem (tss + 102)).toNat + 256 * (mem (tss + 103)).toNat + n / 8; k + 1 ≤ limit ∧ (mem (tss + k)).toNat / 2 ^ (n % 8) % 2 = 0
/-- where the parts lie, and the numbers in them -/
structure Ways where (gdt idt tss stack stubs : Nat)
def Ways.write (w : Ways) : List UInt8 := be8 w.tss ++ be8 w.stack ++ be8 w.stubs
def Ways.Small (w : Ways) : Prop := w.tss < 2 ^ 64 ∧ w.stack < 2 ^ 64 ∧ w.stubs + 4096 < 2 ^ 64
/-- the output, cut into its three parts, lies in memory -/
def Loaded (w : Ways) (mem : Nat → UInt8) : Prop :=
  (∀ k < 56, mem (w.gdt + k) = (m w.write).getD k 0) ∧ (∀ k < 104, mem (w.tss + k) = (m w.write).getD (56 + k) 0) ∧ ∀ k < 4096, mem (w.idt + k) = (m w.write).getD (160 + k) 0

/-! ## The program -/
def Reads (w : Ways) (x : List UInt8) : Prop := (at' x 0).toNat = w.tss ∧ (at' x 1).toNat = w.stack ∧ (at' x 2).toNat = w.stubs
theorem reads (w : Ways) (h : w.Small) : Reads w w.write := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨at_nat _ 0 (by decide) _ h0 ?_, at_nat _ 1 (by decide) _ h1 ?_, at_nat _ 2 (by decide) _ (by omega) ?_⟩
  all_goals intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
/-- number i of the output -/
def ent (w : Ways) (i : Nat) : Nat :=
  if i < 7 then (if i = 1 then 0x00af9a000000ffff else if i = 2 then 0x00cf92000000ffff else if i = 3 then 0x00cff2000000ffff else if i = 4 then 0x00affa000000ffff else
    if i = 5 then 0x890000000067 + w.tss % 16777216 * 65536 + w.tss / 16777216 % 256 * 72057594037927936 else if i = 6 then w.tss / 4294967296 else 0)
  else if i < 20 then (if i - 7 = 0 then w.stack % 4294967296 * 4294967296 else if i - 7 = 1 then w.stack / 4294967296 else if i - 7 = 12 then 29273397577908224 else 0)
  else if (i - 20) % 2 = 0 then (w.stubs + (i - 20) / 2 * 16) % 65536 + 524288 + (if i - 20 = 256 then 0xEE else 0x8E) * 1099511627776 + (w.stubs + (i - 20) / 2 * 16) / 65536 % 65536 * 281474976710656
  else (w.stubs + (i - 20) / 2 * 16) / 4294967296
theorem same {a b : UInt64} {n k : Nat} (h1 : a.toNat = n) (h2 : b.toNat = k) : (a == b) = true ↔ n = k := by rw [eq', h1, h2, decide_eq_true_iff]
theorem less {a : UInt64} {n : Nat} (k : UInt64) (h1 : a.toNat = n) (h : k.toNat ≤ n) : (a - k).toNat = n - k.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
theorem pick {c d : Prop} [Decidable c] [Decidable d] {a b : UInt64} {n k : Nat} (h : c ↔ d) (h1 : d → a.toNat = n) (h2 : ¬ d → b.toNat = k) : (if c then a else b).toNat = if d then n else k := by
  by_cases q : d
  · rw [if_pos (h.2 q), if_pos q, h1 q]
  · rw [if_neg (fun k => q (h.1 k)), if_neg q, h2 q]
theorem entry_nat (w : Ways) (h : w.Small) (x : List UInt8) (r : Reads w x) (i : UInt64) (hi : i.toNat < 532) : (entry x i).toNat = ent w i.toNat := by
  obtain ⟨r0, r1, r2⟩ := r; obtain ⟨h0, h1, h2⟩ := h
  unfold entry ent
  refine pick (lt' _ _) (fun _ => ?_) fun c7 => pick (lt' _ _) (fun _ => ?_) fun c20 => ?_
  · unfold seg
    refine pick (same rfl rfl) (fun _ => rfl) fun _ => pick (same rfl rfl) (fun _ => rfl) fun _ => pick (same rfl rfl) (fun _ => rfl) fun _ => pick (same rfl rfl) (fun _ => rfl) fun _ => pick (same rfl rfl) (fun _ => ?_) fun _ => pick (same rfl rfl) (fun _ => ?_) fun _ => rfl
    · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, r0, UInt64.reduceToNat]; omega
    · simp only [UInt64.toNat_div, r0, UInt64.reduceToNat]
  · have e : (i - 7).toNat = i.toNat - 7 := less 7 rfl (Nat.le_of_not_lt c7)
    unfold task
    refine pick (same e rfl) (fun _ => ?_) fun _ => pick (same e rfl) (fun _ => ?_) fun _ => pick (same e rfl) (fun _ => rfl) fun _ => rfl
    · simp only [UInt64.toNat_mul, UInt64.toNat_mod, r1, UInt64.reduceToNat]; omega
    · simp only [UInt64.toNat_div, r1, UInt64.reduceToNat]
  · have e : (i - 20).toNat = i.toNat - 20 := less 20 rfl (Nat.le_of_not_lt c20)
    generalize i - 20 = j at e; have hj : j.toNat < 512 := by omega
    have f : (at' x 2 + j / 2 * 16).toNat = w.stubs + j.toNat / 2 * 16 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, r2, UInt64.reduceToNat]; omega
    rw [← e]; unfold gate
    refine pick (by rw [same (by rw [UInt64.toNat_mod]) rfl]; simp only [UInt64.reduceToNat]) (fun _ => ?_) fun _ => by rw [UInt64.toNat_div, f]; simp only [UInt64.reduceToNat]
    have k : (if j == 256 then 0xEE else 0x8E : UInt64).toNat = if j.toNat = 256 then 0xEE else 0x8E := pick (same rfl rfl) (fun _ => rfl) fun _ => rfl
    unfold entry'; generalize (if j == 256 then 0xEE else 0x8E : UInt64) = u at k ⊢; rw [← k]
    have ul : u.toNat ≤ 0xEE := by rw [k]; split <;> decide
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, f, UInt64.reduceToNat]; omega
theorem go_eq (w : Ways) (h : w.Small) (x : List UInt8) (r : Reads w x) (n : Nat) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = 532 → go n x i o = o ++ (List.range n).flatMap fun j => le8 (ent w (i.toNat + j)) := by
  induction n with
  | zero => intro i o _; simp [go]
  | succ n ih =>
    intro i o k
    have e : (i + 1).toNat = i.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
    rw [go, ih _ _ (by omega), p8_eq, entry_nat w h x r i (by omega), e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    simp only [Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
theorem out_eq (w : Ways) (h : w.Small) : m w.write = (List.range 532).flatMap fun i => le8 (ent w i) := by
  have e : ∀ n, n = 532 → go n w.write 0 [] = (List.range n).flatMap fun i => le8 (ent w i) := by
    intro n hn; rw [go_eq w h _ (reads w h) n 0 [] (by rw [hn]; decide), show (0 : UInt64).toNat = 0 from rfl]; simp only [Nat.zero_add, List.nil_append]
  rw [m, e 532 (Eq.refl _)]
/-- its length is what box.c copies -/
theorem out_length (w : Ways) (h : w.Small) : (m w.write).length = 4256 := by rw [out_eq w h, (blocks 8 _ 532 (fun _ => rfl)).1]
theorem ent_lt (w : Ways) (h : w.Small) (i : Nat) (hi : i < 532) : ent w i < 2 ^ 64 := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold ent; repeat' split
  all_goals omega
/-- byte j of number i of the output -/
theorem byte_eq (w : Ways) (h : w.Small) (i j : Nat) (hi : i < 532) (hj : j < 8) : (m w.write).getD (i * 8 + j) 0 = (le8 (ent w i)).getD j 0 := by
  rw [out_eq w h]; exact (blocks 8 (fun i => le8 (ent w i)) 532 (fun _ => rfl)).2 i j hi hj
section
variable {w : Ways} (h : w.Small) {mem : Nat → UInt8} (l : Loaded w mem)
include h l
theorem seg_word (i : Nat) (hi : i < 7) : word mem (w.gdt + i * 8) = ent w i :=
  word_le8 _ _ _ (ent_lt w h i (by omega)) fun j hj => by rw [Nat.add_assoc, l.1 _ (by omega)]; exact byte_eq w h i j (by omega) hj
theorem gate_word (i : Nat) (hi : i < 512) : word mem (w.idt + i * 8) = ent w (20 + i) :=
  word_le8 _ _ _ (ent_lt w h _ (by omega)) fun j hj => by rw [Nat.add_assoc, l.2.2 _ (by omega), show 160 + (i * 8 + j) = (20 + i) * 8 + j by omega]; exact byte_eq w h _ j (by omega) hj
omit h l in
/-- the two numbers of a gate, taken apart again -/
theorem gate_parts (f k : Nat) (hf : f < 2 ^ 64) (hk : k = 0xEE ∨ k = 0x8E) : let a := f % 65536 + 524288 + k * 1099511627776 + f / 65536 % 65536 * 281474976710656
    (⟨a % 2 ^ 16 + a / 2 ^ 48 * 2 ^ 16 + f / 4294967296 % 2 ^ 32 * 2 ^ 32, a / 2 ^ 16 % 2 ^ 16, a / 2 ^ 32 % 8, a / 2 ^ 40 % 32, a / 2 ^ 45 % 4, bit 47 a⟩ : Gate) = ⟨f, 8, 0, 14, k / 32 % 4, true⟩ := by
  obtain ⟨x, y, z, e, hx, hy, hz⟩ : ∃ x y z, f = x + y * 65536 + z * 4294967296 ∧ x < 65536 ∧ y < 65536 ∧ z < 4294967296 := ⟨f % 65536, f / 65536 % 65536, f / 4294967296, by omega, by omega, by omega, by omega⟩
  have e0 : f % 65536 = x := by omega
  have e1 : f / 65536 % 65536 = y := by omega
  have e2 : f / 4294967296 = z := by omega
  dsimp only; rw [e0, e1, e2]; clear e0 e1 e2
  rcases hk with rfl | rfl <;> simp only [Gate.mk.injEq, bit, decide_eq_true_eq] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
/-- all 256 gates: gate n leads to the supervisor's entry n, in ring 0's code, with interrupts off, on the stack of the task state; `int` may use only 128 -/
theorem gates (n : Nat) (hn : n < 256) : gateAt mem w.idt n = ⟨w.stubs + 16 * n, 8, 0, 14, if n = 128 then 3 else 0, true⟩ := by
  have a : word mem (w.idt + 16 * n) = ent w (20 + 2 * n) := by rw [show 16 * n = 2 * n * 8 by omega]; exact gate_word h l (2 * n) (by omega)
  have b : word mem (w.idt + 16 * n + 8) = ent w (20 + (2 * n + 1)) := by rw [show w.idt + 16 * n + 8 = w.idt + (2 * n + 1) * 8 by omega]; exact gate_word h l (2 * n + 1) (by omega)
  obtain ⟨h0, h1, h2⟩ := h
  unfold ent at a b
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (20 + 2 * n - 20) / 2 * 16 = 16 * n by omega] at a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (20 + (2 * n + 1) - 20) / 2 * 16 = 16 * n by omega] at b
  unfold gateAt; rw [a, b]; dsimp only
  refine (gate_parts _ _ (by omega) (by split <;> simp)).trans ?_
  by_cases c : n = 128
  · rw [if_pos (by omega), if_pos c]
  · rw [if_neg (by omega), if_neg c]
/-- **`int n` in ring 3 leads in for 128 only, and to one place** -/
theorem one_gate (n : Nat) : call mem w.idt n = if n = 128 then some (w.stubs + 2048) else none := by
  unfold call; dsimp only
  by_cases hn : n < 256
  · rw [gates h l n hn]; by_cases c : n = 128
    · subst c; rfl
    · simp [hn, c]
  · rw [if_neg (fun k => hn k.1), if_neg (by omega)]
/-- **No far jump, call or return leads out of ring 3:** the only segment that ring 3 can go to is its own code -/
theorem no_far (sel : Nat) : far mem w.gdt 55 sel = if sel / 4 = 8 then some 3 else none := by
  unfold far; dsimp only
  by_cases c : sel / 4 % 2 = 1 ∨ sel / 8 = 0 ∨ 55 < sel / 8 * 8 + 7
  · rw [if_pos (by omega), if_neg (by omega)]
  rw [seg_word h l (sel / 8) (by omega)]; simp only [show sel / 4 = 8 ↔ sel / 8 = 4 by omega]
  have k : sel / 8 = 1 ∨ sel / 8 = 2 ∨ sel / 8 = 3 ∨ sel / 8 = 4 ∨ sel / 8 = 5 ∨ sel / 8 = 6 := by omega
  generalize sel / 8 = q at *; generalize sel / 4 % 2 = u at *
  obtain ⟨h0, -, -⟩ := h
  have five : ent w 5 = 0x890000000067 + w.tss % 16777216 * 65536 + w.tss / 16777216 % 256 * 72057594037927936 := rfl
  have six : ent w 6 = w.tss / 4294967296 := rfl
  have c' : ∀ b, (u = 1 ∨ q = 0 ∨ 55 < q * 8 + 7 ∨ b = false) ↔ b = false := fun b => ⟨fun k => by
    rcases k with k | k | k | k
    · exact absurd (.inl k) c
    · exact absurd (.inr (.inl k)) c
    · exact absurd (.inr (.inr k)) c
    · exact k, fun k => .inr (.inr (.inr k))⟩
  simp only [c']
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show ent w 1 = 0x00af9a000000ffff from rfl]; decide
  · rw [show ent w 2 = 0x00cf92000000ffff from rfl]; decide
  · rw [show ent w 3 = 0x00cff2000000ffff from rfl]; decide
  · rw [show ent w 4 = 0x00affa000000ffff from rfl]; decide
  · rw [five]; generalize hy : w.tss % 16777216 = y; generalize hz : w.tss / 16777216 % 256 = z; have : y < 2 ^ 24 := by omega
    have : z < 2 ^ 8 := by omega
    generalize ha : 0x890000000067 + y * 65536 + z * 72057594037927936 = a
    have b44 : bit 44 a = false := by simp only [bit, decide_eq_false_iff_not]; omega
    have r : ¬ (a / 2 ^ 40 % 16 = 12 ∧ a / 2 ^ 45 % 4 = 3) := by omega
    simp only [b44, r, if_false, Bool.false_eq_true, ite_self]; rfl
  · rw [six]; have b47 : bit 47 (w.tss / 4294967296) = false := by simp only [bit, decide_eq_false_iff_not]; omega
    rw [b47]; rfl
/-- the task state: its descriptor (selector 0x28) has its place, 104 bytes, and only ring 0 may use it; traps from ring 3 begin at the end of the supervisor's stack -/
theorem task_state : (let d := word mem (w.gdt + 40); d / 65536 % 16777216 + d / 2 ^ 56 * 16777216 + word mem (w.gdt + 48) % 2 ^ 32 * 2 ^ 32 = w.tss ∧ d % 65536 = 103 ∧ d / 2 ^ 48 % 16 = 0 ∧ d / 2 ^ 40 % 256 = 0x89) ∧ word mem (w.tss + 4) = w.stack := by
  have a := seg_word h l 5 (by decide); have b := seg_word h l 6 (by decide)
  rw [show ent w 5 = 0x890000000067 + w.tss % 16777216 * 65536 + w.tss / 16777216 % 256 * 72057594037927936 from rfl] at a; rw [show ent w 6 = w.tss / 4294967296 from rfl] at b
  refine ⟨?_, word_le8 _ _ _ h.2.1 fun j hj => ?_⟩
  · dsimp only; rw [a, b]; have := h.1; omega
  · have e0 : ent w 7 = w.stack % 4294967296 * 4294967296 := rfl
    have e1 : ent w 8 = w.stack / 4294967296 := rfl
    rw [Nat.add_assoc, l.2.1 _ (by omega)]
    by_cases k : j < 4
    · rw [show 56 + (4 + j) = 7 * 8 + (4 + j) by omega, byte_eq w h 7 _ (by decide) (by omega), e0]
      match j, k with | 0, _ | 1, _ | 2, _ | 3, _ => simp only [le8, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]; try (apply UInt8.toNat_inj.1; simp only [UInt8.toNat_ofNat']; omega)
    · rw [show 56 + (4 + j) = 8 * 8 + (j - 4) by omega, byte_eq w h 8 _ (by decide) (by omega), e1]
      match j, hj with | 4, _ | 5, _ | 6, _ | 7, _ => simp only [le8, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub]; try (apply UInt8.toNat_inj.1; simp only [UInt8.toNat_ofNat']; omega)
/-- **No port** -/
theorem no_port (n : Nat) : ¬ port mem w.tss 103 n := by
  have a : mem (w.tss + 102) = 104 := by rw [l.2.1 _ (by decide)]; rw [show 56 + 102 = 19 * 8 + 6 from rfl, byte_eq w h 19 6 (by decide) (by decide), show ent w 19 = 29273397577908224 from rfl]; decide
  have b : mem (w.tss + 103) = 0 := by rw [l.2.1 _ (by decide)]; rw [show 56 + 103 = 19 * 8 + 7 from rfl, byte_eq w h 19 7 (by decide) (by decide), show ent w 19 = 29273397577908224 from rfl]; decide
  unfold port; dsimp only; rw [a, b]; rintro ⟨k, -⟩; have : (104 : UInt8).toNat = 104 := rfl; omega
end
