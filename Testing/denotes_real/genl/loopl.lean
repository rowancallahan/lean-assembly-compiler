import Lean
-- DENOTES-4: the GENERAL prelude (no program): TinyS's prelude without m/m_eq, plus buffers, u64_mod, bitwise/shift
-- ops, ==/Nat ite, general rd/put/bget/bset, and the Nat recursion equations the bridge evaluates literals with.
-- Export (lean4export v4.35.0-rc3), every declaration of this file:
--   lean4export TinyG -- rd put f len len_nil len_cons lp lp_zero lp_succ f_eq rd_nil0 rd_cons0 u8_u64 lit64 ite_lt cond_t cond_f ble_z ble_sz ble_ss zero_add' succ_add' mod_small br_litN outParam_eq put_nil br_add64 br_mul64 mul_zero' mul_succ' add_mod_right' u8_mod br_sub64 nsub_n0 nsub_ss nsub_zs len' Buf bnew bsize bget bset bpush buf_eq bnew_eq bpush_eq bsize_eq len'_eq nil_append8 cons_append8 nil_append64 cons_append64 length_nil8 length_cons8 length_nil64 length_cons64 u64_mod put_ofNat rdN bgetN bsetN rdN_getD bgetN_getD bsetN_set rd_ofNat bget_ofNat bset_ofNat rdN_nil rdN_cons0 rdN_consS bgetN_nil bgetN_cons0 bgetN_consS bsetN_nil bsetN_cons0 bsetN_consS br_and64 br_or64 br_shl64 br_shr64 shl_zero shl_succ shr_zero shr_succ div2_0 div2_1 div2_ss mod2_0 mod2_1 mod2_ss land_mod2 lor_mod2 land_zero_l land_zero_r land_ss lor_zero_l lor_zero_r lor_ss ite_lt_gen ite_beq_gen ite_ltN_gen ite_beqN_gen cond_t_gen cond_f_gen beq_zz beq_zs beq_sz beq_ss ite_lt.u64 cond_t.u64 cond_f.u64 ite_ltN.u64 ite_lt.nat cond_t.nat cond_f.nat ite_ltN.nat ite_lt.lu8 cond_t.lu8 cond_f.lu8 ite_ltN.lu8 ite_lt.buf cond_t.buf cond_f.buf ite_ltN.buf rd_nil rd_cons_z rd_cons_s put_cons lenN_nil lenN_cons deq_bool bnew_L bsize_L bget_L bset_L bpush_L deq.u64 deq.nat ite_beq.u64 ite_beqN.u64 ite_beq.nat ite_beqN.nat ite_beq.lu8 ite_beqN.lu8 ite_beq.buf ite_beqN.buf
-- then drop nothing: the generator appends the program after this stream (tinyg.ndjson).
def rd (xs : List UInt8) (i : UInt64) : UInt64 := (xs.getD i.toNat 0).toUInt64
def put (o : List UInt8) (b : UInt64) : List UInt8 := o ++ [b.toUInt8]
def f (a : UInt64) : UInt64 := a + 1
def len (xs : List UInt8) : UInt64 := xs.length.toUInt64
theorem len_nil : len [] = UInt64.ofNat 0 := rfl
theorem len_cons : ∀ (a : UInt8) (l : List UInt8), len (a :: l) = len l + 1 := by
  intro a l; apply UInt64.toNat_inj.mp; simp [len, Nat.add_mod]
def lp : Nat → List UInt8 → UInt64 → UInt64
  | 0, _, a => a
  | n + 1, x, a => lp n x (a + 1)
theorem lp_zero : ∀ (x : List UInt8) (a : UInt64), lp Nat.zero x a = a := fun _ _ => rfl
theorem lp_succ : ∀ (n : Nat) (x : List UInt8) (a : UInt64), lp (Nat.succ n) x a = lp n x (a + 1) := fun _ _ _ => rfl
theorem f_eq : ∀ a : UInt64, f a = a + 1 := fun _ => rfl
theorem rd_nil0 : rd [] 0 = UInt64.ofNat 0 := rfl
theorem rd_cons0 : ∀ (a : UInt8) (l : List UInt8), rd (a :: l) 0 = a.toUInt64 := fun _ _ => rfl
theorem u8_u64 : ∀ n : Nat, (UInt8.ofNat n).toUInt64 = UInt64.ofNat (n % 256) := by
  intro n; apply UInt64.toNat_inj.mp; simp; omega
theorem lit64 : ∀ n : Nat, @OfNat.ofNat UInt64 n (UInt64.instOfNat) = UInt64.ofNat n := fun _ => rfl
theorem ite_lt : ∀ (a b : Nat) (t e : UInt64),
    @ite UInt64 (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble ((b % 18446744073709551616)) (a % 18446744073709551616)) e t := by
  intro a b t e
  have hlt : (UInt64.ofNat a < UInt64.ofNat b) ↔ a % 18446744073709551616 < b % 18446744073709551616 := by
    rw [UInt64.lt_iff_toNat_lt]; simp
  by_cases h : UInt64.ofNat a < UInt64.ofNat b
  · rw [ite_eq_left h]
    have : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) = false := by
      have := hlt.mp h; cases hb : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) <;> simp_all [Nat.ble_eq] <;> omega
    rw [this]; rfl
  · rw [ite_eq_right h]
    have : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) = true := by
      have := mt hlt.mpr h; rw [Nat.ble_eq]; omega
    rw [this]; rfl
theorem cond_t : ∀ (t e : UInt64), cond true t e = t := fun _ _ => rfl
theorem cond_f : ∀ (t e : UInt64), cond false t e = e := fun _ _ => rfl
theorem ble_z : ∀ m : Nat, Nat.ble Nat.zero m = true := fun _ => rfl
theorem ble_sz : ∀ n : Nat, Nat.ble (Nat.succ n) Nat.zero = false := fun _ => rfl
theorem ble_ss : ∀ n m : Nat, Nat.ble (Nat.succ n) (Nat.succ m) = Nat.ble n m := fun _ _ => rfl
theorem zero_add' : ∀ m : Nat, Nat.zero + m = m := Nat.zero_add
theorem succ_add' : ∀ n m : Nat, Nat.succ n + m = Nat.succ (n + m) := Nat.succ_add
theorem mod_small : ∀ n m : Nat, n % (n + Nat.succ m) = n := fun n m => Nat.mod_eq_of_lt (by omega)
theorem br_litN : ∀ n : Nat, @OfNat.ofNat Nat n (instOfNatNat n) = n := fun _ => rfl
theorem outParam_eq : outParam.{2} Type = Type := rfl
theorem put_nil : ∀ n : Nat, put [] (UInt64.ofNat n) = [UInt8.ofNat n] := by
  intro n; simp only [put, List.nil_append, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.mp; simp
-- arithmetic prelude (UInt64 `+`/`*` through `ofNat`, Nat `*`, `%` on bytes)
theorem br_add64 : ∀ a b : Nat, UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  intro a b; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.add_mod]
theorem br_mul64 : ∀ a b : Nat, UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a * b) := by
  intro a b; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_mul, Nat.mul_mod]
theorem mul_zero' : ∀ n : Nat, n * Nat.zero = Nat.zero := fun _ => rfl
theorem mul_succ' : ∀ n m : Nat, n * Nat.succ m = n * m + n := fun _ _ => rfl
theorem add_mod_right' : ∀ n m : Nat, (n + m) % m = n % m := Nat.add_mod_right
theorem u8_mod : ∀ n : Nat, UInt8.ofNat n = UInt8.ofNat (n % 256) := by
  intro n; apply UInt8.toNat_inj.mp; simp
-- subtraction prelude (UInt64 `-` through `ofNat` and the 2^64 complement, `Nat.sub` recursion)
theorem br_sub64 : ∀ a b : Nat, UInt64.ofNat a - UInt64.ofNat b
    = UInt64.ofNat (a + Nat.sub 18446744073709551616 (b % 18446744073709551616)) := by
  intro a b; apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_sub, Nat.sub_eq]
  omega
theorem nsub_n0 : ∀ n : Nat, Nat.sub n Nat.zero = n := fun _ => rfl
theorem nsub_ss : ∀ n m : Nat, Nat.sub (Nat.succ n) (Nat.succ m) = Nat.sub n m := fun n m => Nat.succ_sub_succ n m
theorem nsub_zs : ∀ m : Nat, Nat.sub Nat.zero (Nat.succ m) = Nat.zero := fun m => Nat.zero_sub (Nat.succ m)
-- ===== DENOTES-4 additions =====
-- buffers (Nano/Main/Prelude.lean verbatim) and len'
def len' (xs : List UInt8) : Nat := xs.length
abbrev Buf := List UInt64
def bnew : Buf := []
def bsize (b : Buf) : UInt64 := b.length.toUInt64
def bget (b : Buf) (i : UInt64) : UInt64 := b.getD i.toNat 0
def bset (b : Buf) (i v : UInt64) : Buf := b.set i.toNat v
def bpush (b : Buf) (v : UInt64) : Buf := b ++ [v]
theorem buf_eq : Buf = List UInt64 := rfl
theorem bnew_eq : bnew = ([] : List UInt64) := rfl
theorem bpush_eq : ∀ (b : Buf) (v : UInt64), bpush b v = b ++ [v] := fun _ _ => rfl
theorem bsize_eq : ∀ b : Buf, bsize b = UInt64.ofNat b.length := fun _ => rfl
theorem len'_eq : ∀ xs : List UInt8, len' xs = xs.length := fun _ => rfl
-- list recursion (structural, rfl)
theorem nil_append8 : ∀ l : List UInt8, [] ++ l = l := fun _ => rfl
theorem cons_append8 : ∀ (a : UInt8) (l r : List UInt8), (a :: l) ++ r = a :: (l ++ r) := fun _ _ _ => rfl
theorem nil_append64 : ∀ l : List UInt64, [] ++ l = l := fun _ => rfl
theorem cons_append64 : ∀ (a : UInt64) (l r : List UInt64), (a :: l) ++ r = a :: (l ++ r) := fun _ _ _ => rfl
theorem length_nil8 : ([] : List UInt8).length = 0 := rfl
theorem length_cons8 : ∀ (a : UInt8) (l : List UInt8), (a :: l).length = l.length + 1 := fun _ _ => rfl
theorem length_nil64 : ([] : List UInt64).length = 0 := rfl
theorem length_cons64 : ∀ (a : UInt64) (l : List UInt64), (a :: l).length = l.length + 1 := fun _ _ => rfl
-- the wrap-around (GenOps.u64Mod)
theorem u64_mod : ∀ n : Nat, UInt64.ofNat n = UInt64.ofNat (n % 18446744073709551616) := by
  intro n; apply UInt64.toNat_inj.mp; simp
-- put at any output
theorem put_ofNat : ∀ (o : List UInt8) (n : Nat), put o (UInt64.ofNat n) = o ++ [UInt8.ofNat n] := by
  intro o n; simp only [put]; congr 2; apply UInt8.toNat_inj.mp; simp
-- rd / bget / bset at any index, through structural Nat-indexed versions
def rdN : List UInt8 → Nat → UInt64
  | [], _ => 0
  | a :: _, 0 => a.toUInt64
  | _ :: l, n + 1 => rdN l n
def bgetN : List UInt64 → Nat → UInt64
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => bgetN l n
def bsetN : List UInt64 → Nat → UInt64 → List UInt64
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | a :: l, n + 1, v => a :: bsetN l n v
theorem rdN_getD : ∀ (l : List UInt8) (n : Nat), rdN l n = (l.getD n 0).toUInt64
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simp [rdN, rdN_getD l n]
theorem bgetN_getD : ∀ (l : List UInt64) (n : Nat), bgetN l n = l.getD n 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simp [bgetN, bgetN_getD l n]
theorem bsetN_set : ∀ (l : List UInt64) (n : Nat) (v : UInt64), bsetN l n v = l.set n v
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, v => by simp [bsetN, bsetN_set l n v]
theorem rd_ofNat : ∀ (l : List UInt8) (n : Nat), rd l (UInt64.ofNat n) = rdN l (n % 18446744073709551616) := by
  intro l n; simp [rd, rdN_getD]
theorem bget_ofNat : ∀ (l : Buf) (n : Nat), bget l (UInt64.ofNat n) = bgetN l (n % 18446744073709551616) := by
  intro l n; simp [bget, bgetN_getD]
theorem bset_ofNat : ∀ (l : Buf) (n : Nat) (v : UInt64),
    bset l (UInt64.ofNat n) v = bsetN l (n % 18446744073709551616) v := by
  intro l n v; simp [bset, bsetN_set]
theorem rdN_nil : ∀ n : Nat, rdN [] n = UInt64.ofNat 0 := fun _ => rfl
theorem rdN_cons0 : ∀ (a : UInt8) (l : List UInt8), rdN (a :: l) Nat.zero = a.toUInt64 := fun _ _ => rfl
theorem rdN_consS : ∀ (a : UInt8) (l : List UInt8) (n : Nat), rdN (a :: l) (Nat.succ n) = rdN l n := fun _ _ _ => rfl
theorem bgetN_nil : ∀ n : Nat, bgetN [] n = UInt64.ofNat 0 := fun _ => rfl
theorem bgetN_cons0 : ∀ (a : UInt64) (l : List UInt64), bgetN (a :: l) Nat.zero = a := fun _ _ => rfl
theorem bgetN_consS : ∀ (a : UInt64) (l : List UInt64) (n : Nat), bgetN (a :: l) (Nat.succ n) = bgetN l n :=
  fun _ _ _ => rfl
theorem bsetN_nil : ∀ (n : Nat) (v : UInt64), bsetN [] n v = [] := fun _ _ => rfl
theorem bsetN_cons0 : ∀ (a : UInt64) (l : List UInt64) (v : UInt64), bsetN (a :: l) Nat.zero v = v :: l :=
  fun _ _ _ => rfl
theorem bsetN_consS : ∀ (a : UInt64) (l : List UInt64) (n : Nat) (v : UInt64),
    bsetN (a :: l) (Nat.succ n) v = a :: bsetN l n v := fun _ _ _ _ => rfl
-- bitwise and shifts on UInt64, through Nat (operands reduced mod 2^64)
theorem br_and64 : ∀ a b : Nat, UInt64.ofNat a &&& UInt64.ofNat b
    = UInt64.ofNat (Nat.land (a % 18446744073709551616) (b % 18446744073709551616)) := by
  intro a b; apply UInt64.toNat_inj.mp
  have hb : b % 18446744073709551616 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h := Nat.and_lt_two_pow (a % 18446744073709551616) hb
  have e : ∀ x, (UInt64.ofNat x).toNat = x % 18446744073709551616 := fun x => UInt64.toNat_ofNat'
  rw [UInt64.toNat_and, e, e, e]
  exact (Nat.mod_eq_of_lt (by simpa using h)).symm
theorem br_or64 : ∀ a b : Nat, UInt64.ofNat a ||| UInt64.ofNat b
    = UInt64.ofNat (Nat.lor (a % 18446744073709551616) (b % 18446744073709551616)) := by
  intro a b; apply UInt64.toNat_inj.mp
  have ha : a % 18446744073709551616 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hb : b % 18446744073709551616 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h := Nat.or_lt_two_pow ha hb
  have e : ∀ x, (UInt64.ofNat x).toNat = x % 18446744073709551616 := fun x => UInt64.toNat_ofNat'
  rw [UInt64.toNat_or, e, e, e]
  exact (Nat.mod_eq_of_lt (by simpa using h)).symm
theorem br_shl64 : ∀ a b : Nat, UInt64.ofNat a <<< UInt64.ofNat b
    = UInt64.ofNat (Nat.shiftLeft (a % 18446744073709551616) (b % 18446744073709551616 % 64)) := by
  intro a b; apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem br_shr64 : ∀ a b : Nat, UInt64.ofNat a >>> UInt64.ofNat b
    = UInt64.ofNat (Nat.shiftRight (a % 18446744073709551616) (b % 18446744073709551616 % 64)) := by
  intro a b; apply UInt64.toNat_inj.mp
  have h : (a % 18446744073709551616) >>> (b % 18446744073709551616 % 64) < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide))
  have e : ∀ x, (UInt64.ofNat x).toNat = x % 18446744073709551616 := fun x => UInt64.toNat_ofNat'
  rw [UInt64.toNat_shiftRight, e, e, e]
  exact (Nat.mod_eq_of_lt h).symm
-- Nat recursion equations for literals
theorem shl_zero : ∀ m : Nat, Nat.shiftLeft m Nat.zero = m := fun _ => rfl
theorem shl_succ : ∀ m n : Nat, Nat.shiftLeft m (Nat.succ n) = Nat.shiftLeft (2 * m) n := fun _ _ => rfl
theorem shr_zero : ∀ m : Nat, Nat.shiftRight m Nat.zero = m := fun _ => rfl
theorem shr_succ : ∀ m n : Nat, Nat.shiftRight m (Nat.succ n) = Nat.shiftRight m n / 2 := fun _ _ => rfl
theorem div2_0 : (0 : Nat) / 2 = 0 := rfl
theorem div2_1 : (1 : Nat) / 2 = 0 := rfl
theorem div2_ss : ∀ n : Nat, Nat.succ (Nat.succ n) / 2 = Nat.succ (n / 2) := by intro n; omega
theorem mod2_0 : (0 : Nat) % 2 = 0 := rfl
theorem mod2_1 : (1 : Nat) % 2 = 1 := rfl
theorem mod2_ss : ∀ n : Nat, Nat.succ (Nat.succ n) % 2 = n % 2 := by intro n; omega
theorem land_mod2 (a b : Nat) : (a &&& b) % 2 = a % 2 * (b % 2) := by
  have h : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
    rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod a, ← Nat.and_one_is_mod b]
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> cases Nat.testBit 1 i <;> rfl
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
    rw [h1, h2] <;> rfl
theorem lor_mod2 (a b : Nat) : (a ||| b) % 2 = (a % 2 + b % 2 + 1) / 2 := by
  have h : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
    rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod a, ← Nat.and_one_is_mod b, Nat.and_or_distrib_right]
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
    rw [h1, h2] <;> rfl
theorem land_zero_l : ∀ m : Nat, Nat.land Nat.zero m = 0 := fun m => Nat.zero_and m
theorem land_zero_r : ∀ n : Nat, Nat.land (Nat.succ n) Nat.zero = 0 := fun n => Nat.and_zero _
theorem land_ss : ∀ n m : Nat, Nat.land (Nat.succ n) (Nat.succ m)
    = 2 * Nat.land (Nat.succ n / 2) (Nat.succ m / 2) + Nat.succ n % 2 * (Nat.succ m % 2) := by
  intro n m
  have h1 := Nat.div_add_mod (Nat.succ n &&& Nat.succ m) 2
  rw [Nat.and_div_two, land_mod2] at h1
  exact h1.symm
theorem lor_zero_l : ∀ m : Nat, Nat.lor Nat.zero m = m := fun m => Nat.zero_or m
theorem lor_zero_r : ∀ n : Nat, Nat.lor (Nat.succ n) Nat.zero = Nat.succ n := fun n => Nat.or_zero _
theorem lor_ss : ∀ n m : Nat, Nat.lor (Nat.succ n) (Nat.succ m)
    = 2 * Nat.lor (Nat.succ n / 2) (Nat.succ m / 2) + (Nat.succ n % 2 + Nat.succ m % 2 + 1) / 2 := by
  intro n m
  have h1 := Nat.div_add_mod (Nat.succ n ||| Nat.succ m) 2
  rw [Nat.or_div_two, lor_mod2] at h1
  exact h1.symm
-- comparisons at ANY result type (instantiate per type: `fun a b t e => ite_lt_gen T a b t e`)
theorem ite_lt_gen {α : Type} (a b : Nat) (t e : α) :
    @ite α (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := by
  have hlt : (UInt64.ofNat a < UInt64.ofNat b) ↔ a % 18446744073709551616 < b % 18446744073709551616 := by
    rw [UInt64.lt_iff_toNat_lt]; simp
  by_cases h : UInt64.ofNat a < UInt64.ofNat b
  · rw [ite_eq_left h]
    have : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) = false := by
      have := hlt.mp h; cases hb : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) <;> simp_all [Nat.ble_eq] <;> omega
    rw [this]; rfl
  · rw [ite_eq_right h]
    have : Nat.ble (b % 18446744073709551616) (a % 18446744073709551616) = true := by
      have := mt hlt.mpr h; rw [Nat.ble_eq]; omega
    rw [this]; rfl
theorem ite_beq_gen {α : Type} (a b : Nat) (t e : α) :
    @ite α (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b) = true)
      (instDecidableEqBool _ true) t e
      = cond (Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)) t e := by
  have he : (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b))
      = Nat.beq (a % 18446744073709551616) (b % 18446744073709551616) := by
    cases h : Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)
    · have h' := Nat.ne_of_beq_eq_false h
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hab; apply h'; have := congrArg UInt64.toNat hab; simpa using this
    · have h' := Nat.eq_of_beq_eq_true h
      simp only [beq_iff_eq]
      apply UInt64.toNat_inj.mp; simpa using h'
  cases hc : Nat.beq (a % 18446744073709551616) (b % 18446744073709551616) <;> simp [he, hc]
theorem ite_ltN_gen {α : Type} (a b : Nat) (t e : α) :
    @ite α (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t := by
  by_cases h : a < b
  · rw [ite_eq_left h]; have : Nat.ble b a = false := by cases hb : Nat.ble b a <;> simp_all [Nat.ble_eq] <;> omega
    rw [this]; rfl
  · rw [ite_eq_right h]; have : Nat.ble b a = true := by rw [Nat.ble_eq]; omega
    rw [this]; rfl
theorem ite_beqN_gen {α : Type} (a b : Nat) (t e : α) :
    @ite α (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) (instDecidableEqBool _ true) t e
      = cond (Nat.beq a b) t e := by
  have he : (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b) = Nat.beq a b := by
    cases h : Nat.beq a b
    · simp only [beq_eq_false_iff_ne, ne_eq]; exact Nat.ne_of_beq_eq_false h
    · simp only [beq_iff_eq]; exact Nat.eq_of_beq_eq_true h
  cases hc : Nat.beq a b <;> simp [he, hc]
theorem cond_t_gen {α : Type} (t e : α) : cond true t e = t := rfl
theorem cond_f_gen {α : Type} (t e : α) : cond false t e = e := rfl
theorem beq_zz : Nat.beq Nat.zero Nat.zero = true := rfl
theorem beq_zs : ∀ m : Nat, Nat.beq Nat.zero (Nat.succ m) = false := fun _ => rfl
theorem beq_sz : ∀ n : Nat, Nat.beq (Nat.succ n) Nat.zero = false := fun _ => rfl
theorem beq_ss : ∀ n m : Nat, Nat.beq (Nat.succ n) (Nat.succ m) = Nat.beq n m := fun _ _ => rfl
-- ===== DENOTES-4, round 2: the stored equations GenIte/GenRd/GenLenN/GenPrims read (exact statements) =====
theorem ite_lt.u64 : ∀ (a b : Nat) (t e : UInt64),
    @ite (UInt64) (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.u64 : ∀ (t e : UInt64), cond true t e = t := fun _ _ => rfl
theorem cond_f.u64 : ∀ (t e : UInt64), cond false t e = e := fun _ _ => rfl
theorem ite_ltN.u64 : ∀ (a b : Nat) (t e : UInt64), @ite (UInt64) (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem ite_lt.nat : ∀ (a b : Nat) (t e : Nat),
    @ite (Nat) (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.nat : ∀ (t e : Nat), cond true t e = t := fun _ _ => rfl
theorem cond_f.nat : ∀ (t e : Nat), cond false t e = e := fun _ _ => rfl
theorem ite_ltN.nat : ∀ (a b : Nat) (t e : Nat), @ite (Nat) (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem ite_lt.lu8 : ∀ (a b : Nat) (t e : List UInt8),
    @ite (List UInt8) (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.lu8 : ∀ (t e : List UInt8), cond true t e = t := fun _ _ => rfl
theorem cond_f.lu8 : ∀ (t e : List UInt8), cond false t e = e := fun _ _ => rfl
theorem ite_ltN.lu8 : ∀ (a b : Nat) (t e : List UInt8), @ite (List UInt8) (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem ite_lt.buf : ∀ (a b : Nat) (t e : Buf),
    @ite (Buf) (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.buf : ∀ (t e : Buf), cond true t e = t := fun _ _ => rfl
theorem cond_f.buf : ∀ (t e : Buf), cond false t e = e := fun _ _ => rfl
theorem ite_ltN.buf : ∀ (a b : Nat) (t e : Buf), @ite (Buf) (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem rd_nil : ∀ n : Nat, rd [] (UInt64.ofNat n) = UInt64.ofNat 0 := fun _ => rfl
theorem rd_cons_z : ∀ (a : UInt8) (l : List UInt8), rd (a :: l) (UInt64.ofNat 0) = a.toUInt64 := fun _ _ => rfl
theorem rd_cons_s : ∀ (a : UInt8) (l : List UInt8) (n : Nat),
    rd (a :: l) (UInt64.ofNat (n % 18446744073709551615 + 1)) = rd l (UInt64.ofNat (n % 18446744073709551615)) := by
  intro a l n
  have h : n % 18446744073709551615 < 18446744073709551615 := Nat.mod_lt _ (by decide)
  have e1 : (UInt64.ofNat (n % 18446744073709551615 + 1)).toNat = n % 18446744073709551615 + 1 := by
    simp [UInt64.toNat_ofNat']; omega
  have e2 : (UInt64.ofNat (n % 18446744073709551615)).toNat = n % 18446744073709551615 := by
    simp [UInt64.toNat_ofNat']; omega
  simp only [rd, e1, e2, List.getD_cons_succ]
theorem put_cons : ∀ (a : UInt8) (l : List UInt8) (b : UInt64), put (a :: l) b = a :: put l b := fun _ _ _ => rfl
theorem lenN_nil : len' [] = 0 := rfl
theorem lenN_cons : ∀ (a : UInt8) (l : List UInt8), len' (a :: l) = len' l + 1 := fun _ _ => rfl
-- type equation for EqsOk (DecidableEq Bool; `Type (max 0 0) = Type` is not expressible: Lean normalizes it to `Type = Type`)
theorem deq_bool : DecidableEq Bool = ((a b : Bool) → Decidable (a = b)) := rfl
-- ===== round 3: EXPR-1's TinyH (keep_round1_denotes-3-expr @0b506ef3) without fst_mk/snd_mk (those are now per program) =====
theorem bnew_L : @Eq (List UInt64) bnew [] := rfl
theorem bsize_L : ∀ b : List UInt64, bsize b = UInt64.ofNat b.length := fun _ => rfl
theorem bget_L : ∀ (l : List UInt64) (n : Nat), bget l (UInt64.ofNat n) = bgetN l (n % 18446744073709551616) :=
  fun l n => bget_ofNat l n
theorem bset_L : ∀ (l : List UInt64) (n : Nat) (v : UInt64),
    @Eq (List UInt64) (bset l (UInt64.ofNat n) v) (bsetN l (n % 18446744073709551616) v) := fun l n v => bset_ofNat l n v
theorem bpush_L : ∀ (b : List UInt64) (v : UInt64), @Eq (List UInt64) (bpush b v) (b ++ [v]) := fun _ _ => rfl
-- `==` (GenIte.headsEq / iteBeqT / iteBeqNT): the instances `binX` emits for `==`, as stored defs
def deq.u64 (a b : UInt64) : Decidable (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) a b = true) :=
  instDecidableEqBool _ true
def deq.nat (a b : Nat) : Decidable (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) :=
  instDecidableEqBool _ true
theorem ite_beq.u64 : ∀ (a b : Nat) (t e : UInt64),
    @ite UInt64 (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b) = true)
      (deq.u64 (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)) t e := fun a b t e => ite_beq_gen a b t e
theorem ite_beqN.u64 : ∀ (a b : Nat) (t e : UInt64),
    @ite UInt64 (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) (deq.nat a b) t e
      = cond (Nat.beq a b) t e := fun a b t e => ite_beqN_gen a b t e
theorem ite_beq.nat : ∀ (a b : Nat) (t e : Nat),
    @ite Nat (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b) = true)
      (deq.u64 (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)) t e := fun a b t e => ite_beq_gen a b t e
theorem ite_beqN.nat : ∀ (a b : Nat) (t e : Nat),
    @ite Nat (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) (deq.nat a b) t e
      = cond (Nat.beq a b) t e := fun a b t e => ite_beqN_gen a b t e
theorem ite_beq.lu8 : ∀ (a b : Nat) (t e : (List UInt8)),
    @ite (List UInt8) (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b) = true)
      (deq.u64 (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)) t e := fun a b t e => ite_beq_gen a b t e
theorem ite_beqN.lu8 : ∀ (a b : Nat) (t e : (List UInt8)),
    @ite (List UInt8) (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) (deq.nat a b) t e
      = cond (Nat.beq a b) t e := fun a b t e => ite_beqN_gen a b t e
theorem ite_beq.buf : ∀ (a b : Nat) (t e : Buf),
    @ite Buf (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) (UInt64.ofNat a) (UInt64.ofNat b) = true)
      (deq.u64 (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.beq (a % 18446744073709551616) (b % 18446744073709551616)) t e := fun a b t e => ite_beq_gen a b t e
theorem ite_beqN.buf : ∀ (a b : Nat) (t e : Buf),
    @ite Buf (@BEq.beq Nat (@instBEqOfDecidableEq Nat instDecidableEqNat) a b = true) (deq.nat a b) t e
      = cond (Nat.beq a b) t e := fun a b t e => ite_beqN_gen a b t e

open Lean Elab Command Meta in
elab "gen_vdef " n:ident : command => liftTermElabM do
  let ci ← getConstInfo n.getId
  let c := mkConst ci.name (ci.levelParams.map mkLevelParam)
  let ty ← mkEq c (← instantiateMVars ci.value!)
  let pf ← mkEqRefl c
  let nm := ci.name ++ Name.mkSimple "vdef"
  addDecl (Declaration.thmDecl { name := nm, levelParams := ci.levelParams, type := ty, value := pf })
def «lq» : ((x0 : @«Nat») → ((x1 : (@«List».{0} @«UInt8»)) → ((x2 : @«UInt64») → @«UInt64»))) :=
  (fun (x0 : @«Nat») => (fun (x1 : (@«List».{0} @«UInt8»)) => (fun (x2 : @«UInt64») => (@«Nat».«rec».{1} (fun (x3 : @«Nat») => ((x4 : (@«List».{0} @«UInt8»)) → ((x5 : @«UInt64») → @«UInt64»))) (fun (x3 : (@«List».{0} @«UInt8»)) => (fun (x4 : @«UInt64») => x4)) (fun (x3 : @«Nat») => (fun (x4 : ((x4 : (@«List».{0} @«UInt8»)) → ((x5 : @«UInt64») → @«UInt64»))) => (fun (x5 : (@«List».{0} @«UInt8»)) => (fun (x6 : @«UInt64») => (let x7 : @«UInt64» := (@«HAdd».«hAdd».{0, 0, 0} @«UInt64» @«UInt64» @«UInt64» (@«instHAdd».{0} @«UInt64» @«instAddUInt64») x6 (@«rd» x5 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 0) (@«UInt64».«instOfNat» (nat_lit 0))))); (x4 x5 (@«HMul».«hMul».{0, 0, 0} @«UInt64» @«UInt64» @«UInt64» (@«instHMul».{0} @«UInt64» @«instMulUInt64») x7 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 2) (@«UInt64».«instOfNat» (nat_lit 2)))))))))) x0 x1 x2))))
gen_vdef «lq»
def «m» : ((x0 : (@«List».{0} @«UInt8»)) → (@«List».{0} @«UInt8»)) :=
  (fun (x0 : (@«List».{0} @«UInt8»)) => (@«put» (@«List».«nil».{0} @«UInt8») (@«lq» (@«OfNat».«ofNat».{0} @«Nat» (nat_lit 3) (@«instOfNatNat» (nat_lit 3))) x0 (@«rd» x0 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 1) (@«UInt64».«instOfNat» (nat_lit 1)))))))
gen_vdef «m»
def «k».«8991589803699744346» : ((x0 : @«Nat») → ((x1 : (@«List».{0} @«UInt8»)) → ((x2 : @«UInt64») → ((x3 : @«Nat») → ((x4 : @«UInt64») → @«UInt64»))))) :=
  (fun (x0 : @«Nat») => (fun (x1 : (@«List».{0} @«UInt8»)) => (fun (x2 : @«UInt64») => (fun (x3 : @«Nat») => (fun (x4 : @«UInt64») => (@«lq» x3 x1 (@«HMul».«hMul».{0, 0, 0} @«UInt64» @«UInt64» @«UInt64» (@«instHMul».{0} @«UInt64» @«instMulUInt64») x4 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 2) (@«UInt64».«instOfNat» (nat_lit 2))))))))))
theorem «lq».«zero» : ∀ (x0 : (@«List».{0} @«UInt8»)) (x1 : @«UInt64»), (@Eq.{1} @«UInt64» (@«lq» (nat_lit 0) x0 x1) x1) :=
  by
  intro x0 x1
  try simp only [«deq».«u64», «deq».«nat»]
  rw [«lq».«vdef»]
  try simp only [«deq».«u64», «deq».«nat»]
  try rfl
theorem «lq».«succ» : ∀ (x0 : @«Nat») (x1 : (@«List».{0} @«UInt8»)) (x2 : @«UInt64»), (@Eq.{1} @«UInt64» (@«lq» (@«Nat».«succ» x0) x1 x2) (@«k».«8991589803699744346» (@«Nat».«succ» x0) x1 x2 x0 (@«HAdd».«hAdd».{0, 0, 0} @«UInt64» @«UInt64» @«UInt64» (@«instHAdd».{0} @«UInt64» @«instAddUInt64») x2 (@«rd» x1 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 0) (@«UInt64».«instOfNat» (nat_lit 0))))))) :=
  by
  intro x0 x1 x2
  try simp only [«k».«8991589803699744346», «deq».«u64», «deq».«nat»]
  rw [«lq».«vdef»]
  try simp only [«k».«8991589803699744346», «deq».«u64», «deq».«nat»]
  try rfl
theorem «k».«8991589803699744346».«eq» : ∀ (x0 : @«Nat») (x1 : (@«List».{0} @«UInt8»)) (x2 : @«UInt64») (x3 : @«Nat») (x4 : @«UInt64»), (@Eq.{1} @«UInt64» (@«k».«8991589803699744346» x0 x1 x2 x3 x4) (@«lq» x3 x1 (@«HMul».«hMul».{0, 0, 0} @«UInt64» @«UInt64» @«UInt64» (@«instHMul».{0} @«UInt64» @«instMulUInt64») x4 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 2) (@«UInt64».«instOfNat» (nat_lit 2)))))) :=
  fun x0 x1 x2 x3 x4 => rfl
theorem «m».«eq» : ∀ (x0 : (@«List».{0} @«UInt8»)), (@Eq.{1} (@«List».{0} @«UInt8») (@«m» x0) (@«put» (@«List».«nil».{0} @«UInt8») (@«lq» (@«OfNat».«ofNat».{0} @«Nat» (nat_lit 3) (@«instOfNatNat» (nat_lit 3))) x0 (@«rd» x0 (@«OfNat».«ofNat».{0} @«UInt64» (nat_lit 1) (@«UInt64».«instOfNat» (nat_lit 1))))))) :=
  by
  intro x0
  try simp only [«deq».«u64», «deq».«nat»]
  rw [«m».«vdef»]
  try simp only [«deq».«u64», «deq».«nat»]
  try rfl
