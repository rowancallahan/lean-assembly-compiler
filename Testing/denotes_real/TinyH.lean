-- TinyH: the stored equations / defs of Bridge.GenTabs.thmsAll and tabG that TinyG.lean (round 2, @49f039a8) lacks,
-- with the exact names and statements of their records. To be APPENDED to TinyG.lean (uses TinyG's defs and *_gen).
-- Check: cat TinyG.lean TinyH.lean > /tmp/TGH.lean && lean /tmp/TGH.lean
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
-- pairs (GenIte.fstMkT / sndMkT)
theorem fst_mk.u64.u64 : ∀ (a : UInt64) (b : UInt64), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.u64.u64 : ∀ (a : UInt64) (b : UInt64), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.u64.nat : ∀ (a : UInt64) (b : Nat), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.u64.nat : ∀ (a : UInt64) (b : Nat), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.u64.lu8 : ∀ (a : UInt64) (b : (List UInt8)), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.u64.lu8 : ∀ (a : UInt64) (b : (List UInt8)), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.u64.buf : ∀ (a : UInt64) (b : Buf), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.u64.buf : ∀ (a : UInt64) (b : Buf), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.nat.u64 : ∀ (a : Nat) (b : UInt64), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.nat.u64 : ∀ (a : Nat) (b : UInt64), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.nat.nat : ∀ (a : Nat) (b : Nat), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.nat.nat : ∀ (a : Nat) (b : Nat), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.nat.lu8 : ∀ (a : Nat) (b : (List UInt8)), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.nat.lu8 : ∀ (a : Nat) (b : (List UInt8)), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.nat.buf : ∀ (a : Nat) (b : Buf), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.nat.buf : ∀ (a : Nat) (b : Buf), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.lu8.u64 : ∀ (a : (List UInt8)) (b : UInt64), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.lu8.u64 : ∀ (a : (List UInt8)) (b : UInt64), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.lu8.nat : ∀ (a : (List UInt8)) (b : Nat), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.lu8.nat : ∀ (a : (List UInt8)) (b : Nat), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.lu8.lu8 : ∀ (a : (List UInt8)) (b : (List UInt8)), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.lu8.lu8 : ∀ (a : (List UInt8)) (b : (List UInt8)), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.lu8.buf : ∀ (a : (List UInt8)) (b : Buf), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.lu8.buf : ∀ (a : (List UInt8)) (b : Buf), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.buf.u64 : ∀ (a : Buf) (b : UInt64), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.buf.u64 : ∀ (a : Buf) (b : UInt64), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.buf.nat : ∀ (a : Buf) (b : Nat), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.buf.nat : ∀ (a : Buf) (b : Nat), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.buf.lu8 : ∀ (a : Buf) (b : (List UInt8)), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.buf.lu8 : ∀ (a : Buf) (b : (List UInt8)), (a, b).2 = b := fun _ _ => rfl
theorem fst_mk.buf.buf : ∀ (a : Buf) (b : Buf), (a, b).1 = a := fun _ _ => rfl
theorem snd_mk.buf.buf : ∀ (a : Buf) (b : Buf), (a, b).2 = b := fun _ _ => rfl
