-- TinyH: the stored equations of Bridge.GenTabs.thmsAll that tinyg.ndjson (@d5c3863) lacks, with the exact names and
-- statements of their Thm records (GenIte.iteLtT/condTT/condFT/iteLtNT per shape, GenRd.rdNil/rdConsZ/rdConsS,
-- GenPrims.putCons, GenLenN.lenNNil/lenNCons). To be APPENDED to TinyG.lean (it uses TinyG's rd, put, len' and *_gen).
-- Buffers (Bridge/GenBuf.lean): bnew_L..bpush_L, stated with List UInt64 binders/Eq type (GenBuf.bnewL..bpushL).
-- Check: cat TinyG.lean TinyH.lean > /tmp/TGH.lean && lean /tmp/TGH.lean
theorem ite_lt.u64 : ∀ (a b : Nat) (t e : UInt64),
    @ite UInt64 (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem ite_lt.nat : ∀ (a b : Nat) (t e : Nat),
    @ite Nat (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem ite_lt.lu8 : ∀ (a b : Nat) (t e : List UInt8),
    @ite (List UInt8) (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.u64 : ∀ (t e : UInt64), cond true t e = t := fun t e => cond_t_gen t e
theorem cond_t.nat : ∀ (t e : Nat), cond true t e = t := fun t e => cond_t_gen t e
theorem cond_t.lu8 : ∀ (t e : List UInt8), cond true t e = t := fun t e => cond_t_gen t e
theorem cond_f.u64 : ∀ (t e : UInt64), cond false t e = e := fun t e => cond_f_gen t e
theorem cond_f.nat : ∀ (t e : Nat), cond false t e = e := fun t e => cond_f_gen t e
theorem cond_f.lu8 : ∀ (t e : List UInt8), cond false t e = e := fun t e => cond_f_gen t e
theorem ite_ltN.u64 : ∀ (a b : Nat) (t e : UInt64), @ite UInt64 (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem ite_ltN.nat : ∀ (a b : Nat) (t e : Nat), @ite Nat (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
theorem ite_ltN.lu8 : ∀ (a b : Nat) (t e : List UInt8),
    @ite (List UInt8) (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t := fun a b t e => ite_ltN_gen a b t e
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
theorem put_cons : ∀ (a : UInt8) (o : List UInt8) (v : UInt64), put (a :: o) v = a :: put o v := fun _ _ _ => rfl
theorem lenN_nil : len' [] = 0 := rfl
theorem lenN_cons : ∀ (a : UInt8) (l : List UInt8), len' (a :: l) = len' l + 1 := fun _ _ => rfl
theorem bnew_L : @Eq (List UInt64) bnew [] := rfl
theorem bsize_L : ∀ b : List UInt64, bsize b = UInt64.ofNat b.length := fun _ => rfl
theorem bget_L : ∀ (l : List UInt64) (n : Nat), bget l (UInt64.ofNat n) = bgetN l (n % 18446744073709551616) :=
  fun l n => bget_ofNat l n
theorem bset_L : ∀ (l : List UInt64) (n : Nat) (v : UInt64),
    @Eq (List UInt64) (bset l (UInt64.ofNat n) v) (bsetN l (n % 18446744073709551616) v) := fun l n v => bset_ofNat l n v
theorem bpush_L : ∀ (b : List UInt64) (v : UInt64), @Eq (List UInt64) (bpush b v) (b ++ [v]) := fun _ _ => rfl
theorem ite_lt.buf : ∀ (a b : Nat) (t e : Buf),
    @ite Buf (UInt64.ofNat a < UInt64.ofNat b) (UInt64.decLt (UInt64.ofNat a) (UInt64.ofNat b)) t e
      = cond (Nat.ble (b % 18446744073709551616) (a % 18446744073709551616)) e t := fun a b t e => ite_lt_gen a b t e
theorem cond_t.buf : ∀ (t e : Buf), cond true t e = t := fun t e => cond_t_gen t e
theorem cond_f.buf : ∀ (t e : Buf), cond false t e = e := fun t e => cond_f_gen t e
theorem ite_ltN.buf : ∀ (a b : Nat) (t e : Buf), @ite Buf (a < b) (Nat.decLt a b) t e = cond (Nat.ble b a) e t :=
  fun a b t e => ite_ltN_gen a b t e
