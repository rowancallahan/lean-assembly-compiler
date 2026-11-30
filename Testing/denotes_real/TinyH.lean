-- TinyH: the stored equations of Bridge.GenTabs.thmsAll that tinyg.ndjson (@d5c3863) lacks, with the exact names and
-- statements of their Thm records (GenIte.iteLtT/condTT/condFT/iteLtNT per shape, GenRd.rdNil/rdConsZ/rdConsS,
-- GenPrims.putCons, GenLenN.lenNNil/lenNCons). To be APPENDED to TinyG.lean (it uses TinyG's rd, put, len' and *_gen).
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
