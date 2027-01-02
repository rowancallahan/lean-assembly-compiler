/- Kraken-bound: the memory blocks of `X86Sem` on `x86K` (8-byte load / store / store of 0, byte load / store). The
data bytes are writable (`X86Writable`: in Kraken's data memory, not code), so `observe` shows Kraken's data memory
there. -/
import X86K.KBlk
set_option autoImplicit false
namespace X86K
open Proven.Top JT

theorem addr_k (A : UInt64) (a k : Nat) (ha : a = A.toNat) (hk : a + k < 2 ^ 64) :
    A.toBitVec + BitVec.ofNat 64 k = (UInt64.ofNat (a + k)).toBitVec := by
  apply BitVec.eq_of_toNat_eq; subst ha; simp; try omega

/-- a writable byte: `observe` shows Kraken's data memory -/
theorem wr_data {s : X86KState} {a : Nat} (hw : X86Writable s a) :
    s.code (UInt64.ofNat a) = none ∧ (x86K.observe s).memory (UInt64.ofNat a) = s.core.data.dmem[(UInt64.ofNat a).toBitVec]? :=
  ⟨hw.2, obs_data hw.2⟩

theorem kLd (s : X86KState) (d b : Nat) (f : UInt64) (a : Nat) (vl : UInt64) (hd : d < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e107 [] 139 d.toUInt64 b.toUInt64 f)))
    (ha : a = ((x86K.observe s).register b + sx f).toNat) (h8 : a + 8 ≤ 2 ^ 64)
    (hW : ∀ k < 8, X86Writable s (a + k))
    (hm : ∀ k < 8, (x86K.observe s).memory (UInt64.ofNat (a + k)) = some (cbyte vl k)) :
    GoesIn x86K X86Executable X86Writable (bs (C.e107 [] 139 d.toUInt64 b.toUInt64 f)).length s (setRegX (x86K.observe s) 8 d vl) := by
  have hc := block_code hB
  rw [reg_obs s hb] at ha
  have hm' : ∀ k < 8, s.core.data.dmem[(rg s.core.data b + sx f).toBitVec + BitVec.ofNat 64 k]? = some (cbyte vl k) := by
    intro k hk
    rw [addr_k _ a k ha (by omega), ← (wr_data (hW k hk)).2]; exact hm k hk
  obtain ⟨s1, h1, S1, R1⟩ := i_load s d b f vl hd hb hm' (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, obs_setU s s1 8 d hd _ S1.code S1.pc S1.dmem R1, keep_dm S1.code S1.dmem⟩

/-- the observation after a store of the `w` low bytes of `V` at `a` (Kraken's data memory `hdm`, no code there) -/
theorem obs_store (s s' : X86KState) (n a w : Nat) (V : UInt64) (hc : s'.code = s.code)
    (hpc : s'.core.pc = s.core.pc + Int64.ofNat n) (hregs : s'.core.data.regs = s.core.data.regs)
    (hdm : ∀ p : BitVec 64, s'.core.data.dmem[p]? =
      if (p - (UInt64.ofNat a).toBitVec).toNat < w then some (cbyte V (p - (UInt64.ofNat a).toBitVec).toNat)
      else s.core.data.dmem[p]?)
    (hcode : ∀ k < w, s.code (UInt64.ofNat (a + k)) = none) (haw : a + w ≤ 2 ^ 64) (hw : 0 < w) :
    x86K.observe s' = storeX (x86K.observe s) n a w V := by
  show (⟨_, _, _⟩ : Proven.Top.MachineState) = ⟨_, _, _⟩
  congr 1
  · rw [hpc, pcU_add]; rfl
  · funext k
    show (if k < 16 then rg _ k else 0) = (if k < 16 then rg _ k else 0)
    simp only [rg, hregs]
  · funext u
    show (match s'.code u with | some b => some b | none => s'.core.data.dmem[u.toBitVec]?) =
      if a ≤ u.toNat ∧ u.toNat < a + w then some (cbyte V (u.toNat - a)) else
        (match s.code u with | some b => some b | none => s.core.data.dmem[u.toBitVec]?)
    rw [hc, hdm]
    have hu := u.toNat_lt
    have hsub : (u.toBitVec - (UInt64.ofNat a).toBitVec).toNat = (2 ^ 64 - a % 2 ^ 64 + u.toNat) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]; try omega
    by_cases hin : a ≤ u.toNat ∧ u.toNat < a + w
    · rw [ite_eq_left hin]
      have hcu : s.code u = none := by
        have := hcode (u.toNat - a) (by omega)
        rwa [show UInt64.ofNat (a + (u.toNat - a)) = u by apply UInt64.toNat_inj.1; simp; omega] at this
      rw [hcu]; simp only
      rw [ite_eq_left (by rw [hsub]; omega), hsub, show (2 ^ 64 - a % 2 ^ 64 + u.toNat) % 2 ^ 64 = u.toNat - a by omega]
    · rw [ite_eq_right hin]
      cases s.code u with
      | some b => rfl
      | none => simp only; rw [ite_eq_right (by rw [hsub]; omega)]

theorem kSd (s : X86KState) (t b : Nat) (f : UInt64) (a : Nat) (ht : t < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e107 [] 137 t.toUInt64 b.toUInt64 f)))
    (ha : a = ((x86K.observe s).register b + sx f).toNat) (h8 : a + 8 ≤ 2 ^ 64)
    (hW : ∀ k < 8, X86Writable s (a + k)) :
    GoesIn x86K X86Executable X86Writable (bs (C.e107 [] 137 t.toUInt64 b.toUInt64 f)).length s (storeX (x86K.observe s) 8 a 8 ((x86K.observe s).register t)) := by
  have hc := block_code hB
  rw [reg_obs s hb] at ha
  have hm : ∀ k < 8, (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k]?).isSome := by
    intro k hk
    have e : (rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k = (UInt64.ofNat (a + k)).toBitVec := by
      apply BitVec.eq_of_toNat_eq; subst ha; simp
    rw [e]; exact (hW k hk).1
  obtain ⟨s1, h1, c1, p1, r1, d1⟩ := i_store s t b f ht hb hm (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  have hA : (rg s.core.data b).toBitVec + (sx f).toBitVec = (UInt64.ofNat a).toBitVec := by
    rw [← UInt64.toBitVec_add]; have := addr_k _ a 0 ha (by omega); simpa using this
  refine ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, ?_, keep_of c1 (fun p h => ?_)⟩
  · rw [reg_obs s ht]
    exact obs_store s s1 8 a 8 _ c1 p1 r1 (fun p => by rw [d1, hA, store8_get]) (fun k hk => (hW k hk).2) h8 (by decide)
  · rw [d1, store8_get]; split
    · simp
    · exact h

theorem kSd0 (s : X86KState) (b : Nat) (f : UInt64) (a : Nat) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e110 [] b.toUInt64 f)))
    (ha : a = ((x86K.observe s).register b + sx f).toNat) (h8 : a + 8 ≤ 2 ^ 64)
    (hW : ∀ k < 8, X86Writable s (a + k)) :
    GoesIn x86K X86Executable X86Writable (bs (C.e110 [] b.toUInt64 f)).length s (storeX (x86K.observe s) 12 a 8 0) := by
  have hc := block_code hB
  rw [reg_obs s hb] at ha
  have hm : ∀ k < 8, (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k]?).isSome := by
    intro k hk
    have e : (rg s.core.data b).toBitVec + (sx f).toBitVec + BitVec.ofNat 64 k = (UInt64.ofNat (a + k)).toBitVec := by
      apply BitVec.eq_of_toNat_eq; subst ha; simp
    rw [e]; exact (hW k hk).1
  obtain ⟨s1, h1, c1, p1, r1, d1⟩ := i_store0 s b f hb hm (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  have hA : (rg s.core.data b).toBitVec + (sx f).toBitVec = (UInt64.ofNat a).toBitVec := by
    rw [← UInt64.toBitVec_add]; have := addr_k _ a 0 ha (by omega); simpa using this
  refine ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, ?_, keep_of c1 (fun p h => ?_)⟩
  · exact obs_store s s1 12 a 8 _ c1 p1 r1 (fun p => by rw [d1, hA, store8_get]) (fun k hk => (hW k hk).2) h8 (by decide)
  · rw [d1, store8_get]; split
    · simp
    · exact h

theorem kSb (s : X86KState) (t b : Nat) (f : UInt64) (a : Nat) (ht : t < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e109 [] t.toUInt64 b.toUInt64 f)))
    (ha : a = ((x86K.observe s).register b + sx f).toNat) (hW : X86Writable s a) :
    GoesIn x86K X86Executable X86Writable (bs (C.e109 [] t.toUInt64 b.toUInt64 f)).length s (storeX (x86K.observe s) 8 a 1 ((x86K.observe s).register t)) := by
  have hc := block_code hB
  rw [reg_obs s hb] at ha
  have hA : (rg s.core.data b).toBitVec + (sx f).toBitVec = (UInt64.ofNat a).toBitVec := by
    rw [← UInt64.toBitVec_add]; have := addr_k _ a 0 ha (by subst ha; have := (rg s.core.data b + sx f).toNat_lt; omega)
    simpa using this
  have hm : (s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec]?).isSome := by rw [hA]; exact hW.1
  obtain ⟨s1, h1, c1, p1, r1, d1⟩ := i_stb s t b f ht hb hm (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  refine ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, ?_, keep_of c1 (fun p h => ?_)⟩
  · rw [reg_obs s ht]
    have ha64 : a + 1 ≤ 2 ^ 64 := by subst ha; have := (rg s.core.data b + sx f).toNat_lt; omega
    exact obs_store s s1 8 a 1 _ c1 p1 r1 (fun p => by rw [d1, hA, store1_get])
      (fun k hk => by rw [show k = 0 by omega]; exact hW.2) ha64 (by decide)
  · rw [d1, store1_get]; split
    · simp
    · exact h

theorem kLbu (s : X86KState) (d b : Nat) (f : UInt64) (a : Nat) (y : UInt8) (hd : d < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e108 [] d.toUInt64 b.toUInt64 f)))
    (ha : a = ((x86K.observe s).register b + sx f).toNat) (hW : X86Writable s a)
    (hy : (x86K.observe s).memory (UInt64.ofNat a) = some y) :
    GoesIn x86K X86Executable X86Writable (bs (C.e108 [] d.toUInt64 b.toUInt64 f)).length s (setRegX (x86K.observe s) 9 d y.toUInt64) := by
  have hc := block_code hB
  rw [reg_obs s hb] at ha
  have hA : (rg s.core.data b).toBitVec + (sx f).toBitVec = (UInt64.ofNat a).toBitVec := by
    rw [← UInt64.toBitVec_add]; have := addr_k _ a 0 ha (by subst ha; have := (rg s.core.data b + sx f).toNat_lt; omega)
    simpa using this
  have hm : s.core.data.dmem[(rg s.core.data b).toBitVec + (sx f).toBitVec]? = some y := by
    rw [hA, ← (wr_data hW).2]; exact hy
  obtain ⟨s1, h1, S1, R1⟩ := i_movzx s d b f y hd hb hm (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, obs_setU s s1 9 d hd _ S1.code S1.pc S1.dmem R1, keep_dm S1.code S1.dmem⟩

end X86K
