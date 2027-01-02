/- Kraken-bound: the register blocks of `X86Sem` on `x86K` (one or two instructions each), from the instruction
lemmas of KInst.lean. -/
import X86K.KInstM
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

theorem obs_setU (s s' : X86KState) (n d : Nat) (hd : d < 16) (V : UInt64) (hc : s'.code = s.code)
    (hpc : s'.core.pc = s.core.pc + Int64.ofNat n) (hdm : s'.core.data.dmem = s.core.data.dmem)
    (hr : ∀ k < 16, rg s'.core.data k = if k = d then V else rg s.core.data k) :
    x86K.observe s' = setRegX (x86K.observe s) n d V := by
  have := obs_set s s' n d hd V.toBitVec hc hpc hdm (by simpa using hr)
  simpa using this

theorem fetch_at {s0 s : X86KState} {B P I Q : List UInt8} (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) B)
    (hB : B = P ++ I ++ Q) (hs : s.code = s0.code) (hpc : s.core.pc = s0.core.pc + Int64.ofNat P.length)
    (hI : I.length ≤ 16) : FetchIs s I := by
  subst hB; exact ⟨_, fetch_in hc hs hpc hI⟩

theorem keep_dm {s s' : X86KState} (hc : s'.code = s.code) (hd : s'.core.data.dmem = s.core.data.dmem) :
    Keep (M := x86K) X86Executable X86Writable s s' := keep_of hc (fun a h => by rw [hd]; exact h)

theorem reg_obs (s : X86KState) {b : Nat} (hb : b < 16) : (x86K.observe s).register b = rg s.core.data b := by
  rw [obs_rg, ite_eq_left hb]

theorem pc0 (s : X86KState) : s.core.pc = s.core.pc + Int64.ofNat ([] : List UInt8).length := by simp

theorem kLea (s : X86KState) (d b : Nat) (f : UInt64) (hd : d < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f)).length s (setRegX (x86K.observe s) 8 d ((x86K.observe s).register b + sx f)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, -, R1⟩ := i_lea s d b f hd hb (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, by rw [reg_obs s hb]; exact obs_setU s s1 8 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem Same.trans {s s1 s2 : X86KState} {n1 n2 : Nat} (h1 : Same s s1 n1) (h2 : Same s1 s2 n2) : Same s s2 (n1 + n2) :=
  ⟨h2.code.trans h1.code, by rw [h2.pc, h1.pc, Int64.add_assoc]; congr 1; simp [Int64.ofNat_add],
   h2.dmem.trans h1.dmem, h2.zmms.trans h1.zmms⟩

theorem bs_app (x y : Buf) : bs (x ++ y) = bs x ++ bs y := by simp [bs]

theorem kAlu1 (s : X86KState) (p b d : Nat) (hb : b < 16) (hd : d < 16) (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64)).length s
      (setRegX (x86K.observe s) 3 d (opX p ((x86K.observe s).register d) ((x86K.observe s).register b))) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, R1⟩ := i_alu s p b d hp hb hd (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, by rw [reg_obs s hb, reg_obs s hd]; exact obs_setU s s1 3 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem kMul1 (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e130 [] d.toUInt64 b.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e130 [] d.toUInt64 b.toUInt64)).length s
      (setRegX (x86K.observe s) 4 d ((x86K.observe s).register d * (x86K.observe s).register b)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, R1⟩ := i_imul s d b hd hb (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, by rw [reg_obs s hb, reg_obs s hd]; exact obs_setU s s1 4 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

/-- two instructions: `mov r64(d), r64(b)` then one that writes `d` from (the new) `d` and maybe `c` -/
theorem kAlu2 (s : X86KState) (p b c d : Nat) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 (C.e106 [] 137 b.toUInt64 d.toUInt64) p.toUInt64 c.toUInt64 d.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e106 (C.e106 [] 137 b.toUInt64 d.toUInt64) p.toUInt64 c.toUInt64 d.toUInt64)).length s (setRegX (x86K.observe s) 6 d (opX p ((x86K.observe s).register b)
      (if c = d then (x86K.observe s).register b else (x86K.observe s).register c))) := by
  have h0 := block_code hB
  rw [e106_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e106 [] p.toUInt64 c.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_alu s1 p c d hp hc hd (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hc]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 c hc, R1 k hk]
  simp only [ite_true]
  split
  · rfl
  · rfl

theorem kNegAdd (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16) (hbd : b ≠ d)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 (C.e111 [] 247 3 d.toUInt64) 1 b.toUInt64 d.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e106 (C.e111 [] 247 3 d.toUInt64) 1 b.toUInt64 d.toUInt64)).length s
      (setRegX (x86K.observe s) 6 d ((x86K.observe s).register b - (x86K.observe s).register d)) := by
  have h0 := block_code hB
  rw [e106_app, bs_app] at h0
  obtain ⟨s1, h1, S1, R1⟩ := i_neg s d hd (fetch_at h0 (P := []) (Q := bs (C.e106 [] 1 b.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_alu s1 1 b d (Or.inl rfl) hb hd (fetch_at h0 (P := bs (C.e111 [] 247 3 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hd]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 b hb, R1 k hk, ite_eq_right hbd]
  split
  · simp only [ite_true, opX]; rw [UInt64.add_comm]; simp [UInt64.sub_eq_add_neg]
  · rfl

theorem kMul2 (s : X86KState) (b c d : Nat) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e130 (C.e106 [] 137 b.toUInt64 d.toUInt64) d.toUInt64 c.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e130 (C.e106 [] 137 b.toUInt64 d.toUInt64) d.toUInt64 c.toUInt64)).length s (setRegX (x86K.observe s) 7 d ((x86K.observe s).register b *
      (if c = d then (x86K.observe s).register b else (x86K.observe s).register c))) := by
  have h0 := block_code hB
  rw [e130_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e130 [] d.toUInt64 c.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_imul s1 d c hd hc (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hc]
  refine obs_setU s s2 7 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 c hc, R1 k hk]
  by_cases e : k = d <;> simp [e]

theorem kShI (s : X86KState) (x b d k0 : Nat) (hb : b < 16) (hd : d < 16) (hx : x = 4 ∨ x = 5) (hk0 : k0 < 64)
    (hB : BlockAt x86K X86Executable s (bs (C.e113 (C.e106 [] 137 b.toUInt64 d.toUInt64) x.toUInt64 d.toUInt64 k0.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e113 (C.e106 [] 137 b.toUInt64 d.toUInt64) x.toUInt64 d.toUInt64 k0.toUInt64)).length s (setRegX (x86K.observe s) 7 d
      (if x = 4 then (x86K.observe s).register b <<< k0.toUInt64 else (x86K.observe s).register b >>> k0.toUInt64)) := by
  have h0 := block_code hB
  rw [e113_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e113 [] x.toUInt64 d.toUInt64 k0.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_shI s1 x d k0 hx hd hk0 (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb]
  refine obs_setU s s2 7 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 k hk]
  by_cases e : k = d <;> simp [e]

theorem kMovR (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 [] 137 b.toUInt64 d.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e106 [] 137 b.toUInt64 d.toUInt64)).length s (setRegX (x86K.observe s) 3 d ((x86K.observe s).register b)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, by rw [reg_obs s hb]; exact obs_setU s s1 3 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem kShI1 (s : X86KState) (x d k0 : Nat) (hd : d < 16) (hx : x = 4 ∨ x = 5) (hk0 : k0 < 64)
    (hB : BlockAt x86K X86Executable s (bs (C.e113 [] x.toUInt64 d.toUInt64 k0.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e113 [] x.toUInt64 d.toUInt64 k0.toUInt64)).length s (setRegX (x86K.observe s) 4 d
      (if x = 4 then (x86K.observe s).register d <<< k0.toUInt64 else (x86K.observe s).register d >>> k0.toUInt64)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, R1⟩ := i_shI s x d k0 hx hd hk0 (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, by rw [reg_obs s hd]; exact obs_setU s s1 4 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem kShC (s : X86KState) (x b d : Nat) (hb : b < 16) (hd : d < 16) (hx : x = 4 ∨ x = 5)
    (hB : BlockAt x86K X86Executable s (bs (C.e111 (C.e106 [] 137 b.toUInt64 d.toUInt64) 211 x.toUInt64 d.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e111 (C.e106 [] 137 b.toUInt64 d.toUInt64) 211 x.toUInt64 d.toUInt64)).length s (setRegX (x86K.observe s) 6 d
      (if x = 4 then (x86K.observe s).register b <<< (if d = 1 then (x86K.observe s).register b else (x86K.observe s).register 1)
       else (x86K.observe s).register b >>> (if d = 1 then (x86K.observe s).register b else (x86K.observe s).register 1))) := by
  have h0 := block_code hB
  rw [e111_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e111 [] 211 x.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_shcl s1 x d hx hd (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s (show 1 < 16 by decide)]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 1 (by decide), R1 k hk]
  simp only [ite_true]
  by_cases e : d = 1
  · subst e; by_cases e2 : k = 1 <;> simp [e2]
  · by_cases e2 : k = d <;> simp [e, Ne.symm e, e2]

/-! ## jumps -/

theorem obs_jump (s s' : X86KState) (hc : s'.code = s.code) (hr : ∀ k < 16, rg s'.core.data k = rg s.core.data k)
    (hdm : s'.core.data.dmem = s.core.data.dmem) :
    x86K.observe s' = jumpTo (x86K.observe s) (UInt64.ofBitVec s'.core.pc.toBitVec) := by
  show (⟨_, _, _⟩ : Proven.Top.MachineState) = ⟨_, _, _⟩
  congr 1
  · funext k
    show (if k < 16 then rg _ k else 0) = (if k < 16 then rg _ k else 0)
    by_cases hk : k < 16
    · rw [ite_eq_left hk, ite_eq_left hk, hr k hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
  · funext a
    show (match s'.code a with | some b => some b | none => s'.core.data.dmem[a.toBitVec]?) =
      (match s.code a with | some b => some b | none => s.core.data.dmem[a.toBitVec]?)
    rw [hc, hdm]

theorem pcU_imm (pc : Int64) (n : Nat) (f : UInt64) :
    UInt64.ofBitVec (pc + Int64.ofNat n + imm32B f).toBitVec = UInt64.ofBitVec pc.toBitVec + n.toUInt64 + sx f := by
  rw [← imm32B_sx]
  apply UInt64.toBitVec_inj.1
  simp [Int64.toBitVec_add]
  rfl

theorem cond_cmp (c : Nat) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12) (st : StatusFlags) (a b : UInt64)
    (hcf : st.cf = decide (a.toNat < b.toNat)) (hzf : st.zf = (a == b))
    (hlt : (st.sf != st.of) = decide ((a + 9223372036854775808).toNat < (b + 9223372036854775808).toNat)) :
    (x86Cond c).interp st = condX c a b := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · simp [x86Cond, CondCode.interp, condX, hcf]
  · simp [x86Cond, CondCode.interp, condX, hcf]
    by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega
  · simp [x86Cond, CondCode.interp, condX, hzf]
  · simp [x86Cond, CondCode.interp, condX, hzf, bne]
  · simp only [x86Cond, CondCode.interp, hlt]; rfl

theorem kBr (s : X86KState) (c a b : Nat) (f : UInt64) (ha : a < 16) (hb : b < 16) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12)
    (hB : BlockAt x86K X86Executable s (bs (C.e114 (C.e106 [] 57 b.toUInt64 a.toUInt64) c.toUInt64 f))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e114 (C.e106 [] 57 b.toUInt64 a.toUInt64) c.toUInt64 f)).length s (jumpTo (x86K.observe s)
      (if condX c ((x86K.observe s).register a) ((x86K.observe s).register b)
       then (x86K.observe s).programCounter + 9 + sx f else (x86K.observe s).programCounter + 9)) := by
  have h0 := block_code hB
  rw [e114_app, bs_app] at h0
  obtain ⟨s1, h1, S1, R1, hcf, hzf, hlt⟩ := i_cmp s b a hb ha (fetch_at h0 (P := []) (Q := bs (C.e114 [] c.toUInt64 f))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, c2, d2, p2⟩ := i_jcc s1 c hc f (fetch_at h0 (P := bs (C.e106 [] 57 b.toUInt64 a.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_of (c2.trans S1.code) (fun a h => by rw [d2, S1.dmem]; exact h)⟩
  rw [obs_jump s s2 (c2.trans S1.code) (fun k hk => by rw [d2]; exact R1 k hk) (by rw [d2, S1.dmem]), p2,
    cond_cmp c hc _ _ _ hcf hzf hlt, reg_obs s ha, reg_obs s hb, obs_pc, S1.pc]
  split
  · congr 1; rw [← imm32B_sx]; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]
  · congr 1; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]

theorem kBr0 (s : X86KState) (c a : Nat) (f : UInt64) (ha : a < 16) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12)
    (hB : BlockAt x86K X86Executable s (bs (C.e114 (C.e112 [] 129 7 a.toUInt64 0) c.toUInt64 f))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e114 (C.e112 [] 129 7 a.toUInt64 0) c.toUInt64 f)).length s (jumpTo (x86K.observe s)
      (if condX c ((x86K.observe s).register a) 0
       then (x86K.observe s).programCounter + 13 + sx f else (x86K.observe s).programCounter + 13)) := by
  have h0 := block_code hB
  rw [e114_app, bs_app] at h0
  obtain ⟨s1, h1, S1, R1, hcf, hzf, hlt⟩ := i_cmpI s a 0 ha (fetch_at h0 (P := []) (Q := bs (C.e114 [] c.toUInt64 f))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, c2, d2, p2⟩ := i_jcc s1 c hc f (fetch_at h0 (P := bs (C.e112 [] 129 7 a.toUInt64 0)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have hsx : sx 0 = 0 := by decide
  rw [hsx] at hcf hzf hlt
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_of (c2.trans S1.code) (fun a h => by rw [d2, S1.dmem]; exact h)⟩
  rw [obs_jump s s2 (c2.trans S1.code) (fun k hk => by rw [d2]; exact R1 k hk) (by rw [d2, S1.dmem]), p2,
    cond_cmp c hc _ _ _ hcf hzf hlt, reg_obs s ha, obs_pc, S1.pc]
  split
  · congr 1; rw [← imm32B_sx]; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]
  · congr 1; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]

theorem kJmp (s : X86KState) (f : UInt64) (hB : BlockAt x86K X86Executable s (bs (C.e103 (bpush [] 233) f))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e103 (bpush [] 233) f)).length s (jumpTo (x86K.observe s) ((x86K.observe s).programCounter + 5 + sx f)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, c1, d1, p1⟩ := i_jmp s f (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs, bpush]))
  refine ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, ?_, keep_of c1 (fun a h => by rw [d1]; exact h)⟩
  rw [obs_jump s s1 c1 (fun k hk => by rw [d1]) (by rw [d1]), p1, obs_pc]
  congr 1; rw [← imm32B_sx]; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]

theorem kJmpR (s : X86KState) (t : Nat) (ht : t < 16) (hB : BlockAt x86K X86Executable s (bs (C.e116 [] t.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e116 [] t.toUInt64)).length s (jumpTo (x86K.observe s) ((x86K.observe s).register t)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, c1, d1, p1⟩ := i_jmpR s t ht (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  refine ⟨s1, RunsIn.one (M := x86K) (by blen) h1, trivial, ?_, keep_of c1 (fun a h => by rw [d1]; exact h)⟩
  rw [obs_jump s s1 c1 (fun k hk => by rw [d1]) (by rw [d1]), p1, reg_obs s ht]

theorem kJal (s : X86KState) (d : Nat) (f : UInt64) (hd : d < 16) (hB : BlockAt x86K X86Executable s (bs (C.e135 [] d.toUInt64 f))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e135 [] d.toUInt64 f)).length s (jumpSet (x86K.observe s) d ((x86K.observe s).programCounter + 12)
      ((x86K.observe s).programCounter + 12 + sx f)) := by
  have h0 := block_code hB
  have e : C.e135 [] d.toUInt64 f = C.e103 (C.e132 [] (C.e104 d.toUInt64 0) 141 (C.e105 0 d.toUInt64 5)) 5 ++
      C.e103 (bpush [] 233) (f) := by
    simp [C.e135, C.e103, C.e132, C.e133, bpush]
  rw [e, bs_app] at h0
  obtain ⟨s1, h1, S1, R1⟩ := i_leaRip s d hd (fetch_at h0 (P := []) (Q := bs (C.e103 (bpush [] 233) f))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, c2, d2, p2⟩ := i_jmp s1 f (fetch_at h0
    (P := bs (C.e103 (C.e132 [] (C.e104 d.toUInt64 0) 141 (C.e105 0 d.toUInt64 5)) 5)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs, bpush]))
  refine ⟨s2, in_two hB h1 S1.pc (by blen) h2, trivial, ?_, keep_of (c2.trans S1.code) (fun a h => by rw [d2, S1.dmem]; exact h)⟩
  show (⟨_, _, _⟩ : Proven.Top.MachineState) = ⟨_, _, _⟩
  congr 1
  · rw [p2, S1.pc, obs_pc]
    rw [← imm32B_sx]; apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_add, BitVec.add_assoc]
  · funext k
    show (if k < 16 then rg _ k else 0) = if k = d then _ else (if k < 16 then rg _ k else 0)
    by_cases hk : k < 16
    · rw [ite_eq_left hk, ite_eq_left hk, d2, R1 k hk, obs_pc]
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (by omega)]
  · funext a
    show (match s2.code a with | some b => some b | none => s2.core.data.dmem[a.toBitVec]?) =
      (match s.code a with | some b => some b | none => s.core.data.dmem[a.toBitVec]?)
    rw [c2, S1.code, d2, S1.dmem]

end X86K
