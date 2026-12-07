/- Kraken-bound: the register blocks of `X86Sem` on `x86K` (one or two instructions each), from the instruction
lemmas of KInst.lean. -/
import X86K.KInstM
set_option autoImplicit false
namespace X86K
open Proven.Top JT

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
  rw [obs_rg, if_pos hb]

theorem pc0 (s : X86KState) : s.core.pc = s.core.pc + Int64.ofNat ([] : List UInt8).length := by simp

theorem kLea (s : X86KState) (d b : Nat) (f : UInt64) (hd : d < 16) (hb : b < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f))) :
    GoesK x86K X86Executable X86Writable s (setRegX (x86K.observe s) 8 d ((x86K.observe s).register b + sx f)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, -, R1⟩ := i_lea s d b f hd hb (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, runs_one h1, trivial, by rw [reg_obs s hb]; exact obs_setU s s1 8 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem Same.trans {s s1 s2 : X86KState} {n1 n2 : Nat} (h1 : Same s s1 n1) (h2 : Same s1 s2 n2) : Same s s2 (n1 + n2) :=
  ⟨h2.code.trans h1.code, by rw [h2.pc, h1.pc, Int64.add_assoc]; congr 1; simp [Int64.ofNat_add],
   h2.dmem.trans h1.dmem, h2.zmms.trans h1.zmms⟩

theorem bs_app (x y : Buf) : bs (x ++ y) = bs x ++ bs y := by simp [bs]

theorem kAlu1 (s : X86KState) (p b d : Nat) (hb : b < 16) (hd : d < 16) (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64))) :
    GoesK x86K X86Executable X86Writable s
      (setRegX (x86K.observe s) 3 d (opX p ((x86K.observe s).register d) ((x86K.observe s).register b))) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, R1⟩ := i_alu s p b d hp hb hd (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, runs_one h1, trivial, by rw [reg_obs s hb, reg_obs s hd]; exact obs_setU s s1 3 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

theorem kMul1 (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e130 [] d.toUInt64 b.toUInt64))) :
    GoesK x86K X86Executable X86Writable s
      (setRegX (x86K.observe s) 4 d ((x86K.observe s).register d * (x86K.observe s).register b)) := by
  have hc := block_code hB
  obtain ⟨s1, h1, S1, R1⟩ := i_imul s d b hd hb (fetch_at hc (P := []) (Q := []) (by simp) rfl (pc0 s) (by simp [bs]))
  exact ⟨s1, runs_one h1, trivial, by rw [reg_obs s hb, reg_obs s hd]; exact obs_setU s s1 4 d hd _ S1.code S1.pc S1.dmem R1,
    keep_dm S1.code S1.dmem⟩

/-- two instructions: `mov r64(d), r64(b)` then one that writes `d` from (the new) `d` and maybe `c` -/
theorem kAlu2 (s : X86KState) (p b c d : Nat) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (hp : p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 (C.e106 [] 137 b.toUInt64 d.toUInt64) p.toUInt64 c.toUInt64 d.toUInt64))) :
    GoesK x86K X86Executable X86Writable s (setRegX (x86K.observe s) 6 d (opX p ((x86K.observe s).register b)
      (if c = d then (x86K.observe s).register b else (x86K.observe s).register c))) := by
  have h0 := block_code hB
  rw [e106_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e106 [] p.toUInt64 c.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_alu s1 p c d hp hc hd (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, .step h1 (runs_one h2), trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hc]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 c hc, R1 k hk]
  simp only [if_true]
  split
  · rfl
  · rfl

theorem kNegAdd (s : X86KState) (b d : Nat) (hb : b < 16) (hd : d < 16) (hbd : b ≠ d)
    (hB : BlockAt x86K X86Executable s (bs (C.e106 (C.e111 [] 247 3 d.toUInt64) 1 b.toUInt64 d.toUInt64))) :
    GoesK x86K X86Executable X86Writable s
      (setRegX (x86K.observe s) 6 d ((x86K.observe s).register b - (x86K.observe s).register d)) := by
  have h0 := block_code hB
  rw [e106_app, bs_app] at h0
  obtain ⟨s1, h1, S1, R1⟩ := i_neg s d hd (fetch_at h0 (P := []) (Q := bs (C.e106 [] 1 b.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_alu s1 1 b d (Or.inl rfl) hb hd (fetch_at h0 (P := bs (C.e111 [] 247 3 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, .step h1 (runs_one h2), trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hd]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 b hb, R1 k hk, if_neg hbd]
  split
  · simp only [if_true, opX]; rw [UInt64.add_comm]; simp [UInt64.sub_eq_add_neg]
  · rfl

theorem kMul2 (s : X86KState) (b c d : Nat) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (hB : BlockAt x86K X86Executable s (bs (C.e130 (C.e106 [] 137 b.toUInt64 d.toUInt64) d.toUInt64 c.toUInt64))) :
    GoesK x86K X86Executable X86Writable s (setRegX (x86K.observe s) 7 d ((x86K.observe s).register b *
      (if c = d then (x86K.observe s).register b else (x86K.observe s).register c))) := by
  have h0 := block_code hB
  rw [e130_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e130 [] d.toUInt64 c.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_imul s1 d c hd hc (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, .step h1 (runs_one h2), trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s hc]
  refine obs_setU s s2 7 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 c hc, R1 k hk]
  by_cases e : k = d <;> simp [e]

theorem kShI (s : X86KState) (x b d k0 : Nat) (hb : b < 16) (hd : d < 16) (hx : x = 4 ∨ x = 5) (hk0 : k0 < 64)
    (hB : BlockAt x86K X86Executable s (bs (C.e113 (C.e106 [] 137 b.toUInt64 d.toUInt64) x.toUInt64 d.toUInt64 k0.toUInt64))) :
    GoesK x86K X86Executable X86Writable s (setRegX (x86K.observe s) 7 d
      (if x = 4 then (x86K.observe s).register b <<< k0.toUInt64 else (x86K.observe s).register b >>> k0.toUInt64)) := by
  have h0 := block_code hB
  rw [e113_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e113 [] x.toUInt64 d.toUInt64 k0.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_shI s1 x d k0 hx hd hk0 (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, .step h1 (runs_one h2), trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb]
  refine obs_setU s s2 7 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 k hk]
  by_cases e : k = d <;> simp [e]

theorem kShC (s : X86KState) (x b d : Nat) (hb : b < 16) (hd : d < 16) (hx : x = 4 ∨ x = 5)
    (hB : BlockAt x86K X86Executable s (bs (C.e111 (C.e106 [] 137 b.toUInt64 d.toUInt64) 211 x.toUInt64 d.toUInt64))) :
    GoesK x86K X86Executable X86Writable s (setRegX (x86K.observe s) 6 d
      (if x = 4 then (x86K.observe s).register b <<< (if d = 1 then (x86K.observe s).register b else (x86K.observe s).register 1)
       else (x86K.observe s).register b >>> (if d = 1 then (x86K.observe s).register b else (x86K.observe s).register 1))) := by
  have h0 := block_code hB
  rw [e111_app, bs_app] at h0
  obtain ⟨s1, h1, S1, -, R1⟩ := i_mov s b d hb hd (fetch_at h0 (P := []) (Q := bs (C.e111 [] 211 x.toUInt64 d.toUInt64))
    (by simp) rfl (pc0 s) (by simp [bs]))
  obtain ⟨s2, h2, S2, R2⟩ := i_shcl s1 x d hx hd (fetch_at h0 (P := bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) (Q := [])
    (by simp) S1.code (by rw [S1.pc]; simp [bs]) (by simp [bs]))
  have S := S1.trans S2
  refine ⟨s2, .step h1 (runs_one h2), trivial, ?_, keep_dm S.code S.dmem⟩
  rw [reg_obs s hb, reg_obs s (show 1 < 16 by decide)]
  refine obs_setU s s2 6 d hd _ S.code S.pc S.dmem (fun k hk => ?_)
  rw [R2 k hk, R1 d hd, R1 1 (by decide), R1 k hk]
  simp only [if_true]
  by_cases e : d = 1
  · subst e; by_cases e2 : k = 1 <;> simp [e2]
  · by_cases e2 : k = d <;> simp [e, Ne.symm e, e2]

end X86K
