/- Kraken-bound: the D1 division block (`C.e117`, 150 bytes) on `x86K`: operands to xmm1 / xmm2, rax rbx rcx rdx rdi
spilled to xmm3..xmm7, the shift-subtract loop (KDivM.lean's `dloop`) on rax (remainder) rbx (divisor) rdx (quotient)
rcx (bit), the result to xmm1, the spills restored, the result to the destination. -/
import X86K.KBlk
import X86K.KDivM
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- the block's instructions -/
def dl (q d g b : Nat) : List Buf :=
  [C.e115 [] 110 1 g.toUInt64, C.e115 [] 110 2 b.toUInt64, C.e115 [] 110 3 0, C.e115 [] 110 4 3, C.e115 [] 110 5 1,
   C.e115 [] 110 6 2, C.e115 [] 110 7 7, C.e115 [] 126 1 0, C.e115 [] 126 2 3, C.e112 [] 199 0 2 0, C.e112 [] 199 0 1 63,
   C.e106 [] 1 2 2, C.e106 [] 137 0 7, C.e111 [] 211 5 7, C.e106 [] 57 3 7, C.e114 [] 2 17, C.e106 [] 137 3 7,
   C.e111 [] 211 4 7, C.e106 [] 41 7 0, C.e107 [] 141 2 2 1, C.e107 [] 141 1 1 C.e_14, C.e112 [] 129 7 1 C.e_14,
   C.e114 [] 5 (C.e_0 - 56),
   C.e115 [] 110 1 (q.toUInt64 + q.toUInt64), C.e115 [] 126 3 0, C.e115 [] 126 4 3, C.e115 [] 126 5 1, C.e115 [] 126 6 2,
   C.e115 [] 126 7 7, C.e115 [] 126 1 d.toUInt64]

set_option maxRecDepth 20000 in
theorem e117_dl (q d g b : Nat) : C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64 = (dl q d g b).flatten := by
  simp only [dl, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [← List.append_assoc]
  simp only [← e115_cat, ← e112_cat, ← e106_cat, ← e111_cat, ← e114_cat, ← e107_cat, List.append_nil]
  rfl

theorem fetch_nth {s0 s : X86KState} {L : List Buf} (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs L.flatten))
    (n : Nat) (hn : n < L.length) (hs : s.code = s0.code)
    (hpc : s.core.pc = s0.core.pc + Int64.ofNat ((L.take n).flatten.length)) (hI : (L[n]).length ≤ 16) :
    FetchIs s (bs L[n]) := by
  have e : L.flatten = (L.take n).flatten ++ L[n] ++ (L.drop (n + 1)).flatten := by
    have := List.take_append_drop n L
    rw [List.drop_eq_getElem_cons hn] at this
    rw [show L.flatten = (List.take n L ++ L[n] :: List.drop (n + 1) L).flatten by rw [this]]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  rw [e, bs_app, bs_app] at hc
  exact fetch_at hc rfl hs (by rw [hpc]; simp [bs, Function.comp_def]) (by simpa [bs] using hI)

/-- the frame of the division block: the code, the data memory, the untouched registers, the spills -/
structure DFrame (s0 s : X86KState) : Prop where
  code : s.code = s0.code
  dmem : s.core.data.dmem = s0.core.data.dmem
  regs : ∀ k < 16, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 7 → rg s.core.data k = rg s0.core.data k
  x3 : xv s.core.data 3 = rg s0.core.data 0
  x4 : xv s.core.data 4 = rg s0.core.data 3
  x5 : xv s.core.data 5 = rg s0.core.data 1
  x6 : xv s.core.data 6 = rg s0.core.data 2
  x7 : xv s.core.data 7 = rg s0.core.data 7

/-- an instruction that writes one of the scratch registers 0 1 2 3 7 keeps the frame -/
theorem DFrame.step {s0 s s' : X86KState} (F : DFrame s0 s) {n d : Nat} (S : Same s s' n)
    (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7) {vl : UInt64}
    (R : ∀ k < 16, rg s'.core.data k = if k = d then vl else rg s.core.data k) : DFrame s0 s' :=
  ⟨S.code.trans F.code, S.dmem.trans F.dmem,
   fun k hk h0 h1 h2 h3 h7 => by rw [R k hk, ite_eq_right (by omega)]; exact F.regs k hk h0 h1 h2 h3 h7,
   by unfold xv; rw [S.zmms]; exact F.x3, by unfold xv; rw [S.zmms]; exact F.x4, by unfold xv; rw [S.zmms]; exact F.x5,
   by unfold xv; rw [S.zmms]; exact F.x6, by unfold xv; rw [S.zmms]; exact F.x7⟩

/-- a flag-only instruction keeps the frame -/
theorem DFrame.flags {s0 s s' : X86KState} (F : DFrame s0 s) {n : Nat} (S : Same s s' n)
    (R : ∀ k < 16, rg s'.core.data k = rg s.core.data k) : DFrame s0 s' :=
  F.step (d := 0) (vl := rg s.core.data 0) S (Or.inl rfl) (fun k hk => by rw [R k hk]; split <;> simp_all)


/-- the instruction lengths -/
def DL : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 3, 3, 3, 3, 6, 3, 3, 3, 8, 8, 7, 6, 5, 5, 5, 5, 5, 5, 5]

theorem dl_lens (q d g b : Nat) : (dl q d g b).map List.length = DL := by simp [dl, DL]

theorem dl_off (q d g b n : Nat) : ((dl q d g b).take n).flatten.length = (DL.take n).sum := by
  rw [List.length_flatten, List.map_take, dl_lens]

/-- the fetch of instruction `n` at offset `o` -/
theorem dfetch {s0 s : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten))
    (n : Nat) (hn : n < 30) {o : Nat} (ho : (DL.take n).sum = o) (hs : s.code = s0.code)
    (hpc : s.core.pc = s0.core.pc + Int64.ofNat o) : FetchIs s (bs ((dl q d g b)[n]'(by simp [dl]; omega))) := by
  have hl : ∀ x ∈ dl q d g b, x.length ≤ 16 := by simp [dl]
  exact fetch_nth hc n _ hs (by rw [hpc, dl_off, ho]) (hl _ (List.getElem_mem _))

/-- a point of the division block: the frame, the pc at offset `o`, rcx rdx rax rbx -/
structure DAt (s0 s : X86KState) (B : UInt64) (o : Nat) (c qv rv : UInt64) : Prop where
  F : DFrame s0 s
  pc : s.core.pc = s0.core.pc + Int64.ofNat o
  r0 : rg s.core.data 0 = rv
  r1 : rg s.core.data 1 = c
  r2 : rg s.core.data 2 = qv
  r3 : rg s.core.data 3 = B

theorem DAt.set {s0 s s' : X86KState} {B : UInt64} {c qv rv : UInt64} {p : Nat} (H : DAt s0 s B p c qv rv)
    {n d : Nat} (S : Same s s' n) (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 7) {V : UInt64}
    (R : ∀ k < 16, rg s'.core.data k = if k = d then V else rg s.core.data k) :
    DAt s0 s' B (p + n) (if d = 1 then V else c) (if d = 2 then V else qv) (if d = 0 then V else rv) :=
  ⟨H.F.step S (by omega) R, S.pc.trans (pc_add H.pc n _ rfl),
   by rw [R 0 (by decide), ← H.r0]; by_cases e : d = 0 <;> simp [e, eq_comm],
   by rw [R 1 (by decide), ← H.r1]; by_cases e : d = 1 <;> simp [e, eq_comm],
   by rw [R 2 (by decide), ← H.r2]; by_cases e : d = 2 <;> simp [e, eq_comm],
   by rw [R 3 (by decide), ← H.r3, ite_eq_right (by omega)]⟩

theorem DAt.keep {s0 s s' : X86KState} {B : UInt64} {c qv rv : UInt64} {p : Nat} (H : DAt s0 s B p c qv rv)
    {n : Nat} (S : Same s s' n) (R : ∀ k < 16, rg s'.core.data k = rg s.core.data k) :
    DAt s0 s' B (p + n) c qv rv :=
  ⟨H.F.flags S R, S.pc.trans (pc_add H.pc n _ rfl), by rw [R 0 (by decide), H.r0], by rw [R 1 (by decide), H.r1],
   by rw [R 2 (by decide), H.r2], by rw [R 3 (by decide), H.r3]⟩

theorem DAt.jump {s0 s s' : X86KState} {B : UInt64} {c qv rv : UInt64} {p : Nat} (H : DAt s0 s B p c qv rv)
    (hc : s'.code = s.code) (hd : s'.core.data = s.core.data) (o : Nat) (hpc : s'.core.pc = s0.core.pc + Int64.ofNat o) :
    DAt s0 s' B o c qv rv :=
  ⟨⟨hc.trans H.F.code, by rw [hd]; exact H.F.dmem, fun k hk h0 h1 h2 h3 h7 => by rw [hd]; exact H.F.regs k hk h0 h1 h2 h3 h7,
    by rw [hd]; exact H.F.x3, by rw [hd]; exact H.F.x4, by rw [hd]; exact H.F.x5, by rw [hd]; exact H.F.x6,
    by rw [hd]; exact H.F.x7⟩, hpc, by rw [hd]; exact H.r0, by rw [hd]; exact H.r1, by rw [hd]; exact H.r2,
   by rw [hd]; exact H.r3⟩


theorem i64_off (P : Int64) (a b : Nat) (x y : Int64) (h : Int64.ofNat a + (x + y) = Int64.ofNat b) :
    P + Int64.ofNat a + x + y = P + Int64.ofNat b := by
  rw [Int64.add_assoc, Int64.add_assoc, h]

theorem i64_off1 (P : Int64) (a b : Nat) (x : Int64) (h : Int64.ofNat a + x = Int64.ofNat b) :
    P + Int64.ofNat a + x = P + Int64.ofNat b := by
  rw [Int64.add_assoc, h]

/-- the loop body from offset 59 to offset 94 (one `dstep` at bit `j`) -/
theorem dbody {s0 : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten)) (hw : (x86K.observe s0).programCounter.toNat + 150 < 2 ^ 64)
    {s : X86KState} {B qv rv : UInt64} {j : Nat} (H : DAt s0 s B 59 j.toUInt64 qv rv) :
    ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 150 s t ∧ DAt s0 t B 94 j.toUInt64 (dstep B j (qv, rv)).1 (dstep B j (qv, rv)).2 := by
  obtain ⟨s1, h1, S1, R1⟩ := i_alu s 1 2 2 (Or.inl rfl) (by decide) (by decide)
    (dfetch hc 11 (by decide) rfl H.F.code H.pc)
  have H1 : DAt s0 s1 B 62 j.toUInt64 (qv + qv) rv := by simpa [opX, H.r2] using H.set S1 (by decide) R1
  obtain ⟨s2, h2, S2, -, R2⟩ := i_mov s1 0 7 (by decide) (by decide) (dfetch hc 12 (by decide) rfl H1.F.code H1.pc)
  have H2 : DAt s0 s2 B 65 j.toUInt64 (qv + qv) rv := by simpa using H1.set S2 (by decide) R2
  have r2 : rg s2.core.data 7 = rv := by rw [R2 7 (by decide), ite_eq_left rfl, H1.r0]
  obtain ⟨s3, h3, S3, R3⟩ := i_shcl s2 5 7 (Or.inr rfl) (by decide) (dfetch hc 13 (by decide) rfl H2.F.code H2.pc)
  have H3 : DAt s0 s3 B 68 j.toUInt64 (qv + qv) rv := by simpa using H2.set S3 (by decide) R3
  have r3 : rg s3.core.data 7 = rv >>> j.toUInt64 := by rw [R3 7 (by decide), ite_eq_left rfl, r2, H2.r1]; rfl
  obtain ⟨s4, h4, S4, R4, hcf, hzf, hlt⟩ := i_cmp s3 3 7 (by decide) (by decide)
    (dfetch hc 14 (by decide) rfl H3.F.code H3.pc)
  have H4 : DAt s0 s4 B 71 j.toUInt64 (qv + qv) rv := H3.keep S4 R4
  obtain ⟨s5, h5, c5, d5, p5⟩ := i_jcc s4 2 (Or.inl rfl) 17 (dfetch hc 15 (by decide) rfl H4.F.code H4.pc)
  rw [cond_cmp 2 (Or.inl rfl) _ _ _ hcf hzf hlt, r3, H3.r3] at p5
  simp only [condX, ite_true] at p5
  by_cases hlt : rv >>> j.toUInt64 < B
  · have e : dstep B j (qv, rv) = (qv + qv, rv) := by simp [dstep, hlt]
    rw [e]
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using hlt), H4.pc] at p5
    exact ⟨s5, .step (in_block hw H.pc (by decide)) h1 (.step (in_block hw H1.pc (by decide)) h2 (.step (in_block hw H2.pc (by decide)) h3 (.step (in_block hw H3.pc (by decide)) h4 (.step (in_block hw H4.pc (by decide)) h5 (.stop))))),
      H4.jump c5 d5 94 (by rw [p5]; exact i64_off _ 71 94 _ _ (by decide))⟩
  · have e : dstep B j (qv, rv) = (qv + qv + 1, rv - (B <<< j.toUInt64)) := by simp [dstep, hlt]
    rw [e]
    rw [ite_eq_right (by simpa [UInt64.lt_iff_toNat_lt] using hlt)] at p5
    have H5 : DAt s0 s5 B 77 j.toUInt64 (qv + qv) rv := H4.jump c5 d5 77 (by rw [p5, H4.pc]; exact pc_add rfl 6 77 rfl)
    obtain ⟨s6, h6, S6, -, R6⟩ := i_mov s5 3 7 (by decide) (by decide) (dfetch hc 16 (by decide) rfl H5.F.code H5.pc)
    have H6 : DAt s0 s6 B 80 j.toUInt64 (qv + qv) rv := by simpa using H5.set S6 (by decide) R6
    have r6 : rg s6.core.data 7 = B := by rw [R6 7 (by decide), ite_eq_left rfl, H5.r3]
    obtain ⟨s7, h7, S7, R7⟩ := i_shcl s6 4 7 (Or.inl rfl) (by decide) (dfetch hc 17 (by decide) rfl H6.F.code H6.pc)
    have H7 : DAt s0 s7 B 83 j.toUInt64 (qv + qv) rv := by simpa using H6.set S7 (by decide) R7
    have r7 : rg s7.core.data 7 = B <<< j.toUInt64 := by rw [R7 7 (by decide), ite_eq_left rfl, r6, H6.r1]; rfl
    obtain ⟨s8, h8, S8, R8⟩ := i_alu s7 41 7 0 (by decide) (by decide) (by decide)
      (dfetch hc 18 (by decide) rfl H7.F.code H7.pc)
    have H8 : DAt s0 s8 B 86 j.toUInt64 (qv + qv) (rv - (B <<< j.toUInt64)) := by
      simpa [opX, H7.r0, r7] using H7.set S8 (by decide) R8
    obtain ⟨s9, h9, S9, -, R9⟩ := i_lea s8 2 2 1 (by decide) (by decide) (dfetch hc 19 (by decide) rfl H8.F.code H8.pc)
    have hsx : sx 1 = 1 := by decide
    have H9 : DAt s0 s9 B 94 j.toUInt64 (qv + qv + 1) (rv - (B <<< j.toUInt64)) := by
      simpa [H8.r2, hsx] using H8.set S9 (by decide) R9
    exact ⟨s9, .step (in_block hw H.pc (by decide)) h1 (.step (in_block hw H1.pc (by decide)) h2 (.step (in_block hw H2.pc (by decide)) h3 (.step (in_block hw H3.pc (by decide)) h4 (.step (in_block hw H4.pc (by decide)) h5 (.step (in_block hw H5.pc (by decide)) h6 (.step (in_block hw H6.pc (by decide)) h7 (.step (in_block hw H7.pc (by decide)) h8 (.step (in_block hw H8.pc (by decide)) h9 (.stop))))))))), H9⟩


theorem sx14 : sx C.e_14 = 0 - 1 := by decide

/-- the loop tail from offset 94: rcx := rcx − 1, back to 59 unless it was 0, else on to 115 -/
theorem dtail {s0 : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten)) (hw : (x86K.observe s0).programCounter.toNat + 150 < 2 ^ 64)
    {s : X86KState} {B c qv rv : UInt64} (H : DAt s0 s B 94 c qv rv) :
    ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 150 s t ∧ DAt s0 t B (if c = 0 then 115 else 59) (c + (0 - 1)) qv rv := by
  obtain ⟨s1, h1, S1, -, R1⟩ := i_lea s 1 1 C.e_14 (by decide) (by decide) (dfetch hc 20 (by decide) rfl H.F.code H.pc)
  have H1 : DAt s0 s1 B 102 (c + (0 - 1)) qv rv := by simpa [H.r1, sx14] using H.set S1 (by decide) R1
  obtain ⟨s2, h2, S2, R2, hcf, hzf, hlt⟩ := i_cmpI s1 1 C.e_14 (by decide) (dfetch hc 21 (by decide) rfl H1.F.code H1.pc)
  have H2 : DAt s0 s2 B 109 (c + (0 - 1)) qv rv := H1.keep S2 R2
  obtain ⟨s3, h3, c3, d3, p3⟩ := i_jcc s2 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (C.e_0 - 56)
    (dfetch hc 22 (by decide) rfl H2.F.code H2.pc)
  have hcx : ∀ x y : UInt64, condX 5 x y = (x != y) := fun _ _ => rfl
  rw [cond_cmp 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ _ _ hcf hzf hlt, H1.r1, sx14, H2.pc, hcx] at p3
  refine ⟨s3, .step (in_block hw H.pc (by decide)) h1 (.step (in_block hw H1.pc (by decide)) h2 (.step (in_block hw H2.pc (by decide)) h3 (.stop))), H2.jump c3 d3 _ ?_⟩
  by_cases e : c = 0
  · subst e
    rw [ite_eq_left rfl, p3]; simp only [UInt64.zero_add, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact pc_add rfl 6 115 rfl
  · have hne : (c + (0 - 1) != (0 - 1 : UInt64)) = true := by
      rw [bne_iff_ne]; intro h; apply e
      have := congrArg (· + 1) h; simpa [UInt64.add_assoc] using this
    rw [ite_eq_right e, p3, ite_eq_left hne]
    exact i64_off _ 109 59 _ _ (by decide)

/-- **the loop**: from offset 59 with bit index `j`, to offset 115 with `dloop` over bits `j..0` -/
theorem dloopK {s0 : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten)) (hw : (x86K.observe s0).programCounter.toNat + 150 < 2 ^ 64) {B : UInt64} :
    ∀ (j : Nat), j < 64 → ∀ {s : X86KState} {qv rv : UInt64}, DAt s0 s B 59 j.toUInt64 qv rv →
      ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 150 s t ∧ DAt s0 t B 115 (0 - 1) (dloop B (j + 1) (qv, rv)).1 (dloop B (j + 1) (qv, rv)).2
  | 0, _, s, qv, rv, H => by
    obtain ⟨s1, r1, H1⟩ := dbody hc hw H
    obtain ⟨s2, r2, H2⟩ := dtail hc hw H1
    refine ⟨s2, r1.trans r2, ?_⟩
    simpa [dloop] using H2
  | j + 1, hj, s, qv, rv, H => by
    obtain ⟨s1, r1, H1⟩ := dbody hc hw H
    obtain ⟨s2, r2, H2⟩ := dtail hc hw H1
    have e0 : ¬ (j + 1).toUInt64 = 0 := fun h => by
      have := congrArg UInt64.toNat h; simp at this; omega
    have e1 : (j + 1).toUInt64 + (0 - 1) = j.toUInt64 := by
      apply UInt64.toNat_inj.1; simp [UInt64.toNat_add]; omega
    rw [ite_eq_right e0, e1] at H2
    obtain ⟨s3, r3, H3⟩ := dloopK hc hw j (by omega) H2
    exact ⟨s3, r1.trans (r2.trans r3), H3⟩


theorem rg_regs {d d' : MachineData} (h : d'.regs = d.regs) (k : Nat) : rg d' k = rg d k := by simp only [rg, h]

/-- the prologue (offsets 0..59): operands and spills to xmm1..xmm7, rax := g, rbx := b, rdx := 0, rcx := 63 -/
theorem dpre {s0 : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten)) (hw : (x86K.observe s0).programCounter.toNat + 150 < 2 ^ 64) (hg : g < 16) (hb : b < 16) :
    ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 150 s0 t ∧ DAt s0 t (rg s0.core.data b) 59 (63 : Nat).toUInt64 0 (rg s0.core.data g) := by
  obtain ⟨t1, h1, c1, p1, g1, m1, X1⟩ := i_vmovIn s0 1 g (by decide) hg (dfetch hc 0 (by decide) rfl rfl (by simp))
  obtain ⟨t2, h2, c2, p2, g2, m2, X2⟩ := i_vmovIn t1 2 b (by decide) hb (dfetch hc 1 (by decide) rfl c1 p1)
  have q2 := pc_add p1 5 10 rfl; rw [← p2] at q2
  obtain ⟨t3, h3, c3, p3, g3, m3, X3⟩ := i_vmovIn t2 3 0 (by decide) (by decide)
    (dfetch hc 2 (by decide) rfl (c2.trans c1) q2)
  have q3 := pc_add q2 5 15 rfl; rw [← p3] at q3
  obtain ⟨t4, h4, c4, p4, g4, m4, X4⟩ := i_vmovIn t3 4 3 (by decide) (by decide)
    (dfetch hc 3 (by decide) rfl (c3.trans (c2.trans c1)) q3)
  have q4 := pc_add q3 5 20 rfl; rw [← p4] at q4
  obtain ⟨t5, h5, c5, p5, g5, m5, X5⟩ := i_vmovIn t4 5 1 (by decide) (by decide)
    (dfetch hc 4 (by decide) rfl (c4.trans (c3.trans (c2.trans c1))) q4)
  have q5 := pc_add q4 5 25 rfl; rw [← p5] at q5
  obtain ⟨t6, h6, c6, p6, g6, m6, X6⟩ := i_vmovIn t5 6 2 (by decide) (by decide)
    (dfetch hc 5 (by decide) rfl (c5.trans (c4.trans (c3.trans (c2.trans c1)))) q5)
  have q6 := pc_add q5 5 30 rfl; rw [← p6] at q6
  obtain ⟨t7, h7, c7, p7, g7, m7, X7⟩ := i_vmovIn t6 7 7 (by decide) (by decide)
    (dfetch hc 6 (by decide) rfl (c6.trans (c5.trans (c4.trans (c3.trans (c2.trans c1))))) q6)
  have q7 := pc_add q6 5 35 rfl; rw [← p7] at q7
  have cc7 : t7.code = s0.code := c7.trans (c6.trans (c5.trans (c4.trans (c3.trans (c2.trans c1)))))
  have mm7 : t7.core.data.dmem = s0.core.data.dmem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
  have gg : ∀ (t : X86KState), t.core.data.regs = s0.core.data.regs → ∀ k, rg t.core.data k = rg s0.core.data k :=
    fun t h k => rg_regs h k
  have r1 := gg t1 g1
  have r2 := gg t2 (g2.trans g1)
  have r3 := gg t3 (g3.trans (g2.trans g1))
  have r4 := gg t4 (g4.trans (g3.trans (g2.trans g1)))
  have r5 := gg t5 (g5.trans (g4.trans (g3.trans (g2.trans g1))))
  have r6 := gg t6 (g6.trans (g5.trans (g4.trans (g3.trans (g2.trans g1)))))
  have r7 := gg t7 (g7.trans (g6.trans (g5.trans (g4.trans (g3.trans (g2.trans g1))))))
  have xx : ∀ k, 0 < k ∧ k < 8 → xv t7.core.data k =
      if k = 7 then rg s0.core.data 7 else if k = 6 then rg s0.core.data 2 else if k = 5 then rg s0.core.data 1
      else if k = 4 then rg s0.core.data 3 else if k = 3 then rg s0.core.data 0 else if k = 2 then rg s0.core.data b
      else rg s0.core.data g := by
    intro k hk
    rw [X7 k hk, X6 k hk, X5 k hk, X4 k hk, X3 k hk, X2 k hk, X1 k hk, r6, r5, r4, r3, r2, r1]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨t8, h8, S8, R8⟩ := i_vmovOut t7 0 1 (by decide) (by decide) (dfetch hc 7 (by decide) rfl cc7 q7)
  have q8 := pc_add q7 5 40 rfl; rw [← S8.pc] at q8
  obtain ⟨t9, h9, S9, R9⟩ := i_vmovOut t8 3 2 (by decide) (by decide) (dfetch hc 8 (by decide) rfl (S8.code.trans cc7) q8)
  have q9 := pc_add q8 5 45 rfl; rw [← S9.pc] at q9
  obtain ⟨t10, h10, S10, R10⟩ := i_movI t9 2 0 (by decide) (dfetch hc 9 (by decide) rfl (S9.code.trans (S8.code.trans cc7)) q9)
  have q10 := pc_add q9 7 52 rfl; rw [← S10.pc] at q10
  obtain ⟨t11, h11, S11, R11⟩ := i_movI t10 1 63 (by decide)
    (dfetch hc 10 (by decide) rfl (S10.code.trans (S9.code.trans (S8.code.trans cc7))) q10)
  have q11 := pc_add q10 7 59 rfl; rw [← S11.pc] at q11
  have S := S8.trans (S9.trans (S10.trans S11))
  have hz : ∀ k, xv t11.core.data k = xv t7.core.data k := fun k => by unfold xv; rw [S.zmms]
  have e0 : sx 0 = 0 := by decide
  have e63 : sx 63 = (63 : Nat).toUInt64 := by decide
  have RR : ∀ k < 16, rg t11.core.data k = if k = 1 then (63 : Nat).toUInt64 else if k = 2 then 0
      else if k = 3 then rg s0.core.data b else if k = 0 then rg s0.core.data g else rg s0.core.data k := by
    intro k hk
    rw [R11 k hk, R10 k hk, R9 k hk, R8 k hk, r7, e0, e63]
    by_cases k1 : k = 1
    · simp [k1]
    by_cases k2 : k = 2
    · simp [k2]
    by_cases k3 : k = 3
    · subst k3; have : xv t8.core.data 2 = xv t7.core.data 2 := by unfold xv; rw [S8.zmms]
      simp [this, xx 2 (by decide)]
    by_cases k0 : k = 0
    · subst k0; simp [xx 1 (by decide)]
    simp [k0, k1, k2, k3]
  refine ⟨t11, .step (in_block hw (n := 0) (by simp) (by decide)) h1 (.step (in_block hw p1 (by decide)) h2 (.step (in_block hw q2 (by decide)) h3 (.step (in_block hw q3 (by decide)) h4 (.step (in_block hw q4 (by decide)) h5 (.step (in_block hw q5 (by decide)) h6 (.step (in_block hw q6 (by decide)) h7 (.step (in_block hw q7 (by decide)) h8 (.step (in_block hw q8 (by decide)) h9 (.step (in_block hw q9 (by decide)) h10 (.step (in_block hw q10 (by decide)) h11 (.stop))))))))))), ⟨⟨S.code.trans cc7, S.dmem.trans mm7, fun k hk h0 h1 h2 h3 _ => ?_, ?_, ?_, ?_, ?_, ?_⟩,
    q11, ?_, ?_, ?_, ?_⟩⟩
  · rw [RR k hk]; simp [h0, h1, h2, h3]
  · rw [hz, xx 3 (by decide)]; rfl
  · rw [hz, xx 4 (by decide)]; rfl
  · rw [hz, xx 5 (by decide)]; rfl
  · rw [hz, xx 6 (by decide)]; rfl
  · rw [hz, xx 7 (by decide)]; rfl
  · rw [RR 0 (by decide)]; rfl
  · rw [RR 1 (by decide)]; rfl
  · rw [RR 2 (by decide)]; rfl
  · rw [RR 3 (by decide)]; rfl


/-- the epilogue (offsets 115..150): the result to xmm1, the spills back, the result to `d` -/
theorem dsuf {s0 : X86KState} {q d g b : Nat}
    (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) (bs (dl q d g b).flatten)) (hw : (x86K.observe s0).programCounter.toNat + 150 < 2 ^ 64) (hq : q = 0 ∨ q = 1) (hd : d < 16)
    {s : X86KState} {B c qv rv : UInt64} (H : DAt s0 s B 115 c qv rv) :
    ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 150 s t ∧ t.code = s0.code ∧ t.core.pc = s0.core.pc + Int64.ofNat 150 ∧
      t.core.data.dmem = s0.core.data.dmem ∧
      ∀ k < 16, rg t.core.data k = if k = d then (if q = 1 then qv else rv) else rg s0.core.data k := by
  have eq : (q + q).toUInt64 = q.toUInt64 + q.toUInt64 := by simp
  obtain ⟨u1, h1, c1, p1, g1, m1, X1⟩ := i_vmovIn s 1 (q + q) (by decide) (by omega)
    (by rw [eq]; exact dfetch hc 23 (by decide) rfl H.F.code H.pc)
  have q1 := pc_add H.pc 5 120 rfl; rw [← p1] at q1
  have x1 : ∀ k, 2 < k ∧ k < 8 → xv u1.core.data k = xv s.core.data k := fun k hk => by
    rw [X1 k (by omega), ite_eq_right (by omega)]
  have cc1 : u1.code = s0.code := c1.trans H.F.code
  obtain ⟨u2, h2, S2, R2⟩ := i_vmovOut u1 0 3 (by decide) (by decide) (dfetch hc 24 (by decide) rfl cc1 q1)
  have q2 := pc_add q1 5 125 rfl; rw [← S2.pc] at q2
  obtain ⟨u3, h3, S3, R3⟩ := i_vmovOut u2 3 4 (by decide) (by decide) (dfetch hc 25 (by decide) rfl (S2.code.trans cc1) q2)
  have q3 := pc_add q2 5 130 rfl; rw [← S3.pc] at q3
  obtain ⟨u4, h4, S4, R4⟩ := i_vmovOut u3 1 5 (by decide) (by decide)
    (dfetch hc 26 (by decide) rfl (S3.code.trans (S2.code.trans cc1)) q3)
  have q4 := pc_add q3 5 135 rfl; rw [← S4.pc] at q4
  obtain ⟨u5, h5, S5, R5⟩ := i_vmovOut u4 2 6 (by decide) (by decide)
    (dfetch hc 27 (by decide) rfl (S4.code.trans (S3.code.trans (S2.code.trans cc1))) q4)
  have q5 := pc_add q4 5 140 rfl; rw [← S5.pc] at q5
  obtain ⟨u6, h6, S6, R6⟩ := i_vmovOut u5 7 7 (by decide) (by decide)
    (dfetch hc 28 (by decide) rfl (S5.code.trans (S4.code.trans (S3.code.trans (S2.code.trans cc1)))) q5)
  have q6 := pc_add q5 5 145 rfl; rw [← S6.pc] at q6
  have S := S2.trans (S3.trans (S4.trans (S5.trans S6)))
  obtain ⟨u7, h7, S7, R7⟩ := i_vmovOut u6 d 1 (by decide) hd
    (dfetch hc 29 (by decide) rfl (S.code.trans cc1) q6)
  have q7 := pc_add q6 5 150 rfl; rw [← S7.pc] at q7
  have z : ∀ k, xv u6.core.data k = xv u1.core.data k := fun k => by unfold xv; rw [S.zmms]
  have z2 : ∀ k, xv u2.core.data k = xv u1.core.data k := fun k => by unfold xv; rw [S2.zmms]
  have z3 : ∀ k, xv u3.core.data k = xv u1.core.data k := fun k => by unfold xv; rw [S3.zmms, S2.zmms]
  have z4 : ∀ k, xv u4.core.data k = xv u1.core.data k := fun k => by unfold xv; rw [S4.zmms, S3.zmms, S2.zmms]
  have z5 : ∀ k, xv u5.core.data k = xv u1.core.data k := fun k => by
    unfold xv; rw [S5.zmms, S4.zmms, S3.zmms, S2.zmms]
  have r1 : ∀ k, rg u1.core.data k = rg s.core.data k := rg_regs g1
  refine ⟨u7, .step (in_block hw H.pc (by decide)) h1 (.step (in_block hw q1 (by decide)) h2 (.step (in_block hw q2 (by decide)) h3 (.step (in_block hw q3 (by decide)) h4 (.step (in_block hw q4 (by decide)) h5 (.step (in_block hw q5 (by decide)) h6 (.step (in_block hw q6 (by decide)) h7 (.stop))))))), S7.code.trans (S.code.trans cc1),
    q7, S7.dmem.trans (S.dmem.trans (m1.trans H.F.dmem)), fun k hk => ?_⟩
  rw [R7 k hk]
  by_cases kd : k = d
  · rw [ite_eq_left kd, ite_eq_left kd, z, X1 1 (by decide), ite_eq_left rfl]
    rcases hq with rfl | rfl
    · simp [H.r0]
    · simp [H.r2]
  rw [ite_eq_right kd, ite_eq_right kd, R6 k hk, R5 k hk, R4 k hk, R3 k hk, R2 k hk, z5, z4, z3, z2,
    x1 3 (by decide), x1 4 (by decide), x1 5 (by decide), x1 6 (by decide), x1 7 (by decide),
    H.F.x3, H.F.x4, H.F.x5, H.F.x6, H.F.x7, r1]
  by_cases k7 : k = 7
  · subst k7; simp
  by_cases k2 : k = 2
  · subst k2; simp
  by_cases k1 : k = 1
  · subst k1; simp
  by_cases k3 : k = 3
  · subst k3; simp
  by_cases k0 : k = 0
  · subst k0; simp
  simp only [ite_eq_right k7, ite_eq_right k2, ite_eq_right k1, ite_eq_right k3, ite_eq_right k0]
  exact H.F.regs k hk k0 k1 k2 k3 k7

/-- **the D1 block on Kraken** -/
theorem kDiv (s : X86KState) (q d g b : Nat) (hd : d < 16) (hg : g < 16) (hb : b < 16) (hq : q = 0 ∨ q = 1)
    (hB : BlockAt x86K X86Executable s (bs (C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64))) :
    GoesIn x86K X86Executable X86Writable (bs (C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64)).length s
      (setRegX (x86K.observe s) 150 d (divX q ((x86K.observe s).register g) ((x86K.observe s).register b))) := by
  have hl : (bs (C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64)).length = 150 := by rw [e117_dl]; simp [bs, dl]
  have hw := hB.2.2.2
  rw [hl] at hw ⊢
  have hc := block_code hB
  rw [e117_dl] at hc
  obtain ⟨t1, r1, H1⟩ := dpre hc hw hg hb
  obtain ⟨t2, r2, H2⟩ := dloopK hc hw 63 (by decide) H1
  obtain ⟨t3, r3, c3, p3, m3, R3⟩ := dsuf hc hw hq hd H2
  refine ⟨t3, r1.trans (r2.trans r3), trivial, ?_, keep_dm c3 m3⟩
  rw [reg_obs s hg, reg_obs s hb]
  refine obs_setU s t3 150 d hd _ c3 p3 m3 (fun k hk => ?_)
  rw [R3 k hk, show (63 + 1 : Nat) = 64 from rfl, dloop_div]
  rcases hq with rfl | rfl <;> simp

end X86K
