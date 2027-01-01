/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- From the trap to the next turn of the loop: every request path is safe. -/
import Restricted.KernelCalls
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

local macro "W" k:num d:ident : term =>
  `((⟨by decide +kernel, $d, rfl, by decide⟩ : Word_ $k _ _))

/-- the bytes `l` lie at `a` -/
def HoldsM (m : Bytes) (a : Nat) (l : List UInt8) : Prop :=
  ∀ (i : Nat) (h : i < l.length), m[a + i]? = some (l[i]).toBitVec

/-- what stays known of the state that the trap left, once mstatus is zeroed -/
structure Base_ (z : St) : Prop where
  own : Own z
  rep : ∃ a, Rep z a ∧ (∀ i < 64, a.cfg[i]! = 0#8) ∧ a.m = 0x0000000A00000000#64

/-- what a request is worked on: the saved registers, the window, the disk, what has been shown,
the round -/
structure Now where
  p : List UInt64
  w : List UInt8
  D : Disk
  O : List UInt8
  N : Nat

/-- a state reached from `z` by instructions of ours has the registers of `z` that we never write -/
theorem At_.kept {z s k x m} (h : At_ z s k x m) (r : Register) (kr : r ∉ roundWrites) :
    s.regs.get? r = z.regs.get? r :=
  h.same r (fun e => kr (List.mem_append_left _ e))
    (fun e => kr (e ▸ by decide)) (fun e => kr (e ▸ by decide)) (fun e => kr (e ▸ by decide))
    (fun e => kr (e ▸ by decide))

/-- and its `mstatus` is the one the kernel set -/
theorem At_.status {z s k x m} (h : At_ z s k x m) (b : Base_ z) :
    s.regs.get? .mstatus = some 0x0000000A00000000#64 := by
  obtain ⟨a, r, _, am⟩ := b.rep
  rw [h.same .mstatus (by decide) (by decide) (by decide) (by decide) (by decide),
    r.1.mach.mstatus, am]

/-- the kernel at work on a request -/
structure Mid (u : Setup) (d0 : Disk) (z : St) (c : Mc) (k : Nat) (x : Fin 32 → BitVec 64)
    (m : Bytes) (n : Now) : Prop where
  at_ : At_ z c.s k x m
  base : Base_ z
  s0 : x 8 = at_P
  code : Code_ m
  plen : n.p.length = 50
  input : HoldsM m 0x80100000 (encode u n.p)
  even : (n.p.getD 0 0).toNat % 2 = 0
  wlen : n.w.length = 65536
  win : HoldsM m 0x80400000 n.w
  ram : Ram m
  disk : c.disk = n.D
  safe : ∀ b, ¬ may u.write b → n.D b = d0 b
  out : c.out = n.O
  round : c.round = n.N

theorem Mid.good {u d0 z c k x m n} (h : Mid u d0 z c k x m n) :
    ∀ b, ¬ may u.write b → c.disk b = d0 b := fun b w => by rw [h.disk]; exact h.safe b w

/-- a run that ends: at `stop` or at `killed` -/
structure Ending (u : Setup) (d0 : Disk) (z0 : St) (c : Mc) (k : Nat) : Prop where
  /-- the registers that the round does not write are as at `z0` -/
  kept : ∀ r, r ∉ roundWrites → c.s.regs.get? r = z0.regs.get? r
  mstatus : c.s.regs.get? .mstatus = some 0x0000000A00000000#64
  disk : ∀ b, ¬ may u.write b → c.disk b = d0 b
  /-- 117 is `stop`, 119 is `killed` -/
  which : k = 117 ∨ k = 119
  at_ : ∃ z x m, At_ z c.s k x m ∧ Code_ m ∧ x 8 = at_P ∧ Ram m

/-- the kernel has done with a request: the world is `R`, and it is at the top of the loop again,
or at the end -/
structure Reached (u : Setup) (d0 : Disk) (z0 : St) (c : Mc) (R : World (List UInt64))
    (N k : Nat) : Prop where
  /-- the registers that the round does not write are as at `z0` -/
  kept : ∀ r, r ∉ roundWrites → c.s.regs.get? r = z0.regs.get? r
  mstatus : c.s.regs.get? .mstatus = some 0x0000000A00000000#64
  rlen : R.regs.length = 50
  regs : HoldsM c.s.mem 0x80100000 (encode u R.regs)
  wlen : R.memory.length = 65536
  window : HoldsM c.s.mem 0x80400000 R.memory
  disk : c.disk = R.disk
  out : c.out = R.out
  round : c.round = N
  phase : (R.stopped = false ∧ Top u d0 c) ∨ (R.stopped = true ∧ Ending u d0 z0 c k)

theorem rep_of {z s k x m} (b : Base_ z) (h : At_ z s k x m) :
    ∃ a, Rep s a ∧ (∀ i < 64, a.cfg[i]! = 0#8) ∧ a.m = 0x0000000A00000000#64 := by
  obtain ⟨a, r, cfg, am⟩ := b.rep
  obtain ⟨m', mh⟩ := h.own.mach
  have k_ := fun q (c1 : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment) v (e : z.regs.get? q = v) =>
    (h.same q c1.1 c1.2.1 c1.2.2.1 c1.2.2.2.1 c1.2.2.2.2).trans e
  have me : m' = a.m := by
    have e := k_ .mstatus (by decide) _ r.1.mach.mstatus
    rw [mh.mstatus] at e
    exact Option.some.inj e
  subst me
  obtain ⟨count, hcount⟩ := mh.minstret
  refine ⟨{ a with pc := ip k, x := xval s.regs, mem := s.mem, minstret := count }, ⟨{
    rest := fun q kq => k_ q ⟨kq.not_x, (kq.ne .PC (by decide)), (kq.ne .nextPC (by decide)), (kq.ne .minstret (by decide)), (kq.ne .minstret_increment (by decide))⟩ _ (r.1.rest q kq)
    mach := mh, x := fun _ => rfl, mem := rfl
    mscratch := k_ _ (by decide) _ r.1.mscratch
    mtvec := ?_
    medeleg := k_ _ (by decide) _ r.1.medeleg
    mideleg := k_ _ (by decide) _ r.1.mideleg
    satp := k_ _ (by decide) _ r.1.satp
    senvcfg := k_ _ (by decide) _ r.1.senvcfg
    mepc := k_ _ (by decide) _ r.1.mepc
    mcause := k_ _ (by decide) _ r.1.mcause
    mtval := k_ _ (by decide) _ r.1.mtval
    mtime := k_ _ (by decide) _ r.1.mtime
    mtimecmp := k_ _ (by decide) _ r.1.mtimecmp
    cfg := k_ _ (by decide) _ r.1.cfg
    pa := k_ _ (by decide) _ r.1.pa
    menvcfg := k_ _ (by decide) _ r.1.menvcfg
    tlb := k_ _ (by decide) _ r.1.tlb
    mip := k_ _ (by decide) _ r.1.mip
    mie := k_ _ (by decide) _ r.1.mie
    mcounteren := k_ _ (by decide) _ r.1.mcounteren
    minstret := hcount
    nextPC := ?_ }, h.here⟩, cfg, am⟩
  · exact k_ _ (by decide) _ r.1.mtvec
  · exact h.own.npc

/- The way back to the top of the loop. -/

theorem to_top {u d0 z c x m n} (h : Mid u d0 z c 16 x m n) : Top u d0 c := by
  obtain ⟨a, r, cfg, am⟩ := rep_of h.base h.at_
  obtain ⟨m', mh⟩ := h.at_.own.mach
  refine
    { own := h.at_.own
      here := ⟨by show c.s.regs.get? .PC = _; rw [h.at_.here]; decide +kernel, mh.priv⟩
      s0 := by rw [h.at_.x]; exact h.s0
      rep := ⟨a, r, cfg, by rw [am]; decide, by rw [am]; decide⟩
      loaded := fun q hq => by rw [h.at_.mem]; exact h.code q hq
      input := ⟨n.p, h.plen, fun i hi => by rw [h.at_.mem]; exact h.input i hi, h.even⟩
      ram := fun j h1 h2 => by rw [h.at_.mem]; exact h.ram j h1 h2
      disk := h.good }

theorem input_word {u m p} (hp : p.length = 50) (input : HoldsM m 0x80100000 (encode u p))
    (i : Nat) (hi : i < 50) : Word m (0x80100028 + 8 * i) (p.getD i 0).toBitVec := by
  let s : St := { (default : St) with mem := m }
  exact reg_word (s := s) hp input i hi

section
variable {v : Driver} {blocks : UInt64} {u : Setup} {d0 : Disk} {G : Mc → Prop}
  (hG : Closed v blocks u d0 G)
include hG

/-- `answer`: the result goes into the program's a0, its pc passes the ecall; then `run` -/
theorem answer {z c x m n} (h : Mid u d0 z c 66 x m n) (fit : Fits image u) {r : UInt64}
    (xr : x 19 = r.toBitVec)
    (next : ∀ c', Reached u d0 z c' ⟨answerP n.p r, n.w, n.D, n.O, false⟩ n.N 117 → G c') : G c := by
  have hp := h.plen
  have input := h.input
  have P80 : at_P.toNat + 80 = 0x80100078 := by decide +kernel
  refine go' hG h.at_ (by unfold Ours; omega) h.good
    (i_sd h.at_ h.code (by decide) 19#5 8#5 80#12 (W 66 dec_05343823) 0x80100078#64
      (by show x 8 + _ = _; rw [h.s0]; decide +kernel) (by decide) (by decide) (by decide))
    (fun s1 h1 => ?_)
  generalize e1 : put8 m (0x80100078#64).toNat (x (19#5 : BitVec 5).toFin) = m1 at h1
  have m1out : ∀ a, ¬ (0x80100078 ≤ a ∧ a < 0x80100080) → m1[a]? = m[a]? := fun a na => by
    rw [← e1, get_put8, if_neg (by exact na)]
  have c1 : Code_ m1 := by rw [← e1]; exact code_put8 h.code _ _ (.inr (by decide))
  have pc1 : Word m1 0x80100028 (n.p.getD 0 0).toBitVec := fun i hi => by
    rw [m1out _ (by omega)]; exact input_word hp input 0 (by decide) i hi
  have a0 : Word m1 0x80100078 r.toBitVec := by
    have e : Word m1 0x80100078 (x (19#5 : BitVec 5).toFin) := by rw [← e1]; exact Word.same _ _ _
    rwa [show x (19#5 : BitVec 5).toFin = r.toBitVec from xr] at e
  refine go' hG h1 (by unfold Ours; omega) h.good
    (i_ld h1 c1 (by decide) 5#5 8#5 0#12 (W 67 dec_00043283) 0x80100028#64 (n.p.getD 0 0).toBitVec
      (by show x 8 + _ = _; rw [h.s0]; decide +kernel) (by decide) (by decide) (by decide) pc1)
    (fun s2 h2 => ?_)
  refine go' hG h2 (by unfold Ours; omega) h.good
    (i_addi h2 c1 (by decide) 5#5 5#5 4#12 (W 68 dec_00428293) ((n.p.getD 0 0).toBitVec + 4#64)
      (by simp [Kernel.set]; rfl)) (fun s3 h3 => ?_)
  refine go' hG h3 (by unfold Ours; omega) h.good
    (i_sd h3 c1 (by decide) 5#5 8#5 0#12 (W 69 dec_00543023) 0x80100028#64
      (by simp [Kernel.set, h.s0]; decide +kernel) (by decide) (by decide) (by decide))
    (fun s4 h4 => ?_)
  generalize e2 : put8 m1 (0x80100028#64).toNat _ = m2 at h4
  have m2out : ∀ a, ¬ (0x80100028 ≤ a ∧ a < 0x80100030) → m2[a]? = m1[a]? := fun a na => by
    rw [← e2, get_put8, if_neg (by exact na)]
  have c2 : Code_ m2 := by rw [← e2]; exact code_put8 c1 _ _ (.inr (by decide))
  have ram2 : Ram m2 := by rw [← e2, ← e1]; exact ram_put8 (ram_put8 h.ram _ _) _ _
  have pc2 : Word m2 0x80100028 ((n.p.getD 0 0).toBitVec + 4#64) := by
    have v : Word m2 0x80100028 (set (set x (5#5).toFin (n.p.getD 0 0).toBitVec) (5#5).toFin
        ((n.p.getD 0 0).toBitVec + 4#64) (5#5).toFin) := by
      rw [← e2]; exact Word.same _ _ _
    simpa [Kernel.set] using v
  refine go' hG h4 (by unfold Ours; omega) h.good
    (i_jal h4 c2 (by decide) 0#5 2096936#21 (W 70 dec_f29ff06f) 16 (by decide +kernel)
      (by decide +kernel)) (fun s5 h5 => ?_)
  /- the saved registers now -/
  have len : (answerP n.p r).length = 50 := by simp [answerP, hp]
  have regs : ((List.range 50).map fun j => wordAt m2 (0x80100028 + 8 * j)) = answerP n.p r := by
    refine List.ext_getElem (by simp [len]) fun j h1 h2 => ?_
    have hj : j < 50 := by omega
    rw [List.getElem_map, List.getElem_range]
    apply UInt64.toBitVec_inj.1
    by_cases j0 : j = 0
    · subst j0
      have e : (answerP n.p r)[0] = n.p.getD 0 0 + 4 := by simp [answerP]
      rw [e, wordAt_word pc2]; rfl
    have other : ∀ i < 8, m2[0x80100028 + 8 * j + i]? = m1[0x80100028 + 8 * j + i]? :=
      fun i hi => m2out _ (by omega)
    by_cases j10 : j = 10
    · subst j10
      have e : (answerP n.p r)[10] = r := by simp [answerP]
      rw [e]
      exact wordAt_word (fun i hi => (other i hi).trans (a0 i hi))
    have hj' : j < n.p.length := by omega
    have e : (answerP n.p r)[j] = n.p.getD j 0 := by
      have e1 : (answerP n.p r)[j] = n.p[j] := by
        simp only [answerP]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [e1]
      simp [List.getD_eq_getElem?_getD, hj']
    rw [e]
    refine wordAt_word (fun i hi => ?_)
    rw [other i hi, m1out _ (by omega)]
    exact input_word hp input j hj i hi
  have input2 : HoldsM m2 0x80100000 (encode u (answerP n.p r)) := by
    rw [← regs]
    refine input_after fit hp (old := m) input (fun a a1 a2 a3 => ?_)
      (fun j hj => ram2 _ (by omega) (by omega))
    rw [m2out a (by omega), m1out a (by omega)]
  have win2 : HoldsM m2 0x80400000 n.w := fun i hi => by
    have := h.wlen
    rw [m2out _ (by omega), m1out _ (by omega)]; exact h.win i hi
  have e0 : (answerP n.p r).getD 0 0 = n.p.getD 0 0 + 4 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [answerP]
  have even2 : ((answerP n.p r).getD 0 0).toNat % 2 = 0 := by
    rw [e0]
    show ((n.p.getD 0 0).toBitVec + 4#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    have e : (n.p.getD 0 0).toBitVec.toNat % 2 = 0 := h.even
    generalize (n.p.getD 0 0).toBitVec.toNat = q at e ⊢
    have four : (4#64 : BitVec 64).toNat = 4 := rfl
    omega
  have top : Top u d0 { c with s := s5 } :=
    to_top (x := _) (m := m2) (n := { n with p := answerP n.p r })
      { at_ := h5, base := h.base, s0 := by simp [Kernel.set, h.s0], code := c2, plen := len,
        input := input2, even := even2, wlen := h.wlen, win := win2, ram := ram2, disk := h.disk,
        safe := h.safe, out := h.out, round := h.round }
  refine next _
    { kept := fun r kr => h5.kept r kr, mstatus := h5.status h.base, rlen := len, regs := fun i hi => ?_, wlen := h.wlen, window := fun i hi => ?_, disk := h.disk,
      out := h.out, round := h.round, phase := .inl ⟨rfl, top⟩ }
  · show s5.mem[0x80100000 + i]? = _
    rw [h5.mem]; exact input2 i hi
  · show s5.mem[0x80400000 + i]? = _
    rw [h5.mem]; exact win2 i hi

end

/- Calls of the drivers, and of copy512. -/

/-- a change of memory that touches neither the code nor the input, and loses no byte -/
structure Keeps_ (m m' : Bytes) : Prop where
  low : ∀ a, 0x80000000 ≤ a → a < 0x801001d8 → m'[a]? = m[a]?
  window : ∀ a, 0x80400000 ≤ a → a < 0x80410000 → m'[a]? = m[a]?
  there : ∀ a : Nat, (m[a]?).isSome = true → (m'[a]?).isSome = true

theorem Keeps_.refl (m : Bytes) : Keeps_ m m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩

theorem Mid.move {u d0 z c x m k n} (h : Mid u d0 z c k x m n) (fit : Fits image u) {c' : Mc}
    {k' x' m'} (at_ : At_ z c'.s k' x' m') (eight : x' 8 = x 8) (keep : Keeps_ m m')
    (disk : c'.disk = n.D) (out : c'.out = n.O) (round : c'.round = n.N) :
    Mid u d0 z c' k' x' m' n := by
  refine
    { at_ := at_, base := h.base, s0 := eight.trans h.s0
      code := code_same h.code (fun a a1 a2 => keep.low a a1 (by omega))
      plen := h.plen, input := fun i hi => ?_, even := h.even, wlen := h.wlen
      win := fun i hi => ?_, ram := fun j a b => keep.there j (h.ram j a b)
      disk := disk, safe := h.safe, out := out, round := round }
  · have len := encode_length u n.p h.plen fit
    rw [keep.low _ (by omega) (by omega)]; exact h.input i hi
  · have := h.wlen
    rw [keep.window _ (by omega) (by omega)]; exact h.win i hi

/-- a driver or copy512 has come back to `ra` -/
theorem back_of {z s t : St} {k k' x m} (h : At_ z s k x m) (r : Returns s t)
    (ra : x 1 = ip k') :
    At_ z t k' (xval t.regs) t.mem ∧ ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24,
      25, 26, 27], xval t.regs j = x j := by
  refine ⟨⟨?_, own_after h.own r.csr r.there, fun _ => rfl, rfl, fun q c1 c2 c3 c4 c5 =>
    (r.csr q c1 c2 c3 c4 c5).trans (h.same q c1 c2 c3 c4 c5)⟩,
    fun j hj => (r.saved j hj).trans (h.x j)⟩
  have b : t.regs.get? .PC = some (xval s.regs 1) := r.back
  rw [b, h.x, ra]

theorem xset_there (regs : Proven.Regs) (rd : Fin 32) (v : BitVec 64) (r : Register)
    (h : regs.contains r = true) : (xset regs rd v).contains r = true := by
  unfold Proven.xset
  split <;> first | exact h | simp [Std.ExtDHashMap.contains_insert, h]

/-- the state after a driver: `a0` may hold a result, the memory is `m'` -/
def retS (s : St) (back : BitVec 64) (a0 : Option (BitVec 64)) (m' : Bytes) : St :=
  { s with regs := (match a0 with | some v => xset s.regs 10 v | none => s.regs).insert .PC back,
           mem := m' }

theorem retS_returns {s : St} {back a0 m'} (h : back = xval s.regs 1)
    (there : ∀ a : Nat, (s.mem[a]?).isSome = true → (m'[a]?).isSome = true) :
    Returns s (retS s back a0 m') := by
  have other : ∀ q, q ≠ Register.PC → q ∉ Proven.xregs →
      (retS s back a0 m').regs.get? q = s.regs.get? q := fun q h1 h2 => by
    unfold retS
    show ((match a0 with | some v => xset s.regs 10 v | none => s.regs).insert .PC back).get? q = _
    rw [get_put _ _ _ _ (Ne.symm h1)]
    cases a0 with
    | none => rfl
    | some v => exact get_xset _ _ _ _ h2
  have xs : ∀ j : Fin 32, j ≠ 10 → xval (retS s back a0 m').regs j = xval s.regs j := fun j hj => by
    unfold retS
    show xval ((match a0 with | some v => xset s.regs 10 v | none => s.regs).insert .PC back) j = _
    rw [Proven.xval_insert_other (by decide)]
    cases a0 with
    | none => rfl
    | some v =>
      show xval (xset s.regs 10 v) j = _
      rw [Proven.xval_xset, if_neg (by rintro ⟨e, _⟩; exact hj e)]
  refine
    { back := by
        show (retS s back a0 m').regs.get? .PC = some (xval s.regs 1)
        unfold retS
        simp [Std.ExtDHashMap.get?_insert, h]
      saved := fun j hj => xs j (fun e => by subst e; revert hj; decide)
      csr := fun r a b _ _ _ => other r b a
      there := fun r hr => by
        unfold retS
        show ((match a0 with | some v => xset s.regs 10 v | none => s.regs).insert .PC back).contains r
          = true
        rw [Std.ExtDHashMap.contains_insert]
        cases a0 with
        | none => simp [hr]
        | some v => simp [xset_there _ _ _ _ hr]
      bytes := there }

/-- copy512: it ends at `ra`, having copied 512 bytes from `src` to `dst`; no other byte changed,
and no register but t0, t1, a0, a1 -/
theorem copy {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {z : St} {r : Nat}
    (dst src : Nat) (low : 0x801001d8 ≤ dst)
    (apart : src + 512 ≤ dst ∨ dst + 512 ≤ src)
    (top : dst + 512 ≤ 0x82000000) (slow : 0x80000000 ≤ src) (stop : src + 512 ≤ 0x82000000)
    (al : (ip r).toNat % 4 = 0) :
    ∀ n, 1 ≤ n → n ≤ 512 → ∀ (c : Mc) (x : Fin 32 → BitVec 64) (m : Bytes),
    At_ z c.s 110 x m → x 1 = ip r → x 5 = BitVec.ofNat 64 n →
    x 10 = BitVec.ofNat 64 (dst + (512 - n)) → x 11 = BitVec.ofNat 64 (src + (512 - n)) →
    Code_ m → Ram m → (∀ b, ¬ may u.write b → c.disk b = d0 b) →
    (∀ (t : St) (x' : Fin 32 → BitVec 64) (m' : Bytes), At_ z t r x' m' →
      (∀ j : Fin 32, j ≠ 5 → j ≠ 6 → j ≠ 10 → j ≠ 11 → x' j = x j) →
      (∀ a, a < dst + (512 - n) ∨ dst + 512 ≤ a → m'[a]? = m[a]?) →
      (∀ i, 512 - n ≤ i → i < 512 → m'[dst + i]? = m[src + i]?) → Ram m' → G { c with s := t }) →
    G c := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ le c x m h ra x5 x10 x11 code ram disk next_
    have ours : ∀ k, 110 ≤ k → k < 117 → Ours k := fun k a b => by unfold Ours; omega
    have to_ : ∀ a : Nat, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun a h => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    have sa : (BitVec.ofNat 64 (src + (512 - (n + 1)))).toNat = src + (512 - (n + 1)) :=
      to_ _ (by omega)
    have da : (BitVec.ofNat 64 (dst + (512 - (n + 1)))).toNat = dst + (512 - (n + 1)) :=
      to_ _ (by omega)
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1
      (ram (src + (512 - (n + 1))) (by omega) (by omega))
    refine go' hG h (ours 110 (by omega) (by omega)) disk
      (i_lbu h code (by decide) 6#5 11#5 0#12 (W 110 dec_0005c303) (BitVec.ofNat 64
        (src + (512 - (n + 1)))) b (by show x 11 + _ = _; rw [x11]; simp [sign_extend,
          Sail.BitVec.signExtend]) (by omega) (by omega) (by rw [sa]; exact eb)) (fun s1 h1 => ?_)
    refine go' hG h1 (ours 111 (by omega) (by omega)) disk
      (i_sb h1 code (by decide) 6#5 10#5 0#12 (W 111 dec_00650023)
        (BitVec.ofNat 64 (dst + (512 - (n + 1))))
        (by simp [Kernel.set, x10, sign_extend, Sail.BitVec.signExtend]) (by omega) (by omega))
      (fun s2 h2 => ?_)
    generalize e1 : m.insert (BitVec.ofNat 64 (dst + (512 - (n + 1)))).toNat _ = m1 at h2
    have m1out : ∀ a, a ≠ dst + (512 - (n + 1)) → m1[a]? = m[a]? := fun a na => by
      rw [← e1, Std.ExtHashMap.getElem?_insert, if_neg (by rw [da, beq_iff_eq]; exact Ne.symm na)]
    have code1 : Code_ m1 := code_same code (fun a a1 a2 => m1out a (by omega))
    have ram1 : Ram m1 := fun j a1 a2 => by
      rw [← e1, Std.ExtHashMap.getElem?_insert]; split
      · rfl
      · exact ram j a1 a2
    refine go' hG h2 (ours 112 (by omega) (by omega)) disk
      (i_addi h2 code1 (by decide) 10#5 10#5 1#12 (W 112 dec_00150513)
        (BitVec.ofNat 64 (dst + (512 - n))) (by
          simp [Kernel.set, x10]
          apply BitVec.eq_of_toNat_eq
          have one : (sign_extend (m := 64) (1#12)).toNat = 1 := by decide
          rw [BitVec.toNat_add, one, to_ _ (by omega), to_ _ (by omega)]
          omega)) (fun s3 h3 => ?_)
    refine go' hG h3 (ours 113 (by omega) (by omega)) disk
      (i_addi h3 code1 (by decide) 11#5 11#5 1#12 (W 113 dec_00158593)
        (BitVec.ofNat 64 (src + (512 - n))) (by
          simp [Kernel.set, x11]
          apply BitVec.eq_of_toNat_eq
          have one : (sign_extend (m := 64) (1#12)).toNat = 1 := by decide
          rw [BitVec.toNat_add, one, to_ _ (by omega), to_ _ (by omega)]
          omega)) (fun s4 h4 => ?_)
    refine go' hG h4 (ours 114 (by omega) (by omega)) disk
      (i_addi h4 code1 (by decide) 5#5 5#5 4095#12 (W 114 dec_fff28293) (BitVec.ofNat 64 n) (by
          simp [Kernel.set, x5]
          apply BitVec.eq_of_toNat_eq
          have minus : (sign_extend (m := 64) (4095#12)).toNat = 2 ^ 64 - 1 := by decide
          rw [BitVec.toNat_add, minus, to_ _ (by omega), to_ _ (by omega)]
          omega)) (fun s5 h5 => ?_)
    generalize e5 : set (set (set (set x _ _) _ _) _ _) _ _ = y at h5
    have y5 : y 5 = BitVec.ofNat 64 n := by rw [← e5]; simp [Kernel.set]
    have y10 : y 10 = BitVec.ofNat 64 (dst + (512 - n)) := by rw [← e5]; simp [Kernel.set]
    have y11 : y 11 = BitVec.ofNat 64 (src + (512 - n)) := by rw [← e5]; simp [Kernel.set]
    have yo : ∀ j : Fin 32, j ≠ 5 → j ≠ 6 → j ≠ 10 → j ≠ 11 → y j = x j := fun j a b c d => by
      rw [← e5]
      simp [Kernel.set, a, b, c, d]
    have keep1 : ∀ a, a < dst + (512 - (n + 1)) ∨ dst + 512 ≤ a → m1[a]? = m[a]? := fun a out =>
      m1out a (by omega)
    have here : m1[dst + (512 - (n + 1))]? = m[src + (512 - (n + 1))]? := by
      rw [← e1, Std.ExtHashMap.getElem?_insert, if_pos (by rw [da, beq_iff_eq]), eb]
      simp [Kernel.set]
    by_cases last : n = 0
    · refine go' hG h5 (ours 115 (by omega) (by omega)) disk
        (i_untaken h5 code1 (by decide) 5#5 0#5 8172#13 .BNE (W 115 dec_fe0296e3)
          (by decide +kernel) (by
            show (y 5 != y 0) = false
            have y0 : y 0 = 0#64 := (h5.x 0).symm
            rw [y5, y0, last]; rfl)) (fun s6 h6 => ?_)
      refine go' hG h6 (ours 116 (by omega) (by omega)) disk
        (i_jalr h6 code1 (by decide) 0#5 1#5 0#12 (W 116 dec_00008067) r (by
          show y 1 + _ = _
          rw [yo 1 (by decide) (by decide) (by decide) (by decide), ra]
          simp [sign_extend, Sail.BitVec.signExtend]) al) (fun s7 h7 => ?_)
      refine next_ s7 _ m1 h7 (fun j a b c d => ?_) keep1 (fun i i1 i2 => by
        have e : i = 512 - (n + 1) := by omega
        subst e; exact here) ram1
      have : Kernel.set y (0#5).toFin (ip (116 + 1)) j = y j := by
        show (if j = 0 ∧ j ≠ 0 then _ else y j) = y j
        rw [if_neg (by rintro ⟨e, f⟩; exact f e)]
      rw [this, yo j a b c d]
    · refine go' hG h5 (ours 115 (by omega) (by omega)) disk
        (i_taken h5 code1 5#5 0#5 8172#13 .BNE (W 115 dec_fe0296e3) 110 (by decide +kernel)
          (by decide +kernel) (by
            show (y 5 != y 0) = true
            have y0 : y 0 = 0#64 := (h5.x 0).symm
            rw [y5, y0, bne_iff_ne]
            intro e
            have := congrArg BitVec.toNat e
            rw [to_ _ (by omega)] at this
            exact last (by simpa using this))) (fun s6 h6 => ?_)
      refine ih (by omega) (by omega) { c with s := s6 } y m1 h6 ?_ y5 y10 y11 code1 ram1 disk
        (fun t x' m' ht reg_ mem_ got ram_ => next_ t x' m' ht (fun j a b c d => ?_)
          (fun a out => (mem_ a (by omega)).trans (keep1 a (by omega)))
          (fun i i1 i2 => ?_) ram_)
      · rw [yo 1 (by decide) (by decide) (by decide) (by decide), ra]
      · rw [reg_ j a b c d, yo j a b c d]
      · by_cases e : i = 512 - (n + 1)
        · subst e
          exact (mem_ _ (by omega)).trans here
        · rw [got i (by omega) i2, m1out _ (by omega)]

theorem within_nat (u : Setup) (fit : Fits image u) {o n : UInt64} (w : Within u o n) :
    n.toBitVec.toNat ≤ 65536 ∧ o.toBitVec.toNat + n.toBitVec.toNat ≤ 65536 := by
  obtain ⟨a, b⟩ := w
  have len : u.length.toNat = 65536 := by rw [fit.window.2]; rfl
  have a' := UInt64.le_iff_toNat_le.1 a
  have b' := UInt64.le_iff_toNat_le.1 b
  rw [UInt64.toNat_sub_of_le _ _ a] at b'
  show n.toNat ≤ 65536 ∧ o.toNat + n.toNat ≤ 65536
  omega

theorem window_at (o : BitVec 64) (h : o.toNat ≤ 65536) :
    (0x80400000#64 + o).toNat = 0x80400000 + o.toNat := by
  rw [BitVec.toNat_add, show (0x80400000#64 : BitVec 64).toNat = 0x80400000 from rfl]; omega

/-- a driver's entry: only the driver can step -/
theorem only_driver {v blocks} {c y : Mc} {d : BitVec 64} (here : atM c.s d)
    (which : d ∈ [image.blkInit, image.blkIo, image.putn]) (h : Step image v blocks c y) :
    (d = image.blkInit ∧ InitDoes image blocks c y) ∨ (d = image.blkIo ∧ IoDoes image v blocks c y) ∨
      (d = image.putn ∧ PutDoes c y) := by
  have same : ∀ e, atM c.s e → e = d := fun e at_ =>
    Option.some.inj (at_.1.symm.trans here.1)
  cases h with
  | cpu s2 _ nd _ _ _ => exact absurd here (nd d which)
  | init _ at_ h => exact .inl ⟨(same _ at_).symm, h⟩
  | io _ at_ h => exact .inr (.inl ⟨(same _ at_).symm, h⟩)
  | put _ at_ h => exact .inr (.inr ⟨(same _ at_).symm, h⟩)
  | time user => exact absurd (user.symm.trans here.2) (by simp)

section
variable {v : Driver} {blocks : UInt64} {u : Setup} {d0 : Disk} {G : Mc → Prop}
  (hG : Closed v blocks u d0 G)
include hG

/-- `print`: putn shows bytes of the window; the answer is how many -/
theorem print_ {z c x m n} (h : Mid u d0 z c 71 x m n)
    (fit : Fits image u) {a b : UInt64} (xa : x 19 = a.toBitVec) (xb : x 20 = b.toBitVec)
    (w : Within u a b)
    (next : ∀ c', Reached u d0 z c' ⟨answerP n.p b, n.w, n.D, n.O ++ bytes n.w a b, false⟩ n.N 117 → G c') :
    G c := by
  have ours : ∀ k, 71 ≤ k → k < 79 → Ours k := fun k a b => by unfold Ours; omega
  obtain ⟨len, fits⟩ := within_nat u fit w
  refine go' hG h.at_ (ours 71 (by omega) (by omega)) h.good
    (i_addiw h.at_ h.code (by decide) 5#5 0#5 513#12 (W 71 dec_2010029b) 513#64 (by
      have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
      rw [x0]; decide +kernel)) (fun s1 h1 => ?_)
  refine go' hG h1 (ours 72 (by omega) (by omega)) h.good
    (i_slli h1 h.code (by decide) 5#5 5#5 22#6 (W 72 dec_01629293) 0x80400000#64
      (by simp [Kernel.set])) (fun s2 h2 => ?_)
  refine go' hG h2 (ours 73 (by omega) (by omega)) h.good
    (i_add h2 h.code (by decide) 10#5 5#5 19#5 (W 73 dec_01328533) (0x80400000#64 + a.toBitVec)
      (by simp [Kernel.set, xa])) (fun s3 h3 => ?_)
  refine go' hG h3 (ours 74 (by omega) (by omega)) h.good
    (i_addi h3 h.code (by decide) 11#5 20#5 0#12 (W 74 dec_000a0593) b.toBitVec
      (by simp [Kernel.set, xb, sign_extend, Sail.BitVec.signExtend])) (fun s4 h4 => ?_)
  refine go' hG h4 (ours 75 (by omega) (by omega)) h.good
    (i_auipc h4 h.code (by decide) 1#5 1#20 (W 75 dec_00001097) 0x8000112c#64
      (by decide +kernel)) (fun s5 h5 => ?_)
  refine go' hG h5 (ours 76 (by omega) (by omega)) h.good
    (i_jalr h5 h.code (by decide) 1#5 1#5 1652#12 (W 76 dec_674080e7) 1512
      (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s6 h6 => ?_)
  generalize e6 : Kernel.set (Kernel.set (Kernel.set (Kernel.set (Kernel.set (Kernel.set x _ _)
    _ _) _ _) _ _) _ _) _ _ = y at h6
  have y1 : y 1 = ip 77 := by rw [← e6]; simp [Kernel.set]
  have y10 : y 10 = 0x80400000#64 + a.toBitVec := by rw [← e6]; simp [Kernel.set]
  have y11 : y 11 = b.toBitVec := by rw [← e6]; simp [Kernel.set]
  have yo : ∀ j : Fin 32, j = 8 ∨ j = 19 ∨ j = 20 → y j = x j := fun j hj => by
    rw [← e6]
    rcases hj with rfl | rfl | rfl <;> simp [Kernel.set]
  obtain ⟨m', mh⟩ := h6.own.mach
  have here : atM s6 image.putn :=
    ⟨show s6.regs.get? .PC = _ by rw [h6.here]; decide +kernel, mh.priv⟩
  have put : ∃ t, PutDoes { c with s := s6 } t := by
    have r10 : (Kernel.reg s6 10).toNat = 0x80400000 + a.toBitVec.toNat := by
      show (xval s6.regs 10).toNat = _
      rw [h6.x, y10, window_at _ (by omega)]
    have r11 : (Kernel.reg s6 11).toNat = b.toBitVec.toNat := by
      show (xval s6.regs 11).toNat = _
      rw [h6.x, y11]
    have lv : (bytes n.w a b).length = b.toBitVec.toNat := by
      have := h.wlen
      have e1 : a.toNat = a.toBitVec.toNat := rfl
      have e2 : b.toNat = b.toBitVec.toNat := rfl
      simp [bytes, List.length_take, List.length_drop]; omega
    refine ⟨{ c with s := retS s6 (ip 77) none s6.mem, out := c.out ++ bytes n.w a b }, ?_⟩
    refine
      { ret := retS_returns (a0 := none) (by rw [h6.x, y1]) (fun _ h => h)
        mem := rfl
        out := ⟨bytes n.w a b, by
          rw [show (Kernel.reg ({ c with s := s6 } : Mc).s 11).toNat = b.toBitVec.toNat from r11]
          exact lv, fun i hi => ?_, rfl⟩
        rest := ⟨rfl, rfl⟩ }
    have il : i < b.toBitVec.toNat := lv ▸ hi
    show s6.mem[(Kernel.reg s6 10).toNat + i]? = some ((bytes n.w a b)[i]).toBitVec
    rw [r10, h6.mem, show 0x80400000 + a.toBitVec.toNat + i = 0x80400000 + (a.toBitVec.toNat + i)
      by omega, h.win _ (by rw [h.wlen]; omega)]
    have e : (bytes n.w a b)[i] = n.w[a.toBitVec.toNat + i]'(by rw [h.wlen]; omega) := by
      simp only [bytes, List.getElem_take, List.getElem_drop]
      rfl
    rw [e]
  refine hG _ ⟨h.good, fun at_ => ?_, fun _ => ?_, not_back here.1 (by decide +kernel)⟩
    (here_own h6.own here.1 (by decide +kernel))
    (quiet_at here.1 (by decide +kernel)) ?_ fun t st => ?_
  · have : image.panic = image.putn := Option.some.inj (at_.1.symm.trans here.1)
    exact absurd this (by decide +kernel)
  · obtain ⟨t, p⟩ := put
    exact ⟨t, Step.put _ _ here p⟩
  · obtain ⟨t, p⟩ := put
    exact ⟨t, Step.put _ _ here p⟩
  rcases only_driver here (by simp) st with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, p⟩
  · exact absurd e (by decide +kernel)
  · exact absurd e (by decide +kernel)
  obtain ⟨back, saved⟩ := back_of h6 (k' := 77) p.ret y1
  have mt : t.s.mem = m := p.mem.trans h6.mem
  rw [mt] at back
  have tdisk : ∀ n, ¬ may u.write n → t.disk n = d0 n := fun n w => by
    rw [p.rest.1]; exact h.good n w
  refine go' hG back (ours 77 (by omega) (by omega)) tdisk
    (i_addi back h.code (by decide) 19#5 20#5 0#12 (W 77 dec_000a0993) b.toBitVec
      (by
        show xval t.s.regs 20 + _ = _
        rw [saved 20 (by decide), yo 20 (by simp), xb]
        simp [sign_extend, Sail.BitVec.signExtend])) (fun s7 h7 => ?_)
  refine go' hG h7 (ours 78 (by omega) (by omega)) tdisk
    (i_jal h7 h.code (by decide) 0#5 2097104#21 (W 78 dec_fd1ff06f) 66 (by decide +kernel)
      (by decide +kernel)) (fun s8 h8 => ?_)
  have pout : t.out = n.O ++ bytes n.w a b := by
    obtain ⟨l, ll, holds, e⟩ := p.out
    have same : l = bytes n.w a b := by
      have len : l.length = (bytes n.w a b).length := by
        rw [ll]
        show (xval s6.regs 11).toNat = _
        have := h.wlen
        have e1 : a.toNat = a.toBitVec.toNat := rfl
        have e2 : b.toNat = b.toBitVec.toNat := rfl
        rw [h6.x, y11]
        simp [bytes, List.length_take, List.length_drop]; omega
      refine List.ext_getElem len fun i h1 h2 => ?_
      have g := holds i h1
      have il : i < b.toBitVec.toNat := by
        rw [ll] at h1
        have : (xval s6.regs 11).toNat = b.toBitVec.toNat := by rw [h6.x, y11]
        exact this ▸ h1
      have r10 : (Kernel.reg ({ c with s := s6 } : Mc).s 10).toNat =
          0x80400000 + a.toBitVec.toNat := by
        show (xval s6.regs 10).toNat = _
        rw [h6.x, y10, window_at _ (by omega)]
      rw [r10] at g
      have g' : s6.mem[0x80400000 + (a.toBitVec.toNat + i)]? = some (l[i]).toBitVec := by
        rw [show 0x80400000 + (a.toBitVec.toNat + i) = 0x80400000 + a.toBitVec.toNat + i by omega]
        exact g
      rw [h6.mem, h.win _ (by rw [h.wlen]; omega)] at g'
      have e : (bytes n.w a b)[i] = n.w[a.toBitVec.toNat + i]'(by rw [h.wlen]; omega) := by
        simp only [bytes, List.getElem_take, List.getElem_drop]
        rfl
      rw [e]
      exact (UInt8.toBitVec_inj.1 (Option.some.inj g')).symm
    rw [e, same]
    show c.out ++ _ = _
    rw [h.out]
  have round : t.round = n.N := p.rest.2.trans h.round
  have disk : t.disk = n.D := p.rest.1.trans h.disk
  have mid : Mid u d0 z { t with s := s8 } 66 (Kernel.set (Kernel.set (xval t.s.regs) (19#5).toFin
      b.toBitVec) (0#5).toFin (ip (78 + 1))) m { n with O := n.O ++ bytes n.w a b } := by
    have e8 : xval t.s.regs 8 = x 8 := by rw [saved 8 (by decide), yo 8 (by simp)]
    exact
      { at_ := h8, base := h.base, s0 := by simp [Kernel.set, e8, h.s0], code := h.code,
        plen := h.plen, input := h.input, even := h.even, wlen := h.wlen, win := h.win,
        ram := h.ram, disk := disk, safe := h.safe, out := pout, round := round }
  exact answer hG mid fit (r := b) (by simp [Kernel.set]) next

end

theorem storeBytes_in : ∀ (l : List (BitVec 8)) (m : Bytes) (a i : Nat) (h : i < l.length),
    (Proven.storeBytes m a l)[a + i]? = some l[i]
  | [], _, _, _, h => by simp at h
  | v :: l, m, a, 0, _ => by
    show (Proven.writeCells (m.insert a v) (List.range' (a + 1) l.length) l)[a + 0]? = _
    have := storeBytes_out l (m.insert a v) (a + 1) a (.inl (by omega))
    unfold Proven.storeBytes at this
    simp only [Nat.add_zero]
    rw [this]; simp
  | v :: l, m, a, i + 1, h => by
    show (Proven.writeCells (m.insert a v) (List.range' (a + 1) l.length) l)[a + (i + 1)]? = _
    have := storeBytes_in l (m.insert a v) (a + 1) i (by simpa using h)
    unfold Proven.storeBytes at this
    rw [show a + (i + 1) = a + 1 + i by omega, this]; rfl

theorem asked_nat {a n : UInt64} (h : a < n) : a.toBitVec.toNat < n.toNat :=
  UInt64.lt_iff_toNat_lt.1 h

section
variable {v : Driver} {blocks : UInt64} {u : Setup} {d0 : Disk} {G : Mc → Prop}
  (hG : Closed v blocks u d0 G)
include hG

/-- `eio` -/
theorem eio {z c x m n} (h : Mid u d0 z c 107 x m n) (fit : Fits image u)
    (next : ∀ c', Reached u d0 z c' ⟨answerP n.p (errno 5), n.w, n.D, n.O, false⟩ n.N 117 → G c') :
    G c := by
  have ours : ∀ k, 107 ≤ k → k < 109 → Ours k := fun k a b => by unfold Ours; omega
  refine go' hG h.at_ (ours 107 (by omega) (by omega)) h.good
    (i_addi h.at_ h.code (by decide) 19#5 0#5 4091#12 (W 107 dec_ffb00993) _ rfl) (fun s1 h1 => ?_)
  refine go' hG h1 (ours 108 (by omega) (by omega)) h.good
    (i_jal h1 h.code (by decide) 0#5 2096984#21 (W 108 dec_f59ff06f) 66 (by decide +kernel)
      (by decide +kernel)) (fun s2 h2 => ?_)
  refine answer hG (h.move fit (c' := { c with s := s2 }) h2 (by simp [Kernel.set])
    (Keeps_.refl m) h.disk h.out h.round) fit (r := errno 5) ?_ next
  have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
  show Kernel.set (Kernel.set x (19#5).toFin _) (0#5).toFin _ 19 = _
  simp [Kernel.set]
  rw [show x 0 = 0#64 from x0]
  decide +kernel

omit hG in
theorem outside_keeps {m m' : Bytes} (out : ∀ a, a < 0x801001d8 → m'[a]? = m[a]?)
    (win : ∀ a, 0x80400000 ≤ a → a < 0x80410000 → m'[a]? = m[a]?)
    (there : ∀ a : Nat, (m[a]?).isSome = true → (m'[a]?).isSome = true) : Keeps_ m m' :=
  ⟨fun a _ h => out a h, win, there⟩

/-- `read`: the block comes into blockbuf and is copied into the window -/
theorem read_ {z c x m n} (good : v.Good) (bl : blocks = u.blocks)
    (h : Mid u d0 z c 79 x m n) (fit : Fits image u) {a b : UInt64} (xa : x 19 = a.toBitVec)
    (xb : x 20 = b.toBitVec) (lt : a < u.blocks) (w : Within u b 512)
    (next : ∀ c', Reached u d0 z c' (match v.read (n.N - 1) n.D a with
      | some blk => ⟨answerP n.p 0, store n.w b blk.toList, n.D, n.O, false⟩
      | none => ⟨answerP n.p (errno 5), n.w, n.D, n.O, false⟩) n.N 117 → G c') : G c := by
  have ours : ∀ k, 79 ≤ k → k < 93 → Ours k := fun k a b => by unfold Ours; omega
  obtain ⟨_, fits⟩ := within_nat u fit w
  have fits : b.toBitVec.toNat + 512 ≤ 65536 := by
    have e : (512 : UInt64).toBitVec.toNat = 512 := rfl
    omega
  have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
  refine go' hG h.at_ (ours 79 (by omega) (by omega)) h.good
    (i_addi h.at_ h.code (by decide) 10#5 0#5 0#12 (W 79 dec_00000513) 0#64
      (by rw [x0]; decide +kernel)) (fun s1 h1 => ?_)
  refine go' hG h1 (ours 80 (by omega) (by omega)) h.good
    (i_addi h1 h.code (by decide) 11#5 19#5 0#12 (W 80 dec_00098593) a.toBitVec
      (by simp [Kernel.set, xa, sign_extend, Sail.BitVec.signExtend])) (fun s2 h2 => ?_)
  refine go' hG h2 (ours 81 (by omega) (by omega)) h.good
    (i_auipc h2 h.code (by decide) 1#5 1#20 (W 81 dec_00001097) 0x80001144#64
      (by decide +kernel)) (fun s3 h3 => ?_)
  refine go' hG h3 (ours 82 (by omega) (by omega)) h.good
    (i_jalr h3 h.code (by decide) 1#5 1#5 1892#12 (W 82 dec_764080e7) 1578
      (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s4 h4 => ?_)
  generalize e4 : Kernel.set (Kernel.set (Kernel.set (Kernel.set x _ _) _ _) _ _) _ _ = y at h4
  have y1 : y 1 = ip 83 := by rw [← e4]; simp [Kernel.set]
  have y10 : y 10 = 0#64 := by rw [← e4]; simp [Kernel.set]
  have y11 : y 11 = a.toBitVec := by rw [← e4]; simp [Kernel.set]
  have yo : ∀ j : Fin 32, j = 8 ∨ j = 19 ∨ j = 20 → y j = x j := fun j hj => by
    rw [← e4]
    rcases hj with rfl | rfl | rfl <;> simp [Kernel.set]
  obtain ⟨m', mh⟩ := h4.own.mach
  have here : atM s4 image.blkIo :=
    ⟨show s4.regs.get? .PC = _ by rw [h4.here]; decide +kernel, mh.priv⟩
  have r10 : Kernel.reg ({ c with s := s4 } : Mc).s 10 = 0#64 := by
    show xval s4.regs 10 = _; rw [h4.x, y10]
  have r11 : Kernel.reg ({ c with s := s4 } : Mc).s 11 = a.toBitVec := by
    show xval s4.regs 11 = _; rw [h4.x, y11]
  have asked : Asked blocks { c with s := s4 } :=
    ⟨.inl r10, by rw [r11, bl]; exact asked_nat lt⟩
  have bb : image.blockbuf.toNat = 0x80100220 := by decide +kernel
  have qq : image.queue.toNat = 0x80101420 := by decide +kernel
  have ra : ip 83 = xval s4.regs 1 := by rw [h4.x, y1]
  have gives : ∃ t, IoDoes image v blocks { c with s := s4 } t := by
    have back : ({ c with s := s4 } : Mc).disk = c.disk := rfl
    cases r : v.read (c.round - 1) c.disk (Kernel.reg s4 11).toNat.toUInt64 with
    | some blk =>
      let l := blk.toList.map UInt8.toBitVec
      have ll : l.length = 512 := by simp [l]
      refine ⟨{ c with s := retS s4 (ip 83) (some 0#64) (Proven.storeBytes s4.mem 0x80100220 l) },
        fun _ => ?_⟩
      have ret : Returns s4 (retS s4 (ip 83) (some 0#64) (Proven.storeBytes s4.mem 0x80100220 l)) :=
        retS_returns ra (storeBytes_keeps _ _ _)
      have a0 : Kernel.reg (retS s4 (ip 83) (some 0#64) (Proven.storeBytes s4.mem 0x80100220 l)) 10
          = 0#64 := by
        show xval ((xset s4.regs 10 0#64).insert .PC (ip 83)) 10 = _
        rw [Proven.xval_insert_other (by decide), Proven.xval_xset, if_pos (by decide)]
      refine { ret := ret, read := fun _ => ⟨rfl, fun i out => ?_, ?_⟩,
               write := fun n => absurd r10 n, rest := ⟨rfl, rfl⟩ }
      · have o := out (image.blockbuf.toNat, image.blockbuf.toNat + 512) (by simp)
        rw [bb] at o
        exact storeBytes_out _ _ _ _ (by rw [ll]; exact o)
      · rw [r]
        refine ⟨a0, fun i hi => ?_⟩
        have il : i < 512 := by simpa using hi
        show (Proven.storeBytes s4.mem 0x80100220 l)[image.blockbuf.toNat + i]? = _
        rw [bb, storeBytes_in l _ _ i (by omega)]
        simp [l]
    | none =>
      refine ⟨{ c with s := retS s4 (ip 83) (some 1#64) s4.mem }, fun _ => ?_⟩
      have a0 : Kernel.reg (retS s4 (ip 83) (some 1#64) s4.mem) 10 = 1#64 := by
        show xval ((xset s4.regs 10 1#64).insert .PC (ip 83)) 10 = _
        rw [Proven.xval_insert_other (by decide), Proven.xval_xset, if_pos (by decide)]
      refine { ret := retS_returns (a0 := some 1#64) ra (fun _ h => h),
               read := fun _ => ⟨rfl, fun _ _ => rfl, ?_⟩,
               write := fun n => absurd r10 n, rest := ⟨rfl, rfl⟩ }
      rw [r]
      show Kernel.reg (retS s4 (ip 83) (some 1#64) s4.mem) 10 ≠ 0
      rw [a0]; decide
  refine hG _ ⟨h.good, fun at_ => ?_, fun _ => ?_, not_back here.1 (by decide +kernel)⟩
    (here_own h4.own here.1 (by decide +kernel))
    (quiet_at here.1 (by decide +kernel)) ?_ fun t st => ?_
  · have : image.panic = image.blkIo := Option.some.inj (at_.1.symm.trans here.1)
    exact absurd this (by decide +kernel)
  · obtain ⟨t, p⟩ := gives
    exact ⟨t, Step.io _ _ here p⟩
  · obtain ⟨t, p⟩ := gives
    exact ⟨t, Step.io _ _ here p⟩
  rcases only_driver here (by simp) st with ⟨e, _⟩ | ⟨_, p⟩ | ⟨e, _⟩
  · exact absurd e (by decide +kernel)
  rotate_left
  · exact absurd e (by decide +kernel)
  have g := p asked
  obtain ⟨back, saved⟩ := back_of h4 (k' := 83) g.ret y1
  obtain ⟨tdisk_, same, res⟩ := g.read r10
  have an : (Kernel.reg s4 11).toNat.toUInt64 = a := by
    rw [show Kernel.reg s4 11 = a.toBitVec from r11]; exact UInt64.ofNat_toNat
  replace res : match v.read (n.N - 1) n.D a with
      | some blk => Kernel.reg t.s 10 = 0 ∧ Holds t.s image.blockbuf.toNat blk.toList
      | none => Kernel.reg t.s 10 ≠ 0 := by
    have e : v.read (c.round - 1) c.disk (Kernel.reg s4 11).toNat.toUInt64 =
        v.read (n.N - 1) n.D a := by rw [an, h.round, h.disk]
    rw [← e]; exact res
  have tdisk : ∀ q, ¬ may u.write q → t.disk q = d0 q := fun q w => by
    rw [tdisk_]; exact h.good q w
  have keep : Keeps_ m t.s.mem := by
    have far : ∀ i, i < 0x801001d8 ∨ (0x80400000 ≤ i ∧ i < 0x80410000) → t.s.mem[i]? = m[i]? :=
      fun i hi => by
        rw [← h4.mem]
        exact same i (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · show i < image.queue.toNat ∨ image.queueEnd.toNat ≤ i
            have qe : image.queueEnd.toNat ≤ 0x80400000 := by decide +kernel
            omega
          · show i < image.blockbuf.toNat ∨ image.blockbuf.toNat + 512 ≤ i
            omega)
    exact outside_keeps (fun i hi => far i (.inl hi)) (fun i a b => far i (.inr ⟨a, b⟩))
      (fun i hi => g.ret.bytes i (by
        show (s4.mem[i]?).isSome = true
        rw [h4.mem]; exact hi))
  have mid : Mid u d0 z t 83 (xval t.s.regs) t.s.mem n :=
    h.move fit back (by rw [saved 8 (by decide), yo 8 (by simp)]) keep (tdisk_.trans h.disk)
      (g.rest.1.trans h.out) (g.rest.2.trans h.round)
  have t19 : xval t.s.regs 20 = b.toBitVec := by rw [saved 20 (by decide), yo 20 (by simp), xb]
  have t10 : Kernel.reg t.s 10 = xval t.s.regs 10 := rfl
  rw [t10] at res
  generalize xval t.s.regs = q at mid t19 res
  have q0 : q (0#5).toFin = 0#64 := (mid.at_.x 0).symm.trans rfl
  cases hv : v.read (n.N - 1) n.D a with
  | none =>
    rw [hv] at res next
    refine go' hG mid.at_ (ours 83 (by omega) (by omega)) tdisk
      (i_taken mid.at_ mid.code 10#5 0#5 96#13 .BNE (W 83 dec_06051063) 107 (by decide +kernel)
        (by decide +kernel) (by
          show (q 10 != q (0#5).toFin) = true
          rw [q0, bne_iff_ne]; exact res)) (fun s5 h5 => ?_)
    exact eio hG (mid.move fit (c' := { t with s := s5 }) h5 rfl (Keeps_.refl _) mid.disk mid.out
      mid.round) fit next
  | some blk =>
    rw [hv] at res next
    obtain ⟨fine, held⟩ := res
    refine go' hG mid.at_ (ours 83 (by omega) (by omega)) tdisk
      (i_untaken mid.at_ mid.code (by decide) 10#5 0#5 96#13 .BNE (W 83 dec_06051063)
        (by decide +kernel) (by
          show (q 10 != q (0#5).toFin) = false
          rw [q0, fine]; rfl)) (fun s5 h5 => ?_)
    refine go' hG h5 (ours 84 (by omega) (by omega)) tdisk
      (i_addiw h5 mid.code (by decide) 5#5 0#5 513#12 (W 84 dec_2010029b) 513#64
        (by rw [q0]; decide +kernel)) (fun s6 h6 => ?_)
    refine go' hG h6 (ours 85 (by omega) (by omega)) tdisk
      (i_slli h6 mid.code (by decide) 5#5 5#5 22#6 (W 85 dec_01629293) 0x80400000#64
        (by simp [Kernel.set])) (fun s7 h7 => ?_)
    refine go' hG h7 (ours 86 (by omega) (by omega)) tdisk
      (i_add h7 mid.code (by decide) 10#5 5#5 20#5 (W 86 dec_01428533) (0x80400000#64 + b.toBitVec)
        (by simp [Kernel.set, t19])) (fun s8 h8 => ?_)
    refine go' hG h8 (ours 87 (by omega) (by omega)) tdisk
      (i_auipc h8 mid.code (by decide) 11#5 256#20 (W 87 dec_00100597) 0x8010015c#64
        (by decide +kernel)) (fun s9 h9 => ?_)
    refine go' hG h9 (ours 88 (by omega) (by omega)) tdisk
      (i_addi h9 mid.code (by decide) 11#5 11#5 196#12 (W 88 dec_0c458593) 0x80100220#64
        (by simp [Kernel.set]; decide +kernel)) (fun s10 h10 => ?_)
    refine go' hG h10 (ours 89 (by omega) (by omega)) tdisk
      (i_auipc h10 mid.code (by decide) 1#5 0#20 (W 89 dec_00000097) (ip 89)
        (by decide +kernel)) (fun s11 h11 => ?_)
    refine go' hG h11 (ours 90 (by omega) (by omega)) tdisk
      (i_jalr h11 mid.code (by decide) 1#5 1#5 80#12 (W 90 dec_050080e7) 109
        (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s12 h12 => ?_)
    refine go' hG h12 (by unfold Ours; omega) tdisk
      (i_addi h12 mid.code (by decide) 5#5 0#5 512#12 (W 109 dec_20000293) 512#64
        (by rw [← h12.x (0#5).toFin]; show (0#64 : BitVec 64) + _ = _; decide +kernel))
      (fun s13 h13 => ?_)
    generalize e13 : Kernel.set _ (5#5).toFin 512#64 = y' at h13
    have n10 : (0x80400000#64 + b.toBitVec) = BitVec.ofNat 64 (0x80400000 + b.toBitVec.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [window_at _ (by omega), BitVec.toNat_ofNat]; omega
    have k1 : y' 1 = ip 91 := by rw [← e13]; simp [Kernel.set]
    have k5 : y' 5 = BitVec.ofNat 64 512 := by rw [← e13]; simp [Kernel.set]
    have k10 : y' 10 = BitVec.ofNat 64 (0x80400000 + b.toBitVec.toNat + (512 - 512)) := by
      rw [Nat.sub_self, Nat.add_zero, ← n10, ← e13]; simp [Kernel.set]
    have k11 : y' 11 = BitVec.ofNat 64 (0x80100220 + (512 - 512)) := by
      rw [← e13]; simp [Kernel.set]
    have k8 : y' 8 = q 8 := by rw [← e13]; simp [Kernel.set]
    refine copy hG (r := 91) (0x80400000 + b.toBitVec.toNat) 0x80100220 (by omega)
      (.inl (by omega)) (by omega) (by omega) (by omega) (by decide +kernel) 512 (by omega)
      (by omega) { t with s := s13 } y' t.s.mem h13 k1 k5 k10 k11 mid.code mid.ram tdisk
      (fun s14 x14 m14 h14 reg_ mem_ got ram14 => ?_)
    have code14 : Code_ m14 := code_same mid.code (fun i a1 a2 => mem_ i (by omega))
    refine go' hG h14 (by unfold Ours; omega) tdisk
      (i_addi h14 code14 (by decide) 19#5 0#5 0#12 (W 91 dec_00000993) _ rfl) (fun s15 h15 => ?_)
    refine go' hG h15 (by unfold Ours; omega) tdisk
      (i_jal h15 code14 (by decide) 0#5 2097048#21 (W 92 dec_f99ff06f) 66 (by decide +kernel)
        (by decide +kernel)) (fun s16 h16 => ?_)
    have bl_ : blk.toList.length = 512 := by simp
    have sl : (store n.w b blk.toList).length = 65536 := by
      have := mid.wlen
      have e : b.toNat = b.toBitVec.toNat := rfl
      simp [store, List.length_take, List.length_drop, this, bl_]; omega
    have win : HoldsM m14 0x80400000 (store n.w b blk.toList) := fun i hi => by
      have wl := mid.wlen
      have e : b.toNat = b.toBitVec.toNat := rfl
      have tl : (n.w.take b.toNat).length = b.toBitVec.toNat := by
        rw [List.length_take]; omega
      simp only [store]
      by_cases i1 : i < b.toBitVec.toNat
      · rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega), List.getElem_take,
          mem_ _ (.inl (by omega))]
        exact mid.win i (by omega)
      by_cases i2 : i < b.toBitVec.toNat + 512
      · rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        have g := got (i - b.toBitVec.toNat) (by omega) (by omega)
        rw [show 0x80400000 + b.toBitVec.toNat + (i - b.toBitVec.toNat) = 0x80400000 + i by
          omega] at g
        have hh := held (i - b.toBitVec.toNat) (by omega)
        rw [show image.blockbuf.toNat = 0x80100220 from bb] at hh
        rw [g, hh]
        simp only [tl]
      · rw [List.getElem_append_right (by rw [List.length_append]; omega), List.getElem_drop,
          mem_ _ (.inr (by omega))]
        have g := mid.win i (by omega)
        rw [g]
        have idx : b.toNat + blk.toList.length +
            (i - (n.w.take b.toNat ++ blk.toList).length) = i := by
          rw [List.length_append]; omega
        simp only [idx]
    have x8 : x14 8 = q 8 := by rw [reg_ 8 (by decide) (by decide) (by decide) (by decide), k8]
    have len := encode_length u n.p mid.plen fit
    have mid' : Mid u d0 z { t with s := s16 } 66 (Kernel.set (Kernel.set x14 (19#5).toFin
        (x14 (0#5).toFin + sign_extend (m := 64) (0#12))) (0#5).toFin (ip (92 + 1))) m14
        { n with w := store n.w b blk.toList } :=
      { at_ := h16, base := mid.base, s0 := by simp [Kernel.set, x8, mid.s0], code := code14,
        plen := mid.plen,
        input := fun i hi => by
          have : i < 472 := len ▸ hi
          rw [mem_ _ (.inl (by omega))]; exact mid.input i hi,
        even := mid.even, wlen := sl, win := win,
        ram := fun j a1 a2 => by
          by_cases inside : 0x80400000 + b.toBitVec.toNat ≤ j ∧
              j < 0x80400000 + b.toBitVec.toNat + 512
          · exact ram14 j a1 a2
          · exact ram14 j a1 a2
        disk := mid.disk, safe := mid.safe, out := mid.out, round := mid.round }
    refine answer hG mid' fit (r := 0) ?_ next
    have z0 : x14 (0#5).toFin = 0#64 := (h14.x 0).symm
    show Kernel.set (Kernel.set x14 (19#5).toFin _) (0#5).toFin _ 19 = _
    simp [Kernel.set]
    rw [show x14 0 = 0#64 from z0]
    decide +kernel

theorem write_ {z c x m n} (good : v.Good) (bl : blocks = u.blocks)
    (h : Mid u d0 z c 93 x m n) (fit : Fits image u) {a b : UInt64} (xa : x 19 = a.toBitVec)
    (xb : x 20 = b.toBitVec) (lt : a < u.blocks) (allowed : may u.write a) (w : Within u b 512)
    (next : ∀ c', Reached u d0 z c' ⟨answerP n.p
        (if (v.write (n.N - 1) n.D a (blockAt n.w b)).2 then 0 else errno 5), n.w,
        (v.write (n.N - 1) n.D a (blockAt n.w b)).1, n.O, false⟩ n.N 117 → G c') : G c := by
  have ours : ∀ k, 93 ≤ k → k < 107 → Ours k := fun k a b => by unfold Ours; omega
  obtain ⟨_, fits⟩ := within_nat u fit w
  have fits : b.toBitVec.toNat + 512 ≤ 65536 := by
    have e : (512 : UInt64).toBitVec.toNat = 512 := rfl
    omega
  have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
  refine go' hG h.at_ (ours 93 (by omega) (by omega)) h.good
    (i_addiw h.at_ h.code (by decide) 5#5 0#5 513#12 (W 93 dec_2010029b) 513#64
      (by rw [x0]; decide +kernel)) (fun s1 h1 => ?_)
  refine go' hG h1 (ours 94 (by omega) (by omega)) h.good
    (i_slli h1 h.code (by decide) 5#5 5#5 22#6 (W 94 dec_01629293) 0x80400000#64
      (by simp [Kernel.set])) (fun s2 h2 => ?_)
  refine go' hG h2 (ours 95 (by omega) (by omega)) h.good
    (i_add h2 h.code (by decide) 11#5 5#5 20#5 (W 95 dec_014285b3) (0x80400000#64 + b.toBitVec)
      (by simp [Kernel.set, xb])) (fun s3 h3 => ?_)
  refine go' hG h3 (ours 96 (by omega) (by omega)) h.good
    (i_auipc h3 h.code (by decide) 10#5 256#20 (W 96 dec_00100517) 0x80100180#64
      (by decide +kernel)) (fun s4 h4 => ?_)
  refine go' hG h4 (ours 97 (by omega) (by omega)) h.good
    (i_addi h4 h.code (by decide) 10#5 10#5 160#12 (W 97 dec_0a050513) 0x80100220#64
      (by simp [Kernel.set]; decide +kernel)) (fun s5 h5 => ?_)
  refine go' hG h5 (ours 98 (by omega) (by omega)) h.good
    (i_auipc h5 h.code (by decide) 1#5 0#20 (W 98 dec_00000097) (ip 98)
      (by decide +kernel)) (fun s6 h6 => ?_)
  refine go' hG h6 (ours 99 (by omega) (by omega)) h.good
    (i_jalr h6 h.code (by decide) 1#5 1#5 44#12 (W 99 dec_02c080e7) 109
      (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s7 h7 => ?_)
  refine go' hG h7 (by unfold Ours; omega) h.good
    (i_addi h7 h.code (by decide) 5#5 0#5 512#12 (W 109 dec_20000293) 512#64
      (by rw [← h7.x (0#5).toFin]; show (0#64 : BitVec 64) + _ = _; decide +kernel))
    (fun s8 h8 => ?_)
  generalize e8 : Kernel.set _ (5#5).toFin 512#64 = y at h8
  have n11 : (0x80400000#64 + b.toBitVec) = BitVec.ofNat 64 (0x80400000 + b.toBitVec.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [window_at _ (by omega), BitVec.toNat_ofNat]; omega
  have k1 : y 1 = ip 100 := by rw [← e8]; simp [Kernel.set]
  have k5 : y 5 = BitVec.ofNat 64 512 := by rw [← e8]; simp [Kernel.set]
  have k10 : y 10 = BitVec.ofNat 64 (0x80100220 + (512 - 512)) := by
    rw [← e8]; simp [Kernel.set]
  have k11 : y 11 = BitVec.ofNat 64 (0x80400000 + b.toBitVec.toNat + (512 - 512)) := by
    rw [Nat.sub_self, Nat.add_zero, ← n11, ← e8]; simp [Kernel.set]
  have ko : ∀ j : Fin 32, j = 8 ∨ j = 19 → y j = x j := fun j hj => by
    rw [← e8]
    rcases hj with rfl | rfl <;> simp [Kernel.set]
  refine copy hG (r := 100) 0x80100220 (0x80400000 + b.toBitVec.toNat) (by omega)
    (.inr (by omega)) (by omega) (by omega) (by omega) (by decide +kernel) 512 (by omega) (by omega) { c with s := s8 } y
    m h8 k1 k5 k10 k11 h.code h.ram h.good (fun s9 x9 m9 h9 reg_ mem_ got ram9 => ?_)
  have code9 : Code_ m9 := code_same h.code (fun i a1 a2 => mem_ i (by omega))
  have q0 : x9 (0#5).toFin = 0#64 := (h9.x 0).symm
  have q19 : x9 19 = a.toBitVec := by
    rw [reg_ 19 (by decide) (by decide) (by decide) (by decide), ko 19 (by simp), xa]
  have q8 : x9 8 = x 8 := by
    rw [reg_ 8 (by decide) (by decide) (by decide) (by decide), ko 8 (by simp)]
  refine go' hG h9 (ours 100 (by omega) (by omega)) h.good
    (i_addi h9 code9 (by decide) 10#5 0#5 1#12 (W 100 dec_00100513) 1#64
      (by rw [q0]; decide +kernel)) (fun s10 h10 => ?_)
  refine go' hG h10 (ours 101 (by omega) (by omega)) h.good
    (i_addi h10 code9 (by decide) 11#5 19#5 0#12 (W 101 dec_00098593) a.toBitVec
      (by simp [Kernel.set, q19, sign_extend, Sail.BitVec.signExtend])) (fun s11 h11 => ?_)
  refine go' hG h11 (ours 102 (by omega) (by omega)) h.good
    (i_auipc h11 code9 (by decide) 1#5 1#20 (W 102 dec_00001097) 0x80001198#64
      (by decide +kernel)) (fun s12 h12 => ?_)
  refine go' hG h12 (ours 103 (by omega) (by omega)) h.good
    (i_jalr h12 code9 (by decide) 1#5 1#5 1808#12 (W 103 dec_710080e7) 1578
      (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s13 h13 => ?_)
  generalize e13 : Kernel.set (Kernel.set (Kernel.set (Kernel.set x9 _ _) _ _) _ _) _ _ = q at h13
  have p1 : q 1 = ip 104 := by rw [← e13]; simp [Kernel.set]
  have p10 : q 10 = 1#64 := by rw [← e13]; simp [Kernel.set]
  have p11 : q 11 = a.toBitVec := by rw [← e13]; simp [Kernel.set]
  have po : ∀ j : Fin 32, j = 8 ∨ j = 19 → q j = x9 j := fun j hj => by
    rw [← e13]
    rcases hj with rfl | rfl <;> simp [Kernel.set]
  obtain ⟨m', mh⟩ := h13.own.mach
  have here : atM s13 image.blkIo :=
    ⟨show s13.regs.get? .PC = _ by rw [h13.here]; decide +kernel, mh.priv⟩
  have r10 : Kernel.reg ({ c with s := s13 } : Mc).s 10 = 1#64 := by
    show xval s13.regs 10 = _; rw [h13.x, p10]
  have r11 : Kernel.reg ({ c with s := s13 } : Mc).s 11 = a.toBitVec := by
    show xval s13.regs 11 = _; rw [h13.x, p11]
  have an : (Kernel.reg ({ c with s := s13 } : Mc).s 11).toNat.toUInt64 = a := by
    rw [r11]; exact UInt64.ofNat_toNat
  have asked : Asked blocks { c with s := s13 } :=
    ⟨.inr r10, by rw [r11, bl]; exact asked_nat lt⟩
  have bb : image.blockbuf.toNat = 0x80100220 := by decide +kernel
  have ra : ip 104 = xval s13.regs 1 := by rw [h13.x, p1]
  let b0 : Block := Vector.ofFn fun i : Fin 512 => UInt8.ofBitVec (byteAt s13.mem (0x80100220 + i.val))
  have held : ∀ i : Nat, i < 512 →
      s13.mem[0x80100220 + i]? = some (byteAt s13.mem (0x80100220 + i)) := fun i hi => by
    have := ram9 (0x80100220 + i) (by omega) (by omega)
    rw [← h13.mem] at this
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this
    unfold byteAt; rw [e]; rfl
  have only : ∀ bk : Block, Holds s13 image.blockbuf.toNat bk.toList → bk = b0 := fun bk hh => by
    refine Vector.ext fun i hi => ?_
    have g := hh i (by simpa using hi)
    rw [bb, held i hi] at g
    have e : byteAt s13.mem (0x80100220 + i) = (bk[i]).toBitVec := by
      have g := Option.some.inj g
      rwa [Vector.getElem_toList] at g
    simp [b0, e]
  have isb : b0 = blockAt n.w b := by
    refine Vector.ext fun i hi => ?_
    have g := got i (by omega) hi
    rw [show 0x80400000 + b.toBitVec.toNat + i = 0x80400000 + (b.toBitVec.toNat + i) by omega,
      h.win _ (by rw [h.wlen]; omega)] at g
    have e : b.toNat = b.toBitVec.toNat := rfl
    have bi : byteAt s13.mem (0x80100220 + i) =
        (n.w[b.toBitVec.toNat + i]'(by rw [h.wlen]; omega)).toBitVec := by
      unfold byteAt; rw [h13.mem, g]; rfl
    have lt_ : b.toBitVec.toNat + i < n.w.length := by rw [h.wlen]; omega
    have l0 : b0[i] = UInt8.ofBitVec (byteAt s13.mem (0x80100220 + i)) := by simp [b0]
    rw [l0, bi]
    simp only [blockAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, e, List.getElem?_eq_getElem lt_]
    rfl
  have gives : ∃ t, IoDoes image v blocks { c with s := s13 } t := by
    let r := v.write (c.round - 1) c.disk a b0
    let ans : BitVec 64 := if r.2 then 0#64 else 1#64
    refine ⟨{ c with s := retS s13 (ip 104) (some ans) s13.mem, disk := r.1 }, fun _ => ?_⟩
    have a0 : Kernel.reg (retS s13 (ip 104) (some ans) s13.mem) 10 = ans := by
      show xval ((xset s13.regs 10 ans).insert .PC (ip 104)) 10 = _
      rw [Proven.xval_insert_other (by decide), Proven.xval_xset, if_pos (by decide)]
    refine { ret := retS_returns (a0 := some ans) ra (fun _ h => h),
             read := fun e => absurd (r10.symm.trans e) (by decide),
             write := fun _ => ⟨fun _ _ => rfl, fun bk hh => ?_⟩, rest := ⟨rfl, rfl⟩ }
    have eb := only bk hh
    subst eb
    rw [an]
    refine ⟨rfl, ?_⟩
    show Kernel.reg (retS s13 (ip 104) (some ans) s13.mem) 10 = 0 ↔ r.2 = true
    rw [a0]
    show (if r.2 then 0#64 else 1#64) = 0#64 ↔ r.2 = true
    cases r.2 <;> simp
  refine hG _ ⟨h.good, fun at_ => ?_, fun _ => ?_, not_back here.1 (by decide +kernel)⟩
    (here_own h13.own here.1 (by decide +kernel))
    (quiet_at here.1 (by decide +kernel)) ?_ fun t st => ?_
  · have : image.panic = image.blkIo := Option.some.inj (at_.1.symm.trans here.1)
    exact absurd this (by decide +kernel)
  · obtain ⟨t, p⟩ := gives
    exact ⟨t, Step.io _ _ here p⟩
  · obtain ⟨t, p⟩ := gives
    exact ⟨t, Step.io _ _ here p⟩
  rcases only_driver here (by simp) st with ⟨e, _⟩ | ⟨_, p⟩ | ⟨e, _⟩
  · exact absurd e (by decide +kernel)
  rotate_left
  · exact absurd e (by decide +kernel)
  have g := p asked
  obtain ⟨back, saved⟩ := back_of h13 (k' := 104) g.ret p1
  have hold : Holds s13 image.blockbuf.toNat b0.toList := fun i hi => by
    have il : i < 512 := by simpa using hi
    rw [bb, held i il]
    simp [b0]
  obtain ⟨same, done⟩ := g.write (by rw [r10]; decide)
  have eargs : v.write (c.round - 1) c.disk (Kernel.reg s13 11).toNat.toUInt64 b0 =
      v.write (n.N - 1) n.D a (blockAt n.w b) := by
    rw [show (Kernel.reg s13 11).toNat.toUInt64 = a from an, h.round, h.disk, isb]
  have disk_ : t.disk = (v.write (n.N - 1) n.D a (blockAt n.w b)).1 := by
    rw [← eargs]; exact (done b0 hold).1
  have ok : Kernel.reg t.s 10 = 0 ↔ (v.write (n.N - 1) n.D a (blockAt n.w b)).2 = true := by
    rw [← eargs]; exact (done b0 hold).2
  have safe' : ∀ q, ¬ may u.write q → (v.write (n.N - 1) n.D a (blockAt n.w b)).1 q = d0 q :=
    fun q w => by
      have ne : q ≠ a := fun e => w (e ▸ allowed)
      rw [good.write_only _ _ _ _ _ ne]; exact h.safe q w
  have tdisk : ∀ q, ¬ may u.write q → t.disk q = d0 q := fun q w => by
    rw [disk_]; exact safe' q w
  have qe : image.queueEnd.toNat ≤ 0x80400000 := by decide +kernel
  have qq : image.queue.toNat = 0x80101420 := by decide +kernel
  have far : ∀ i, i < 0x801001d8 ∨ (0x80400000 ≤ i ∧ i < 0x80410000) → t.s.mem[i]? = m[i]? :=
    fun i hi => by
      rw [same i (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        show i < image.queue.toNat ∨ image.queueEnd.toNat ≤ i
        omega)]
      show s13.mem[i]? = m[i]?
      rw [h13.mem, mem_ i (by omega)]
  have keep : Keeps_ m t.s.mem := by
    refine outside_keeps (fun i hi => far i (.inl hi)) (fun i a b => far i (.inr ⟨a, b⟩))
      (fun i hi => g.ret.bytes i (by
        show (s13.mem[i]?).isSome = true
        rw [h13.mem]
        by_cases inside : 0x80100220 ≤ i ∧ i < 0x80100220 + 512
        · exact ram9 i (by omega) (by omega)
        · rw [mem_ i (by omega)]; exact hi))
  have mid : Mid u d0 z t 104 (xval t.s.regs) t.s.mem
      { n with D := (v.write (n.N - 1) n.D a (blockAt n.w b)).1 } := by
    have e8 : xval t.s.regs 8 = x 8 := by rw [saved 8 (by decide), po 8 (by simp), q8]
    have len := encode_length u n.p h.plen fit
    exact
      { at_ := back, base := h.base, s0 := e8.trans h.s0,
        code := code_same h.code (fun i a1 a2 => far i (.inl (by omega))),
        plen := h.plen,
        input := fun i hi => by
          have : i < 472 := len ▸ hi
          rw [far _ (.inl (by omega))]; exact h.input i hi,
        even := h.even, wlen := h.wlen,
        win := fun i hi => by
          have := h.wlen
          have : i < 65536 := h.wlen ▸ hi
          rw [far _ (.inr (by omega))]; exact h.win i hi,
        ram := fun j a1 a2 => keep.there j (h.ram j a1 a2),
        disk := disk_, safe := safe', out := g.rest.1.trans h.out,
        round := g.rest.2.trans h.round }
  have t10 : Kernel.reg t.s 10 = xval t.s.regs 10 := rfl
  rw [t10] at ok
  generalize xval t.s.regs = w at mid ok
  have w0 : w (0#5).toFin = 0#64 := (mid.at_.x 0).symm.trans rfl
  cases res : (v.write (n.N - 1) n.D a (blockAt n.w b)).2 with
  | false =>
    rw [res] at ok next
    refine go' hG mid.at_ (ours 104 (by omega) (by omega)) tdisk
      (i_taken mid.at_ mid.code 10#5 0#5 12#13 .BNE (W 104 dec_00051663) 107 (by decide +kernel)
        (by decide +kernel) (by
          show (w 10 != w (0#5).toFin) = true
          rw [w0, bne_iff_ne]
          intro e
          exact absurd (ok.1 e) (by decide))) (fun s14 h14 => ?_)
    exact eio hG (mid.move fit (c' := { t with s := s14 }) h14 rfl (Keeps_.refl _) mid.disk mid.out
      mid.round) fit next
  | true =>
    rw [res] at ok next
    have fine : w 10 = 0#64 := ok.2 rfl
    refine go' hG mid.at_ (ours 104 (by omega) (by omega)) tdisk
      (i_untaken mid.at_ mid.code (by decide) 10#5 0#5 12#13 .BNE (W 104 dec_00051663)
        (by decide +kernel) (by
          show (w 10 != w (0#5).toFin) = false
          rw [w0, fine]; rfl)) (fun s14 h14 => ?_)
    refine go' hG h14 (ours 105 (by omega) (by omega)) tdisk
      (i_addi h14 mid.code (by decide) 19#5 0#5 0#12 (W 105 dec_00000993) _ rfl) (fun s15 h15 => ?_)
    refine go' hG h15 (ours 106 (by omega) (by omega)) tdisk
      (i_jal h15 mid.code (by decide) 0#5 2096992#21 (W 106 dec_f61ff06f) 66 (by decide +kernel)
        (by decide +kernel)) (fun s16 h16 => ?_)
    refine answer hG (mid.move fit (c' := { t with s := s16 }) h16 (by simp [Kernel.set])
      (Keeps_.refl _) mid.disk mid.out mid.round) fit (r := 0) ?_ next
    show Kernel.set (Kernel.set w (19#5).toFin _) (0#5).toFin _ 19 = _
    simp [Kernel.set]
    rw [show w 0 = 0#64 from w0]
    decide +kernel

/-- the act that the three words of `decide` stand for -/
def actOf (k a b : UInt64) : Act :=
  if k = 1 then .print a b else if k = 2 then .read a b else if k = 3 then .write a b
  else if k = 4 then .stop else .answer a

/-- the branch table: to the path that the kind asks for -/
theorem table {S : Type} {ad : Adapter (List UInt64) S} (ha : ∀ r y, ad.answer r y = answerP r y)
    {z c x m n} (good : v.Good) (bl : blocks = u.blocks) (h : Mid u d0 z c 56 x m n) (fit : Fits image u) {k a b : UInt64} (xk : x 6 = k.toBitVec)
    (xa : x 19 = a.toBitVec) (xb : x 20 = b.toBitVec) (fine : Fine u k a b)
    (next : ∀ c', Reached u d0 z c' (perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b)) n.N 117 →
      G c') : G c := by
  have ours : ∀ k, 56 ≤ k → k < 66 → Ours k := fun k a b => by unfold Ours; omega
  have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
  have six : x (6#5).toFin = k.toBitVec := xk
  by_cases k0 : k = 0
  · refine go' hG h.at_ (ours 56 (by omega) (by omega)) h.good
      (i_taken h.at_ h.code 6#5 0#5 40#13 .BEQ (W 56 dec_02030463) 66 (by decide +kernel)
        (by decide +kernel) (by
          show (x (6#5).toFin == x (0#5).toFin) = true
          rw [x0, six, k0]; rfl)) (fun s1 h1 => ?_)
    have e : perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b) =
        ⟨answerP n.p a, n.w, n.D, n.O, false⟩ := by
      simp [actOf, k0, perform, ha]
    rw [e] at next
    exact answer hG (h.move fit (c' := { c with s := s1 }) h1 rfl (Keeps_.refl _) h.disk h.out
      h.round) fit (r := a) xa next
  refine go' hG h.at_ (ours 56 (by omega) (by omega)) h.good
    (i_untaken h.at_ h.code (by decide) 6#5 0#5 40#13 .BEQ (W 56 dec_02030463) (by decide +kernel)
      (by
        show (x (6#5).toFin == x (0#5).toFin) = false
        rw [x0, six, beq_eq_false_iff_ne]
        exact fun e => k0 (UInt64.toBitVec_inj.1 e))) (fun s1 h1 => ?_)
  /- one compare: load the number, branch if the kind is that -/
  have row : ∀ (i : Nat) (n : Nat) (imm : BitVec 12) (off : BitVec 13) (wi wb : BitVec 32)
      (to_ : Nat) (y : Fin 32 → BitVec 64) (c' : Mc), Ours i → Ours (i + 1) → 56 < i ∧ i < 65 →
      At_ z c'.s i y m → c'.disk = c.disk → y 6 = k.toBitVec →
      Word_ i wi (.Make_instruction_I (.ITYPE (imm, Restricted.reg 0#5, Restricted.reg 7#5, .ADDI))) →
      Word_ (i + 1) wb
        (.Make_instruction_B (.BTYPE (off, Restricted.reg 7#5, Restricted.reg 6#5, .BEQ))) →
      (0#64 : BitVec 64) + sign_extend (m := 64) imm = BitVec.ofNat 64 n →
      ip (i + 1) + sign_extend (m := 64) off = ip to_ → (ip to_).toNat % 4 = 0 →
      (ip (i + 1) + sign_extend (m := 64) off).toNat % 4 = 0 →
      (k.toBitVec = BitVec.ofNat 64 n →
        ∀ t y', At_ z t to_ y' m → (∀ j : Fin 32, j ≠ 7 → y' j = y j) →
          G { c' with s := t }) →
      (k.toBitVec ≠ BitVec.ofNat 64 n →
        ∀ t y', At_ z t (i + 2) y' m → (∀ j : Fin 32, j ≠ 7 → y' j = y j) →
          G { c' with s := t }) →
      G c' := by
    intro i n imm off wi wb to_ y c' o1 o2 small at_ same six wi_ wb_ value target al al' yes no
    have dk : ∀ q, ¬ may u.write q → c'.disk q = d0 q := fun q w => by
      rw [same]; exact h.good q w
    have y0 : y (0#5).toFin = 0#64 := (at_.x 0).symm
    refine go' hG at_ o1 dk (i_addi at_ h.code (by omega) 7#5 0#5 imm wi_ (BitVec.ofNat 64 n)
      (by rw [y0]; exact value)) (fun t1 h1 => ?_)
    have k6 : Kernel.set y (7#5).toFin (BitVec.ofNat 64 n) (6#5).toFin = k.toBitVec := by
      simp [Kernel.set, six]
    have k7 : Kernel.set y (7#5).toFin (BitVec.ofNat 64 n) (7#5).toFin = BitVec.ofNat 64 n := by
      simp [Kernel.set]
    have others : ∀ j : Fin 32, j ≠ 7 → Kernel.set y (7#5).toFin (BitVec.ofNat 64 n) j = y j :=
      fun j hj => by
        show (if j = (7#5).toFin ∧ j ≠ 0 then _ else y j) = y j
        rw [if_neg (by rintro ⟨e, _⟩; exact hj e)]
    by_cases e : k.toBitVec = BitVec.ofNat 64 n
    · refine go' hG h1 o2 dk (i_taken h1 h.code 6#5 7#5 off .BEQ wb_ to_ target al (by
        show (_ == _) = true
        rw [k6, k7, e, beq_self_eq_true])) (fun t2 h2 => ?_)
      exact yes e t2 _ h2 others
    · refine go' hG h1 o2 dk (i_untaken h1 h.code (by omega) 6#5 7#5 off .BEQ wb_ al' (by
        show (_ == _) = false
        rw [k6, k7, beq_eq_false_iff_ne]; exact e)) (fun t2 h2 => ?_)
      exact no e t2 _ h2 others
  have o : ∀ i, 57 ≤ i → i < 66 → Ours i := fun i a b => by unfold Ours; omega
  have same : ∀ (t : St) (y : Fin 32 → BitVec 64) (to_ : Nat), At_ z t to_ y m →
      (∀ j : Fin 32, j ≠ 7 → y j = x j) → Mid u d0 z { c with s := t } to_ y m n :=
    fun t y to_ at_ e => h.move fit (c' := { c with s := t }) at_ (e 8 (by decide))
      (Keeps_.refl _) h.disk h.out h.round
  have is : ∀ n : Nat, n < 2 ^ 64 → k.toBitVec = BitVec.ofNat 64 n → k = n.toUInt64 :=
    fun n _ e => UInt64.toBitVec_inj.1 (by rw [e]; rfl)
  have keep : ∀ (y : Fin 32 → BitVec 64), (∀ j : Fin 32, j ≠ 7 → y j = x j) →
      y 6 = k.toBitVec ∧ y 19 = a.toBitVec ∧ y 20 = b.toBitVec := fun y e =>
    ⟨(e 6 (by decide)).trans xk, (e 19 (by decide)).trans xa, (e 20 (by decide)).trans xb⟩
  refine row 57 1 1#12 52#13 _ _ 71 x { c with s := s1 } (o 57 (by omega) (by omega))
    (o 58 (by omega) (by omega)) (by omega) h1 rfl xk (W 57 dec_00100393) (W 58 dec_02730a63)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun e t y at_ ey => ?_) (fun n1 t y at_ ey => ?_)
  · have k1 : k = 1 := is 1 (by omega) e
    have w : Within u a b := by
      rcases fine with f | ⟨_, w⟩ | ⟨f, _⟩ | ⟨f, _⟩ | f
      · exact absurd f k0
      · exact w
      all_goals exact absurd (f.symm.trans k1) (by decide)
    have e : perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b) =
        ⟨answerP n.p b, n.w, n.D, n.O ++ bytes n.w a b, false⟩ := by
      simp [actOf, k1, perform, ha]
    rw [e] at next
    exact print_ hG (same t y 71 at_ ey) fit (keep y ey).2.1 (keep y ey).2.2 w next
  refine row 59 2 2#12 76#13 _ _ 79 y { c with s := t } (o 59 (by omega) (by omega))
    (o 60 (by omega) (by omega)) (by omega) at_ rfl (keep y ey).1 (W 59 dec_00200393)
    (W 60 dec_04730663) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun e t2 y2 at2 ey2 => ?_) (fun n2 t2 y2 at2 ey2 => ?_)
  · have e2 : ∀ j : Fin 32, j ≠ 7 → y2 j = x j := fun j hj => (ey2 j hj).trans (ey j hj)
    have k2 : k = 2 := is 2 (by omega) e
    have w : a < u.blocks ∧ Within u b 512 := by
      rcases fine with f | ⟨f, _⟩ | ⟨_, lt, w⟩ | ⟨f, _⟩ | f
      · exact absurd f k0
      · exact absurd (f.symm.trans k2) (by decide)
      · exact ⟨lt, w⟩
      all_goals exact absurd (f.symm.trans k2) (by decide)
    refine read_ hG good bl (same t2 y2 79 at2 e2) fit (keep y2 e2).2.1 (keep y2 e2).2.2 w.1 w.2
      (fun c' h' => next c' ?_)
    have e : perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b) =
        match v.read (n.N - 1) n.D a with
        | some blk => ⟨answerP n.p 0, store n.w b blk.toList, n.D, n.O, false⟩
        | none => ⟨answerP n.p (errno 5), n.w, n.D, n.O, false⟩ := by
      have t2_ : (2 : UInt64) ≠ 1 := by decide
      simp only [actOf, k2, if_neg t2_, if_true, perform]
      cases hv : v.read (n.N - 1) n.D a <;> simp [hv, ha]
    rw [e]; exact h'
  have e2 : ∀ j : Fin 32, j ≠ 7 → y2 j = x j := fun j hj => (ey2 j hj).trans (ey j hj)
  refine row 61 3 3#12 124#13 _ _ 93 y2 { c with s := t2 } (o 61 (by omega) (by omega))
    (o 62 (by omega) (by omega)) (by omega) at2 rfl (keep y2 e2).1 (W 61 dec_00300393)
    (W 62 dec_06730e63) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun e t3 y3 at3 ey3 => ?_) (fun n3 t3 y3 at3 ey3 => ?_)
  · have e3 : ∀ j : Fin 32, j ≠ 7 → y3 j = x j := fun j hj => (ey3 j hj).trans (e2 j hj)
    have k3 : k = 3 := is 3 (by omega) e
    have w : a < u.blocks ∧ may u.write a ∧ Within u b 512 := by
      rcases fine with f | ⟨f, _⟩ | ⟨f, _⟩ | ⟨_, lt, al, w⟩ | f
      · exact absurd f k0
      · exact absurd (f.symm.trans k3) (by decide)
      · exact absurd (f.symm.trans k3) (by decide)
      · exact ⟨lt, al, w⟩
      · exact absurd (f.symm.trans k3) (by decide)
    refine write_ hG good bl (same t3 y3 93 at3 e3) fit (keep y3 e3).2.1 (keep y3 e3).2.2 w.1 w.2.1
      w.2.2 (fun c' h' => next c' ?_)
    have e : perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b) =
        ⟨answerP n.p (if (v.write (n.N - 1) n.D a (blockAt n.w b)).2 then 0 else errno 5), n.w,
          (v.write (n.N - 1) n.D a (blockAt n.w b)).1, n.O, false⟩ := by
      have t1 : (3 : UInt64) ≠ 1 := by decide
      have t2_ : (3 : UInt64) ≠ 2 := by decide
      simp only [actOf, k3, if_neg t1, if_neg t2_, if_true, perform, ha]
    rw [e]; exact h'
  have e3 : ∀ j : Fin 32, j ≠ 7 → y3 j = x j := fun j hj => (ey3 j hj).trans (e2 j hj)
  have k4 : k = 4 := by
    rcases fine with f | ⟨f, _⟩ | ⟨f, _⟩ | ⟨f, _⟩ | f
    · exact absurd f k0
    · exact absurd (by rw [f]; rfl) n1
    · exact absurd (by rw [f]; rfl) n2
    · exact absurd (by rw [f]; rfl) n3
    · exact f
  refine row 63 4 4#12 212#13 _ _ 117 y3 { c with s := t3 } (o 63 (by omega) (by omega))
    (o 64 (by omega) (by omega)) (by omega) at3 rfl (keep y3 e3).1 (W 63 dec_00400393)
    (W 64 dec_0c730a63) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ t4 y4 at4 ey4 => ?_) (fun n4 _ _ _ _ => ?_)
  · have mid := same t4 y4 117 at4 (fun j hj => (ey4 j hj).trans (e3 j hj))
    have e : perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩ (actOf k a b) =
        ⟨n.p, n.w, n.D, n.O, true⟩ := by
      have t1 : (4 : UInt64) ≠ 1 := by decide
      have t2_ : (4 : UInt64) ≠ 2 := by decide
      have t3_ : (4 : UInt64) ≠ 3 := by decide
      simp only [actOf, k4, if_neg t1, if_neg t2_, if_neg t3_, if_true, perform]
    rw [e] at next
    exact next _
      { kept := fun r kr => mid.at_.kept r kr, mstatus := mid.at_.status mid.base, rlen := mid.plen, regs := fun i hi => by
          show t4.mem[_]? = _
          rw [mid.at_.mem]; exact mid.input i hi
        wlen := mid.wlen, window := fun i hi => by
          show t4.mem[_]? = _
          rw [mid.at_.mem]; exact mid.win i hi
        disk := mid.disk, out := mid.out, round := mid.round
        phase := .inr ⟨rfl, ⟨fun r kr => mid.at_.kept r kr, mid.at_.status mid.base, mid.good, .inl rfl, z, y4, m, mid.at_, mid.code, mid.s0, mid.ram⟩⟩ }
  · exact absurd (by rw [k4]; rfl) n4

set_option maxHeartbeats 2000000 in
/-- from `call decide` to the table -/
theorem decide_ {S : Type} {ad : Adapter (List UInt64) S} (ha : ∀ r y, ad.answer r y = answerP r y)
    {z c x m n} (good : v.Good) (bl : blocks = u.blocks) (h : Mid u d0 z c 33 x m n) (fit : Fits image u) (nano : NanoDoes image)
    (next : ∀ c', Reached u d0 z c' (perform ad v (n.N - 1) ⟨n.p, n.w, n.D, n.O, false⟩
      (decideCall u (callIn n.p))) n.N 117 → G c') : G c := by
  have ours : ∀ k, 33 ≤ k → k < 56 → Ours k := fun k a b => by unfold Ours; omega
  have x0 : x (0#5).toFin = 0#64 := (h.at_.x 0).symm
  refine go' hG h.at_ (ours 33 (by omega) (by omega)) h.good
    (i_auipc h.at_ h.code (by decide) 10#5 256#20 (W 33 dec_00100517) 0x80100084#64
      (by decide +kernel)) (fun s1 h1 => ?_)
  refine go' hG h1 (ours 34 (by omega) (by omega)) h.good
    (i_addi h1 h.code (by decide) 10#5 10#5 3964#12 (W 34 dec_f7c50513) 0x80100000#64
      (by simp [Kernel.set]; decide +kernel)) (fun s2 h2 => ?_)
  refine go' hG h2 (ours 35 (by omega) (by omega)) h.good
    (i_auipc h2 h.code (by decide) 11#5 256#20 (W 35 dec_00100597) 0x8010008c#64
      (by decide +kernel)) (fun s3 h3 => ?_)
  refine go' hG h3 (ours 36 (by omega) (by omega)) h.good
    (i_addi h3 h.code (by decide) 11#5 11#5 332#12 (W 36 dec_14c58593) 0x801001d8#64
      (by simp [Kernel.set]; decide +kernel)) (fun s4 h4 => ?_)
  refine go' hG h4 (ours 37 (by omega) (by omega)) h.good
    (i_sub h4 h.code (by decide) 11#5 11#5 10#5 (W 37 dec_40a585b3) 472#64
      (by simp [Kernel.set])) (fun s5 h5 => ?_)
  refine go' hG h5 (ours 38 (by omega) (by omega)) h.good
    (i_addiw h5 h.code (by decide) 12#5 0#5 129#12 (W 38 dec_0810061b) 129#64
      (by have x00 : x 0 = 0#64 := x0
          simp [Kernel.set, x00]; decide +kernel)) (fun s6 h6 => ?_)
  refine go' hG h6 (ours 39 (by omega) (by omega)) h.good
    (i_slli h6 h.code (by decide) 12#5 12#5 24#6 (W 39 dec_01861613) 0x81000000#64
      (by simp [Kernel.set])) (fun s7 h7 => ?_)
  refine go' hG h7 (ours 40 (by omega) (by omega)) h.good
    (i_auipc h7 h.code (by decide) 13#5 256#20 (W 40 dec_00100697) 0x801000a0#64
      (by decide +kernel)) (fun s8 h8 => ?_)
  refine go' hG h8 (ours 41 (by omega) (by omega)) h.good
    (i_addi h8 h.code (by decide) 13#5 13#5 320#12 (W 41 dec_14068693) 0x801001e0#64
      (by simp [Kernel.set]; decide +kernel)) (fun s9 h9 => ?_)
  refine go' hG h9 (ours 42 (by omega) (by omega)) h.good
    (i_addi h9 h.code (by decide) 18#5 2#5 0#12 (W 42 dec_00010913) _ rfl) (fun s10 h10 => ?_)
  refine go' hG h10 (ours 43 (by omega) (by omega)) h.good
    (i_addiw h10 h.code (by decide) 2#5 0#5 65#12 (W 43 dec_0410011b) 65#64
      (by have x00 : x 0 = 0#64 := x0
          simp [Kernel.set, x00]; decide +kernel)) (fun s11 h11 => ?_)
  refine go' hG h11 (ours 44 (by omega) (by omega)) h.good
    (i_slli h11 h.code (by decide) 2#5 2#5 25#6 (W 44 dec_01911113) 0x82000000#64
      (by simp [Kernel.set])) (fun s12 h12 => ?_)
  refine go' hG h12 (ours 45 (by omega) (by omega)) h.good
    (i_auipc h12 h.code (by decide) 1#5 0#20 (W 45 dec_00000097) (ip 45)
      (by decide +kernel)) (fun s13 h13 => ?_)
  refine go' hG h13 (ours 46 (by omega) (by omega)) h.good
    (i_jalr h13 h.code (by decide) 1#5 1#5 348#12 (W 46 dec_15c080e7) 132
      (by simp [Kernel.set]; decide +kernel) (by decide +kernel)) (fun s14 h14 => ?_)
  generalize e14 : Kernel.set _ (1#5).toFin (ip (46 + 1)) = y at h14
  have r1 : y 1 = ip 47 := by rw [← e14]; simp [Kernel.set]
  have r2 : y 2 = 0x82000000#64 := by rw [← e14]; simp [Kernel.set]
  have r8 : y 8 = at_P := by rw [← e14]; simp [Kernel.set, h.s0]
  have r10 : y 10 = 0x80100000#64 := by rw [← e14]; simp [Kernel.set]
  have r11 : y 11 = 472#64 := by rw [← e14]; simp [Kernel.set]
  have r12 : y 12 = 0x81000000#64 := by rw [← e14]; simp [Kernel.set]
  have r13 : y 13 = 0x801001e0#64 := by rw [← e14]; simp [Kernel.set]
  /- nano's code -/
  have hp := h.plen
  have input := h.input
  obtain ⟨am, rp, cfg, mst⟩ := rep_of h.base h14
  have len := encode_length u n.p hp fit
  have count : u.read.length + u.write.length = 2 := fit.count
  have img : image.inbuf = 0x80100000#64 ∧ image.work = 0x81000000#64 ∧
      image.workTop = 0x82000000#64 ∧ image.outbuf = 0x801001e0#64 ∧
      image.decide = ip 132 := by decide +kernel
  have rg : ∀ j : Fin 32, Kernel.reg s14 j = y j := fun j => h14.x j
  have mach : Mach s14 0x0000000A00000000#64 := mst ▸ rp.1.mach
  have present : ∀ lo hi : Nat, 0x80000000 ≤ lo → hi ≤ 0x82000000 → Present s14 lo hi :=
    fun lo hi a b j j1 j2 => by rw [h14.mem]; exact h.ram j (by omega) (by omega)
  obtain ⟨k, s', path, each, ret, a0, a1, outb, same⟩ := nano s14 u n.p hp (by omega) mach
    (by rw [img.2.1, img.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [img.2.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [rg, r1, img.1]; decide +kernel)
    (by rw [rg, r1]; decide +kernel) (by rw [rg, r1, img.2.2.2.2]; decide +kernel)
    ⟨am.cfg, rp.1.cfg, cfg⟩ h14.own.pa
    (fun q hq => by rw [h14.mem]; exact h.code q hq)
    (show s14.regs.get? .PC = _ by rw [h14.here, img.2.2.2.2])
    (by rw [rg, r10, img.1]) (by rw [rg, r11, len]; rfl) (by rw [rg, r12, img.2.1])
    (by rw [rg, r13, img.2.2.2.1]) (by rw [rg, r2, img.2.2.1]) (by rw [rg, r1]; decide +kernel)
    (fun i hi => by
      rw [img.1, h14.mem]
      exact input i hi)
  refine nano_until hG (x := { c with s := s14 }) path each
    (fun dk => dk s14 u n.p hp (by omega) mach
      (by rw [img.2.1, img.2.2.1]; exact present _ _ (by decide) (by decide))
      (by rw [img.2.2.2.1]; exact present _ _ (by decide) (by decide))
      (by rw [rg, r1, img.1]; decide +kernel)
      (by rw [rg, r1]; decide +kernel) (by rw [rg, r1, img.2.2.2.2]; decide +kernel)
      ⟨am.cfg, rp.1.cfg, cfg⟩ h14.own.pa
      (fun q hq => by rw [h14.mem]; exact h.code q hq)
      (show s14.regs.get? .PC = _ by rw [h14.here, img.2.2.2.2])
      (by rw [rg, r10, img.1]) (by rw [rg, r11, len]; rfl) (by rw [rg, r12, img.2.1])
      (by rw [rg, r13, img.2.2.2.1]) (by rw [rg, r2, img.2.2.1]) (by rw [rg, r1]; decide +kernel)
      (fun i hi => by
        rw [img.1, h14.mem]
        exact input i hi)
      k (fun j t lt way => by
        obtain ⟨c, hc, lo, _⟩ := ((each j t (by omega) way).2 lt).1
        exact ⟨c, hc, lo⟩)) h.good ?_
  obtain ⟨back, saved⟩ := back_of h14 (k' := 47) ret r1
  have m'same : ∀ a, a < 0x801001d8 → s'.mem[a]? = m[a]? := fun a ha => by
    rw [← h14.mem]
    refine same a (fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (by rw [img.2.2.2.1]; show a < 0x801001e0; omega)
    · exact .inl (by rw [img.2.1]; show a < 0x81000000; omega)
  have m'win : ∀ a, 0x80400000 ≤ a → a < 0x80410000 → s'.mem[a]? = m[a]? := fun a h1 h2 => by
    rw [← h14.mem]
    refine same a (fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr (by rw [img.2.2.2.1]; show 0x801001e0 + 64 ≤ a; omega)
    · exact .inl (by rw [img.2.1]; show a < 0x81000000; omega)
  have keep : Keeps_ m s'.mem := outside_keeps m'same m'win (fun a ha => ret.bytes a (by
    rw [h14.mem]; exact ha))
  have mid : Mid u d0 z { c with s := s' } 47 (xval s'.regs) s'.mem n :=
    h.move fit back (by rw [saved 8 (by decide), r8, h.s0]) keep h.disk h.out h.round
  /- what it answered -/
  obtain ⟨kk, a, b, eq, fine⟩ := decided u n.p hp (by omega)
  have w0 : ∀ j (hj : j < 3), Word s'.mem (0x801001e0 + 8 * j)
      ([kk, a, b][j]'hj).toBitVec := fun j hj => by
    have g : Holds s' 0x801001e0 (words [kk, a, b]) := by
      rw [← eq]
      have o : image.outbuf.toNat = 0x801001e0 := by rw [img.2.2.2.1]; rfl
      exact o ▸ outb
    exact holds_word g j hj
  have q10 : xval s'.regs 10 = 0#64 := a0
  have q11 : xval s'.regs 11 = 24#64 := a1
  generalize xval s'.regs = q at mid q10 q11
  have q0 : q (0#5).toFin = 0#64 := (mid.at_.x 0).symm.trans rfl
  have q00 : q 0 = 0#64 := q0
  refine go' hG mid.at_ (ours 47 (by omega) (by omega)) h.good
    (i_addi mid.at_ mid.code (by decide) 2#5 18#5 0#12 (W 47 dec_00090113) _ rfl) (fun t1 g1 => ?_)
  refine go' hG g1 (ours 48 (by omega) (by omega)) h.good
    (i_untaken g1 mid.code (by decide) 10#5 0#5 292#13 .BNE (W 48 dec_12051263)
      (by decide +kernel) (by
        show (_ != _) = false
        simp [Kernel.set, q10, q00])) (fun t2 g2 => ?_)
  refine go' hG g2 (ours 49 (by omega) (by omega)) h.good
    (i_addi g2 mid.code (by decide) 5#5 0#5 24#12 (W 49 dec_01800293) 24#64
      (by simp [Kernel.set, q00]; decide +kernel)) (fun t3 g3 => ?_)
  refine go' hG g3 (ours 50 (by omega) (by omega)) h.good
    (i_untaken g3 mid.code (by decide) 11#5 5#5 284#13 .BNE (W 50 dec_10559e63)
      (by decide +kernel) (by
        show (_ != _) = false
        simp [Kernel.set, q11])) (fun t4 g4 => ?_)
  refine go' hG g4 (ours 51 (by omega) (by omega)) h.good
    (i_auipc g4 mid.code (by decide) 5#5 256#20 (W 51 dec_00100297) 0x801000cc#64
      (by decide +kernel)) (fun t5 g5 => ?_)
  refine go' hG g5 (ours 52 (by omega) (by omega)) h.good
    (i_addi g5 mid.code (by decide) 5#5 5#5 276#12 (W 52 dec_11428293) 0x801001e0#64
      (by simp [Kernel.set]; decide +kernel)) (fun t6 g6 => ?_)
  refine go' hG g6 (ours 53 (by omega) (by omega)) h.good
    (i_ld g6 mid.code (by decide) 6#5 5#5 0#12 (W 53 dec_0002b303) 0x801001e0#64 kk.toBitVec
      (by simp [Kernel.set]) (by decide) (by decide) (by decide) (w0 0 (by decide)))
    (fun t7 g7 => ?_)
  refine go' hG g7 (ours 54 (by omega) (by omega)) h.good
    (i_ld g7 mid.code (by decide) 19#5 5#5 8#12 (W 54 dec_0082b983) 0x801001e8#64 a.toBitVec
      (by simp [Kernel.set]) (by decide) (by decide) (by decide)
      (w0 1 (by decide))) (fun t8 g8 => ?_)
  refine go' hG g8 (ours 55 (by omega) (by omega)) h.good
    (i_ld g8 mid.code (by decide) 20#5 5#5 16#12 (W 55 dec_0102ba03) 0x801001f0#64 b.toBitVec
      (by simp [Kernel.set]) (by decide) (by decide) (by decide)
      (w0 2 (by decide))) (fun t9 g9 => ?_)
  have act : actOf kk a b = decideCall u (callIn n.p) := by
    have d := program_decides u n.p hp (by omega)
    rw [eq, ← out_eq (encode u n.p), decode_out] at d
    exact d
  rw [← act] at next
  refine table hG ha good bl (mid.move fit (c' := { c with s := t9 }) g9 ?_ (Keeps_.refl _) h.disk
    h.out h.round) fit (k := kk) (a := a) (b := b) ?_ ?_ ?_ fine next
  all_goals simp [Kernel.set]

set_option maxHeartbeats 2000000 in
/-- from the trap to the next turn of the loop, or to the end -/
theorem after_trap {S : Type} {ad : Adapter (List UInt64) S} (ha : ∀ r y, ad.answer r y = answerP r y)
    (good : v.Good) (bl : blocks = u.blocks) (fit : Fits image u) (nano : NanoDoes image)
    (z : St) (c : Mc) (t : Trapped u z) (disk : ∀ b, ¬ may u.write b → c.disk b = d0 b)
    (p : List UInt64) (hp : p.length = 50) (input : Holds z 0x80100000 (encode u p))
    (even : (p.getD 0 0).toNat % 2 = 0) (w : List UInt8) (wlen : w.length = 65536)
    (win : Holds z 0x80400000 w)
    (next : ∀ c', Reached u d0 z c' (if xval z.regs 10 = 8#64
      then perform ad v (c.round - 1) ⟨p, w, c.disk, c.out, false⟩ (decideCall u (callIn p))
      else ⟨p, w, c.disk, c.out, true⟩) c.round (if xval z.regs 10 = 8#64 then 117 else 119) →
      G c') : G { c with s := z } := by
  obtain ⟨a, r, cfg, mpp, kept⟩ := t.rep
  have loaded : Code_ z.mem := t.loaded
  have ours : ∀ k, 28 ≤ k → k < 33 → Ours k := fun k a b => by unfold Ours; omega
  have h0 : At_ z z 27 (xval z.regs) z.mem :=
    ⟨t.here.1, t.own, fun _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  have dk : ∀ b, ¬ may u.write b → ({ c with s := z } : Mc).disk b = d0 b := disk
  obtain ⟨s1, st1, h1, kn1⟩ := i_auipc h0 loaded (by decide) 6#5 0#20 (W 27 dec_00000317) (ip 27)
    (by decide +kernel)
  have n27 : ip 27 ≠ image.blkInit ∧ ip 27 ≠ image.blkIo ∧ ip 27 ≠ image.putn ∧
      ip 27 ≠ image.run ∧ ip 27 ≠ image.panic := by decide +kernel
  have q27 : ip 27 ≠ image.stop ∧ ip 27 ≠ image.killed := by decide +kernel
  refine adv' hG (c := { c with s := z }) h0.own h0.here st1 n27 q27 (fun _ => t) dk ?_ (kn := fun _ => kn1)
  refine go' hG h1 (ours 28 (by omega) (by omega)) dk
    (i_addi h1 loaded (by decide) 6#5 6#5 376#12 (W 28 dec_17830313) at_panic
      (by simp [Kernel.set]; decide +kernel)) (fun s2 h2 => ?_)
  /- csrw mtvec, then csrw mstatus -/
  have same2 := h2.same
  obtain ⟨m2, mh2⟩ := h2.own.mach
  obtain ⟨s3, st3, a3, tv⟩ := step_mtvec h2.own (h2.at_ loaded (W 29 dec_30531073))
    at_panic (fun uu mm mh e old => by
      have v6 : xval uu.regs (6#5 : BitVec 5).toFin = at_panic := by
        show xval uu.regs 6 = _
        rw [e, next_x, h2.x]; simp [Kernel.set]
      have := exec_csrw_mtvec mh 6#5 (by rw [v6]; decide +kernel) old
      rwa [v6] at this)
    ⟨_, (same2 .mtvec (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      r.1.mtvec⟩
    (rdy_mtvec 6#5 (v := at_panic) (by rw [h2.x]; simp [Kernel.set]) (by decide +kernel)
    ⟨_, (same2 .mtvec (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.1.mtvec⟩)
  have n29 := ours_ne (ours 29 (by omega) (by omega))
  have q29 : ip 29 ≠ image.stop ∧ ip 29 ≠ image.killed := by decide +kernel
  refine adv' hG (c := { c with s := s2 }) h2.own h2.here st3
    ⟨n29.1, n29.2.1, n29.2.2.1, n29.2.2.2.1, n29.2.2.2.2.1⟩ q29
    (not_back h2.here n29.2.2.2.2.2) dk ?_
  have here3 : s3.regs.get? .PC = some (ip 30) := a3.pc.trans (by rw [pc_plus 29 (by decide)])
  have mem3 : s3.mem = z.mem := a3.mem.trans h2.mem
  have same3 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s3.regs.get? q = z.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a3.frame q c1 c2 c3 c4 c5 c6).trans (h2.same q c1 c2 c3 c4 c5)
  have ms3 : Mach s3 a.m := by
    obtain ⟨m3, mh3⟩ := a3.own.mach
    have e := (same3 .mstatus (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.1.mach.mstatus
    rw [mh3.mstatus] at e
    exact Option.some.inj e ▸ mh3
  obtain ⟨s4, st4, a4, ms⟩ := step_mstatus a3.own
    (atk a3.own (fun q hq => by rw [mem3]; exact loaded q hq) 30 here3 0x30001073#32
      (by decide +kernel) _ dec_30001073 rfl (by decide)) ms3
  have n30 := ours_ne (ours 30 (by omega) (by omega))
  have q30 : ip 30 ≠ image.stop ∧ ip 30 ≠ image.killed := by decide +kernel
  refine adv' hG (c := { c with s := s3 }) a3.own here3 st4
    ⟨n30.1, n30.2.1, n30.2.2.1, n30.2.2.2.1, n30.2.2.2.2.1⟩ q30
    (not_back here3 n30.2.2.2.2.2) dk ?_
  have here4 : s4.regs.get? .PC = some (ip 31) := a4.pc.trans (by rw [pc_plus 30 (by decide)])
  have mem4 : s4.mem = z.mem := a4.mem.trans mem3
  have keep4 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → q ≠ .mstatus → s4.regs.get? q = z.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 c7 =>
      (a4.frame q c1 c2 c3 c4 c5 c7).trans (same3 q c1 c2 c3 c4 c5 c6)
  have am : a.m &&& keptMask = 0x0000000A00000000#64 := kept
  rw [am] at ms
  have base : Base_ s4 := by
    refine ⟨a4.own, ?_⟩
    obtain ⟨m4, mh4⟩ := a4.own.mach
    have me : m4 = 0x0000000A00000000#64 :=
      Option.some.inj (mh4.mstatus.symm.trans ms)
    subst me
    have k := fun q (x : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
        q ≠ .minstret_increment ∧ q ≠ .mtvec ∧ q ≠ .mstatus) v (e : z.regs.get? q = v) =>
      (keep4 q x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2).trans e
    have tv4 : s4.regs.get? .mtvec = some at_panic :=
      (a4.frame .mtvec (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans tv
    obtain ⟨count, hcount⟩ := mh4.minstret
    refine ⟨{ a with pc := ip 31, x := xval s4.regs, mem := s4.mem, m := 0x0000000A00000000#64,
                     mtvec := at_panic, minstret := count },
      ⟨{ rest := fun q kq => k q ⟨kq.not_x, (kq.ne .PC (by decide)), (kq.ne .nextPC (by decide)), (kq.ne .minstret (by decide)), (kq.ne .minstret_increment (by decide)), (kq.ne .mtvec (by decide)), (kq.ne .mstatus (by decide))⟩ _ (r.1.rest q kq)
         mach := mh4, x := fun _ => rfl, mem := rfl
         mscratch := k _ (by decide) _ r.1.mscratch
         mtvec := tv4
         medeleg := k _ (by decide) _ r.1.medeleg
         mideleg := k _ (by decide) _ r.1.mideleg
         satp := k _ (by decide) _ r.1.satp
         senvcfg := k _ (by decide) _ r.1.senvcfg
         mepc := k _ (by decide) _ r.1.mepc
         mcause := k _ (by decide) _ r.1.mcause
         mtval := k _ (by decide) _ r.1.mtval
         mtime := k _ (by decide) _ r.1.mtime
         mtimecmp := k _ (by decide) _ r.1.mtimecmp
         cfg := k _ (by decide) _ r.1.cfg
         pa := k _ (by decide) _ r.1.pa
         menvcfg := k _ (by decide) _ r.1.menvcfg
         tlb := k _ (by decide) _ r.1.tlb
         mip := k _ (by decide) _ r.1.mip
         mie := k _ (by decide) _ r.1.mie
         mcounteren := k _ (by decide) _ r.1.mcounteren
         minstret := hcount
         nextPC := a4.own.npc }, here4⟩, cfg, rfl⟩
  /- up to here, only what the round writes has changed -/
  have back : ∀ q, q ∉ roundWrites → s4.regs.get? q = z.regs.get? q := fun q kq =>
    keep4 q (fun e => kq (List.mem_append_left _ e)) (fun e => kq (e ▸ by decide))
      (fun e => kq (e ▸ by decide)) (fun e => kq (e ▸ by decide)) (fun e => kq (e ▸ by decide))
      (fun e => kq (e ▸ by decide)) (fun e => kq (e ▸ by decide))
  replace next := fun c' (r : Reached u d0 s4 c' _ c.round _) => next c'
    { r with
      kept := fun q kq => (r.kept q kq).trans (back q kq)
      phase := r.phase.imp id fun e => ⟨e.1, { e.2 with
        kept := fun q kq => (e.2.kept q kq).trans (back q kq) }⟩ }
  have x4 : ∀ j, xval s4.regs j = Kernel.set (Kernel.set (xval z.regs) 6 (ip 27)) 6 at_panic j :=
    fun j => by
      rw [a4.x, a3.x, h2.x]
      rfl
  have h4 : At_ s4 s4 31 (xval s4.regs) z.mem :=
    ⟨here4, a4.own, fun _ => rfl, mem4, fun _ _ _ _ _ _ => rfl⟩
  have x8 : xval s4.regs 8 = at_P := by
    rw [x4]
    simp [Kernel.set, t.s0]
  have ram : Ram z.mem := t.ram
  have y0 : xval s4.regs (0#5).toFin = 0#64 := rfl
  refine go' hG (c := { c with s := s4 }) h4 (ours 31 (by omega) (by omega)) dk
    (i_addi h4 loaded (by decide) 5#5 0#5 8#12 (W 31 dec_00800293) 8#64
      (by rw [y0]; decide +kernel)) (fun s5 h5 => ?_)
  have z0 : Kernel.set (xval s4.regs) (5#5).toFin 8#64 (0 : Fin 32) = 0#64 := rfl
  have mid : ∀ (s : St) (k : Nat) (y : Fin 32 → BitVec 64), At_ s4 s k y z.mem → y 8 = at_P →
      Mid u d0 s4 { c with s := s } k y z.mem ⟨p, w, c.disk, c.out, c.round⟩ := fun s k y at_ e =>
    { at_ := at_, base := base, s0 := e, code := loaded, plen := hp, input := input, even := even,
      wlen := wlen, win := win, ram := ram, disk := rfl, safe := disk, out := rfl, round := rfl }
  have s8 : Kernel.set (xval s4.regs) (5#5).toFin 8#64 8 = at_P := by simp [Kernel.set, x8]
  have cause : Kernel.set (xval s4.regs) (5#5).toFin 8#64 10 = xval z.regs 10 := by
    simp [Kernel.set, x4]
  by_cases call : xval z.regs 10 = 8#64
  · refine go' hG h5 (ours 32 (by omega) (by omega)) dk
      (i_untaken h5 loaded (by decide) 10#5 5#5 348#13 .BNE (W 32 dec_14551e63)
        (by decide +kernel) (by
          show (_ != _) = false
          rw [show (10#5 : BitVec 5).toFin = (10 : Fin 32) from rfl, cause, call]
          simp [Kernel.set])) (fun s6 h6 => ?_)
    simp only [if_pos call] at next
    exact decide_ hG ha good bl (mid s6 33 _ h6 s8) fit nano next
  · refine go' hG h5 (ours 32 (by omega) (by omega)) dk
      (i_taken h5 loaded 10#5 5#5 348#13 .BNE (W 32 dec_14551e63) 119 (by decide +kernel)
        (by decide +kernel) (by
          show (_ != _) = true
          rw [bne_iff_ne]
          intro e; apply call
          rw [← cause]
          simpa [Kernel.set] using e)) (fun s6 h6 => ?_)
    simp only [if_neg call] at next
    have m6 := mid s6 119 _ h6 s8
    exact next _
      { kept := fun r kr => h6.kept r kr, mstatus := h6.status base, rlen := hp, regs := fun i hi => by
          show s6.mem[_]? = _
          rw [h6.mem]; exact input i hi
        wlen := wlen, window := fun i hi => by
          show s6.mem[_]? = _
          rw [h6.mem]; exact win i hi
        disk := rfl, out := rfl, round := rfl
        phase := .inr ⟨rfl, ⟨fun r kr => h6.kept r kr, h6.status base, disk, .inr rfl, s4, _, z.mem, h6, loaded, s8, ram⟩⟩ }

end

end Restricted.Kernel
