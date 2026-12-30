/-! ### The record that reads from a disk
Before each read the firmware is asked again what the device can do (`again` in `Reply`: whatever it answers). Only if it names the same place as at the start, ReadBlocks is called. -/
def loadCode : List Ins := [.cmpi 2 65537, .jcc atLeast stop, .ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .st 11 176 2, .st 11 224 8, .st 11 232 1, .shl 8 3, .num 3 HANDLES, .add 3 8]
def askCode : List Ins := List.flatten [[.ld 1 3 0], Code.real 2 BLOCKS, Code.real 8 (V + 240), [.ld 0 11 4248], [.adr 15 216, .ld 14 11 32, .jr 14]]
def code216 : List Ins := List.flatten [vars, [.cmpi 0 0, .jcc equal 218]]
def code217 : List Ins := [.num 3 (Code.W + 0x1200010), .ld 0 3 0, .num 1 4294967297, .add 0 1, .st 3 0 0, .jmp loop]
def code218 : List Ins := [.ld 0 11 224, .shl 0 5, .num 3 DEV, .add 3 0]
def sameCode : List Ins := List.flatten [[.ld 0 11 240, .ld 1 3 0, .cmp 0 1, .jcc unequal 217, .ld 9 11 176, .ld 8 11 232, .ld 2 3 8], Code.real 10 BUF, [.ld 0 3 16], [.adr 15 207, .ld 14 11 32, .jr 14]]
def code207 : List Ins := List.flatten [vars, [.cmpi 0 0, .jcc equal 208, .num 3 (Code.W + 0x1200010), .ld 0 3 0, .lea 0 0 1, .st 3 0 0, .jmp loop]]
def code208 : List Ins := [.num 12 BUF, .num 13 (Code.W + 0x1320000), .ld 14 11 176, .adr 10 loop, .jmp move]
theorem at_load : behind load = loadCode ++ (askCode ++ ((behind load).drop loadCode.length).drop askCode.length) := by decide +kernel
theorem at_216 : behind 216 = (code216 ++ [.lab 217]) ++ behind 217 := by decide +kernel
theorem at_217 : behind 217 = code217 ++ (behind 217).drop code217.length := by decide +kernel
theorem at_218 : behind 218 = code218 ++ (sameCode ++ ((behind 218).drop code218.length).drop sameCode.length) := by decide +kernel
theorem at_207 : behind 207 = code207 ++ (behind 207).drop code207.length := by decide +kernel
theorem at_208 : behind 208 = code208 ++ (behind 208).drop code208.length := by decide +kernel
/-- cell 2 gets `d` more -/
theorem more_failed {s r p c' c''} (T : At F P s r p c') (d : UInt64) (n : Nat) (h : d.toNat = n) (m : c''.mem = write c'.mem 2183135248 (word (ld8 c'.mem 2183135248 + d))) : At F P { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + n) % 2 ^ 64) } r p c'' := by
  have q := slice_W T (CELLS + 16) 8 (by decide); simp only [CELLS] at q; nums at q
  refine T.move (CELLS + 8 * 2) _ (by simp [eight, CELLS, Base.size]) ?_
  have e : ld8 c'.mem 2183135248 = UInt64.ofNat (nat8 (slice s.mem 18874384 8)) := by unfold ld8; rw [← q]
  rw [m, e, eight_eq _ (Nat.mod_lt _ (by decide))]
  refine congrArg (fun z => write c'.mem 2183135248 (word z)) (UInt64.toNat_inj.1 ?_)
  simp [UInt64.toNat_add, CELLS, h]
/-- **a disk is read**: the bytes come, or it fails, or the disk was taken out or changed; `gone`: this may be at any time. In no other case ReadBlocks is called -/
theorem load_ok (A' : F.Apart) {s r p c sc t} (G : Got F P s r p c) (hs : ¬(nat4 (r.take 16) 8 ≤ 65536 ∧ nat4 (r.take 16) 0 < F.devs) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (gone : nat4 (r.take 16) 8 ≤ 65536 ∧ nat4 (r.take 16) 0 < F.devs → ∀ c', At F P { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + 4294967297) % 2 ^ 64) } (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩)
    (k : nat4 (r.take 16) 8 ≤ 65536 ∧ nat4 (r.take 16) 0 < F.devs → ∀ c', At F P (match F.read (nat4 (r.take 16) 0) (nat4 (r.take 16) 4) (nat4 (r.take 16) 8) with
      | none => { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + 1) % 2 ^ 64) } | some l => { s with mem := write s.mem SEC l }) (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind load, c, sc, t⟩ := by
  obtain ⟨T, -, a, b, n, -, -, o⟩ := G; have V' := T.home.voice
  replace o : c.reg 11 = 2299527168 := by rw [o]; decide
  have la := nat4_lt (r.take 16) 0; have lb := nat4_lt (r.take 16) 4; have ln := nat4_lt (r.take 16) 8
  generalize nat4 (r.take 16) 0 = A at *; generalize nat4 (r.take 16) 4 = B at *; generalize nat4 (r.take 16) 8 = N at *
  have few := T.home.few
  have h136 := T.home.devs; nums at h136
  have dn : (UInt64.ofNat F.devs).toNat = F.devs := by simp; omega
  rw [at_load]; apply does; unfold loadCode; walk [o, h136]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a, n, UInt64.reduceToNat, dn]
  refine ⟨fun q => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun h1 => ⟨fun q => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun h2 => ?_⟩⟩
  generalize hm : write (write (write c.mem 2299527344 (word (c.reg 2))) 2299527392 (word (c.reg 8))) 2299527400 (word (c.reg 1)) = m1
  have w8 : ∀ x : UInt64, (word x).length = 8 := word_len
  have out : ∀ i, i < 2299527344 ∨ 2299527408 ≤ i ∨ (2299527352 ≤ i ∧ i < 2299527392) → m1 i = c.mem i := fun i hi => by
    rw [← hm, write_off _ _ _ _ (by rw [w8]; omega), write_off _ _ _ _ (by rw [w8]; omega), write_off _ _ _ _ (by rw [w8]; omega)]
  have m176 : ld8 m1 2299527344 = c.reg 2 := by rw [← hm, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega)]; exact ld_same ..
  have m224 : ld8 m1 2299527392 = c.reg 8 := by rw [← hm, ld_other' _ _ _ _ (by omega)]; exact ld_same ..
  have m232 : ld8 m1 2299527400 = c.reg 1 := by rw [← hm]; exact ld_same ..
  have T1 : At F P s (r.drop 16) (p + 16) ⟨c.reg, none, m1⟩ := T.other (c' := ⟨c.reg, none, m1⟩) (fun i hi => out i (by
    unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega))
  have v1 := T1.home.voice; have h16 := v1.add; have h32 := v1.gate; have hh := T1.home.handles A h2; have ho := T1.home.asks; have hb := T1.home.name
  have e3 : ((2299592704 : UInt64) + c.reg 8 <<< 3).toNat = 2299592704 + 8 * A := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  nums at h16 h32 hh ho hb
  generalize hz : (2299592704 : UInt64) + c.reg 8 <<< 3 = z at *
  apply does; unfold askCode; walk [o, e3, h16, h32, hh, ho]
  refine ⟨fun _ => ?_, by omega⟩
  have no : F.fn 152 ≠ F.fn 96 := fun e => A'.1 (by rw [← e]; simp)
  have r2 : (2147493888 : UInt64) + F.add = F.real BLOCKS := by unfold Firm.real; nums; rfl
  have r8 : (2299527408 : UInt64) + F.add = F.real (V + 240) := by unfold Firm.real; nums; rfl
  have r1 : F.w8 (F.list + 8 * UInt64.ofNat A) = F.w8 (F.list + UInt64.ofNat (8 * A)) := by rw [UInt64.ofNat_mul]; rfl
  refine call 216 rfl rfl (by decide +kernel) no (.open' A (V + 240) rfl h2 r1 r2 hb r8 (by decide)) fun c' s' R0 => ?_
  obtain ⟨m, e⟩ := R0.again A rfl h2 r1 r2 hb r8
  subst e; unfold But at m; nums at m
  have T2 : At F P s (r.drop 16) (p + 16) c' := T1.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega)
  replace gone := gone (by omega); replace k := k (by omega)
  have g176 : ld8 c'.mem 2299527344 = c.reg 2 := by rw [← m176]; exact ld_congr fun i i1 i2 => m i (by omega)
  have g224 : ld8 c'.mem 2299527392 = c.reg 8 := by rw [← m224]; exact ld_congr fun i i1 i2 => m i (by omega)
  have g232 : ld8 c'.mem 2299527400 = c.reg 1 := by rw [← m232]; exact ld_congr fun i i1 i2 => m i (by omega)
  have away : ∀ q x, Leads F P Good Q ⟨behind 217, ⟨q, x, c'.mem⟩, s', t⟩ := fun q x => by
    rw [at_217]; apply does; unfold code217; walk []
    exact ⟨by decide +kernel, gone _ (more_failed T2 4294967297 _ rfl rfl)⟩
  rw [at_216]; apply does; unfold code216; walk []
  refine ⟨fun _ => ⟨by decide +kernel, ?_⟩, fun _ => away _ _⟩
  obtain ⟨d1, d2, d3⟩ := T2.home.dev A h2; have v1 := T2.home.voice; have h16 := v1.add; have h32 := v1.gate
  have e5 : ((2299658240 : UInt64) + c.reg 8 <<< 5).toNat = 2299658240 + 32 * A := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  nums at d1 d2 d3 h16 h32
  rw [at_218]; apply does; unfold code218; walk [g224]
  generalize hy : (2299658240 : UInt64) + c.reg 8 <<< 5 = y at *
  have y8 := add_nat e5 8 (by simp; omega); have y16 := add_nat e5 16 (by simp; omega); simp only [UInt64.reduceToNat] at y8 y16
  apply does; unfold sameCode; walk [e5, y8, y16, h16, h32, d1, d3, g176, g232]
  refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, by omega⟩, by omega⟩, fun _ => ⟨by decide +kernel, away _ _⟩⟩, by omega⟩
  have no : F.reads A ≠ F.fn 96 := fun e => A'.2 A h2 e.symm
  have r10 : (2298478592 : UInt64) + F.add = F.real BUF := by unfold Firm.real; nums; rfl
  refine call 207 rfl rfl (by decide +kernel) no (.read A N BUF h2 rfl rfl d2 (ofNat_nat _ _ n) (by omega) r10 (by unfold canWrite; nums; omega)) fun c3 s2 R0 => ?_
  obtain ⟨m, e, R⟩ := R0.read A N BUF h2 rfl rfl d2 (ofNat_nat _ _ n) (by omega) r10 (by unfold canWrite; nums; omega)
  subst e
  change (match F.read A (c.reg 1).toNat N with | none => _ | some l => _) at R; rw [b] at R
  unfold But at m; nums at m
  have T3 : At F P s (r.drop 16) (p + 16) c3 := T2.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega)
  have h176' : ld8 c3.mem 2299527344 = c.reg 2 := by rw [← g176]; exact ld_congr fun i i1 i2 => m i (by omega)
  rw [at_207]; apply does; unfold code207
  cases e : F.read A B N with
  | none =>
    rw [e] at R k; simp only at R
    walk [R]
    exact ⟨by decide +kernel, k _ (more_failed T3 1 _ rfl rfl)⟩
  | some l =>
    rw [e] at R k; obtain ⟨r0, ll, sl⟩ := R
    walk [r0]
    refine ⟨by decide +kernel, ?_⟩
    rw [at_208]; apply does; unfold code208; walk [h176']
    refine ⟨by decide +kernel, move_ok (L := loop) N BUF (Code.W + SEC) rfl (by decide +kernel) (by nums; rfl) (by simp only [SEC]; nums; rfl) n (.inr (by nums; omega)) (by unfold canWrite; simp only [SEC]; nums; omega) (by simp only [SEC]; nums; omega) fun c'' _ m' => k c'' (T3.move SEC l (by simp only [SEC, Base.size]; omega) ?_)⟩
    rw [m']; show write c3.mem _ (slice c3.mem _ _) = _; rw [sl]
