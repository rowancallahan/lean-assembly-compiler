-- SPDX-License-Identifier: GPL-2.0-only
import CarryRounds
/-! # rounds.lean: the first input, and the theorem -/
namespace Carry
open Code Base Asm Files
variable {E : Env} {data : List UInt8} {n : Nat} {op : Op} {Good : List Order → Prop} {Q : World → Prop}
/-- **an operation, as it is to be carried out**: the numbers at `V` and the content (`Home`), and at `NAMES` how many names the path has, and the names, for `rename` the new one behind them -/
structure Given (E : Env) (n : Nat) (op : Op) (m : Mem) : Prop where
  home : Home E op.data op.code m
  count : E.count = n
  many : m 2190475264 = UInt8.ofNat op.path.length
  names : slice m 2190475265 op.names.length = op.names
theorem Given.write {m a l} (h : Given E n op m) (s : Sent n op) (d : 2166358016 ≤ a ∧ a + l.length ≤ 2187329536) : Given E n op (Base.write m a l) := by
  have := names_low s
  exact ⟨h.home.write (.inl ⟨d.1, by omega⟩), h.count, by rw [write_off _ _ _ _ (by omega)]; exact h.many, by rw [slice_other _ _ _ _ _ (by omega)]; exact h.names⟩
/-- 8 bytes in the middle of a slice -/
theorem slice_set {m : Mem} {a k i : Nat} {L w : List UInt8} (h : slice m a k = L) (hw : w.length = 8) (hi : i + 8 ≤ k) : slice (write m (a + i) w) a k = L.take i ++ w ++ L.drop (i + 8) := by
  subst h; rw [slice_take _ _ _ _ (by omega), slice_drop _ _ _ _ hi]
  have e : slice (Base.write m (a + i) w) a k = slice (Base.write m (a + i) w) a i ++ (slice (Base.write m (a + i) w) (a + i) 8 ++ slice (Base.write m (a + i) w) (a + (i + 8)) (k - (i + 8))) := by
    rw [show a + (i + 8) = a + i + 8 by omega, ← slice_append, ← slice_append]; congr 1; omega
  have t := slice_write m (a + i) w; rw [hw] at t
  rw [e, t, slice_other _ _ _ _ _ (by omega), slice_other _ _ _ _ _ (by omega), List.append_assoc]
def zeroCode : List Ins := [.st 7 0 0, .lea 7 7 8, .cmp 7 2, .jcc below 20]
theorem at_code : behind Rounds.begin = [.num 3 Rounds.V, .num 7 Rounds.INPUT, .num 2 (Rounds.INPUT + 256), .num 0 0, .lab 20] ++ behind 20 := by decide +kernel
theorem at_20 : behind 20 = zeroCode ++ (behind 20).drop 4 := by decide +kernel
theorem zero_ok {o f k} (j : Nat) : ∀ {c : Cpu}, Given E n op c.mem → Sent n op → j < 32 → c.reg 3 = 2196766720 → c.reg 0 = 0 → c.reg 2 = 2185232640 → (c.reg 7).toNat = 2185232384 + (248 - 8 * j) → slice c.mem 2185232384 (248 - 8 * j) = List.replicate (248 - 8 * j) 0 →
    (∀ c' : Cpu, Given E n op c'.mem → c'.reg 3 = 2196766720 → slice c'.mem 2185232384 256 = List.replicate 256 0 → Leads E Good Q ⟨(behind 20).drop 4, c', o, f, k⟩) → Leads E Good Q ⟨behind 20, c, o, f, k⟩ := by
  induction j with
  | zero =>
    intro c G s hj h3 h0 h2 h7 z go
    have h7 : (c.reg 7).toNat = 2185232632 := h7
    have e : c.reg 7 + 8 = 2185232640 := by apply UInt64.toNat_inj.1; rw [UInt64.toNat_add, h7]; rfl
    rw [at_20]; apply does; unfold zeroCode; steps [h7, h0, h2, e]
    refine go _ (G.write s ⟨by omega, by rw [word_len]; omega⟩) (by simpa using h3) ?_
    have := slice_write c.mem 2185232632 (word 0); rw [word_len] at this
    show slice (Base.write c.mem 2185232632 (word 0)) 2185232384 (248 + 8) = _
    rw [slice_append, this, slice_other _ _ _ _ _ (by omega), z]; rfl
  | succ j ih =>
    intro c G s hj h3 h0 h2 h7 z go
    have a1 : 2181038080 ≤ 2185232384 + (248 - 8 * (j + 1)) := by omega
    have a2 : 2185232384 + (248 - 8 * (j + 1)) ≤ 2197815288 := by omega
    have e := add_nat h7 8 (by simp; omega)
    have lt : c.reg 7 + 8 < 2185232640 := by rw [UInt64.lt_iff_toNat_lt, e]; simp only [UInt64.reduceToNat]; omega
    rw [at_20]; apply does; unfold zeroCode; steps [h7, h0, h2, a1, a2, lt]
    refine ⟨by decide +kernel, ih (G.write s ⟨by omega, by rw [word_len]; omega⟩) s (by omega) (by simpa using h3) (by simpa using h0) (by simpa using h2) (by simp only [reduceIte]; rw [e]; simp only [UInt64.reduceToNat]; omega) ?_ go⟩
    have := slice_write c.mem (2185232384 + (248 - 8 * (j + 1))) (word 0); rw [word_len] at this
    simp only
    rw [show 248 - 8 * j = (248 - 8 * (j + 1)) + 8 by omega, slice_append, this, slice_other _ _ _ _ _ (by omega), z, show word 0 = List.replicate 8 0 from rfl, List.replicate_append_replicate]
def blockCode : List Ins := [.num 7 Rounds.INPUT, .ld 0 3 8, .mov 1 0, .shr 1 32, .cmpi 1 0, .jcc unequal Rounds.long, .shl 0 32, .st 7 0 0]
def longCode' : List Ins := [.ld 0 3 16, .mov 1 0, .shr 1 32, .cmpi 1 0, .jcc unequal Rounds.long, .num 6 Rounds.NAMES, .ldb 9 6 0, .mov 1 9, .shl 1 32, .or 1 0, .st 7 8 1]
def opCode : List Ins := [.ld 10 3 104, .mov 0 10, .shl 0 32, .st 7 184 0]
def manyCode : List Ins := [.num 1 11, .mul 1 9, .cmpi 10 3, .jcc unequal 21, .lea 1 1 11, .lab 21]
theorem at_20' : (behind 20).drop 4 = blockCode ++ (longCode' ++ (opCode ++ (manyCode ++ behind 21))) := by decide +kernel
theorem at_21 : behind 21 = [.lea 6 6 1, .lea 7 7 256, .adr 15 22, .jmp Rounds.copy] ++ (behind 21).drop 4 := by decide +kernel
theorem at_22 : behind 22 = [.mov 12 7, .lab Rounds.round] ++ behind Rounds.round := by decide +kernel
theorem high_zero {a : Nat} (h : a < 2 ^ 32) : UInt64.ofNat a >>> 32 = 0 := by
  apply UInt64.toNat_inj.1; rw [high_nat]; simp only [UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
theorem word_two {x : UInt64} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : x.toNat = a + 4294967296 * b) : word x = num 4 a ++ num 4 b := by
  rw [word_bytes _ _ h]; simp only [Files.num, Nat.div_div_eq_div_mul, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp only [UInt8.toNat_ofNat', Nat.toUInt8] <;> omega
theorem shl_nat {a : Nat} (h : a < 2 ^ 32) : (UInt64.ofNat a <<< 32).toNat = 4294967296 * a := by
  rw [UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow, UInt64.toNat_ofNat']; omega
theorem or_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ((UInt64.ofNat b <<< 32) ||| UInt64.ofNat a).toNat = a + 4294967296 * b := by
  rw [UInt64.toNat_or, shl_nat hb, show (4294967296 : Nat) * b = 2 ^ 32 * b from rfl, ← Nat.two_pow_add_eq_or_of_lt (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
/-- the first input -/
theorem first_input (s : Sent n op) : ((List.replicate 256 (0 : UInt8)).take 0 ++ (num 4 0 ++ num 4 n) ++ (List.replicate 256 0).drop 8 |> fun L => (L.take 8 ++ (num 4 op.data.length ++ num 4 op.path.length) ++ L.drop 16) |> fun L => (L.take 184 ++ (num 4 0 ++ num 4 op.code) ++ L.drop 192)) ++ op.names = begin' n op := by
  rw [(begin_st s).eq]; unfold bytesOf; simp only [List.flatMap_nil, List.append_nil]; congr 1; unfold zeroth
  generalize op.data.length = a; generalize op.path.length = b; generalize op.code = d
  simp [Files.num, List.replicate, List.range, List.range.loop]
/-- **the beginning**: the first input is that of `begin'` -/
theorem begin_ok {c o f k} (G : Given E n op c.mem) (s : Sent n op) (go : ∀ c' : Cpu, Home E op.data op.code c'.mem → (c'.reg 12).toNat = 2185232640 + op.names.length → slice c'.mem 2185232384 (256 + op.names.length) = begin' n op → Leads E Good Q ⟨behind Rounds.round, c', o, f, k⟩) :
    Leads E Good Q ⟨behind Rounds.begin, c, o, f, k⟩ := by
  have nl := names_low s; have few := s.few; have dl := s.data; have rg := s.range
  have c32 : op.code < 2 ^ 32 := by have := code_lt op; omega
  rw [at_code]; apply does; steps []
  refine zero_ok 31 (n := n) (op := op) (by exact G) s (by decide) (by simp) (by simp) (by simp) (by simp) (by simp [slice]) fun c1 G1 h3 z => ?_
  rw [at_20']
  have a1 := G1.home.count; rw [G1.count] at a1; have h1 := high_zero rg
  apply does; unfold blockCode; steps [h3, a1, h1]
  have w1 := word_two (x := UInt64.ofNat n <<< 32) (a := 0) (b := n) (by decide) rg (by rw [shl_nat rg]; omega)
  have G2 := G1.write (a := 2185232384) (l := word (UInt64.ofNat n <<< 32)) s ⟨by omega, by rw [word_len]; omega⟩
  have z2 := slice_set (i := 0) z (word_len (UInt64.ofNat n <<< 32)) (by decide); rw [w1] at z2 G2
  generalize hm : write c1.mem 2185232384 (word (UInt64.ofNat n <<< 32)) = m2
  rw [← w1] at z2 G2; simp only [Nat.add_zero] at z2; rw [hm] at z2 G2; rw [w1] at z2
  have a2 := G2.home.long; have h2 := high_zero dl; have mn := G2.many
  have mn' : (UInt8.ofNat op.path.length).toUInt64 = UInt64.ofNat op.path.length := by apply UInt64.toNat_inj.1; simp; omega
  apply does; unfold longCode'; steps [h3, a2, h2, mn, mn']
  have p32 : op.path.length < 2 ^ 32 := by omega
  have w3 := word_two (x := (UInt64.ofNat op.path.length <<< 32) ||| UInt64.ofNat op.data.length) dl p32 (or_nat dl p32)
  have G3 := G2.write (a := 2185232392) (l := word ((UInt64.ofNat op.path.length <<< 32) ||| UInt64.ofNat op.data.length)) s ⟨by omega, by rw [word_len]; omega⟩
  have z3 := slice_set (i := 8) z2 (word_len ((UInt64.ofNat op.path.length <<< 32) ||| UInt64.ofNat op.data.length)) (by decide)
  generalize hm3 : write m2 2185232392 (word ((UInt64.ofNat op.path.length <<< 32) ||| UInt64.ofNat op.data.length)) = m3 at G3 ⊢
  rw [show 2185232384 + 8 = 2185232392 from rfl, hm3, w3] at z3
  have a3 := G3.home.op
  apply does; unfold opCode; steps [h3, a3]
  have w4 := word_two (x := UInt64.ofNat op.code <<< 32) (a := 0) (b := op.code) (by decide) c32 (by rw [shl_nat c32]; omega)
  have G4 := G3.write (a := 2185232568) (l := word (UInt64.ofNat op.code <<< 32)) s ⟨by omega, by rw [word_len]; omega⟩
  have z4 := slice_set (i := 184) z3 (word_len (UInt64.ofNat op.code <<< 32)) (by decide)
  generalize hm4 : write m3 2185232568 (word (UInt64.ofNat op.code <<< 32)) = m4 at G4 ⊢
  rw [show 2185232384 + 184 = 2185232568 from rfl, hm4, w4] at z4
  -- how long the names are, and the copy
  have ln := s.length
  have tail : ∀ c' : Cpu, c'.mem = m4 → c'.reg 6 = 2190475264 → c'.reg 7 = 2185232384 → (c'.reg 1).toNat = op.names.length → Leads E Good Q ⟨behind 21, c', o, f, k⟩ := by
    intro c' m g6 g7 g1
    rw [at_21]; apply does; steps [g6, g7]
    refine ⟨by decide +kernel, copy_ok (n := op.names.length) (x := 2190475265) (y := 2185232640) (L := 22) (by simp) (by decide +kernel) (by simp) (by simp) (by simpa using g1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) fun c2 like m2 r7 => ?_⟩
    simp only at m2; rw [m] at m2; rw [G4.names] at m2
    rw [at_22]; apply does; steps []
    refine go _ ?_ (by simpa using r7) ?_
    · simp only; rw [m2]; exact G4.home.write (.inl ⟨by omega, by omega⟩)
    · simp only; rw [m2, slice_append, slice_other _ _ _ _ _ (by omega), show 2185232384 + 256 = 2185232640 from rfl, slice_write, z4]; exact first_input s
  have mul : (11 * UInt64.ofNat op.path.length).toNat = 11 * op.path.length := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  have k3 : UInt64.ofNat op.code = 3 ↔ op.code = 3 := by rw [← UInt64.toNat_inj, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  apply does; unfold manyCode; steps [k3]
  refine ⟨fun y => ?_, fun y => ⟨by decide +kernel, ?_⟩⟩
  · rw [if_pos y] at ln
    exact tail _ rfl (by simp) (by simp) (by simp only [reduceIte]; rw [UInt64.toNat_add, mul, ln]; simp only [UInt64.reduceToNat]; omega)
  · rw [if_neg y] at ln
    exact tail _ rfl (by simp) (by simp) (by simp only [Nat.reduceEqDiff, reduceIte]; rw [mul, ln]; omega)
/-- **The machine code of the rounds does one operation as Lean's library says it.** It begins at `begin` with the operation (`Given`), on a workspace with the blocks `E.disk`; the nano program is one that gives what `Change.m` says, or gives up; the system answers as in `Reply`. Then, however many runs of the nano program are looked at:
- each write and each flush that it asks for is the next one of the orders of `change`, in their order (`Fine`); so what may be on the disk if everything stops is what `Stop` says of the beginning of these orders;
- it asks for nothing after an answer that is not 0, and for no block outside of the workspace;
- if it ends with 0, all orders of `change` are done; if with 1 to 6, nothing was written. -/
theorem carried (hD : Full E.disk) (s : Sent n op) (nr6 : op.code ≠ 6) (P : Follows E.prog Change.m) {c : Cpu} (G : Given E n op c.mem) (k : Nat) :
    Leads E (Fine fun os => change n E.disk op = .ok os) (Last E fun os => change n E.disk op = .ok os) ⟨behind Rounds.begin, c, [], false, k⟩ := by
  have nl := names_low s
  refine begin_ok G s fun c' H h12 sl => ?_
  refine rounds_ok (R := fun _ => False) (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h.elim) (x := begin' n op) k (fun j os e h => .inl (part_strikes P hD s nr6 h)) H h12 (by omega) (by omega) ?_
  rw [show 2185232640 + op.names.length - 2185232384 = 256 + op.names.length by omega]; exact sl
/-- **For `read` it asks for no write and no flush**, and either it ends with a reason, or it goes on at 48 with the content of the file that the tree has at this name -/
theorem reads {p : Path} (hD : Full E.disk) (s : Sent n (.read p)) (P : Follows E.prog Change.m) {c : Cpu} (G : Given E n (.read p) c.mem) (g : Good []) (q : ∀ w, Ended E w → w.cpu.reg 8 ≠ 0 → w.log = [] → ((w.cpu.reg 8).toNat ≤ 6 → w.failed = false) → Q w)
    (go : ∀ k x c', tree E.disk p = some (.file x) → Again E x 6 c' → Leads E Good Q ⟨behind 48, c', [], false, k⟩) (k : Nat) : Leads E Good Q ⟨behind Rounds.begin, c, [], false, k⟩ := by
  have nl := names_low s
  have none' : ∀ {L}, Fine (fun _ => False) L → L = [] := fun h => h.elim id fun ⟨_, h, _⟩ => h.elim
  refine begin_ok G s fun c' H h12 sl => ?_
  refine rounds_ok (T := fun _ => False) (R := fun x => tree E.disk p = some (.file x)) (fun L h => none' h ▸ g) (fun w ⟨e, z, y, f⟩ => q w e (fun r => (z r).1) (none' f) fun s => (y (fun r => (z r).1) s).2) go (x := begin' n (.read p)) k
    (fun j os e h => .inr (by obtain ⟨x, a, b, _, d⟩ := part_reads P hD s h; exact ⟨a, x, b, d⟩)) H h12 (by omega) (by omega) ?_
  rw [show 2185232640 + (Op.read p).names.length - 2185232384 = 256 + (Op.read p).names.length by omega]; exact sl
/-! ## The assumptions can be met -/
/-- for each operation there is a memory as it is wanted -/
theorem given_some (E : Env) (op : Op) (s : Sent n op) (hn : E.count = n) (h : op.data.length ≤ 2097152) (ft : E.said.length + 1 < 2 ^ 20) : ∃ m, Given E n op m := by
  have nl := names_low s; have rg := s.range
  let m0 : Mem := write (fun _ => 0) 2164260864 E.said
  let m1 := write (write (write m0 2188378112 op.data) 2190475264 [UInt8.ofNat op.path.length]) 2190475265 op.names
  let m2 := write (write (write (write m1 2196766720 (word (UInt64.ofNat E.first))) 2196766728 (word (UInt64.ofNat E.count))) 2196766736 (word (UInt64.ofNat op.data.length))) 2196766800 (word E.gate)
  let m3 := write (write (write (write m2 2196766808 (word E.nano)) 2196766816 (word E.stop)) 2196766824 (word (UInt64.ofNat op.code))) 2196766768 (word (UInt64.ofNat E.said.length))
  have low : ∀ i, i < 2196766720 → m3 i = m1 i := fun i hi => by
    simp only [m3, m2]; repeat rw [write_off _ _ _ _ (by rw [word_len]; omega)]
  refine ⟨m3, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_, ft, h, by omega⟩, hn, ?_, ?_⟩
  iterate 7 simp only [m3, m2]; simp [ld_same, ld_other']
  · rw [low _ (by omega)]; simp only [m1]; rw [write_off _ _ _ _ (by omega), write_off _ _ _ _ (by simp only [List.length_singleton]; omega)]; unfold Base.write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [m3, m2]; simp [ld_same]
  · rw [slice_congr fun i _ _ => low i (by omega)]; simp only [m1]; rw [slice_other _ _ _ _ _ (by omega), slice_other _ _ _ _ _ (by simp only [List.length_singleton]; omega), slice_other _ _ _ _ _ (by omega)]; exact slice_write ..
  · rw [low _ (by omega)]; simp only [m1]; rw [write_off _ _ _ _ (by omega)]; simp [Base.write]
  · rw [slice_congr fun i _ _ => low i (by omega)]; exact slice_write ..
/-- each request may be answered with 0, and with anything else -/
theorem reply_some {o : List Order} {c : Cpu} {a : Ask} (x : UInt64) (h : ∀ b, a = .read b → (done E.disk o b).length = 512) : ∃ c', Reply E o c a c' ∧ c'.reg 0 = x := by
  cases a with
  | read b =>
    have l := h b rfl
    refine ⟨{ reg := fun i => if i = 0 then x else c.reg i, cmp := none, mem := write c.mem (c.reg 6).toNat (done E.disk o b) }, ⟨fun i hi => by simp [hi], fun b' e => ?_, fun g => absurd rfl (g b)⟩, by simp⟩
    cases e; refine ⟨write_but _ _ _ _ (by omega), fun _ => ?_⟩; have := slice_write c.mem (c.reg 6).toNat (done E.disk o b); rwa [l] at this
  | write b y => exact ⟨{ reg := fun i => if i = 0 then x else c.reg i, cmp := none, mem := c.mem }, ⟨fun i hi => by simp [hi], (by simp), fun _ => rfl⟩, by simp⟩
  | flush => exact ⟨{ reg := fun i => if i = 0 then x else c.reg i, cmp := none, mem := c.mem }, ⟨fun i hi => by simp [hi], (by simp), fun _ => rfl⟩, by simp⟩
/-- and a program that gives what `Change.m` says is `Change.m`; the machine code is another (`coded_part` in code/Change86.lean) -/
theorem follows_self : Follows (fun x => some (Change.m x)) Change.m := fun _ _ h => (Option.some.inj h).symm
end Carry
