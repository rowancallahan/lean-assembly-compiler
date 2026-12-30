-- SPDX-License-Identifier: GPL-2.0-only
import Ring3
import Rings
/-! # Into ring 3 and back: record 9 says what the process has done
`Obey` says of record 9 only what does not change. Here: the context of the process holds the registers that its code has made, and an interrupt does not disturb it. **`Crossed` is the assumption, and it is about ring.S**: Kraken has no words for what ring.S needs (iretq, xsave, xrstor, the control registers, lgdt, lidt, ltr, lldt, segment registers, popfq, fninit, verw, rdtsc, and the trap itself), so nothing of ring.S is proved on it. All else here is proved. -/
namespace Box.X64
/-! ## The context, as ring.S writes it and reads it -/
/-- 0 to 15: the registers in Intel's order; 16 the next instruction, 17 the flags, 18 why it left ring 3 -/
def reg (m : _root_.Sys.Mem) (a k : Nat) : UInt64 := UInt64.ofNat (_root_.Sys.n8 m (a + 832 + 8 * k))
/-- wide register `i`: 16 bytes in the old part of what xsave writes, 16 behind it (Intel SDM 1, 13.4); the rest is 0: ring 3 has no AVX-512 (xcr0 is 7) -/
def wide (m : _root_.Sys.Mem) (a i : Nat) : BitVec 512 := BitVec.ofNat 512 (_root_.Sys.n8 m (a + 160 + 16 * i) + 2 ^ 64 * _root_.Sys.n8 m (a + 168 + 16 * i) + 2 ^ 128 * _root_.Sys.n8 m (a + 576 + 16 * i) + 2 ^ 192 * _root_.Sys.n8 m (a + 584 + 16 * i))
def flag (m : _root_.Sys.Mem) (a i : Nat) : Bool := (_root_.Sys.n8 m (a + 968)).testBit i
/-- all that Kraken knows of a processor, but the memory -/
def cpuOf (m : _root_.Sys.Mem) (a : Nat) : MachineData where
  regs := { rax := reg m a 0, rcx := reg m a 1, rdx := reg m a 2, rbx := reg m a 3, rsp := reg m a 4, rbp := reg m a 5, rsi := reg m a 6, rdi := reg m a 7, r8 := reg m a 8, r9 := reg m a 9, r10 := reg m a 10, r11 := reg m a 11, r12 := reg m a 12, r13 := reg m a 13, r14 := reg m a 14, r15 := reg m a 15 }
  zmms := { zmm0 := wide m a 0, zmm1 := wide m a 1, zmm2 := wide m a 2, zmm3 := wide m a 3, zmm4 := wide m a 4, zmm5 := wide m a 5, zmm6 := wide m a 6, zmm7 := wide m a 7, zmm8 := wide m a 8, zmm9 := wide m a 9, zmm10 := wide m a 10, zmm11 := wide m a 11, zmm12 := wide m a 12, zmm13 := wide m a 13, zmm14 := wide m a 14, zmm15 := wide m a 15 }
  status := ⟨flag m a 0, flag m a 2, flag m a 4, flag m a 6, flag m a 7, flag m a 11⟩
  df := flag m a 10
def pcOf (m : _root_.Sys.Mem) (a : Nat) : Int64 := Int64.ofNat (_root_.Sys.n8 m (a + 960))
/-- why it left ring 3: the number of the trap or interrupt; 128: `int 0x80` -/
def why (m : _root_.Sys.Mem) (a : Nat) : Nat := _root_.Sys.n8 m (a + 976)
theorem cpuOf_congr {m m' : _root_.Sys.Mem} {a : Nat} (h : ∀ (i : Nat), i < 1024 → m' (a + i) = m (a + i)) : (cpuOf m' a = cpuOf m a) ∧ (pcOf m' a = pcOf m a) := by
  have w : ∀ (k : Nat), k + 8 ≤ 1024 → _root_.Sys.n8 m' (a + k) = _root_.Sys.n8 m (a + k) := fun k hk => _root_.Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact h _ (by omega)
  have g : ∀ (k : Nat), k < 16 → reg m' a k = reg m a k := fun k hk => by unfold reg; rw [Nat.add_assoc, w _ (by omega)]
  have z : ∀ (i : Nat), i < 16 → wide m' a i = wide m a i := fun i hi => by unfold wide; simp only [Nat.add_assoc]; rw [w _ (by omega), w _ (by omega), w _ (by omega), w _ (by omega)]
  have f : ∀ (i : Nat), flag m' a i = flag m a i := fun i => by unfold flag; rw [w 968 (by omega)]
  exact ⟨by unfold cpuOf; simp only [f, g _ (by decide : 0 < 16), g _ (by decide : 1 < 16), g _ (by decide : 2 < 16), g _ (by decide : 3 < 16), g _ (by decide : 4 < 16), g _ (by decide : 5 < 16), g _ (by decide : 6 < 16), g _ (by decide : 7 < 16), g _ (by decide : 8 < 16), g _ (by decide : 9 < 16), g _ (by decide : 10 < 16), g _ (by decide : 11 < 16), g _ (by decide : 12 < 16), g _ (by decide : 13 < 16), g _ (by decide : 14 < 16), g _ (by decide : 15 < 16),
    z _ (by decide : 0 < 16), z _ (by decide : 1 < 16), z _ (by decide : 2 < 16), z _ (by decide : 3 < 16), z _ (by decide : 4 < 16), z _ (by decide : 5 < 16), z _ (by decide : 6 < 16), z _ (by decide : 7 < 16), z _ (by decide : 8 < 16), z _ (by decide : 9 < 16), z _ (by decide : 10 < 16), z _ (by decide : 11 < 16), z _ (by decide : 12 < 16), z _ (by decide : 13 < 16), z _ (by decide : 14 < 16), z _ (by decide : 15 < 16)], by unfold pcOf; rw [w 960 (by omega)]⟩
/-! ## Steps that are really made -/
/-- `n` steps, all of them; `run` stands still where there is none -/
noncomputable def go (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) : Nat → Sys → Option Sys
  | 0, s => some s
  | n + 1, s => (step cr3 fetch (c n) s).bind (go cr3 fetch c n)
theorem go_run {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s q : Sys}, go cr3 fetch c n s = some q → run cr3 fetch c n s = q := by
  induction n with
  | zero => intro s q h; exact Option.some.inj h
  | succ n ih => intro s q h; unfold go at h; unfold run; cases e : step cr3 fetch (c n) s with
    | none => rw [e] at h; cases h
    | some t => rw [e] at h; exact ih h
theorem go_same {cr3 : Nat} {fetch : Fetch} {c c' : Nat → Choice} {n : Nat} : (∀ (i : Nat), i < n → c i = c' i) → ∀ (s : Sys), go cr3 fetch c n s = go cr3 fetch c' n s := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro h s; unfold go; rw [h n (by omega)]; congr 1; funext t; exact ih (fun i hi => h i (by omega)) t
/-- first `n` steps, then `k` steps: that is `n + k` steps -/
def both (c c' : Nat → Choice) (k : Nat) : Nat → Choice := fun i => if i < k then c' i else c (i - k)
theorem go_on {cr3 : Nat} {fetch : Fetch} {c c' : Nat → Choice} {n k : Nat} : ∀ {s q : Sys}, go cr3 fetch c n s = some q → go cr3 fetch (both c c' k) (n + k) s = go cr3 fetch c' k q := by
  induction n with
  | zero => intro s q h; cases h; rw [Nat.zero_add]; exact go_same (fun i hi => if_pos hi) s
  | succ n ih =>
    intro s q h; unfold go at h; rw [show n + 1 + k = (n + k) + 1 by omega]; unfold go
    have e : both c c' k (n + k) = c n := by unfold both; rw [if_neg (by omega)]; congr 1; omega
    rw [e]; cases f : step cr3 fetch (c n) s with
    | none => rw [f] at h; cases h
    | some t => rw [f] at h; exact (ih (s := t) h).trans (by cases k <;> rfl)
theorem go_alike {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s t q : Sys}, Alike p s t → go p.tables fetch c n s = some q → ∃ (q' : Sys), (go p.tables fetch c n t = some q') ∧ (Alike p q q') := by
  induction n with
  | zero => intro s t q h e; cases e; exact ⟨t, rfl, h⟩
  | succ n ih =>
    intro s t q h e; unfold go at e
    rcases step_alike (fetch := fetch) (c := c n) hp g h with ⟨a, _⟩ | ⟨s', t', a, b, k⟩
    · rw [a] at e; cases e
    · rw [a] at e; obtain ⟨q', e', k'⟩ := ih k e; exact ⟨q', by unfold go; rw [b]; exact e', k'⟩
theorem go_loaded {p : Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {n : Nat} : ∀ {s q : Sys}, Loaded p s.real → go p.tables fetch c n s = some q → Loaded p q.real := by
  induction n with
  | zero => intro s q h e; cases e; exact h
  | succ n ih => intro s q h e; unfold go at e; cases f : step p.tables fetch (c n) s with
    | none => rw [f] at e; cases e
    | some t => rw [f] at e; exact ih (step_loaded hp g h f) e
/-! ## Record 9 -/
/-- **what is assumed of ring.S and the processor, for one record 9 of process `j`**: a run in ring 3 of `n` whole steps, from the machine `p` to `q`. It begins with the registers of the context; when it is over the context holds those of `q`; between, the memory changes as the run changes it. An `int 0x80` is no step of Kraken: the process stands at it, two bytes long, and the context says: behind it. If the number is 128, these two bytes stand there (`asks`): no device uses that number for an interrupt of its own, and there is no prefix in front (`66 CD 80` is an `int 0x80` of three bytes).
Not true if an interrupt comes in the middle of an instruction with `rep`, or of another that the processor can leave half done: then the registers are of a state between two steps -/
structure Crossed (j : Nat) (fetch : Fetch) (c : Nat → Choice) (n : Nat) (p q : Sys) (s t : _root_.Sys.State) : Prop where
  cpu : p.cpu = cpuOf s.mem (Sys.PRC j)
  pc : p.pc = pcOf s.mem (Sys.PRC j)
  before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (_root_.Sys.real s.mem + i)
  steps : go (_root_.Sys.real s.mem + Sys.TAB j) fetch c n p = some q
  after : ∀ (i : Nat), i < 0x12000000 → (i < Sys.PRC j ∨ Sys.PRC j + 1024 ≤ i) → t.mem i = q.real (_root_.Sys.real s.mem + i)
  cpu' : cpuOf t.mem (Sys.PRC j) = q.cpu
  pc' : pcOf t.mem (Sys.PRC j) = if why t.mem (Sys.PRC j) = 128 then q.pc + 2 else q.pc
  asks : why t.mem (Sys.PRC j) = 128 → ((view q.real (_root_.Sys.real s.mem + Sys.TAB j))[q.pc.toBitVec]? = some 0xCD) ∧ ((view q.real (_root_.Sys.real s.mem + Sys.TAB j))[q.pc.toBitVec + 1]? = some 0x80)
  beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i
  disk : t.disk = s.disk
  next : t.next = s.next
/-- the same process, and nothing of it has changed: its registers, its memory, its page tables, and where all this lies -/
structure Still (j : Nat) (m m' : _root_.Sys.Mem) : Prop where
  regs : ∀ (i : Nat), i < 1024 → m' (Sys.PRC j + i) = m (Sys.PRC j + i)
  mem : ∀ (i : Nat), i < 0x4000000 → m' (Sys.MEM j + i) = m (Sys.MEM j + i)
  real : _root_.Sys.real m' = _root_.Sys.real m
  boss : _root_.Sys.n8 m' (Sys.CEL + 56) = _root_.Sys.n8 m (Sys.CEL + 56)
theorem crossed_obeys {j c' : Nat} (hj : j < 4) {fetch : Fetch} {c : Nat → Choice} {n : Nat} {p q : Sys} {s t : _root_.Sys.State} (h : Crossed j fetch c n p q s t) : _root_.Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) c' s t :=
  obeys fetch c n p s t h.before (fun k hk e i hi o => by rw [h.after i hi o, go_run h.steps]) h.beyond h.disk h.next
/-- **the process has come from the machine `p` to where the memory `m` of `sys` shows it, by whole steps of Kraken**: registers, next instruction and memory. `asks`: it stands behind an `int 0x80`. `R`: where the memory of `sys` really lies -/
def Held (j : Nat) (fetch : Fetch) (R : Nat) (p : Sys) (asks : Prop) [Decidable asks] (m : _root_.Sys.Mem) : Prop := ∃ (c : Nat → Choice) (n : Nat) (z : Sys), (go (R + Sys.TAB j) fetch c n p = some z) ∧ (cpuOf m (Sys.PRC j) = z.cpu) ∧
  (pcOf m (Sys.PRC j) = if asks then z.pc + 2 else z.pc) ∧ (∀ (i : Nat), i < 0x4000000 → m (Sys.MEM j + i) = z.real (R + (Sys.MEM j + i)))
/-- at the beginning: a machine with the registers of the context, and the memory that is there -/
theorem held_start {j : Nat} {fetch : Fetch} {R : Nat} {p : Sys} {m : _root_.Sys.Mem} (h1 : p.cpu = cpuOf m (Sys.PRC j)) (h2 : p.pc = pcOf m (Sys.PRC j)) (h3 : ∀ (i : Nat), i < 0x4000000 → m (Sys.MEM j + i) = p.real (R + (Sys.MEM j + i))) : Held j fetch R p False m :=
  ⟨fun _ _ α _ => (NondetSupportingType.from_hash 0 : α), 0, p, rfl, h1.symm, by rw [if_neg (fun h => h)]; exact h2.symm, h3⟩
/-- `sys` does its rounds and leaves the process alone -/
theorem held_still {j : Nat} {fetch : Fetch} {R : Nat} {p : Sys} {asks : Prop} [Decidable asks] {m m' : _root_.Sys.Mem} (h : Held j fetch R p asks m) (st : Still j m m') : Held j fetch R p asks m' := by
  obtain ⟨c, n, z, h1, h2, h3, h4⟩ := h; obtain ⟨e1, e2⟩ := cpuOf_congr st.regs
  exact ⟨c, n, z, h1, e1.trans h2, e2.trans h3, fun i hi => (st.mem i hi).trans (h4 i hi)⟩
/-- **record 9, once more**: the process goes on from where it was, on another machine `p'` that is like the first only in what the process can see; what comes out is as if it had run on the first one without a stop. With `held_still`: over any number of interrupts -/
theorem held_on {j : Nat} (hj : j < 4) {fetch : Fetch} {c' : Nat → Choice} {k : Nat} {p p' q' : Sys} {s t : _root_.Sys.State} (l : Loaded (Sys.pl (_root_.Sys.real s.mem) (_root_.Sys.n8 s.mem (Sys.CEL + 56)) j) p.real)
    (h : Held j fetch (_root_.Sys.real s.mem) p False s.mem) (B : Crossed j fetch c' k p' q' s t) (r : Sys.Right s.mem j) : Held j fetch (_root_.Sys.real s.mem) p (why t.mem (Sys.PRC j) = 128) t.mem := by
  obtain ⟨c, n, z, h1, h2, h3, h4⟩ := h; rw [if_neg (fun h => h)] at h3
  obtain ⟨r1, r2, r3, _⟩ := r; obtain ⟨hs, hg⟩ := places_good hj r1 (_root_.Sys.n8_lt _ _) r2
  have ld' : Loaded (Sys.pl (_root_.Sys.real s.mem) (_root_.Sys.n8 s.mem (Sys.CEL + 56)) j) p'.real := by
    intro q hq; rw [← Sys.tb_eq, ← r3 q hq, B.before _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
  have mine : ∀ (q : Nat), Mine (Sys.pl (_root_.Sys.real s.mem) (_root_.Sys.n8 s.mem (Sys.CEL + 56)) j) q → ∃ (i : Nat), (i < 0x4000000) ∧ (q = _root_.Sys.real s.mem + (Sys.MEM j + i)) := fun q hq => by
    unfold Mine Sys.pl at hq; dsimp only at hq; exact ⟨q - (_root_.Sys.real s.mem + Sys.MEM j), by omega, by omega⟩
  have al : Alike (Sys.pl (_root_.Sys.real s.mem) (_root_.Sys.n8 s.mem (Sys.CEL + 56)) j) p' z := by
    refine ⟨B.cpu.trans h2, B.pc.trans h3, fun q hq => ?_, ld', go_loaded hs hg l h1⟩
    obtain ⟨i, hi, rfl⟩ := mine q hq; rw [← h4 i hi, B.before _ (by unfold Sys.MEM; omega)]
  obtain ⟨z', e, a⟩ := go_alike hs hg al B.steps
  refine ⟨both c c' k, n + k, z', (go_on h1).trans e, B.cpu'.trans a.cpu, ?_, fun i hi => ?_⟩
  · rw [B.pc', a.pc]
  · rw [B.after _ (by unfold Sys.MEM; omega) (by unfold Sys.MEM Sys.PRC; omega)]
    exact a.real _ (by unfold Mine Sys.pl; dsimp only; omega)
/-! ## The machine code of the base around it -/
/-- what `ring` of the firmware's model (proofs/Disks.lean) means: `Crossed`, for some choices of the processor and some number of steps -/
def Means (F : Sand.Firm) (fetch : Fetch) : Prop := ∀ (j : Nat), j < 4 → ∀ (m m9 : _root_.Sys.Mem), F.ring (Sys.PRC j) (Sys.TAB j) m m9 →
  ∃ (c : Nat → Choice) (n : Nat) (p q : Sys), ∀ (D : Nat → Nat → List UInt8) (x : List UInt8), Crossed j fetch c n p q ⟨m, D, x⟩ ⟨m9, D, x⟩
/-- **record 9, from the head of the base's loop on**: the machine stops, or it is at the head of the loop again, no disk has changed, and between the memory of `sys` before and after lies a run of process `j` in ring 3, as `Crossed` says; so `Obey` holds, too -/
theorem does_ring9 [Sand.Progs] [F : Sand.Firm] {fetch : Fetch} (means : Means F fetch) {j : Nat} (hj : j < 4) {r : List UInt8} {p : Nat} {d : Sand.Disks} {c : Asm.Cpu} (h : Sand.At r p c) (H : Sand.Home c.mem)
    (k : Base.nat4 r 12 = 9) (ha : Base.nat4 r 0 = Sys.PRC j) (hb : Base.nat4 r 4 = Sys.TAB j) (R : Sys.Right (Sand.view c.mem) j) :
    Sand.Flows (fun d' l c' => ((l = Sand.behind Sand.Code.stop) ∧ (d' = d)) ∨ ((l = Sand.behind Sand.Code.loop) ∧ (Sand.At (r.drop 16) (p + 16) c') ∧ (Sand.Home c'.mem) ∧ (d' = d) ∧
      (∃ (f : Nat → Choice) (n : Nat) (p q : Sys), ∀ (x : List UInt8), Crossed j fetch f n p q ⟨Sand.view c.mem, d, x⟩ ⟨Sand.view c'.mem, d, x⟩) ∧
      (∀ (x : List UInt8), _root_.Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) (Base.nat4 r 8) ⟨Sand.view c.mem, d, x⟩ ⟨Sand.view c'.mem, d', x⟩))) d (Sand.behind Sand.Code.loop) c := by
  have ow : Sand.Code.OWN = 33554432 := rfl
  refine (Sand.does_ring (d := d) h H k (by rw [ha, ow]; unfold Sys.PRC; omega) (by rw [hb, ow]; unfold Sys.TAB; omega) ?_).mono ?_
  · intro m9 q i hi; rw [ha, hb] at q; obtain ⟨f, n, p, q, w⟩ := means j hj _ _ q
    have w := w d []
    obtain ⟨r1, r2, r3, _⟩ := id R; obtain ⟨hs, hg⟩ := places_good hj r1 (_root_.Sys.n8_lt _ _) r2
    have same : m9 (Sys.TAB j + i) = Sand.view c.mem (Sys.TAB j + i) := by
      have o := crossed_obeys (c' := 0) hj w
      rcases o with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, o⟩ | ⟨e, _⟩
      all_goals first | (exfalso; revert e; decide) | skip
      exact o j hj rfl R _ (by unfold Sys.TAB Sys.PRC; omega) (by unfold Sys.TAB Sys.MEM; omega)
    rw [hb, same, r3 i hi, Sys.tb_eq]; exact Sand.tables_clean _ hs hg i hi
  · rintro d' l c' (e | ⟨e, a, b, rfl, q⟩)
    · exact .inl e
    · rw [ha, hb] at q; obtain ⟨f, n, p, q, w⟩ := means j hj _ _ q
      exact .inr ⟨e, a, b, rfl, ⟨f, n, p, q, fun x => w d' x⟩, fun x => crossed_obeys hj (w d' x)⟩
end Box.X64
