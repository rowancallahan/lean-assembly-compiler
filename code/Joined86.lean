-- SPDX-License-Identifier: GPL-2.0-only
import Flat86
import Crossing
import Saved86
import Asking
/-! # A command on files, on the machine: `sys`, the page tables and the process together -/
namespace Joined
open Proven.Top X86K Flat
open Box.X64 (Fetch Choice cpuOf pcOf why go go_run part once Room Mine view view_get)
open Files (Order Cmd Op Stop done tree wanted)
/-! ## The process, as the memory of `sys` shows it -/
/-- where the process has data: the 16 MiB, the work memory; and what it may only read, the typed words and the 2 MiB with its code and its rights -/
def Data (x : Nat) : Prop := (0x82000000 ≤ x ∧ x < 0x83000000) ∨ (0x88000000 ≤ x ∧ x < 0x8AC00000) ∨ (0x80000000 ≤ x ∧ x < 0x80200000) ∨ (0x81000000 ≤ x ∧ x < 0x81200000)
/-- **the flat machine `K` is process 0 as the memory `m` of `sys` shows it**: the registers in its context, its data and its code. `asks`: it stands at an `int 0x80`, and the context says: behind it -/
structure At (K : X86KState) (m : Sys.Mem) (asks : Prop) [Decidable asks] : Prop where
  cpu : { K.core.data with dmem := ∅ } = cpuOf m (Sys.PRC 0)
  pc : pcOf m (Sys.PRC 0) = if asks then K.core.pc + 2 else K.core.pc
  data : ∀ (x : BitVec 64) (b : UInt8), K.core.data.dmem[x]? = some b → Data x.toNat ∧ m (Sys.lay 0 x.toNat) = b
  code : ∀ (a : UInt64) (b : UInt8), K.code a = some b → (0x80000000 ≤ a.toNat ∧ a.toNat < 0x80200000) ∧ m (Sys.lay 0 a.toNat) = b
theorem place_data {R B x : Nat} (h : Data x) : ∃ (w e : Bool), Box.allowed (Sys.pl R B 0) x = some ⟨R + Sys.lay 0 x, true, w, e⟩ := by
  unfold Box.allowed Sys.pl Sys.lay; dsimp only
  rcases h with h | h | h | h
  · refine ⟨true, false, ?_⟩; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp only [Nat.add_assoc]
  · refine ⟨true, false, ?_⟩; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp only [Nat.add_assoc]
  · refine ⟨false, true, ?_⟩; rw [if_pos (by omega), if_pos (by omega)]; simp only [Nat.add_assoc]
  · refine ⟨false, false, ?_⟩; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; simp only [Nat.add_assoc]
theorem place_code {R B x : Nat} (h : 0x80000000 ≤ x ∧ x < 0x80200000) : Box.allowed (Sys.pl R B 0) x = some ⟨R + Sys.lay 0 x, true, false, true⟩ := by
  unfold Box.allowed Sys.pl Sys.lay; dsimp only; rw [if_pos (by omega), if_pos (by omega)]; simp only [Nat.add_assoc]
theorem data_place {R B x : Nat} {y : Box.Page} (h : Box.allowed (Sys.pl R B 0) x = some y) (u : y.user = true) : Data x := by
  unfold Data; unfold Box.allowed Sys.pl at h; dsimp only at h; repeat' split at h
  all_goals first
    | exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
    | (have z := Option.some.inj h; subst z; first | exact absurd u Bool.false_ne_true | omega)
theorem code_place {R B x : Nat} {y : Box.Page} (h : Box.allowed (Sys.pl R B 0) x = some y) (u : y.user = true) (w : y.exec = true) : 0x80000000 ≤ x ∧ x < 0x80200000 := by
  unfold Box.allowed Sys.pl at h; dsimp only at h; repeat' split at h
  all_goals first
    | exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
    | (have z := Option.some.inj h; subst z; first | exact absurd w Bool.false_ne_true | exact absurd u Bool.false_ne_true | omega)
theorem lay_in {x : Nat} (h : Data x) : ∃ i < 0x4000000, Sys.lay 0 x = Sys.MEM 0 + i := by
  unfold Data at h; refine ⟨Sys.lay 0 x - Sys.MEM 0, ?_, ?_⟩ <;> unfold Sys.lay Sys.MEM <;> repeat' split
  all_goals omega
/-- the machine behind the page tables that starts with the context is `Held` -/
theorem at_held {K : X86KState} {m : Sys.Mem} {q : Box.X64.Sys} (h : At K m False) (cpu : q.cpu = cpuOf m (Sys.PRC 0)) (pc : q.pc = pcOf m (Sys.PRC 0)) (real : ∀ (i : Nat), i < 0x12000000 → m i = q.real (Sys.real m + i))
    (tables : ∀ (k : Nat), k < 16384 → m (Sys.TAB 0 + k) = (Sys.tb (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) 0).getD k 0) : Flat.Held (Sys.pl (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) 0) K q := by
  refine ⟨h.cpu.trans cpu.symm, ?_, fun k hk => ?_, fun x b e => ?_, fun a b e => ?_⟩
  · have := h.pc; rw [if_neg (fun z => z)] at this; rw [pc, this]
  · rw [← Sys.tb_eq, ← tables k hk, real _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
  · obtain ⟨p, e⟩ := h.data x b e; obtain ⟨i, hi, l⟩ := lay_in p; obtain ⟨_, _, k⟩ := place_data p
    exact ⟨_, k, rfl, by dsimp only; rw [← e, real _ (by rw [l]; unfold Sys.MEM; omega)]⟩
  · obtain ⟨p, e⟩ := h.code a b e; obtain ⟨i, hi, l⟩ := lay_in (.inr (.inr (.inl p)))
    exact ⟨_, place_code p, rfl, rfl, by dsimp only; rw [← e, real _ (by rw [l]; unfold Sys.MEM; omega)]⟩
/-- and what it comes to is in the context again -/
theorem held_at {K : X86KState} {m : Sys.Mem} {q : Box.X64.Sys} {R B : Nat} {asks : Prop} [Decidable asks] (h : Flat.Held (Sys.pl R B 0) K q) (cpu : cpuOf m (Sys.PRC 0) = q.cpu) (pc : pcOf m (Sys.PRC 0) = if asks then q.pc + 2 else q.pc)
    (real : ∀ (i : Nat), i < 0x4000000 → m (Sys.MEM 0 + i) = q.real (R + (Sys.MEM 0 + i))) : At K m asks := by
  refine ⟨h.cpu.trans cpu.symm, by rw [pc, h.pc], fun x b e => ?_, fun a b e => ?_⟩
  · obtain ⟨y, h1, h2, h4⟩ := h.data x b e; have p := data_place h1 h2; obtain ⟨_, _, k⟩ := place_data p; rw [k] at h1; have z := Option.some.inj h1; subst z
    obtain ⟨i, hi, l⟩ := lay_in p; exact ⟨p, by rw [← h4, l, real i hi]⟩
  · obtain ⟨y, h1, h2, h3, h4⟩ := h.code a b e; have p := code_place h1 h2 h3; rw [place_code p] at h1; have z := Option.some.inj h1; subst z
    obtain ⟨i, hi, l⟩ := lay_in (.inr (.inr (.inl p))); exact ⟨p, by rw [← h4, l, real i hi]⟩
/-- nothing that belongs to the process has changed -/
theorem At.still {K : X86KState} {m m' : Sys.Mem} {asks : Prop} [Decidable asks] (h : At K m asks) (e : ∀ (i : Nat), Sys.Fixed i → m' i = m i) : At K m' asks := by
  obtain ⟨c1, c2⟩ := Box.X64.cpuOf_congr (m := m) (m' := m') (a := Sys.PRC 0) fun i hi => e _ (by unfold Sys.Fixed Sys.PRC; omega)
  have g : ∀ {x}, Data x → m' (Sys.lay 0 x) = m (Sys.lay 0 x) := fun p => by
    obtain ⟨i, hi, l⟩ := lay_in p; exact e _ (by rw [l]; unfold Sys.Fixed Sys.MEM; omega)
  exact ⟨h.cpu.trans c1.symm, c2.trans h.pc, fun x b k => ⟨(h.data x b k).1, by rw [g (h.data x b k).1, (h.data x b k).2]⟩, fun a b k => ⟨(h.code a b k).1, by rw [g (.inr (.inr (.inl (h.code a b k).1))), (h.code a b k).2]⟩⟩
/-! ## What `typed86` says, along a run -/
section
variable {E : Carry.Env} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop}
theorem goes_step {s t : X86KState} {o : List Order} {f : Bool} {k : Nat} (g : Carry.Goes E Good Q s o f k) (hk : 0 < k) (h : x86KStep s = some t) : (Q s o f) ∨ ∃ k', k ≤ k' + 1 ∧ Carry.Goes E Good Q t o f k' := by
  induction g with
  | here q => exact .inl q
  | runs r g ih =>
    cases r with
    | stop => exact ih hk h
    | step a b => cases h.symm.trans a; exact .inr ⟨_, Nat.le_succ _, .runs b g⟩
  | ask a b _ _ _ _ => have := Carry.no_step a b; cases h.symm.trans this
  | last _ => cases hk
  | nano _ a b g _ => cases h.symm.trans a; exact .inr ⟨_, Nat.le_refl _, .runs b g⟩
theorem goes_steps {i : Nat} : ∀ {s t : X86KState} {o : List Order} {f : Bool} {k : Nat}, Carry.Goes E Good Q s o f (k + i) → steps i s = some t → (∃ (j : Nat) (s' : X86KState), (j ≤ i) ∧ (steps j s = some s') ∧ (Q s' o f)) ∨ ∃ k', k ≤ k' ∧ Carry.Goes E Good Q t o f k' := by
  induction i with
  | zero => intro s t o f k g h; cases h; exact .inr ⟨k, Nat.le_refl _, g⟩
  | succ i ih =>
    intro s t o f k g h; unfold steps at h; obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rcases goes_step g (by omega) h1 with q | ⟨k', l, g'⟩
    · exact .inl ⟨0, s, Nat.zero_le _, rfl, q⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k' = k + j + i := ⟨k' - k - i, by omega⟩
      rcases ih g' h2 with ⟨a, s', l1, e, q⟩ | ⟨k'', l', g''⟩
      · exact .inl ⟨a + 1, s', by omega, by unfold steps; rw [h1]; exact e, q⟩
      · exact .inr ⟨k'', by omega, g''⟩
/-- where Kraken is stuck, the process is at the end, or it asks for something: it is never stuck for another reason -/
theorem goes_stuck {s : X86KState} {o : List Order} {f : Bool} {k : Nat} (g : Carry.Goes E Good Q s o f k) (hk : 0 < k) (h : x86KStep s = none) : (Q s o f) ∨
    (f = false ∧ UInt64.ofBitVec s.core.pc.toBitVec = E.gate ∧ CodeAt s E.gate [0xCD, 0x80] ∧ ∃ a, Carry.Asks E (Carry.cpuOf s) a ∧ Good (o ++ a.orders) ∧
      ∀ s', Carry.After E o s a s' → Carry.Goes E Good Q s' (if (Carry.cpuOf s').reg 0 = 0 then o ++ a.orders else o) ((Carry.cpuOf s').reg 0 ≠ 0) k) := by
  induction g with
  | here q => exact .inl q
  | runs r g ih =>
    cases r with
    | stop => exact ih hk h
    | step a b => cases h.symm.trans a
  | ask a b c d e _ => exact .inr ⟨rfl, a, b, _, c, d, e⟩
  | last _ => cases hk
  | nano _ a b g _ => cases h.symm.trans a
end
/-! ## One run in ring 3 -/
/-- **assumed of the processor**: `int` is no instruction that it carries out like the others -/
def Ints (fetch : Fetch) : Prop := ∀ (mem : DataMem) (pc : Int64), mem[pc.toBitVec]? = some 0xCD → fetch mem pc = none
theorem int_stuck (pc : Int64) (l : List UInt8) : x86Decode pc (0xCD :: l) = none := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> rfl
/-- no step is missing in a run that is there -/
theorem go_steps {cr3 : Nat} {fetch : Fetch} {n : Nat} : ∀ {c : Nat → Choice} {z q : Box.X64.Sys} {i : Nat}, go cr3 fetch c n z = some q → i < n → ∃ t, Box.X64.step cr3 fetch (c (n - i - 1)) (Box.X64.run cr3 fetch (fun k => c (k + (n - i))) i z) = some t := by
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro c z q i h hi; unfold go at h; obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases i with
    | zero => exact ⟨t, h1⟩
    | succ i =>
      obtain ⟨t', h3⟩ := ih h2 (show i < n by omega)
      refine ⟨t', ?_⟩; rw [show n + 1 - (i + 1) - 1 = n - i - 1 by omega]; unfold Box.X64.run; rw [show i + (n + 1 - (i + 1)) = n by omega, h1]; rw [show n + 1 - (i + 1) = n - i by omega]; exact h3
section
variable {E : Carry.Env} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} {P : List Order → Bool → Prop}
/-- **what is known when the process is at `K`**, after `u` values of its oracle: `typed86` goes on from there, for as long as one likes, and `P` holds of the orders until now -/
def Here (E : Carry.Env) (Good : List Order → Prop) (Q : X86KState → List Order → Bool → Prop) (P : List Order → Bool → Prop) (K : X86KState) (u : Nat) (h : Nat → UInt64) : Prop :=
  ∀ (k : Nat) (o : Nat → UInt64), With o 0 u h → ∃ k' ≥ k, ∃ o1 f, Carry.Goes E Good Q (tuned K o u) o1 f k' ∧ P o1 f
/-- where the machine stands -/
def at_ (z : Box.X64.Sys) : UInt64 := UInt64.ofBitVec z.pc.toBitVec
/-- **in the next `n` steps in ring 3 the process comes to `stop`**, or it stands there already. `c`: what the processor chooses, as in `go` -/
def Comes (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) (stop : UInt64) : Nat → Box.X64.Sys → Prop
  | 0, z => at_ z = stop
  | n + 1, z => (at_ z = stop) ∨ (∃ (t : Box.X64.Sys), (Box.X64.step cr3 fetch (c n) z = some t) ∧ (Comes cr3 fetch c stop n t))
theorem Comes.here {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {stop : UInt64} {n : Nat} {z : Box.X64.Sys} (h : at_ z = stop) : Comes cr3 fetch c stop n z := by cases n with | zero => exact h | succ n => exact .inl h
theorem Comes.last {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {stop : UInt64} {n : Nat} : ∀ {z q : Box.X64.Sys}, go cr3 fetch c n z = some q → at_ q = stop → Comes cr3 fetch c stop n z := by
  induction n with
  | zero => intro z q h a; cases h; exact a
  | succ n ih => intro z q h a; unfold go at h; obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact .inr ⟨t, h1, ih h2 a⟩
/-- one step -/
theorem came_one {p : Box.Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {K : X86KState} {z q : Box.X64.Sys} {u : Nat} {h : Nat → UInt64} {c : Nat → Choice} {stop : UInt64} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = stop) (z0 : at_ z ≠ stop)
    (H : Here E Good Q P K u h) (hz : Flat.Held p K z) (R : Reads fetch K.code) (I : Ints fetch) (r : go p.tables fetch c 1 z = some q) : ∃ K' u' h', Flat.Held p K' q ∧ Keeps K K' ∧ Here E Good Q P K' u' h' := by
  have k0 : UInt64.ofBitVec K.core.pc.toBitVec ≠ stop := by have := z0; unfold at_ at this; rwa [← hz.pc] at this
  obtain ⟨u2, h2, i, K', le, H', cd, E', st⟩ := run_held hp g 1 c hz R
  have go' : Here E Good Q P K' (u + u2) (fun j => if j < u then h j else h2 (j - u)) := by
    intro k o w; obtain ⟨w1, w2⟩ := With.split w; obtain ⟨k', lk, o1, f, G, hP⟩ := H (k + i) o w1
    obtain ⟨j, rfl⟩ : ∃ j, k' = k + j + i := ⟨k' - k - i, by omega⟩
    have st1 := E' o u (by rwa [Nat.zero_add] at w2)
    rcases goes_steps G st1 with ⟨a, s, la, sa, qs⟩ | ⟨k'', l, G'⟩
    · rcases Nat.eq_zero_or_pos a with rfl | pa
      · cases sa; exact absurd (hQ (tuned K o u) _ _ qs) k0
      · have a1 : a = 1 := by omega
        have i1 : i = 1 := by omega
        subst a1; subst i1; cases sa.symm.trans st1; exact ⟨k, Nat.le_refl _, o1, f, .here qs, hP⟩
    · exact ⟨k'', by omega, o1, f, G', hP⟩
  rcases st with rfl | ⟨l, z⟩ | ⟨m, h', st⟩
  · refine ⟨K', _, _, ?_, cd, go'⟩; rw [← go_run r]; simpa using H'
  · obtain ⟨t, w⟩ := go_steps r l; rw [z] at w; cases w
  · by_cases hi : i = 1
    · subst hi; refine ⟨K', _, _, ?_, cd, go'⟩; rw [← go_run r]; simpa using H'
    · -- the flat machine is stuck at an `int`, and there the other one has made a step
      exfalso
      obtain rfl : i = 0 := by omega
      let o : Nat → UInt64 := fun j => if j < u + u2 then (if j < u then h j else h2 (j - u)) else h' (j - (u + u2))
      obtain ⟨k', lk, o1, f, G, hP⟩ := go' 1 o (fun j hj => by show o _ = _; simp only [o, Nat.zero_add, if_pos hj])
      have s0 := st o (u + u2) (fun j hj => by simp only [o]; rw [if_neg (by omega)]; congr 1; omega)
      rcases goes_stuck G (by omega) s0 with qs | ⟨_, pc, int, _⟩
      · have := hQ _ _ _ qs; have e := H'.pc; have z1 := z0; unfold at_ at z1; exact z1 (by rw [← this]; exact congrArg (fun a : Int64 => UInt64.ofBitVec a.toBitVec) e.symm)
      · obtain ⟨t, w⟩ := go_steps r (show 0 < 1 by omega)
        have c0 := int 0 (by decide); obtain ⟨y, y1, y2, _, y4⟩ := H'.code _ _ c0
        have pc' : (UInt64.ofBitVec K'.core.pc.toBitVec) = E.gate := pc
        have a0 : E.gate + (0 : Nat).toUInt64 = UInt64.ofBitVec K'.core.pc.toBitVec := by rw [pc']; exact UInt64.add_zero _
        unfold Box.X64.step at w; rw [I _ _ ?_] at w
        · cases w
        · rw [view_get, ← H'.pc]; rw [a0] at y1
          rw [Box.box_tables p hp g _ H'.tables _ (BitVec.isLt _), show K'.core.pc.toBitVec.toNat = (UInt64.ofBitVec K'.core.pc.toBitVec).toNat from rfl, y1]; simp only [y2, if_true, y4]; rfl
/-- **`n` steps, and the process does not come to its end in them** (`Comes`): all is as before -/
theorem came {p : Box.Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {q : Box.X64.Sys} {c : Nat → Choice} {stop : UInt64} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = stop) (I : Ints fetch) (n : Nat) :
    ∀ {K : X86KState} {z : Box.X64.Sys} {u : Nat} {h : Nat → UInt64}, ¬ Comes p.tables fetch c stop n z → Here E Good Q P K u h → Flat.Held p K z → Reads fetch K.code → go p.tables fetch c n z = some q →
      ∃ K' u' h', Flat.Held p K' q ∧ Keeps K K' ∧ Here E Good Q P K' u' h' := by
  induction n with
  | zero => intro K z u h _ H hz _ r; cases r; exact ⟨K, u, h, hz, ⟨rfl, fun _ => rfl⟩, H⟩
  | succ n ih =>
    intro K z u h nc H hz R r
    unfold go at r; obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 r
    have nt : ¬ Comes p.tables fetch c stop n t := fun x => nc (.inr ⟨t, h1, x⟩)
    obtain ⟨K1, u1, o1, H1, k1, G1⟩ := came_one (c := fun _ => c n) hp g hQ (fun x => nc (.inl x)) H hz R I (show go p.tables fetch (fun _ => c n) 1 z = some t by unfold go; rw [h1]; rfl)
    obtain ⟨K2, u2, o2, H2, k2, G2⟩ := ih nt G1 H1 (by rw [k1.1]; exact R) h2
    exact ⟨K2, u2, o2, H2, k1.trans k2, G2⟩
end
theorem no_rep_w {op : Operation .W64} {n : Nat} {x : X86Dec} (h : x86W op n = some x) (o : once (.regular .W64 .W64 op) = none) : once x.instr = none := by
  unfold x86W at h; injection h with h; rw [← h]; exact o
theorem no_rep_alu {op : UInt8} {a b : Reg .W64} {o : Operation .W64} (h : x86Alu op a b = some o) : once (.regular .W64 .W64 o) = none := by
  unfold x86Alu at h; repeat' split at h
  all_goals first | (injection h with h; rw [← h]; rfl) | cases h
theorem no_rep_2 {pc : Int64} {r : UInt8} {l : List UInt8} {x : X86Dec} (h : x86Decode.x86DecodeMem2 pc r l = some x) : once x.instr = none := by
  unfold x86Decode.x86DecodeMem2 at h; dsimp only at h; repeat' split at h
  all_goals first | exact no_rep_w h rfl | cases h
theorem no_rep_m {pc : Int64} {r : UInt8} {l : List UInt8} {x : X86Dec} (h : x86Decode.x86DecodeMem pc r l = some x) : once x.instr = none := by
  unfold x86Decode.x86DecodeMem at h; repeat' split at h
  all_goals first | exact no_rep_2 h | exact no_rep_w h rfl | cases h
/-- nano's decoder knows no instruction with `rep` -/
theorem no_rep {pc : Int64} {l : List UInt8} {x : X86Dec} (h : x86Decode pc l = some x) : once x.instr = none := by
  unfold x86Decode at h; dsimp only at h; repeat' split at h
  all_goals first | exact no_rep_m h | exact no_rep_w h rfl | (rename_i a; exact no_rep_w h (no_rep_alu a)) | (injection h with h; rw [← h]; rfl) | cases h
section
variable {E : Carry.Env} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} {P : List Order → Bool → Prop}
/-- **no instruction of these programs is left half done**: until the process comes to `stop` it stands at one that nano's decoder reads, or at `int`; so an interrupt comes between two instructions. For programs with `rep` it can come in the middle of one, and `Crossed` says so -/
theorem whole {p : Box.Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {q z : Box.X64.Sys} {c : Nat → Choice} {stop : UInt64} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = stop) (I : Ints fetch) {n k : Nat}
    {K : X86KState} {u : Nat} {h : Nat → UInt64} (nc : ¬ Comes p.tables fetch c stop n z) (H : Here E Good Q P K u h) (hz : Flat.Held p K z) (R : Reads fetch K.code) (r : part p.tables fetch c n k z = some q) : go p.tables fetch c n z = some q := by
  refine (Box.X64.part_whole r fun z1 h1 l i m f => ?_).2
  obtain ⟨K1, u1, o1, H1, k1, G1⟩ := came hp g hQ I n nc H hz R h1
  have seen : ∀ (a : UInt64) (b : UInt8), K1.code a = some b → (view z1.real p.tables)[a.toBitVec]? = some b := fun a b y => by
    obtain ⟨g', g1, g2, _, g4⟩ := H1.code a b y
    rw [view_get, Box.box_tables p hp g _ H1.tables _ (BitVec.isLt _), show a.toBitVec.toNat = a.toNat from rfl, g1]; simp only [g2, if_true, g4]
  obtain ⟨k', lk, os, f0, G, _⟩ := G1 1 o1 (fun j _ => by rw [Nat.zero_add])
  cases e : x86KStep (tuned K1 o1 u1) with
  | none =>
    exfalso
    rcases goes_stuck G (by omega) e with q | ⟨_, pc, int, _⟩
    · exact nc (.last h1 (by unfold at_; rw [← H1.pc]; exact hQ (tuned K1 o1 u1) _ _ q))
    · have c0 := int 0 (by decide)
      have pc' : UInt64.ofBitVec K1.core.pc.toBitVec = E.gate := pc
      have := seen _ _ c0; rw [show E.gate + (0 : Nat).toUInt64 = UInt64.ofBitVec K1.core.pc.toBitVec by rw [pc']; exact UInt64.add_zero _, show (UInt64.ofBitVec K1.core.pc.toBitVec).toBitVec = z1.pc.toBitVec by rw [H1.pc]] at this
      rw [I _ _ this] at f; cases f
  | some t =>
    unfold x86KStep tuned at e; dsimp only at e
    cases d : x86Decode K1.core.pc (x86Fetch K1.code (UInt64.ofBitVec K1.core.pc.toBitVec)) with
    | none => rw [d] at e; cases e
    | some x =>
      have := R (view z1.real p.tables) K1.core.pc x (fun a b y => seen a b (by rw [k1.1]; exact y)) (by rw [← k1.1]; exact d)
      rw [H1.pc, f] at this; injection this with this; injection this with _ this; injection this with this _; rw [this]; exact no_rep d
end
/-! ## An answer of `sys` is an answer of `serve` -/
theorem reg_at {K : X86KState} {m : Sys.Mem} {asks : Prop} [Decidable asks] (h : At K m asks) {k : Nat} (hk : k < 16) : ((Carry.cpuOf K).reg k).toNat = Sys.kept m 0 k := by
  have e : (Carry.cpuOf K).reg k = Box.X64.reg m (Sys.PRC 0) k := by
    show (if k < 16 then rg K.core.data k else 0) = _
    rw [if_pos hk, show rg K.core.data k = rg { K.core.data with dmem := ∅ } k from rfl, h.cpu]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
  rw [e]; unfold Box.X64.reg Sys.kept; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Sys.n8_lt _ _)]
/-- only rax is another one -/
theorem cpu_rax {m m' : Sys.Mem} {a : Nat} (h : ∀ (i : Nat), i < 1024 → (i < 832 ∨ 840 ≤ i) → m' (a + i) = m (a + i)) :
    cpuOf m' a = { cpuOf m a with regs := { (cpuOf m a).regs with rax := Box.X64.reg m' a 0 } } ∧ pcOf m' a = pcOf m a := by
  have w : ∀ (k : Nat), k + 8 ≤ 1024 → (k + 8 ≤ 832 ∨ 840 ≤ k) → Sys.n8 m' (a + k) = Sys.n8 m (a + k) := fun k hk o => Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact h _ (by omega) (by omega)
  have g : ∀ (k : Nat), 0 < k → k < 16 → Box.X64.reg m' a k = Box.X64.reg m a k := fun k h0 hk => by unfold Box.X64.reg; rw [Nat.add_assoc, w _ (by omega) (by omega)]
  have z : ∀ (i : Nat), i < 16 → Box.X64.wide m' a i = Box.X64.wide m a i := fun i hi => by unfold Box.X64.wide; simp only [Nat.add_assoc]; rw [w _ (by omega) (by omega), w _ (by omega) (by omega), w _ (by omega) (by omega), w _ (by omega) (by omega)]
  have f : ∀ (i : Nat), Box.X64.flag m' a i = Box.X64.flag m a i := fun i => by unfold Box.X64.flag; rw [w 968 (by omega) (by omega)]
  refine ⟨?_, by unfold pcOf; rw [w 960 (by omega) (by omega)]⟩
  unfold cpuOf; simp only [f, g 1 (by decide) (by decide), g 2 (by decide) (by decide), g 3 (by decide) (by decide), g 4 (by decide) (by decide), g 5 (by decide) (by decide), g 6 (by decide) (by decide), g 7 (by decide) (by decide), g 8 (by decide) (by decide), g 9 (by decide) (by decide), g 10 (by decide) (by decide), g 11 (by decide) (by decide), g 12 (by decide) (by decide), g 13 (by decide) (by decide), g 14 (by decide) (by decide), g 15 (by decide) (by decide),
    z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide), z 8 (by decide), z 9 (by decide), z 10 (by decide), z 11 (by decide), z 12 (by decide), z 13 (by decide), z 14 (by decide), z 15 (by decide)]
theorem lay_can {a i : Nat} (h : Carry.can a 512) (hi : i < 512) : Sys.lay 0 (a + i) = Sys.lay 0 a + i := by
  unfold Carry.can at h; unfold Sys.lay; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
/-- the bytes that the process sees are those in the memory of `sys` -/
theorem mem_at {K : X86KState} {m : Sys.Mem} {asks : Prop} [Decidable asks] (h : At K m asks) (room : Carry.Room K) {a : Nat} (c : Carry.sees a 1) : Carry.memOf K a = m (Sys.lay 0 a) := by
  have := (h.data _ _ (Carry.dm room c)).2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Carry.sees Carry.can at c; omega)] at this; exact this.symm
theorem slice_at {K : X86KState} {m : Sys.Mem} {asks : Prop} [Decidable asks] (h : At K m asks) (room : Carry.Room K) {a : Nat} (c : Carry.can a 512) : Base.slice (Carry.memOf K) a 512 = Sys.slice m (Sys.lay 0 a) 512 := by
  unfold Base.slice Sys.slice; refine List.map_congr_left fun i hi => ?_; have hi := List.mem_range.1 hi
  rw [← lay_can c hi]; exact mem_at h room (by unfold Carry.sees; unfold Carry.can at c ⊢; omega)
/-- what `sys` finds in the context is what the process asks for; so it never asks for anything else -/
theorem same_request {E : Carry.Env} {K : X86KState} {m : Sys.Mem} {asks : Prop} [Decidable asks] (h : At K m asks) (room : Carry.Room K) {a : Carry.Ask} (A : Carry.Asks E (Carry.cpuOf K) a) : Sys.request m 0 = Carry.request K ∧ Sys.request m 0 ≠ none := by
  have k0 := reg_at h (k := 0) (by decide); have k6 := reg_at h (k := 6) (by decide); have k7 := reg_at h (k := 7) (by decide)
  have num : ∀ (n : UInt64) (j : Nat), n.toNat = j → ((Carry.cpuOf K).reg 0 = n ↔ Sys.kept m 0 0 = j) := fun n j e => by rw [← k0, ← e, UInt64.toNat_inj]
  unfold Sys.request Carry.request; rw [← k6, ← k7]
  cases A with
  | read r0 => rw [if_pos ((num 1 1 rfl).1 r0), if_pos r0]; exact ⟨rfl, by simp⟩
  | @write b a r0 hb r7 r6 c =>
    have n1 : ¬ (Carry.cpuOf K).reg 0 = 1 := by rw [r0]; decide
    rw [if_neg (fun z => n1 ((num 1 1 rfl).2 z)), if_pos ((num 2 2 rfl).1 r0), if_neg n1, if_pos r0]
    have n6 : ((Carry.cpuOf K).reg 6).toNat = a := by rw [r6]; unfold Carry.can at c; exact (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt (by omega))
    rw [n6]; refine ⟨?_, by simp⟩; rw [show (Carry.cpuOf K).mem = Carry.memOf K from rfl, slice_at h room c]
  | flush r0 =>
    have n1 : ¬ (Carry.cpuOf K).reg 0 = 1 := by rw [r0]; decide
    have n2 : ¬ (Carry.cpuOf K).reg 0 = 2 := by rw [r0]; decide
    rw [if_neg (fun z => n1 ((num 1 1 rfl).2 z)), if_neg (fun z => n2 ((num 2 2 rfl).2 z)), if_pos ((num 5 5 rfl).1 r0), if_neg n1, if_neg n2, if_pos r0]; exact ⟨rfl, by simp⟩
theorem serve_data {w : Sandbox.World} {q : Sandbox.Ask} {x : List UInt8} (h : (Sandbox.serve w 0 q).2 = .data x) : ∃ b, q = .read b := by
  unfold Sandbox.serve at h
  cases e : w.procs[0]? with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h; dsimp only at h; split at h
    · exact ⟨_, rfl⟩
    · split at h <;> exact absurd h (by simp)
    · split at h <;> exact absurd h (by simp)
    · split at h <;> exact absurd h (by simp)
    · split at h
      · split at h <;> exact absurd h (by simp)
      · exact absurd h (by simp)
    · split at h
      · dsimp only at h; split at h <;> exact absurd h (by simp)
      · exact absurd h (by simp)
/-- **behind an answer of `sys` the process is a flat machine again, and `int 0x80` has done what `serve` says** -/
theorem answered_at {E : Carry.Env} {K : X86KState} {s v : Sys.State} {d : Nat} {w : Sandbox.World} {q : Sandbox.Ask} {l : List Order} {a : Carry.Ask} (h : At K s.mem True) (room : Carry.Room K) (A : Carry.Asks E (Carry.cpuOf K) a) (hq : Sys.request s.mem 0 = some q) (V : Sys.Answered d 0 w q s v l) :
    ∃ K' : X86KState, At K' v.mem False ∧ Carry.Served w K q K' ∧ ((Carry.cpuOf K').reg 0).toNat = Sys.kept v.mem 0 0 ∧ Keeps K K' ∧ (∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → v.mem i = s.mem i) := by
  obtain ⟨D, hD⟩ := Carry.mem_some fun x => (K.core.data.dmem[x]?).map fun _ => v.mem (Sys.lay 0 x.toNat)
  let K' : X86KState := { K with core := ⟨{ K.core.data with regs := { K.core.data.regs with rax := Box.X64.reg v.mem (Sys.PRC 0) 0 }, dmem := D }, K.core.pc + 2⟩ }
  -- a buffer for a block lies in the data of the process
  have buf : (∃ b, q = .read b) → Carry.can (Sys.kept s.mem 0 6) 512 := fun hr => by
    obtain ⟨b, rfl⟩ := hr
    cases A with
    | @read b a r0 hb r7 r6 c =>
      have n6 : Sys.kept s.mem 0 6 = a := by rw [← reg_at h (k := 6) (by decide), r6]; unfold Carry.can at c; exact (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt (by omega))
      rw [n6]; exact c
    | write r0 => have k0 := reg_at h (k := 0) (by decide); rw [r0] at k0; unfold Sys.request at hq; rw [← k0, if_neg (by decide), if_pos (by decide)] at hq; cases hq
    | flush r0 => have k0 := reg_at h (k := 0) (by decide); rw [r0] at k0; unfold Sys.request at hq; rw [← k0, if_neg (by decide), if_neg (by decide), if_pos (by decide)] at hq; cases hq
  have ctx : ∀ (i : Nat), i < 1024 → (i < 832 ∨ 840 ≤ i) → v.mem (Sys.PRC 0 + i) = s.mem (Sys.PRC 0 + i) := by
    intro i hi o; refine V.mem _ (by unfold Sys.Fixed Sys.PRC; omega) (by omega) fun hr => ?_
    have c := buf hr; unfold Carry.can at c; unfold Sys.lay Sys.MEM Sys.PRC; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  obtain ⟨c1, c2⟩ := cpu_rax ctx
  have at' : At K' v.mem False := by
    refine ⟨?_, ?_, fun x b e => ?_, fun a b e => ?_⟩
    · rw [c1, ← h.cpu]
    · rw [c2, h.pc]; rfl
    · have e : D[x]? = some b := e; rw [hD] at e; obtain ⟨b', e1, e2⟩ := Option.map_eq_some_iff.1 e; exact ⟨(h.data x b' e1).1, e2⟩
    · obtain ⟨p, e'⟩ := h.code a b e; refine ⟨p, ?_⟩; rw [← e']; refine V.mem _ ?_ ?_ fun hr => ?_
      · unfold Sys.Fixed Sys.lay Sys.MEM; rw [if_pos (by omega)]; omega
      · unfold Sys.lay Sys.MEM Sys.PRC; rw [if_pos (by omega)]; omega
      · have c := buf hr; unfold Carry.can at c; unfold Sys.lay; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  have there : ∀ x : BitVec 64, (K'.core.data.dmem[x]?).isSome = (K.core.data.dmem[x]?).isSome := fun x => by
    show (D[x]?).isSome = _; rw [hD, Option.isSome_map]
  have room' : Carry.Room K' := room.kept rfl there
  have r0 : ((Carry.cpuOf K').reg 0).toNat = Sys.kept v.mem 0 0 := reg_at at' (by decide)
  have k6 := reg_at h (k := 6) (by decide)
  have bytes : ∀ x, ((∃ b, q = .read b) → (x < Sys.kept s.mem 0 6 ∨ Sys.kept s.mem 0 6 + 512 ≤ x)) → Carry.memOf K' x = Carry.memOf K x := fun x o => by
    by_cases c : Carry.sees x 1
    · rw [mem_at at' room' c, mem_at h room c]; unfold Carry.sees Carry.can at c
      refine V.mem _ ?_ ?_ fun hr => ?_
      · unfold Sys.Fixed Sys.lay Sys.MEM; repeat' split
        all_goals omega
      · unfold Sys.lay Sys.MEM Sys.PRC; repeat' split
        all_goals omega
      · have c' := buf hr; have o := o hr; unfold Carry.can at c'; unfold Sys.lay; repeat' split
        all_goals omega
    · unfold Carry.memOf; rw [if_neg c, if_neg c]
  refine ⟨K', at', ⟨rfl, rfl, fun i hi => ?_, there, fun b hb x o => ?_, fun no => funext fun x => bytes x fun ⟨b, hb⟩ => absurd hb (no b), fun e => ?_⟩, r0, ⟨rfl, there⟩, fun i f hi o => V.mem i f (by omega) fun hr => ?_⟩
  · show (if i < 16 then rg K'.core.data i else 0) = (if i < 16 then rg K.core.data i else 0)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | exact absurd rfl hi | rfl | (rw [if_neg (by omega), if_neg (by omega)])
  · exact bytes x fun _ => by rw [← k6]; exact o
  · have y := (V.yes (by rw [← r0, e]; rfl)).1
    generalize sv : (Sandbox.serve w 0 q).2 = z at y ⊢
    cases z with
    | data x =>
      have hr := serve_data sv
      dsimp only at y ⊢; rw [k6, show (Carry.cpuOf K').mem = Carry.memOf K' from rfl, slice_at at' room' (buf hr)]; exact y.1
    | ok => trivial
    | refused => exact y
    | key _ => exact y
    | timeout => exact y
    | size _ _ => exact y
  · have c := buf hr; unfold Carry.can at c; unfold Sys.lay Sys.MEM; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
/-! ## A round -/
/-- it stands at an `int 0x80` -/
def Asking (s : Sys.State) : Prop := why s.mem (Sys.PRC 0) = 128
instance (s : Sys.State) : Decidable (Asking s) := inferInstanceAs (Decidable (_ = _))
/-- **assumed of record 9 for process 0**: `Crossed`. From `Means`, the one assumption about around.S and the processor, `does_ring9` (Crossing.lean) proves it for the machine code of the base -/
def Nine (fetch : Fetch) (a : Nat) (s t : Sys.State) : Prop := a = Sys.PRC 0 → ∃ c n z q, Box.X64.Crossed 0 fetch c n z q s t
/-- **the same, and in this run the process does not come to `stop`** -/
def Nine' (fetch : Fetch) (stop : UInt64) (a : Nat) (s t : Sys.State) : Prop := a = Sys.PRC 0 → ∃ c n z q, (Box.X64.Crossed 0 fetch c n z q s t) ∧ (¬ Comes (Sys.real s.mem + Sys.TAB 0) fetch c stop n z)
theorem Nine'.plain {fetch : Fetch} {stop : UInt64} {a : Nat} {s t : Sys.State} (h : Nine' fetch stop a s t) : Nine fetch a s t := fun e => by obtain ⟨c, n, z, q, x, _⟩ := h e; exact ⟨c, n, z, q, x⟩
/-- the page tables of process 0 lie where they must -/
def Paged (m : Sys.Mem) : Prop := (Sys.real m + 0x12000000 < 18446744073709551616) ∧ ((Sys.tb (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) 0).length = 16384) ∧ (∀ (k : Nat), k < 16384 → m (Sys.TAB 0 + k) = (Sys.tb (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) 0).getD k 0)
theorem Paged.still {m m' : Sys.Mem} (h : Paged m) (e : ∀ (i : Nat), (0x1200038 ≤ i ∧ i < 0x1200048) ∨ (0x1340000 ≤ i ∧ i < 0x1350000) → m' i = m i) : Paged m' := by
  have e1 : Sys.real m' = Sys.real m := Sys.n8_congr fun i hi => e _ (by unfold Sys.CEL; omega)
  have e2 : Sys.n8 m' (Sys.CEL + 56) = Sys.n8 m (Sys.CEL + 56) := Sys.n8_congr fun i hi => e _ (by unfold Sys.CEL; omega)
  exact ⟨by rw [e1]; exact h.1, by rw [e1, e2]; exact h.2.1, fun k hk => by rw [e1, e2, e _ (by unfold Sys.TAB; omega)]; exact h.2.2 k hk⟩
def Stuck (K : X86KState) : Prop := ∀ o t, x86KStep (tuned K o t) = none
section
variable {E : Carry.Env} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} {P : List Order → Bool → Prop}
/-- where an `int` stands the flat machine is stuck -/
theorem int_here {p : Box.Places} (hp : Room p) (g : p.Good) {K : X86KState} {q : Box.X64.Sys} (H : Flat.Held p K q) (cd : (view q.real p.tables)[q.pc.toBitVec]? = some 0xCD) : Stuck K := by
  intro o t; show x86KStep _ = none; unfold x86KStep tuned; dsimp only
  have : x86Decode K.core.pc (x86Fetch K.code (UInt64.ofBitVec K.core.pc.toBitVec)) = none := by
    unfold x86Fetch; rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from rfl, List.map_cons, List.takeWhile_cons, show UInt64.ofBitVec K.core.pc.toBitVec + (0 : Nat).toUInt64 = UInt64.ofBitVec K.core.pc.toBitVec from UInt64.add_zero _]
    cases y : K.code (UInt64.ofBitVec K.core.pc.toBitVec) with
    | none => rfl
    | some b =>
      obtain ⟨g', g1, g2, _, g4⟩ := H.code _ b y
      rw [view_get, ← H.pc, Box.box_tables _ hp g _ H.tables _ (BitVec.isLt _), show K.core.pc.toBitVec.toNat = (UInt64.ofBitVec K.core.pc.toBitVec).toNat from rfl, g1] at cd
      simp only [g2, if_true, g4] at cd; cases Option.some.inj cd
      exact int_stuck _ _
  rw [this]
/-- **record 9**: from the context before it to the context behind it -/
theorem nine {fetch : Fetch} {K : X86KState} {v u : Sys.State} {w : Nat} {h : Nat → UInt64} {stop : UInt64} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = stop) (H : Here E Good Q P K w h) (hK : At K v.mem False) (R : Reads fetch K.code) (I : Ints fetch) (T : Paged v.mem) (N : Nine' fetch stop (Sys.PRC 0) v u) :
    ∃ K' w' h', At K' u.mem (Asking u) ∧ Keeps K K' ∧ Here E Good Q P K' w' h' ∧ (Asking u → Stuck K') ∧ (UInt64.ofBitVec K'.core.pc.toBitVec ≠ stop) := by
  obtain ⟨c, n, z, q, X, nc⟩ := N rfl; obtain ⟨hs, hg⟩ := Box.X64.places_good (by decide : 0 < 4) T.1 (Sys.n8_lt _ _) T.2.1
  obtain ⟨k, st⟩ := X.steps; have hz := at_held hK X.cpu X.pc X.before T.2.2; have st := whole hs hg hQ I nc H hz R st
  obtain ⟨K', w', h', H1, H2, H3⟩ := came hs hg hQ I n nc H hz R st
  exact ⟨K', w', h', held_at H1 X.cpu' X.pc' fun i hi => X.after _ (by unfold Sys.MEM; omega) (by unfold Sys.MEM Sys.PRC; omega), H2, H3, fun a => int_here hs hg H1 (X.asks a).1, fun e => nc (.last st (by unfold at_; rw [← H1.pc]; exact e))⟩
/-- record 9 changes the context and the memory of its process, nothing else -/
theorem nine_keeps {fetch : Fetch} {v u : Sys.State} (T : Paged v.mem) (N : Nine fetch (Sys.PRC 0) v u) : (∀ (i : Nat), i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → u.mem i = v.mem i) ∧ u.disk = v.disk := by
  obtain ⟨c, n, z, q, X⟩ := N rfl; obtain ⟨hs, hg⟩ := Box.X64.places_good (by decide : 0 < 4) T.1 (Sys.n8_lt _ _) T.2.1
  refine ⟨fun i hi o => ?_, X.disk⟩
  have ld : Box.Loaded (Sys.pl (Sys.real v.mem) (Sys.n8 v.mem (Sys.CEL + 56)) 0) z.real := fun k hk => by rw [← Sys.tb_eq, ← T.2.2 k hk, X.before _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
  obtain ⟨k, st⟩ := X.steps; rw [X.after i (by omega) o, X.before i (by omega)]
  exact Box.X64.walk_safe hs hg (Box.X64.part_walk st) ld _ (by unfold Box.X64.Writable Sys.pl Sys.MEM; dsimp only; omega)
/-- **what the disk has been told, in the words of `saved`**: `l` are the orders `o` of the process, on the partition `p`. `f`: the disk has not said yes to one of them; then `l` may have that one more -/
structure Fit (E : Carry.Env) (Good : List Order → Prop) (p : Sandbox.Space) (disk : Nat → List UInt8) (l o : List Order) (f : Bool) : Prop where
  good : Good o
  clean : f = false → l = o.map (Carry.out p) ∧ Carry.view disk p = done E.disk o
  all : ∃ l1, l = l1.map (Carry.out p) ∧ Good l1
/-- **what holds between two rounds while the command runs** -/
structure Now (X : Sys.Mem → Prop) (L Kr : Sandbox.Rights) (D : Nat → Nat → List UInt8) (d : Nat) (p : Sandbox.Space) (s : Sys.State) : Prop where
  runs : Sys.Runs X L Kr D d s
  first : Sys.n8 s.mem (Sys.CEL + 112) = 0
  phase : Sys.phase s = 8 ∨ Sys.phase s = 11 ∨ Sys.phase s = 12
  p11 : Sys.phase s = 11 → ¬ Asking s
  p12 : Sys.phase s = 12 → Asking s
  full : ∀ (b : Nat), (s.disk d b).length = 512
  rights : Sys.rightsOf s.mem 0 = ⟨[p], [p], false, false, false⟩
variable {X : Sys.Mem → Prop} {L Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {p : Sandbox.Space} {comp : Proven.Top.Alloc.CompiledA} {fetch : Fetch}
/-- and the process, with the orders `l` until now -/
structure With' (E : Carry.Env) (Good : List Order → Prop) (Q : X86KState → List Order → Bool → Prop) (comp : Proven.Top.Alloc.CompiledA) (fetch : Fetch) (d : Nat) (p : Sandbox.Space) (s : Sys.State) (l : List Order) (K : X86KState) : Prop where
  at' : At K s.mem (Asking s)
  room : Carry.Room K
  loaded : Carry.Loaded E comp K.code
  reads : Reads fetch K.code
  here : ∃ u h, Here E Good Q (Fit E Good p (s.disk d) l) K u h
  stuck : Asking s → Stuck K
  off : UInt64.ofBitVec K.core.pc.toBitVec ≠ E.stop
theorem now_next {N : Nat → Sys.State → Sys.State → Prop} {s t : Sys.State} {l : List Order} (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (W : Now X L Kr D d p s) (g : Sys.Log N d (Sys.m s.next) s t l)
    (e : ∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → t.mem i = s.mem i) (f : Sys.phase t = 8 ∨ Sys.phase t = 11 ∨ Sys.phase t = 12) (h11 : Sys.phase t = 11 → ¬ Asking t) (h12 : Sys.phase t = 12 → Asking t) : Now X L Kr D d p t := by
  have run : Sys.running (Sys.n8 s.mem (Sys.CEL + 32)) := by have := W.phase; unfold Sys.phase at this; unfold Sys.running; omega
  have few := (W.runs.1.inv.rows 0 (by decide)).1
  refine ⟨Sys.runs_on hX W.runs run t (Sys.log_exec g), ?_, f, h11, h12, Sys.log_full g W.full, ?_⟩
  · rw [← W.first]; exact Sys.n8_congr fun i hi => e _ (by unfold Sys.Fixed; omega) (by unfold Sys.CEL; omega) (by unfold Sys.CEL Sys.PRC; omega)
  · rw [← W.rights]; unfold Sys.rightsOf Sys.rightsIn
    rw [((Sys.table_congr (fun i hi => (e _ (by unfold Sys.Fixed Sys.ROW Sys.PRC; omega) (by unfold Sys.ROW Sys.PRC; omega) (by unfold Sys.ROW; omega)).symm) few).1).symm,
      Sys.n8_congr (m := t.mem) (m' := s.mem) (a := Sys.WORD 0) (a' := Sys.WORD 0) fun i hi => e _ (by unfold Sys.Fixed Sys.WORD Sys.PRC; omega) (by unfold Sys.WORD Sys.PRC; omega) (by unfold Sys.WORD; omega)]
/-- after an answer `typed86` goes on, and the orders fit again -/
theorem served_goes {w : Sandbox.World} (al : Carry.Alone w p) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64) {K K1 : X86KState} {q : Sandbox.Ask} {o1 : List Order} {a : Carry.Ask} {k : Nat} (A : Carry.Asks E (Carry.cpuOf K) a)
    (G' : ∀ s', Carry.After E o1 K a s' → Carry.Goes E Good Q s' (if (Carry.cpuOf s').reg 0 = 0 then o1 ++ a.orders else o1) ((Carry.cpuOf s').reg 0 ≠ 0) k) (hq : Carry.request K = some q) (V : Carry.Served w K q K1) (hd : Carry.view w.disk p = done E.disk o1) :
    Carry.ordered q = a.orders.map (Carry.out p) ∧ Carry.view (Sandbox.serve w 0 q).1.disk p = done E.disk (o1 ++ a.orders) ∧ Carry.Goes E Good Q K1 (if (Carry.cpuOf K1).reg 0 = 0 then o1 ++ a.orders else o1) ((Carry.cpuOf K1).reg 0 ≠ 0) k := by
  obtain ⟨q', e1, e2, _, e4, e5⟩ := Carry.serve_in al first count fits A; cases hq.symm.trans e1
  refine ⟨e2, by rw [e4, hd, Files.done_append], G' _ ⟨V.code, V.pc, ⟨V.regs, fun b hb => ?_, fun hb => ?_⟩, V.there⟩⟩
  · rcases e5 with ⟨b', rfl, rfl, sv⟩ | ⟨no, _⟩
    · cases hb; refine ⟨V.read _ rfl, fun z => ?_⟩
      have := V.yes z; rw [sv] at this; rw [this, hd]
    · exact absurd hb (no b)
  · rcases e5 with ⟨b', rfl, _⟩ | ⟨_, no⟩
    · exact absurd rfl (hb b')
    · exact V.other no
/-- it waits at `int 0x80`: what it asks for is a request that `sys` knows -/
theorem waits {s : Sys.State} {l : List Order} {K : X86KState} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (W : With' E Good Q comp fetch d p s l K) (ask : Asking s) :
    ∀ u h, Here E Good Q (Fit E Good p (s.disk d) l) K u h → ∀ (k : Nat) (o : Nat → UInt64), With o 0 u h → ∃ k' ≥ k, ∃ o1 a, Fit E Good p (s.disk d) l o1 false ∧ Carry.Asks E (Carry.cpuOf K) a ∧ Good (o1 ++ a.orders) ∧
      ∀ s', Carry.After E o1 (tuned K o u) a s' → Carry.Goes E Good Q s' (if (Carry.cpuOf s').reg 0 = 0 then o1 ++ a.orders else o1) ((Carry.cpuOf s').reg 0 ≠ 0) k' := by
  intro u h H k o w
  obtain ⟨k', lk, o1, f, G, F⟩ := H (k + 1) o w
  rcases goes_stuck G (by omega) (W.stuck ask o u) with qs | ⟨rfl, _, _, a, A, gd, G'⟩
  · exact absurd (hQ _ _ _ qs) W.off
  · exact ⟨k', by omega, o1, a, F, A, gd, G'⟩
theorem At.iff {K : X86KState} {m : Sys.Mem} {A B : Prop} [Decidable A] [Decidable B] (h : At K m A) (e : A ↔ B) : At K m B := ⟨h.cpu, by rw [h.pc]; by_cases a : A <;> simp [a, ← e], h.data, h.code⟩
theorem kept_18 (m : Sys.Mem) : Sys.kept m 0 18 = why m (Sys.PRC 0) := rfl
theorem fixed_why {m m' : Sys.Mem} (e : ∀ (i : Nat), Sys.Fixed i → m' i = m i) : why m' (Sys.PRC 0) = why m (Sys.PRC 0) := Sys.n8_congr fun i hi => e _ (by unfold Sys.Fixed Sys.PRC; omega)
theorem With'.keeps {s t : Sys.State} {l l' : List Order} {K K' : X86KState} (W : With' E Good Q comp fetch d p s l K) (k : Keeps K K') (a : At K' t.mem (Asking t)) (h : ∃ u h, Here E Good Q (Fit E Good p (t.disk d) l') K' u h) (st : Asking t → Stuck K') (off : UInt64.ofBitVec K'.core.pc.toBitVec ≠ E.stop) : With' E Good Q comp fetch d p t l' K' :=
  ⟨a, W.room.kept k.1 k.2, by rw [k.1]; exact W.loaded, by rw [k.1]; exact W.reads, h, st, off⟩
/-- **One round of `sys` while the command runs, up to its run in ring 3.** One of three: `v` is the machine at record 9 of this round, `u` behind it, and the process `K1` has its answer, if it had asked for something; the command is over, and the disk has been told one flush more; or `sys` waits, and the process is as before -/
theorem ready {N : Nat → Sys.State → Sys.State → Prop} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64) (hd : d < 4294967296) {s t : Sys.State} {l l' : List Order} {K : X86KState}
    (W : Now X L Kr D d p s) (V : With' E Good Q comp fetch d p s l K) (g : Sys.Log N d (Sys.m s.next) s t l') :
    (∃ (v u : Sys.State) (K1 : X86KState) (w' : Nat) (h' : Nat → UInt64), (∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → v.mem i = s.mem i) ∧ (At K1 v.mem False) ∧ (Keeps K K1) ∧ (Here E Good Q (Fit E Good p (v.disk d) (l ++ l')) K1 w' h') ∧ (Sys.Rest N 0 v u t)) ∨
      (Sys.phase t = 19 ∧ l' = [.flush] ∧ t.disk = s.disk) ∨ ((Sys.phase t = 11 ∨ Sys.phase t = 12) ∧ (Sys.phase t = 12 → Asking s) ∧ (Sys.phase t = 11 → ¬ Asking s) ∧ (Sys.Quiet s t) ∧ (l' = [])) := by
  let w : Sandbox.World := ⟨⟨[p], [p], false, false, false⟩, s.disk d, [⟨[p], [p], false, false, false⟩], [], 0, 0, Sandbox.blank, (0, 0)⟩
  have al : Carry.Alone w p := rfl
  have ask : ∀ (_ : Sys.phase s = 12 ∨ Sys.kept s.mem 0 18 = 128), Asking s := fun h => h.elim W.p12 id
  rcases Sys.answers N X L Kr D d s t l' w W.runs hd W.first W.phase W.full rfl (by rw [W.rights]; rfl) g with ⟨q, v, u, hq, h, ⟨o, r, _, _, R9⟩, A⟩ | ⟨v, u, h, ⟨o, r, _, _, R9⟩, qu, rfl⟩ | ⟨h, h12, h11, qu, rfl⟩ | ⟨h, rfl, dk⟩ | ⟨h, no⟩
  · -- an answer
    have M := waits hQ V (ask h)
    · obtain ⟨w', h', H⟩ := V.here
      obtain ⟨_, _, _, a, _, As, _, _⟩ := M w' h' H 0 h' (fun j _ => by rw [Nat.zero_add])
      obtain ⟨K1, a1, sv, r0, k1, e1⟩ := answered_at (V.at'.iff (iff_true_intro (ask h))) V.room As hq A
      have rq : Carry.request K = some q := ((same_request V.at' V.room As).1).symm.trans hq
      refine .inl ⟨v, u, K1, w', h', e1, a1, k1, fun k o hw => ?_, R9⟩
      obtain ⟨k', lk, o1, a', F, As', gd, G'⟩ := M w' h' H k o hw
      obtain ⟨c1, c2⟩ := F.clean rfl
      obtain ⟨g1, g2, g3⟩ := served_goes (K := tuned K o w') (K1 := tuned K1 o w') (w := w) al first count fits As' G' rq ⟨sv.code, sv.pc, sv.regs, sv.there, sv.read, sv.other, sv.yes⟩ c2
      have oq : Sys.ordered q = a'.orders.map (Carry.out p) := by rw [← g1]; cases q <;> rfl
      refine ⟨k', lk, _, _, g3, ?_⟩
      have r0' : ((Carry.cpuOf (tuned K1 o w')).reg 0).toNat = Sys.kept v.mem 0 0 := r0
      by_cases z : (Carry.cpuOf (tuned K1 o w')).reg 0 = 0
      · obtain ⟨_, y2, y3⟩ := A.yes (by rw [← r0', z]; rfl)
        rw [if_pos z]; exact ⟨gd, fun _ => ⟨by rw [y3, oq, c1, List.map_append], by rw [y2]; exact g2⟩, _, by rw [y3, oq, c1, ← List.map_append], gd⟩
      · rw [if_neg z]; refine ⟨F.good, fun h => absurd h (by simp [z]), ?_⟩
        rcases A.no (by rw [← r0']; exact fun y => z (UInt64.toNat_inj.1 y)) with rfl | rfl
        · exact ⟨o1, by rw [List.append_nil, c1], F.good⟩
        · exact ⟨o1 ++ a'.orders, by rw [oq, c1, List.map_append], gd⟩
  · -- an interrupt is over
    have na : ¬ Asking s := h.elim W.p11 id
    obtain ⟨w', h', H⟩ := V.here
    exact .inl ⟨v, u, K, w', h', fun i f _ _ => qu.mem i f, (V.at'.iff (iff_false_intro na)).still qu.mem, ⟨rfl, fun _ => rfl⟩, by rw [qu.disk, List.append_nil]; exact H, R9⟩
  · -- it waits
    exact .inr (.inr ⟨h, h12, h11, qu, rfl⟩)
  · exact .inr (.inl ⟨h, rfl, dk⟩)
  · -- it never asks for anything else
    have M := waits hQ V (ask h)
    · obtain ⟨w', h', H⟩ := V.here
      obtain ⟨_, _, _, a, _, As, _, _⟩ := M w' h' H 0 h' (fun j _ => by rw [Nat.zero_add])
      exact absurd no (same_request V.at' V.room As).2
/-- **One round of `sys` while the command runs.** The process does not come to its end in it (that is, to the end of the piece rounds.lean: `Nine'`). One of two: the command is over, and the disk has been told one flush more; or the next round finds all as before -/
theorem round (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64) (hd : d < 4294967296) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (I : Ints fetch) {s t : Sys.State} {l l' : List Order} {K : X86KState}
    (W : Now X L Kr D d p s) (V : With' E Good Q comp fetch d p s l K) (g : Sys.Log (Nine' fetch E.stop) d (Sys.m s.next) s t l') :
    (Sys.phase t = 19 ∧ l' = [.flush] ∧ t.disk = s.disk) ∨ (Now X L Kr D d p t ∧ ∃ K', (K'.code = K.code) ∧ With' E Good Q comp fetch d p t (l ++ l') K') := by
  have pg : Paged s.mem := by have := hX _ W.runs.1.inv.more 0 (by decide); exact ⟨this.1, this.2.1, this.2.2.1⟩
  have pgs : ∀ {v : Sys.State}, (∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → v.mem i = s.mem i) → Paged v.mem := fun e => pg.still fun i hi => e i (by unfold Sys.Fixed Sys.CEL; omega) (by omega) (by unfold Sys.PRC; omega)
  -- the process goes on: record 9, and the rest of the round
  have on : ∀ {v u : Sys.State} {K1 : X86KState} {w' : Nat} {h' : Nat → UInt64} {d0 : List Order}, (∀ (i : Nat), Sys.Fixed i → i < 0x2000000 → (i < Sys.PRC 0 ∨ Sys.PRC 0 + 1024 ≤ i) → v.mem i = s.mem i) → At K1 v.mem False → Keeps K K1 → Here E Good Q (Fit E Good p (v.disk d) d0) K1 w' h' → Sys.Rest (Nine' fetch E.stop) 0 v u t →
      Now X L Kr D d p t ∧ ∃ K', (K'.code = K.code) ∧ With' E Good Q comp fetch d p t d0 K' := by
    intro v u K1 w' h' d0 e a k H ⟨n9, qu, p8⟩
    have N := n9.2.2.1 rfl
    obtain ⟨n1, n2⟩ := nine_keeps (pgs e) (N.plain)
    have dk : t.disk = v.disk := qu.disk.trans n2
    obtain ⟨K', w2, h2, a', k', H', st, off⟩ := nine hQ H a (by rw [k.1]; exact V.reads) I (pgs e) N
    · have iff : Asking u ↔ Asking t := by unfold Asking; rw [fixed_why qu.mem]
      refine ⟨now_next hX W g (fun i f hi o => by rw [qu.mem i f, n1 i hi o, e i f hi o]) (.inl p8) (fun z => by rw [p8] at z; cases z) (fun z => by rw [p8] at z; cases z), K', (k.trans k').1, V.keeps (k.trans k') ((a'.still qu.mem).iff iff) ⟨w2, h2, by rw [dk]; exact H'⟩ (fun z => st (iff.2 z)) off⟩
  rcases ready hQ first count fits hd W V g with ⟨v, u, K1, w', h', e1, a1, k1, H, R9⟩ | r | ⟨h, h12, h11, qu, rfl⟩
  · exact .inr (on e1 a1 k1 H R9)
  · exact .inl r
  · -- it waits
    have iff : Asking s ↔ Asking t := by unfold Asking; rw [fixed_why qu.mem]
    exact .inr ⟨now_next hX W g (fun i f _ _ => qu.mem i f) (.inr h) (fun z y => h11 z (iff.2 y)) (fun z => iff.1 (h12 z)), K, rfl, V.keeps ⟨rfl, fun _ => rfl⟩ ((V.at'.still qu.mem).iff iff) (by rw [qu.disk, List.append_nil]; exact V.here) (fun z => V.stuck (iff.2 z)) V.off⟩
/-- **the rounds from `b` on, for as long as the command runs, and what the disk is told in them** -/
inductive Line (N : Nat → Sys.State → Sys.State → Prop) (d : Nat) (b : Sys.State) : Sys.State → List Order → Prop
  | start : Line N d b b []
  | round {s t l l'} : Line N d b s l → (Sys.phase s = 8 ∨ Sys.phase s = 11 ∨ Sys.phase s = 12) → Sys.Log N d (Sys.m s.next) s t l' → Line N d b t (l ++ l')
/-- **where it begins**: the process was at `K` at some moment of a run in ring 3, any number of steps ago, and `b` is the machine right behind this run -/
def FirstRun (fetch : Fetch) (K : X86KState) (b : Sys.State) (R : (Nat → Choice) → Nat → Box.X64.Sys → Prop) : Prop := ∃ (c : Nat → Choice) (n : Nat) (z q : Box.X64.Sys), (R c n z) ∧ Flat.Held (Sys.pl (Sys.real b.mem) (Sys.n8 b.mem (Sys.CEL + 56)) 0) K z ∧ (∃ (k : Nat), part (Sys.real b.mem + Sys.TAB 0) fetch c n k z = some q) ∧
  (cpuOf b.mem (Sys.PRC 0) = q.cpu) ∧ (pcOf b.mem (Sys.PRC 0) = if Asking b then q.pc + 2 else q.pc) ∧ (∀ (i : Nat), i < 0x4000000 → b.mem (Sys.MEM 0 + i) = q.real (Sys.real b.mem + (Sys.MEM 0 + i))) ∧ (Asking b → (view q.real (Sys.real b.mem + Sys.TAB 0))[q.pc.toBitVec]? = some 0xCD)
/-- the same, and in this run the process has not come to its end `stop` -/
def Begins (fetch : Fetch) (stop : UInt64) (K : X86KState) (b : Sys.State) : Prop := FirstRun fetch K b fun c n z => ¬ Comes (Sys.real b.mem + Sys.TAB 0) fetch c stop n z
/-- the same, and in this run the process has come to its end `stop` already: so it has asked for nothing before -/
def EndsAtOnce (fetch : Fetch) (stop : UInt64) (K : X86KState) (b : Sys.State) : Prop := FirstRun fetch K b fun c n z => Comes (Sys.real b.mem + Sys.TAB 0) fetch c stop n z
/-- what holds after any number of rounds -/
theorem line (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop) (first : E.first = p.first) (count : E.count = p.count) (fits : p.first + p.count ≤ 2 ^ 64) (hd : d < 4294967296) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (I : Ints fetch) {b s : Sys.State} {l : List Order} {K : X86KState}
    (W : Now X L Kr D d p b) (B : Begins fetch E.stop K b) (room : Carry.Room K) (loaded : Carry.Loaded E comp K.code) (R : Reads fetch K.code) (g0 : Good []) (disk0 : E.disk = Carry.view (b.disk d) p)
    (free : ∀ (o : Nat → UInt64) (u : Nat) (k : Nat), Carry.Goes E Good Q (tuned K o u) [] false k) (r : Line (Nine' fetch E.stop) d b s l) :
    (Sys.phase s = 19 ∧ ∃ l0 l1, l = l0 ++ [.flush] ∧ l0 = l1.map (Carry.out p) ∧ Good l1) ∨ (Now X L Kr D d p s ∧ ∃ K', (K'.code = K.code) ∧ With' E Good Q comp fetch d p s l K') := by
  induction r with
  | start =>
    obtain ⟨c, n, z, q, nc, H, st, c1, c2, c3, int⟩ := B
    have pg := hX _ W.runs.1.inv.more 0 (by decide)
    obtain ⟨hs, hg⟩ := Box.X64.places_good (by decide : 0 < 4) pg.1 (Sys.n8_lt _ _) pg.2.1
    have h0 : Here E Good Q (Fit E Good p (b.disk d) []) K 0 (fun _ => 0) := fun k o _ => ⟨k, Nat.le_refl _, [], false, free o 0 k, g0, fun _ => ⟨rfl, disk0.symm⟩, [], rfl, g0⟩
    obtain ⟨k, st⟩ := st; have st := whole hs hg hQ I nc h0 H R st
    obtain ⟨K', u', h', H1, H2, H3⟩ := came hs hg hQ I n nc h0 H R st
    · exact .inr ⟨W, K', H2.1, held_at H1 c1 c2 c3, room.kept H2.1 H2.2, by rw [H2.1]; exact loaded, by rw [H2.1]; exact R, ⟨u', h', H3⟩, fun a => int_here hs hg H1 (int a), fun e => nc (.last st (by unfold at_; rw [← H1.pc]; exact e))⟩
  | @round s t l l' _ f g ih =>
    rcases ih with ⟨p19, _⟩ | ⟨W', K', kc, V⟩
    · rw [p19] at f; omega
    · rcases round hQ first count fits hd hX I W' V g with ⟨p19, rfl, _⟩ | ⟨x1, K2, x2, x3⟩
      · obtain ⟨u, h, H⟩ := V.here; obtain ⟨_, _, o1, f, _, F⟩ := H 0 h (fun j _ => by rw [Nat.zero_add]); obtain ⟨l1, e, g1⟩ := F.all
        exact .inl ⟨p19, l, l1, rfl, e, g1⟩
      · exact .inr ⟨x1, K2, x2.trans kc, x3⟩
end
/-! ## The power goes -/
theorem done_told {ws : List Order} (nf : .flush ∉ ws) : ∀ (D : Files.Disk) (i : Nat), done D ws i = D i ∨ .write i (done D ws i) ∈ ws := by
  induction ws with
  | nil => exact fun _ _ => .inl rfl
  | cons a ws ih =>
    intro D i; cases a with
    | flush => exact absurd (List.mem_cons_self ..) nf
    | write b x =>
      have nf' : Order.flush ∉ ws := fun h => nf (.tail _ h)
      rcases ih nf' (Files.set D b x) i with h | h
      · by_cases e : i = b
        · have h : done (Files.set D b x) ws i = x := h.trans (if_pos e)
          right; show Order.write i (done (Files.set D b x) ws i) ∈ _; rw [h, e]; exact List.mem_cons_self ..
        · exact .inl (h.trans (if_neg e))
      · exact .inr (.tail _ h)
/-- one flush more at the end: the disk can have nothing that it could not have before -/
theorem stop_last {d0 d' : Files.Disk} {l : List Order} (h : Stop d0 (l ++ [.flush]) d') : Stop d0 l d' := by
  generalize e : l ++ [Order.flush] = k at h
  induction h generalizing l with
  | now => exact .now ..
  | some D ws rest D' a nf =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨r, x, rfl⟩
    · rw [List.append_nil] at e; exact absurd (by rw [← e]; simp) nf
    · rw [List.concat_eq_append, ← List.append_assoc] at e; obtain ⟨rfl, _⟩ := List.append_inj' e rfl; exact .some _ _ _ _ a nf
  | later D ws rest D' nf h ih =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨r, x, rfl⟩
    · obtain ⟨rfl, _⟩ := List.append_inj' e rfl; have := Carry.stop_nil h; subst this
      have := Stop.some D l [] (done D l) (done_told nf D) nf; rwa [List.append_nil] at this
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e; obtain ⟨rfl, e⟩ := List.append_inj' e rfl
      have e := (List.cons.inj (List.append_cancel_left e)).1; subst e; exact .later _ _ _ _ nf (ih (by rw [List.concat_eq_append]))
/-- **What a power cut leaves**: the tree of the partition is the old one, or the one after the operation that was typed; and no block outside of it has changed -/
def Kept (d0 d' : Nat → List UInt8) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) : Prop :=
  ((tree (Carry.view d' p) = tree (Carry.view d0 p)) ∨ (∃ (old : List UInt8) (op : Op), Files.Copied (tree (Carry.view d0 p)) cmd words old ∧ wanted old cmd words = .ok op ∧ tree (Carry.view d' p) = op.after (tree (Carry.view d0 p)))) ∧ (∀ (b : Nat), ¬ p.has b → d' b = d0 b)
theorem good_kept {E : Carry.Env} {d0 d' : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} (full : ∀ (b : Nat), (d0 b).length = 512) (disk : E.disk = Carry.view d0 p) {l : List Order} (good : Carry.Early (Carry.Meant E p.count cmd words) l) (cut : Stop d0 (l.map (Carry.out p)) d') : Kept d0 d' p cmd words := by
  have still : d' = d0 → Kept d0 d' p cmd words := fun e => by subst e; exact ⟨.inl rfl, fun _ _ => rfl⟩
  rcases good with rfl | ⟨l, rfl, good⟩
  · exact still (Carry.stop_nil cut)
  have cut := Carry.stop_flush (show Stop d0 (.flush :: l.map (Carry.out p)) d' from cut)
  rcases good with rfl | ⟨os, ⟨old, op, cd, hw, h⟩, r, rfl⟩
  · exact still (Carry.stop_nil cut)
  · rw [disk] at h cd
    obtain ⟨c1, c2⟩ := Carry.stop_view cut rfl fun b x m => (Files.inside _ _ _ _ _ _ (fun i => full _) h (List.mem_append_left _ m)).2.1
    exact ⟨(Files.safe _ _ _ _ _ (fun i => full _) h (Carry.stop_more c1 r)).imp id fun e => ⟨old, op, cd, hw, e⟩, c2⟩
/-- the disk has been told a beginning of the orders of `change`, for the operation that the words mean; or this and one flush more -/
def Orders (E : Carry.Env) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (l : List Order) : Prop := ∃ (l1 : List Order), ((l = l1.map (Carry.out p)) ∨ (l = l1.map (Carry.out p) ++ [.flush])) ∧ (Carry.Early (Carry.Meant E p.count cmd words) l1)
/-- each order to write is one for a block of the partition -/
def Inside (p : Sandbox.Space) (l : List Order) : Prop := ∀ (b : Nat) (x : List UInt8), .write b x ∈ l → p.has b
theorem Orders.inside {E : Carry.Env} {d0 : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {l : List Order} (full : ∀ (b : Nat), (d0 b).length = 512) (disk : E.disk = Carry.view d0 p) (h : Orders E p cmd words l) : Inside p l := by
  obtain ⟨l1, e, g⟩ := h
  have w : ∀ (s : Nat) (x : List UInt8), .write s x ∈ l1 → s < p.count := fun s x m => by
    rcases g with rfl | ⟨l2, rfl, g⟩
    · cases m
    · rcases List.mem_cons.1 m with m | m
      · cases m
      · rcases g with rfl | ⟨os, ⟨old, op, _, _, h⟩, r, rfl⟩
        · cases m
        · rw [disk] at h; exact (Files.inside _ _ _ _ _ _ (fun i => full _) h (List.mem_append_left _ m)).2.1
  intro b x m
  have m : .write b x ∈ l1.map (Carry.out p) := by
    rcases e with rfl | rfl
    · exact m
    · rcases List.mem_append.1 m with m | m
      · exact m
      · simp at m
  obtain ⟨o, m1, e⟩ := List.mem_map.1 m
  cases o with
  | write s y => cases e; have := w s _ m1; unfold Sandbox.Space.has; omega
  | flush => cases e
theorem Orders.kept {E : Carry.Env} {d0 d' : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {l : List Order} (full : ∀ (b : Nat), (d0 b).length = 512) (disk : E.disk = Carry.view d0 p) (h : Orders E p cmd words l) (cut : Stop d0 l d') : Kept d0 d' p cmd words := by
  obtain ⟨l1, rfl | rfl, g⟩ := h
  · exact good_kept full disk g cut
  · exact good_kept full disk g (stop_last cut)
/-- what the disk has been told: the assumptions are those of `joined` -/
theorem joined_orders {X : Sys.Mem → Prop} {L Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {p : Sandbox.Space} {comp : Proven.Top.Alloc.CompiledA} {fetch : Fetch} {E : Carry.Env} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {b s : Sys.State} {l l' : List Order}
    (hd : d < 4294967296) (fits : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (now : Now X L Kr D d p b)
    (reads : Reads fetch K.code) (ints : Ints fetch) (handed : Carry.Handed E comp (b.disk d) p cmd words K) (begins : Begins fetch E.stop K b)
    (r : Line (Nine' fetch E.stop) d b s l) (last : (Sys.phase s ≠ 19 ∧ Sys.Cut (Nine' fetch E.stop) d (Sys.m s.next) s l') ∨ l' = []) :
    Orders E p cmd words (l ++ l') := by
  have fullE : Files.Full E.disk := by rw [handed.disk]; exact fun i => now.full _
  have G : ∀ (o : Nat → UInt64) (u k : Nat), Carry.Goes E (Carry.Early (Carry.Meant E p.count cmd words)) (Carry.Final E p.count cmd words) (tuned K o u) [] false k := fun o u k => Carry.typed86 (s := tuned K o u) fullE range ⟨handed.room.base, handed.room.own, handed.room.work, handed.room.bare⟩ handed.loaded handed.pc handed.begins handed.given k
  rcases line (fun s o f F => F.ended) handed.first handed.given.many fits hd hX ints now begins handed.room handed.loaded reads (.inl rfl) handed.disk G r with ⟨p19, l0, l1, rfl, rfl, g1⟩ | ⟨W, K', _, V⟩
  · rcases last with ⟨n, _⟩ | rfl
    · exact absurd p19 n
    · exact ⟨_, .inr (List.append_nil _), g1⟩
  · obtain ⟨u, h, H⟩ := V.here
    have told : ∃ l1, l = l1.map (Carry.out p) ∧ Carry.Early (Carry.Meant E p.count cmd words) l1 := by
      obtain ⟨_, _, _, _, _, F⟩ := H 0 h (fun j _ => by rw [Nat.zero_add]); exact F.all
    have c : (l' = [] ∨ l' = [.flush]) ∨ (Asking s ∧ ((∃ q, Sys.request s.mem 0 = some q ∧ l' = Sys.ordered q) ∨ Sys.request s.mem 0 = none)) := by
      rcases last with ⟨_, c⟩ | rfl
      · have ask : ∀ (_ : Sys.phase s = 12 ∨ Sys.kept s.mem 0 18 = 128), Asking s := fun h => h.elim W.p12 id
        rcases Sys.begun W.runs hd W.first W.phase c with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases h1 with h1 | h1 | h1
          · exact .inl (.inl h1)
          · rcases h2 with h2 | h2 | h2
            · exact .inl (.inl h2)
            · exact .inl (.inr h2)
            · exact .inr ⟨ask h2, .inl h1⟩
          · exact .inl (.inr h1)
        · exact .inr ⟨ask h1, .inr h2⟩
      · exact .inl (.inl rfl)
    rcases c with (rfl | rfl) | ⟨a, c⟩
    · obtain ⟨l1, rfl, g1⟩ := told; exact ⟨_, .inl (List.append_nil _), g1⟩
    · obtain ⟨l1, rfl, g1⟩ := told; exact ⟨_, .inr rfl, g1⟩
    · have M := waits (fun s o f F => F.ended) V a
      · obtain ⟨_, _, o1, a', F, As, gd, _⟩ := M u h H 0 h (fun j _ => by rw [Nat.zero_add])
        obtain ⟨sr, no⟩ := same_request V.at' V.room As
        rcases c with ⟨q, hq, rfl⟩ | c
        · obtain ⟨q', e1, e2, _⟩ := Carry.serve_in (w := ⟨⟨[p], [p], false, false, false⟩, s.disk d, [⟨[p], [p], false, false, false⟩], [], 0, 0, Sandbox.blank, (0, 0)⟩) rfl handed.first handed.given.many fits As
          have : q = q' := Option.some.inj ((hq.symm.trans sr).trans e1); subst this
          have oq : Sys.ordered q = a'.orders.map (Carry.out p) := by rw [← e2]; cases q <;> rfl
          exact ⟨_, .inl (by rw [(F.clean rfl).1, oq, ← List.map_append]), gd⟩
        · exact absurd c no
/-- **A command on files on the machine, and the power is cut at any moment.** `save`, `add`, `rm`, `mv`, `mkdir`, `rmdir`, `touch` or `cp` runs as process 0 of the sandbox, behind its page tables, interrupted as often as one likes, and `sys` answers it: after the cut the partition has the old tree, or the one after the operation that the typed words mean, and all else on the disk is as it was. This is said for as long as the process has not come to the end of the piece rounds.lean (`Nine'`, `Begins`): what `run.S` does behind it, a message, is not in the theorem.
`b`: the machine right behind the run in ring 3 in which the process has begun (`Begins`), with its program file loaded and started by `sys` (`Handed`); `s`: the rounds later (`Line`), and `l` what the disk has been told in them; `l'`: what it has been told in the round that is cut, the order under way included (`Cut`); if the command is over, there is none. -/
theorem joined {X : Sys.Mem → Prop} {L Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {p : Sandbox.Space} {comp : Proven.Top.Alloc.CompiledA} {fetch : Fetch} {E : Carry.Env} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {b s : Sys.State} {l l' : List Order} {d' : Nat → List UInt8}
    (hd : d < 4294967296) (fits : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (now : Now X L Kr D d p b)
    (reads : Reads fetch K.code) (ints : Ints fetch) (handed : Carry.Handed E comp (b.disk d) p cmd words K) (begins : Begins fetch E.stop K b)
    (r : Line (Nine' fetch E.stop) d b s l) (last : (Sys.phase s ≠ 19 ∧ Sys.Cut (Nine' fetch E.stop) d (Sys.m s.next) s l') ∨ l' = []) (cut : Stop (b.disk d) (l ++ l') d') :
    Kept (b.disk d) d' p cmd words := by
  exact (joined_orders hd fits range hX now reads ints handed begins r last).kept now.full handed.disk cut
/-! ## The assumptions can be met
For the processor and for the process here. A machine `b` that meets all of them together: `machine_some`, Example86.lean. That `sys` comes to such states, and that the records do what `Obeys` and `Nine` say, is seen in QEMU (sandbox/obey.py, sandbox/test.py `keep`, test/files_box.py) -/
theorem fetch_some (code : UInt64 → Option UInt8) : ∃ fetch : Fetch, Reads fetch code ∧ Ints fetch := by
  classical
  refine ⟨fun mem pc => if mem[pc.toBitVec]? = some 0xCD then none else (x86Decode pc (x86Fetch code (UInt64.ofBitVec pc.toBitVec))).map fun x => (⟨fun _ => some x.target⟩, x.instr, Int64.ofNat x.length), fun mem pc x a e => ?_, fun mem pc h => if_pos h⟩
  dsimp only; rw [if_neg, e]; · rfl
  intro cd; unfold x86Fetch at e
  rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from rfl, List.map_cons, List.takeWhile_cons, show UInt64.ofBitVec pc.toBitVec + (0 : Nat).toUInt64 = UInt64.ofBitVec pc.toBitVec from UInt64.add_zero _] at e
  cases y : code (UInt64.ofBitVec pc.toBitVec) with
  | none => rw [y] at e; cases e
  | some b => rw [y] at e; cases Option.some.inj ((a _ _ y).symm.trans cd); exact absurd (e.symm.trans (int_stuck _ _)) (by simp)
theorem areas {x : Nat} (h : Carry.sees x 1 ∨ (Rounds.WORK ≤ x ∧ x < Rounds.TOP)) : Data x := by
  unfold Data; unfold Carry.sees Carry.can Rounds.WORK Rounds.TOP at h; omega
/-- for each disk, partition and typed line there is a process that is loaded and started, behind any good page tables of `sys`, if the nano program ends within its 2 MiB of code -/
theorem process_some (some_state : X86KState) (d : Nat → List UInt8) (p : Sandbox.Space) {cmd : Cmd} {words : List _root_.Text} {comp : Proven.Top.Alloc.CompiledA} (range : p.count < 2 ^ 32) (small : (Carry.spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w)
    (made : compileNanoX86 (NanoMain.SrcC.mk Files.text) = some comp) (short : comp.code.length ≤ 0x100000) {R B : Nat} {real : Nat → UInt8} (hp : Room (Sys.pl R B 0)) (g : (Sys.pl R B 0).Good) (tables : Box.Loaded (Sys.pl R B 0) real) :
    ∃ (E : Carry.Env) (K : X86KState) (z : Box.X64.Sys), Carry.Handed E comp d p cmd words K ∧ Flat.Held (Sys.pl R B 0) K z := by
  obtain ⟨E, K, H, _, t1, t2⟩ := Carry.handed_some some_state d p range small ends made short
  obtain ⟨z, hz⟩ := Flat.held_some (K := K) hp g tables
    (fun x hx => have ⟨_, _, k⟩ := place_data (areas (t1 x hx)); ⟨_, k, rfl⟩) (t2.2) (fun a ha => ⟨_, place_code (by have := t2.1 a ha; omega), rfl, rfl⟩)
  exact ⟨E, K, z, H, hz⟩
end Joined
