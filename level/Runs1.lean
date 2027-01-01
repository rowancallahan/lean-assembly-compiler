-- SPDX-License-Identifier: GPL-2.0-only
import Player
import Stood
import Stays
import Flushless
/-! # There is always a next step
`play K r`: the run of the example's machine from `r` on, if `K k` is pressed at step `k`. Where the base's code leads (`Flow`), the run gets there, step by step, each of them one of `Plays`: no question is without an answer, and no process is called that cannot go on. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
attribute [local instance] able
open Classical in
noncomputable def next1 (c : Option Nat) (r : Real) : Real := if h : ∃ r', Plays c r r' then h.choose else r
theorem next_of {c : Option Nat} {r r' : Real} (h : Plays c r r') : next1 c r = r' := by
  have e : ∃ r', Plays c r r' := ⟨r', h⟩
  unfold next1; rw [dif_pos e]; exact plays_one e.choose_spec h
noncomputable def play (K : Nat → Option Nat) (r : Real) : Nat → Real
  | 0 => r
  | k + 1 => next1 (K k) (play K r k)
/-- what is pressed later changes nothing before -/
theorem play_same {K K' : Nat → Option Nat} {r : Real} {m : Nat} (h : ∀ (k : Nat), k < m → K k = K' k) : ∀ (k : Nat), k ≤ m → play K r k = play K' r k := by
  intro k; induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro hk; show next1 _ _ = next1 _ _; rw [h k (by omega), ih (by omega)]
/-- the piece of a run that is looked at: everything may be asked for; a process is called only if it can go on; `q`: whether there may be calls of record 14 -/
@[reducible] def mine (q : Prop) : Scope := ⟨fun _ _ => True, fun _ _ => True, fun a b m => ∃ (j : Nat), (j < 4) ∧ (a = Sys.PRC j) ∧ (b = Sys.TAB j) ∧ (Sys.Right m j) ∧ (Level.Put m), q⟩
/-- from step `i` to step `j` each step is one, and `W` holds where the firmware is called -/
def Goes1 (W : Cpu → Prop) (K : Nat → Option Nat) (p : Nat → Real) (i j : Nat) : Prop := ∀ (k : Nat), i ≤ k → k < j → (Plays (K k) (p k) (p (k + 1))) ∧ (pcOf (p k).cpu = able.gate → W (cpuOf (p k).cpu))
theorem Goes1.join {W : Cpu → Prop} {K : Nat → Option Nat} {p : Nat → Real} {i j l : Nat} (h : Goes1 W K p i j) (h' : Goes1 W K p j l) : Goes1 W K p i l := fun k a b => by
  by_cases x : k < j
  · exact h k a x
  · exact h' k (by omega) b
section
variable [P : Progs] {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8}
theorem runs_join {s t u : x86K.State} (h : Runs x86K s t) (h' : Runs x86K t u) : Runs x86K s u := by
  induction h with
  | stop => exact h'
  | step e _ ih => exact .step e (ih h')
/-- behind a jump the memory is there, as before -/
theorem far_room {s s' : X86KState} {r : Nat} {l : List Ins} {c : Cpu} (h : Is s (.jr r :: l) c) (e : x86K.step s = some s') : Room s' := by
  obtain ⟨s2, e1, e2, e3, _⟩ := far_ok h; cases e1.symm.trans e; exact moved h.room e2 e3
theorem Like.puts [S : Scope] {c c2 : Cpu} (e : Like c c2) (h : Puts c) : Puts c2 := by
  have r0 := e.reg 0 (by decide); have r1 := e.reg 1 (by decide); have r2 := e.reg 2 (by decide); have r8 := e.reg 8 (by decide); have r15 := e.reg 15 (by decide); have m := e.mem
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← r0, ← r8, ← r15, ← m]; exact h1
  · rw [← r0, ← r1, ← r8, ← r15]; exact h2
  · rw [← r0, ← r1, ← r2, ← r15]; exact h3
  · unfold Flushing at h4 ⊢; rw [← r15]; exact h4
/-- our code takes its steps without asking anybody -/
theorem leads_runs (hP : Programs P src comp C) {U : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (L : Leads U l c) :
    ∀ (s : X86KState), Is s l c → s.code = C → ∃ (s' : X86KState) (l' : List Ins) (c' : Cpu), (Runs x86K s s') ∧ (U l' c') ∧ (Is s' l' c') ∧ (s'.code = C) := by
  induction L with
  | now q => exact fun s h e => ⟨s, _, _, .stop, q, h, e⟩
  | through e _ ih =>
    intro s h hc; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this
    obtain ⟨s2, l2, c2, h1, h2⟩ := ih s' e2 ((runs_code e1).trans hc); exact ⟨s2, l2, c2, runs_join e1 h1, h2⟩
  | goes e pl _ ih =>
    intro s h hc; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this pl
    obtain ⟨s2, l2, c2, h1, h2⟩ := ih s' e2 ((runs_code e1).trans hc); exact ⟨s2, l2, c2, runs_join e1 h1, h2⟩
  | back e pl _ ih =>
    intro s h hc; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    have I := land R pl (e4.trans e)
    obtain ⟨s2, l2, c2, h1, h2⟩ := ih s' ⟨R, I.code, fun k hk => by rw [e3]; exact h.regs k hk, by unfold memOf; rw [e3]; exact h.mem, by unfold Flags; rw [e3]; exact h.flags⟩ (e2.trans hc)
    exact ⟨s2, l2, c2, .step e1 h1, h2⟩
  | @run r l c k n o hk hn e e7 e6 e2' e4' e8 ho e15 _ ih =>
    intro s h hc; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    obtain ⟨s2, g1, g2, g3, g4⟩ := called R (by rw [e2, hc]; exact hP) hk (c := c) (fun k hk => by rw [e3]; exact h.regs k hk) (by unfold memOf; rw [e3]; exact h.mem) (e4.trans e) ⟨hn, e7, e6, e2', e4', e8, by split at ho; exact .inr ho; exact .inl ho, e15⟩
    obtain ⟨s3, l3, c3, h1, h2⟩ := ih (cpuOf s2) g4 s2 g3 (g2.trans (e2.trans hc))
    exact ⟨s3, l3, c3, .step e1 (runs_join g1 h1), h2⟩
variable {W : Cpu → Prop} {K : Nat → Option Nat} {p : Nat → Real}
/-- the run does what `Plays` lets it do -/
def Runs1 (K : Nat → Option Nat) (p : Nat → Real) : Prop := ∀ (k : Nat) (r' : Real), Plays (K k) (p k) r' → p (k + 1) = r'
theorem play_runs (K : Nat → Option Nat) (r : Real) : Runs1 K (play K r) := fun _ _ h => next_of h
theorem one1 (aw : Away C) (R : Runs1 K p) {i : Nat} {s' : X86KState} (hc : (p i).cpu.code = C) (e : x86K.step (p i).cpu = some s') : (p (i + 1) = ⟨s', (p i).disks⟩) ∧ (Goes1 W K p i (i + 1)) := by
  have no : ∀ {a : UInt64}, C a = none → pcOf (p i).cpu ≠ a := fun ha h => by have := no_step (by rw [h, hc]; exact ha); rw [this] at e; cases e
  have h : Plays (K i) (p i) ⟨s', (p i).disks⟩ := by unfold Plays; rw [if_neg (no aw.gate), if_neg (no aw.boss), if_neg (no aw.sixteen)]; exact ⟨e, rfl⟩
  have n := R i _ h
  exact ⟨n, fun k a b => by obtain rfl : k = i := by omega
                            exact ⟨by rw [n]; exact h, fun g => absurd g (no aw.gate)⟩⟩
theorem runs1 (aw : Away C) (R : Runs1 K p) {s s' : x86K.State} (e : Runs x86K s s') : ∀ (i : Nat) (d : Disks), p i = ⟨s, d⟩ → s.code = C → ∃ (j : Nat), (i ≤ j) ∧ (p j = ⟨s', d⟩) ∧ (Goes1 W K p i j) := by
  induction e with
  | stop => exact fun i d h _ => ⟨i, Nat.le_refl i, h, fun k a b => by omega⟩
  | step e r ih =>
    intro i d h hc
    obtain ⟨n, g⟩ := one1 (W := W) aw R (i := i) (by rw [h]; exact hc) (by rw [h]; exact e)
    obtain ⟨j, h1, h2, h3⟩ := ih (i + 1) d (by rw [n, h]) ((runs_code (.step e .stop)).trans hc)
    exact ⟨j, by omega, h2, g.join h3⟩
theorem call1 (R : Runs1 K p) {i : Nat} (hk : ∀ x ∈ K i, x < 65536) (Ro : Room (p i).cpu) (g : pcOf (p i).cpu = able.gate) (w : W (cpuOf (p i).cpu)) : (Gate (p i) (p (i + 1))) ∧ (Well (K i) (p i).cpu (p (i + 1)).cpu) ∧ (Goes1 W K p i (i + 1)) := by
  obtain ⟨r', h⟩ := plays_call (c := K i) hk Ro g
  have n := R i _ h; rw [← n] at h; obtain ⟨_, a, b⟩ := plays_gate h g
  exact ⟨a, b, fun k x y => by obtain rfl : k = i := by omega
                               exact ⟨h, fun _ => w⟩⟩
/-- **where the code leads, the run gets** -/
theorem flow_plays (q0 : Prop) (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) {T : [Hist] → Disks → List Ins → Cpu → Prop} (m : Nat) [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow (S := mine q0) T d l c) :
    ∀ (i : Nat), m ≤ i → Z.le (so p m i) → Is (p i).cpu l c → (p i).disks = d → (p i).cpu.code = C → ∃ (j : Nat) (Z' : Hist) (l' : List Ins) (c' : Cpu), (i ≤ j) ∧ (Z'.le (so p m j)) ∧ (T (p j).disks l' c') ∧ (Is (p j).cpu l' c') ∧ ((p j).cpu.code = C) ∧ (Goes1 (Puts (S := mine q0)) K p i j) := by
  induction h with
  | @now Z d l c t => exact fun i hm z I e hc => ⟨i, Z, l, c, Nat.le_refl i, z, by rw [e]; exact t, I, hc, fun k a b => by omega⟩
  | @code U Z d l c L _ ih =>
    intro i hm z I e hc
    obtain ⟨s', l', c', r, u, I', hc'⟩ := leads_runs hP L _ I hc
    obtain ⟨j, h1, h2, h3⟩ := runs1 aw R r i d (by rw [← e]) hc
    obtain ⟨k, Z', l2, c2, a1, a2, a3, a4, a5, a6⟩ := ih l' c' u j (by omega) (z.trans (so_le p m h1)) (by rw [h2]; exact I') (by rw [h2]) (by rw [h2]; exact hc')
    exact ⟨k, Z', l2, c2, by omega, a2, a3, a4, a5, h3.join a6⟩
  | @call Z d l c n g14 g15 pl a pu _ ih =>
    intro i hm z I e hc; obtain ⟨s', e1, e2, L, g⟩ := to_far I hc g15 pl
    obtain ⟨n1, G1⟩ := one1 (W := Puts (S := mine q0)) aw R hc e1
    have q : p (i + 1) = ⟨s', d⟩ := by rw [n1, e]
    have pg : pcOf (p (i + 1)).cpu = able.gate := by rw [q]; exact e2.trans g14
    have Ro : Room (p (i + 1)).cpu := by rw [q]; exact far_room I e1
    have pu' : Puts (S := mine q0) (cpuOf (p (i + 1)).cpu) := by rw [q]; exact Like.puts (S := mine q0) L pu
    obtain ⟨G, _, G2⟩ := call1 R (hk _) Ro pg pu'
    obtain ⟨I', hc2⟩ := g (p (i + 1 + 1)).cpu (by have := G.comes; rw [q] at this; exact this)
    have rp := reply_so (m := m) (by omega) pg G; rw [q] at rp
    have le : Z.le (so p m (i + 1 + 1)) := z.trans (so_le p m (by omega))
    obtain ⟨k, Z', l2, c2, a1, a2, a3, a4, a5, a6⟩ := ih (so p m (i + 1 + 1)) le _ _ (Like.reply (Z := so p m (i + 1 + 1)) L rp) (i + 1 + 1) (by omega) (Hist.le_refl _) I' rfl hc2
    exact ⟨k, Z', l2, c2, by omega, a2, a3, a4, a5, (G1.join G2).join a6⟩
  | far lo hi _ ih =>
    intro i hm z I e hc; obtain ⟨s', e1, e2, I'⟩ := far_st I lo hi
    obtain ⟨n1, G1⟩ := one1 (W := Puts (S := mine q0)) aw R hc e1
    obtain ⟨k, Z', l2, c2, a1, a2, a3, a4, a5, a6⟩ := ih (i + 1) (by omega) (z.trans (so_le p m (by omega))) (by rw [n1]; exact I') (by rw [n1]; exact e) (by rw [n1]; exact e2.trans hc)
    exact ⟨k, Z', l2, c2, by omega, a2, a3, a4, a5, G1.join a6⟩
  | ring a b g14 g15 pl g1 g2 ha hb rg _ ih =>
    intro i hm z I e hc; obtain ⟨s', e1, e2, L, g⟩ := to_far I hc g15 pl
    obtain ⟨n1, G1⟩ := one1 (W := Puts (S := mine q0)) aw R hc e1
    have q : p (i + 1) = ⟨s', (p i).disks⟩ := n1
    obtain ⟨j, hj, rfl, rfl, Rt, pu⟩ := rg
    have Q : Question (Sys.PRC j) (Sys.TAB j) (cpuOf s') := ⟨(L.reg 1 (by decide)).symm.trans g1, (L.reg 2 (by decide)).symm.trans g2, ha, hb⟩
    have pg : pcOf (p (i + 1)).cpu = able.boss := by rw [q]; exact e2.trans g14
    have me : view (memOf s') = view (cpuOf s').mem := rfl
    have Ro : Room s' := far_room I e1
    obtain ⟨r', h⟩ := plays_ring (c := K (i + 1)) (r := p (i + 1)) (by rw [q]; exact Ro) pg hj (by rw [q]; exact Q) (by rw [q]; show Sys.Right (view (memOf s')) j; rw [me, ← L.mem]; exact Rt) (by rw [q]; show Level.Put (view (memOf s')); rw [me, ← L.mem]; exact pu)
    have n2 := R (i + 1) _ h; rw [← n2] at h; obtain ⟨x, E⟩ := plays_boss h pg
    have d2 : (p (i + 1 + 1)).disks = (p i).disks := by rw [x, q]
    have E' : Enter s' (p (i + 1 + 1)).cpu := by rw [q] at E; exact E
    obtain ⟨I', hc2⟩ := g _ E'.comes; obtain ⟨m9, w⟩ := E'.done _ _ Q
    have G2 : Goes1 (Puts (S := mine q0)) K p (i + 1) (i + 1 + 1) := fun k x y => by
      obtain rfl : k = i + 1 := by omega
      exact ⟨h, fun g => absurd (g.symm.trans pg) able_three.1⟩
    obtain ⟨k, Z', l2, c2, a1, a2, a3, a4, a5, a6⟩ := ih _ m9 (L.back w) (i + 1 + 1) (by omega) (z.trans (so_le p m (by omega))) I' (d2.trans e) hc2
    exact ⟨k, Z', l2, c2, by omega, a2, a3, a4, a5, (G1.join G2).join a6⟩
/-- a call of the firmware, and where it comes back to -/
theorem far_gate (aw : Away C) (R : Runs1 K p) {c : Cpu} {l : List Ins} {n i : Nat} (hk : ∀ x ∈ K (i + 1), x < 65536) (I : Is (p i).cpu (.jr 14 :: l) c) (hc : (p i).cpu.code = C) (g14 : c.reg 14 = able.gate) (g15 : c.reg 15 = place n) (pl : isPlace n) :
    ∃ (c2 : Cpu), (Like c c2) ∧ (Is (p (i + 2)).cpu (behind n) (cpuOf (p (i + 2)).cpu)) ∧ ((p (i + 2)).cpu.code = C) ∧ (Gate ⟨(p (i + 1)).cpu, (p i).disks⟩ (p (i + 2))) ∧ (cpuOf (p (i + 1)).cpu = c2) ∧ (Well (K (i + 1)) (p (i + 1)).cpu (p (i + 2)).cpu) ∧ (Goes1 (fun _ => True) K p i (i + 2)) := by
  obtain ⟨s', e1, e2, L, g⟩ := to_far I hc g15 pl
  obtain ⟨n1, G1⟩ := one1 (W := fun _ => True) aw R hc e1
  have q : p (i + 1) = ⟨s', (p i).disks⟩ := n1
  have pg : pcOf (p (i + 1)).cpu = able.gate := by rw [q]; exact e2.trans g14
  obtain ⟨G, We, G2⟩ := call1 (W := fun _ => True) R hk (by rw [q]; exact far_room I e1) pg trivial
  obtain ⟨I', hc2⟩ := g (p (i + 2)).cpu (by have := G.comes; rw [q] at this; exact this)
  exact ⟨cpuOf s', L, I', hc2, by have := G; rw [q] at this ⊢; exact this, by rw [q], We, G1.join G2⟩
/-- the same for `Flows`, where no process is called -/
theorem flows_plays (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) {T : Disks → List Ins → Cpu → Prop} {d : Disks} {l : List Ins} {c : Cpu} (h : Flows (S := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False, True⟩) T d l c) :
    ∀ (i : Nat), Is (p i).cpu l c → (p i).disks = d → (p i).cpu.code = C → ∃ (j : Nat) (l' : List Ins) (c' : Cpu), (i ≤ j) ∧ (T (p j).disks l' c') ∧ (Is (p j).cpu l' c') ∧ ((p j).cpu.code = C) ∧ (Goes1 (fun _ => True) K p i j) := by
  induction h with
  | @now d l c t => exact fun i I e hc => ⟨i, l, c, Nat.le_refl i, by rw [e]; exact t, I, hc, fun k a b => by omega⟩
  | @code U d l c L _ ih =>
    intro i I e hc
    obtain ⟨s', l', c', r, u, I', hc'⟩ := leads_runs hP L _ I hc
    obtain ⟨j, h1, h2, h3⟩ := runs1 aw R r i d (by rw [← e]) hc
    obtain ⟨k, l2, c2, a1, a3, a4, a5, a6⟩ := ih l' c' u j (by rw [h2]; exact I') (by rw [h2]) (by rw [h2]; exact hc')
    exact ⟨k, l2, c2, by omega, a3, a4, a5, h3.join a6⟩
  | @call d l c n g14 g15 pl a _ ih =>
    intro i I e hc; obtain ⟨c2, L, I', hc2, G, rfl, _, G2⟩ := far_gate aw R (hk _) I hc g14 g15 pl; rw [e] at G
    obtain ⟨k, l2, c2, a1, a3, a4, a5, a6⟩ := ih _ _ (Like.reply (Z := anything) L G.reply) (i + 2) I' rfl hc2
    exact ⟨k, l2, c2, by omega, a3, a4, a5, G2.join a6⟩
  | far lo hi _ ih =>
    intro i I e hc; obtain ⟨s', e1, e2, I'⟩ := far_st I lo hi
    obtain ⟨n1, G1⟩ := one1 (W := fun _ => True) aw R hc e1
    obtain ⟨k, l2, c2, a1, a3, a4, a5, a6⟩ := ih (i + 1) (by rw [n1]; exact I') (by rw [n1]; exact e) (by rw [n1]; exact e2.trans hc)
    exact ⟨k, l2, c2, by omega, a3, a4, a5, G1.join a6⟩
  | ring a b _ _ _ _ _ _ _ rg => exact rg.elim
/-! ## What does not go wrong -/
/-- no byte that the firmware shows is E3; so no name of a kind of disk is that of the old IDE mode -/
theorem able_byte (q : UInt64) : able.byte q ≠ 0xE3 := by
  have all : ∀ v ∈ (0 : UInt64) :: cells1.map (·.2), ∀ k < 8, (v >>> (UInt64.ofNat k <<< 3)).toUInt8 ≠ 0xE3 := by decide +kernel
  have look : ∀ (l : List (UInt64 × UInt64)) (a : UInt64), (l.lookup a).getD 0 ∈ (0 : UInt64) :: l.map (·.2) := by
    intro l a; induction l with
    | nil => exact List.mem_cons_self
    | cons y l ih =>
      obtain ⟨x, y⟩ := y; rw [List.lookup_cons]; split
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.1 ih with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have k : (q &&& 7).toNat < 8 := by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h := all _ (look cells1 (q &&& 0xFFFFFFFFFFFFFFF8)) _ k
  rw [UInt64.ofNat_toNat] at h; exact h
theorem able_name (q : UInt64) : able.w8 q ≠ 0x42b526d35e948fe3 := fun h => by
  have l : (able.rd q 8).length = 8 := by simp [Boots.rd]
  have g0 : (able.rd q 8).getD 0 0 = able.byte q := by simp [Boots.rd]
  have e : Base.nat8 (able.rd q 8) = 0x42b526d35e948fe3 := by
    have := congrArg UInt64.toNat h; unfold Boots.w8 at this; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      generalize able.rd q 8 = z; unfold Base.nat8 Base.nat4
      have b : ∀ (i : Nat), (z.getD i 0).toNat < 256 := fun i => UInt8.toNat_lt _
      have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5; have := b 6; have := b 7; simp only [Nat.reduceAdd] at *; omega)] at this; exact this
  have b := able_byte q; rw [← g0] at b
  refine b (UInt8.toNat_inj.1 (show ((able.rd q 8).getD 0 0).toNat = 0xE3 from ?_))
  generalize able.rd q 8 = z at e; unfold Base.nat8 Base.nat4 at e; have := (z.getD 0 0).toNat_lt; simp only [Nat.zero_add] at e; omega
variable {m e : Nat}
theorem not_failed (G : Goes1 (Puts (S := mine False)) K p m e) : ¬ Failed p m e := fun ⟨i, h1, h2, h⟩ => by
  letI : Scope := mine False
  obtain ⟨a, pu⟩ := G i h1 h2
  rcases h with ⟨g, ⟨k, f⟩, no⟩ | ⟨⟨g, l⟩, o⟩
  · obtain ⟨_, _, W⟩ := plays_gate a g; exact no (W.disk (fun f => (pu g).sync f) k f)
  · obtain ⟨_, _, W⟩ := plays_gate a g; obtain ⟨n0, n1, n8⟩ := (pu g).name l
    exact able_name _ ((W.name l n0 n1 n8).symm.trans o)
theorem not_gone (G : Goes1 (Puts (S := mine False)) K p m e) (d : Nat) : ¬ Gone p d m e := fun ⟨i, h1, h2, c, no⟩ => by
  letI : Scope := mine False
  obtain ⟨a, pu⟩ := G i h1 h2
  have g : pcOf (p i).cpu = able.gate := c.elim (·.1) (·.1)
  have l := c.imp (·.2) (·.2)
  obtain ⟨_, _, W⟩ := plays_gate a g; obtain ⟨n0, n8, _⟩ := (pu g).there l
  exact no (W.there l n0 n8)
/-- a key that was reported is one that was pressed -/
theorem pressed_was (G : Goes1 (Puts (S := mine False)) K p m e) {k : Nat} (h : Pressed p m e k) : ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ ((K i).getD 0 = k) := by
  letI : Scope := mine False
  obtain ⟨i, h1, h2, ⟨g, l⟩, w⟩ := h; obtain ⟨a, pu⟩ := G i h1 h2
  obtain ⟨_, _, W⟩ := plays_gate a g
  exact ⟨i, h1, h2, (W.key l ((pu g).key l).1).symm.trans w⟩
/-! ## One round -/
open Sys (phase n8)
/-- the base has written down where the memory and BOSS are in the example -/
def Put1 (b : Sys.State) : Prop := (n8 b.mem 0x1300010 = 0x10000000) ∧ (n8 b.mem 0x1300018 = 0x100000000)
/-- the round that begins in `t` has no record 14 -/
def No14 (t : Sys.State) : Prop := ∀ (o r : List UInt8), Sys.m t.next = o ++ r → o.length % 16 = 0 → Base.nat4 r 12 ≠ 14
/-- what `Flushless.lean` says, for the base -/
theorem no_14 {t : Sys.State} (h : Sys.NoSync.Shut False (Sys.m t.next)) : No14 t := fun o r e ev k => by
  have l16 : 16 ≤ r.length := by
    obtain ⟨l, el, _⟩ := Sys.m_made t.next
    have h1 := congrArg List.length (el.symm.trans e); rw [Sys.records_length, List.length_append] at h1
    rcases Nat.eq_zero_or_pos r.length with z | z
    · rw [List.eq_nil_of_length_eq_zero z] at k; cases k
    · omega
  exact Sys.NoSync.shut_14 h (show Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) by rw [e, List.take_append_drop]) ev (by rw [List.length_take]; omega) (by rw [field_nat r 3 (by decide)]; exact k)
theorem opened_mine (q0 : Prop) {b t : Sys.State} (S : Sys.Start b) (pu : Put1 b) (no : q0 ∨ No14 t) : Opened (F := Boots.firm (B := able)) (S := mine q0) b t :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun {d c o r p j} H hj k9 Rt => by
    obtain ⟨a, b⟩ := H.cells S k9; exact ⟨j, hj, rfl, rfl, Rt, b.trans pu.2, a.trans pu.1⟩, fun {d c o r p} H k => no.elim id fun no => (no o r H.whole H.even k).elim⟩
/-- the machine has stopped in the round `t`: its last order was to run program `k`, and that gave up, or gave nothing (only 4 and 5 can); or `sys` asked for what there is not. That the disk failed or went away is not among the reasons here -/
def Halted (t : Sys.State) (r : Real) : Prop := (Stopped r) ∧ ((∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (Order (memOf r.cpu) k n) ∧ (Calls3 t k n (view (memOf r.cpu))) ∧ ((P.poor k (Base.slice (view (memOf r.cpu)) 0 n)) ∨ ((k = 4 ∨ k = 5) ∧ (P.sem k (Base.slice (view (memOf r.cpu)) 0 n) = [])))) ∨ (Refuses t))
theorem halted {t : Sys.State} {Z : Hist} {l : List Ins} {c : Cpu} (G : Goes1 (Puts (S := mine False)) K p m e) (le : Z.le (so p m e)) (o : Over l c) (I : Is (p e).cpu l c) (h : Because (Z := Z) t c.mem) : Halted t (p e) := by
  refine ⟨⟨l, c, o, I⟩, ?_⟩; rw [show memOf (p e).cpu = c.mem from I.mem]
  rcases h with h | ⟨i, h⟩ | h | h
  · exact (not_failed G (le.1 h)).elim
  · exact (not_gone G i (le.2.1 i h)).elim
  · exact .inl h
  · exact .inr h
/-- from each round the run gets to the next one, or it stops, and how things stand then (`Because`) -/
theorem round_goes (q0 : Prop) (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) (box : Boxed (Boots.firm (B := able))) {b t : Sys.State} (S : Sys.Start b) (pu : Put1 b) (no : q0 ∨ No14 t) (T : Stands b t (p m)) (hc : (p m).cpu.code = C) :
    ∃ (e : Nat), (m < e) ∧ (Goes1 (Puts (S := mine q0)) K p m e) ∧ ((p e).cpu.code = C) ∧
      ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (phase t' = 3 → Pressed p m e (Sys.Keyed.keyOf t'))) ∨ (∃ (Z : Hist) (l : List Ins) (c : Cpu), (Z.le (so p m e)) ∧ (Over l c) ∧ (Is (p e).cpu l c) ∧ (Because (Z := Z) t c.mem))) := by
  obtain ⟨c, H, I⟩ := T
  letI Z : Hist := ⟨False, fun _ => False, fun _ => False⟩
  have op := opened_mine q0 S pu no
  obtain ⟨e, Z1, l1, c1, h1, le, h2, h3, hc1, G1⟩ := flow_plays q0 hP aw R hk m (round_first (S := mine q0) op S box H) m (Nat.le_refl m) ⟨False.elim, fun _ => False.elim, fun _ => False.elim⟩ I rfl hc
  have on : ∀ {e' : Nat} {l' : List Ins} {c' : Cpu}, m ≤ e' → (Over l' c') → (Is (p e').cpu l' c') → m < e' := fun {e' l' c'} h o I' => by
    rcases Nat.lt_or_eq_of_le h with q | q
    · exact q
    · subst q; exact (not_both ⟨l', c', o, I'⟩ I).elim
  rcases h2 with ⟨rfl, o, r, ne, H1, K1⟩ | ⟨o, w⟩
  · have l : m < e := by
      rcases Nat.lt_or_eq_of_le h1 with q | q
      · exact q
      · subst q; exfalso
        have a := H.at'.ptr; have a' := H1.at'.ptr
        rw [← I.mem] at a; rw [← h3.mem] at a'
        exact absurd (a.symm.trans a') (by decide)
    obtain ⟨e', Z2, l2, c2, h4, le2, h5, h6, hc2, G2⟩ := flow_plays q0 hP aw R hk m (round_ok (S := mine q0) op S box r.length (by omega) ne H1 K1) e h1 le h3 rfl hc1
    rcases h5 with ⟨rfl, t', g, T', k⟩ | ⟨o, w⟩
    · exact ⟨e', by omega, G1.join G2, hc2, .inl ⟨t', g, ⟨c2, T', h6⟩, fun f => le2.2.2 _ (k f)⟩⟩
    · exact ⟨e', by omega, G1.join G2, hc2, .inr ⟨Z2, l2, c2, le2, o, h6, w⟩⟩
  · exact ⟨e, on h1 o h3, G1, hc1, .inr ⟨Z1, l1, c1, le, o, h3, w⟩⟩
/-- **without record 14: no error of the disk, and each key is one that was pressed** -/
theorem round_plays (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) (box : Boxed (Boots.firm (B := able))) {b t : Sys.State} (S : Sys.Start b) (pu : Put1 b) (no : No14 t) (T : Stands b t (p m)) (hc : (p m).cpu.code = C) :
    ∃ (e : Nat), (m < e) ∧ (Goes1 (Puts (S := mine False)) K p m e) ∧ ((p e).cpu.code = C) ∧
      ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (phase t' = 3 → ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ ((K i).getD 0 = Sys.Keyed.keyOf t'))) ∨ (Halted t (p e))) := by
  obtain ⟨e, h1, G, hc1, h⟩ := round_goes False hP aw R hk box S pu (.inr no) T hc
  refine ⟨e, h1, G, hc1, ?_⟩; rcases h with ⟨t', g, T', k⟩ | ⟨Z, l, c, le, o, I, w⟩
  · exact .inl ⟨t', g, T', fun f => pressed_was G (k f)⟩
  · exact .inr (halted G le o I w)
/-! ## For ever -/
/-- each step from `m` on is one -/
def On (K : Nat → Option Nat) (p : Nat → Real) (m : Nat) : Prop := ∀ (k : Nat), m ≤ k → Plays (K k) (p k) (p (k + 1))
/-- the machine has stopped: it writes its word, and then it jumps on the spot -/
theorem stopped_on (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) {l : List Ins} {c : Cpu} (o : Over l c) (I : Is (p m).cpu l c) (hc : (p m).cpu.code = C) : On K p m := by
  obtain ⟨e, l', c', h1, ⟨rfl, _⟩, I', hc', G⟩ := flows_plays hP aw R hk (stops_there (S := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False, True⟩) (d := (p m).disks) o) m I rfl hc
  have r : ∀ (j : Nat), (Is (p (e + j)).cpu (behind 223) c') ∧ ((p (e + j)).cpu.code = C) ∧ (Goes1 (fun _ => True) K p (e + j) (e + j + 1)) := by
    have one : ∀ (i : Nat), Is (p i).cpu (behind 223) c' → (p i).cpu.code = C → (Is (p (i + 1)).cpu (behind 223) c') ∧ ((p (i + 1)).cpu.code = C) ∧ (Goes1 (fun _ => True) K p i (i + 1)) := fun i I hc => by
      obtain ⟨s', a, b⟩ := jumps_on I; obtain ⟨n, g⟩ := one1 (W := fun _ => True) aw R hc a
      exact ⟨by rw [n]; exact b, by rw [n]; exact (runs_code (.step a .stop)).trans hc, g⟩
    intro j; induction j with
    | zero => exact ⟨I', hc', (one e I' hc').2.2⟩
    | succ j ih => obtain ⟨a, b, _⟩ := ih; obtain ⟨a', b', _⟩ := one _ a b; exact ⟨a', b', (one _ a' b').2.2⟩
  intro k hk'
  by_cases x : k < e
  · exact (G k hk' x).1
  · have := (r (k - e)).2.2 k (by omega) (by omega); exact this.1
/-- **the run goes on for ever** -/
theorem stands_on (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) (box : Boxed (Boots.firm (B := able))) {b t : Sys.State} (S : Sys.Start b) (pu : Put1 b) (T : Stands b t (p m)) (hc : (p m).cpu.code = C) : On K p m := by
  have all : ∀ (n m : Nat) (t : Sys.State), Stands b t (p m) → (p m).cpu.code = C → ∀ (k : Nat), m ≤ k → k < m + n → Plays (K k) (p k) (p (k + 1)) := by
    intro n; induction n with
    | zero => intro m t _ _ k a b; omega
    | succ n ih =>
      intro m t T hc k a b'
      obtain ⟨e, h1, G, hc1, h⟩ := round_goes True hP aw R hk box S pu (.inl trivial) T hc
      by_cases x : k < e
      · exact (G k a x).1
      · rcases h with ⟨t', _, T', _⟩ | ⟨_, l, c, _, o, I, _⟩
        · exact ih e t' T' hc1 k (by omega) (by omega)
        · exact stopped_on hP aw R hk o I hc1 k (by omega)
  exact fun k h => all (k - m + 1) m t T hc k h (by omega)
/-! ## The start -/
/-- what is known of the answers at the start -/
@[reducible] def good1 : Answers := ⟨fun n c => (n ∈ zeros → c.reg 0 = 0) ∧ (n ∈ ones → c.reg 0 ≠ 0)⟩
theorem good_not_bad {n : Nat} {c : Cpu} (h : good1.says n c) : ¬ Bad n c := fun b => by
  rcases b with ⟨m, x⟩ | ⟨m, x⟩ | ⟨_, x⟩
  · exact x (h.1 (by unfold zeros; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
  · exact h.2 (by unfold ones; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) x
  · have : (600 : Nat) < 1 := x; omega
theorem begins_plays (hP : Programs P src comp C) (aw : Away C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) {T : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (h : Sand.Begins (A := good1) T l c) :
    ∀ (i : Nat), Is (p i).cpu l c → (p i).cpu.code = C → ∃ (j : Nat) (l' : List Ins) (c' : Cpu), (i ≤ j) ∧ (T l' c') ∧ (Is (p j).cpu l' c') ∧ ((p j).disks = (p i).disks) ∧ ((p j).cpu.code = C) ∧ (Goes1 (fun _ => True) K p i j) := by
  induction h with
  | @now l c t => exact fun i I hc => ⟨i, l, c, Nat.le_refl i, t, I, rfl, hc, fun k a b => by omega⟩
  | @code U l c L _ ih =>
    intro i I hc
    obtain ⟨s', l', c', r, u, I', hc'⟩ := leads_runs hP L _ I hc
    obtain ⟨j, h1, h2, h3⟩ := runs1 aw R r i (p i).disks rfl hc
    obtain ⟨k, l2, c2, a1, a3, a4, d, a5, a6⟩ := ih l' c' u j (by rw [h2]; exact I') (by rw [h2]; exact hc')
    exact ⟨k, l2, c2, by omega, a3, a4, d.trans (by rw [h2]), a5, h3.join a6⟩
  | @call l c n g14 g15 pl a _ ih =>
    intro i I hc; obtain ⟨c2, L, I', hc2, G, rfl, We, G2⟩ := far_gate aw R (hk _) I hc g14 g15 pl
    have w := L.wants a; have e15 := (L.reg 15 (by decide)).symm.trans g15
    obtain ⟨k, l2, c2, a1, a3, a4, d, a5, a6⟩ := ih _ (L.gives G.gives) ⟨fun hn => We.zero w n hn e15, fun hn => We.one w n hn e15⟩ (i + 2) I' hc2
    exact ⟨k, l2, c2, by omega, a3, a4, d.trans (G.still w), a5, G2.join a6⟩
  | @clock l c n g14 g15 pl _ ih =>
    intro i I hc; obtain ⟨s', e1, e2, L, g⟩ := to_far I hc g15 pl
    obtain ⟨n1, G1⟩ := one1 (W := fun _ => True) aw R hc e1
    have q : p (i + 1) = ⟨s', (p i).disks⟩ := n1
    have pg : pcOf (p (i + 1)).cpu = able.boss + 16 := by rw [q]; exact e2.trans g14
    obtain ⟨r', h⟩ := plays_clock (c := K (i + 1)) (r := p (i + 1)) (by rw [q]; exact far_room I e1) pg
    have n2 := R (i + 1) _ h; rw [← n2] at h; obtain ⟨x, E, z⟩ := plays_begun h pg
    have E' : Begun s' (p (i + 1 + 1)).cpu := by rw [q] at E; exact E
    obtain ⟨I', hc2⟩ := g _ E'.comes
    have G2 : Goes1 (fun _ => True) K p (i + 1) (i + 1 + 1) := fun k x y => by
      obtain rfl : k = i + 1 := by omega
      exact ⟨h, fun _ => trivial⟩
    have e15 : (cpuOf (p (i + 1)).cpu).reg 15 = place n := by rw [q]; exact (L.reg 15 (by decide)).symm.trans g15
    obtain ⟨k, l2, c2, a1, a3, a4, d, a5, a6⟩ := ih (cpuOf (p (i + 1 + 1)).cpu) (E'.mem.trans L.mem.symm) ⟨fun hn => z.trans (by unfold clock1; rw [if_pos ⟨n, hn, e15⟩]), fun hn => by
      rw [z]; unfold clock1; rw [if_neg]; decide
      rintro ⟨k, hk, x⟩; exact apart_marks k hk n hn (x.symm.trans e15)⟩ (i + 1 + 1) I' hc2
    exact ⟨k, l2, c2, by omega, a3, a4, d.trans (by rw [x, q]), a5, (G1.join G2).join a6⟩
/-- **from its very first step the run gets to the first round**; or the program for `sys` gives up on its first input. And what the base has written down by then is known (`Ready`) -/
theorem first_plays {s : X86KState} (L : Loaded src comp s) (hC : s.code = C) (R : Runs1 K p) (hk : ∀ (k : Nat), ∀ x ∈ K k, x < 65536) (e0 : (p 0).cpu = s) :
    ∃ (e : Nat), (Goes1 (fun _ => True) K p 0 e) ∧ ((p e).cpu.code = C) ∧ ((p e).disks = (p 0).disks) ∧
      (((Stopped (p e)) ∧ (P.poor 0 (Base.slice (view (memOf (p e).cpu)) 0 512))) ∨
       (∃ (c0 : Cpu), (Ready (A := good1) (memOf s) c0) ∧ (let b : Sys.State := ⟨view c0.mem, (p 0).disks, Base.slice (view c0.mem) 0 512⟩; (Sys.Start b) ∧ (Stands b b (p e))))) := by
  have I : Is s prog (cpuOf s) := ⟨L.room, ⟨[], _root_.Code.START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 L.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have F : Sand.Begins (A := good1) (fun l c' => ((Over l c') ∧ (P.poor 0 (Base.slice (view c'.mem) 0 512))) ∨ ((l = behind Code.loop) ∧ (∃ (c0 : Cpu), (Ready (A := good1) (memOf s) c0) ∧ (let b : Sys.State := ⟨view c0.mem, (p 0).disks, Base.slice (view c0.mem) 0 512⟩; Turn b b (p 0).disks c')))) prog (cpuOf s) := by
    refine Sand.Begins.code' (A := good1) (began_why (A := good1) L.add L.boot L.gate L.system L.copy L.name L.table) fun l c' u => ?_
    rcases u with ⟨n, _, bad, sy, _⟩ | ⟨rfl, u⟩
    · exact (good_not_bad sy bad).elim
    · refine Sand.Begins.code (A := good1) (first_why (d := (p 0).disks) (Ready.plain (A := good1) u)) fun l c2 v => Sand.Begins.now (A := good1) ?_
      rcases v with v | v
      · exact .inl ⟨v.1, v.2.2⟩
      · exact .inr ⟨v.1, c', u, v.2⟩
  obtain ⟨e, l', c', _, u, I', d, hc, G⟩ := begins_plays (hC ▸ L.programs) (hC ▸ L.away) R hk F 0 (by rw [e0]; exact I) (by rw [e0]; exact hC)
  refine ⟨e, G, hc, d, ?_⟩; rcases u with ⟨o, po⟩ | ⟨rfl, c0, r0, T⟩
  · exact .inl ⟨⟨l', c', o, I'⟩, by rw [show memOf (p e).cpu = c'.mem from I'.mem]; exact po⟩
  · exact .inr ⟨c0, r0, ready_start (Ready.plain (A := good1) r0) _, c', by rw [d]; exact T, I'⟩
end
end Sand.Bytes
