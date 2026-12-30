-- SPDX-License-Identifier: GPL-2.0-only
import Kin
import Keyed
/-! # Within a record
`machine_never` says what the disks are after each record. Here: in each moment between, the firmware is told to write only blocks that the disk itself allows (`Scope.put`). No other call changes a block, so what `machine_never` says holds at every moment. -/
set_option autoImplicit false
namespace Sand
open Base Asm
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm]
/-- the disks `d0` allow to write this block; read: any one -/
@[reducible] def allowed (d0 : Disks) : Scope := ⟨fun _ _ => True, fun e q => Sys.Allowed (d0 e 0) (d0 e 1) q⟩
/-- a record 6 that comes now is an order of this round -/
theorem writes_order {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (k : nat4 r 12 = 6) : Sys.Order t (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) := by
  have l16 : 16 ≤ r.length := by
    rcases Nat.lt_or_ge r.length 16 with lt | ge
    · have := H.even'; have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact absurd k (by decide)
    · exact ge
  have E := H.even; have e : ∀ (j : Nat), j < 4 → Sys.field (Sys.m t.next) (o.length / 16) j = nat4 r (4 * j) := fun j hj => by
    have g : ∀ (i : Nat), (o ++ r).getD (o.length + i) 0 = r.getD i 0 := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [H.whole]; unfold Sys.field nat4; dsimp only; rw [show 16 * (o.length / 16) + 4 * j = o.length + 4 * j by omega]; simp only [Nat.add_assoc, g, Nat.add_zero]
  refine ⟨o.length / 16, by rw [H.whole, List.length_append]; omega, by rw [e 3 (by decide)]; exact k, by rw [e 0 (by decide)], by rw [e 1 (by decide), e 2 (by decide)]⟩
/-- **one record, moment by moment**: only blocks that the disks themselves allowed at the start are written -/
theorem step_allowed {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (H : Head s d c t o r p) : Flows (S := allowed s.disk) (Steps s t r.length d) d (behind Code.loop) c :=
  step (S := allowed s.disk) b box H (fun _ => trivial) fun k => Sys.sent_allowed b ⟨t, H.rounds, writes_order H k⟩ (by unfold Sys.Near; omega)
/-- only the blocks for which there is an order in the round that begins in `t` -/
@[reducible] def orders (t : Sys.State) : Scope := ⟨fun _ _ => True, fun e q => Sys.Order t e q⟩
/-- **one record, moment by moment**: only blocks are written for which this round has an order -/
theorem step_orders {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (H : Head s d c t o r p) : Flows (S := orders t) (Steps s t r.length d) d (behind Code.loop) c :=
  step (S := orders t) b box H (fun _ => trivial) fun k => writes_order H k
/-- the disks `d` in the middle of a record of the round that begins in `t`: a part of its records is done, and beyond that only blocks have changed for which it has an order. (`Sys.Dark`, which is said of a power cut; so what is proved for a power cut holds here, too) -/
def Amid (s t : Sys.State) (d : Disks) : Prop := (Sys.Rounds s t) ∧ (Sys.Dark s.mem (Sys.Order t) t ⟨t.mem, d, t.next⟩)
theorem Head.amid {s t : Sys.State} {d d' : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (h : ∀ (e q : Nat), (d' e q = d e q) ∨ (Sys.Order t e q)) : Amid s t d' :=
  ⟨H.rounds, ⟨view c.mem, d, t.next⟩, ⟨o, r, H.whole, H.even, H.done⟩, fun e q => (h e q).imp id fun k => ⟨q, k, by unfold Sys.Near; omega⟩⟩
/-- **the typed rights, at such a moment**: they were given in the round that begins in `t0`, and since then no prompt has come: only blocks have changed that these rights allow, on a disk of ours -/
theorem Amid.typed {s t t0 : Sys.State} {d : Disks} (h : Amid s t d) (b : Sys.Start s) (r : Sys.Rounds s t0) (f : Sys.phase t0 = 17) (u : Sys.Through t0 t) : Within s.disk (Sys.typed t0.next) t0.disk d := fun e q => by
  obtain ⟨w, g, k⟩ := h.2
  rcases Sys.typed_writes b r f u (F := fun _ _ => False) (u := ⟨t.mem, d, t.next⟩) ⟨w, g, fun e q => (k e q).imp id fun ⟨a, x, y⟩ => ⟨a, .inr ⟨t, u, x⟩, y⟩⟩ e q with k | k | ⟨_, k, _⟩
  · exact .inl k
  · exact .inr k
  · exact k.elim
/-! ## Each record takes a step -/
theorem nxt_long {x o : List UInt8} {f a n : UInt64} : 64 ≤ (Sys.nxt x f a n o).length := by
  unfold Sys.nxt Sys.run Sys.cp Sys.ce Sys.pk; simp only [Sys.rcd_eq, List.length_append, Sys.enc_length]; omega
theorem prompt_long {x o : List UInt8} : 64 ≤ (Sys.prompt x o).length := by delta Sys.prompt; exact nxt_long
/-- an output of `sys` has more than one record, or it stops the machine -/
theorem sys_long {b s : Sys.State} (B : Sys.Start b) (r : Sys.Rounds b s) : (64 ≤ (Sys.m s.next).length) ∨ (∃ (o : List UInt8), Sys.m s.next = Sys.halt s.next o) := by
  obtain ⟨l1, l4, _⟩ := Sys.Keyed.long B r
  rcases Classical.em (Sys.phase s = 3) with f | f
  · rw [Sys.m_3 (l4.trans f)]; unfold Sys.key; dsimp only; repeat' split
    all_goals first | with_reducible exact .inl nxt_long | with_reducible exact .inl prompt_long | with_reducible exact .inr ⟨_, rfl⟩
  · rcases Sys.Keyed.m_ends l1 (.inl (by rw [l4]; exact f)) with ⟨o, e⟩ | ⟨f', a, n, o, _, _, e⟩ | ⟨o, e⟩
    · rw [e]; exact .inl prompt_long
    · rw [e]; exact .inl nxt_long
    · exact .inr ⟨o, e⟩
theorem ld_nat {m m' : Mem} {a x y : Nat} (e : m' = m) (hx : ld8 m a = UInt64.ofNat x) (hy : ld8 m' a = UInt64.ofNat y) (lx : x < 2 ^ 64) (ly : y < 2 ^ 64) : x = y := by
  rw [e, hx] at hy; have := congrArg UInt64.toNat hy; simp at this; omega
/-- with the same memory it cannot be one record later -/
theorem moves {s t : Sys.State} {d : Disks} {c c' : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (H : Head s d c t o r p) (A : Ahead s t r.length d c') (e : c'.mem = c.mem) : False := by
  obtain ⟨t', o', r', p', H', w⟩ := A; have a := H.at'; have a' := H'.at'
  have h := a.hi; have h' := a'.hi; nums at h h'
  have ep := ld_nat e a.ptr a'.ptr (by omega) (by omega); have es := ld_nat e a.stop a'.stop (by omega) (by omega)
  subst ep; have el : r.length = r'.length := by omega
  rcases w with ⟨_, w⟩ | ⟨n16, R, _, e', _⟩
  · omega
  · have er : r' = r := by rw [← a'.recs, ← a.recs, e, el]
    rcases sys_long b H'.rounds with l | ⟨q, l⟩
    · rw [← e', ← el] at l; omega
    · rw [← e', er] at l; have E := H.whole
      unfold Sys.halt at l; rw [Sys.rcd_eq] at l; rw [l] at E
      have ex : Sys.Exec (Sys.m t.next) t t' := R
      rw [E, ← List.append_assoc] at ex; obtain ⟨_, _, g⟩ := Sys.exec_snoc ex
      obtain ⟨k, _⟩ := Sys.field_enc 7 0 0 0; rw [k] at g; simp [Sys.Obey] at g
end Sand
