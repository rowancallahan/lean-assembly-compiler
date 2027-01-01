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
@[reducible] def allowed (d0 : Disks) : Scope := ⟨fun _ _ => True, fun e q => Sys.Allowed (d0 e 0) (d0 e 1) q, fun _ _ _ => True, True⟩
/-- a record 6 that comes now is an order of this round -/
theorem writes_at {t : Sys.State} {o r : List UInt8} (whole : Sys.m t.next = o ++ r) (even : o.length % 16 = 0) (k : nat4 r 12 = 6) : Sys.Order t (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) := by
  have l16 : 16 ≤ r.length := by
    rcases Nat.lt_or_ge r.length 16 with lt | ge
    · have : r.length % 16 = 0 := by obtain ⟨l, e, _⟩ := Sys.m_made t.next; have := congrArg List.length (e.symm.trans whole); rw [Sys.records_length, List.length_append] at this; omega
      have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact absurd k (by decide)
    · exact ge
  have E := even; have e : ∀ (j : Nat), j < 4 → Sys.field (Sys.m t.next) (o.length / 16) j = nat4 r (4 * j) := fun j hj => by
    have g : ∀ (i : Nat), (o ++ r).getD (o.length + i) 0 = r.getD i 0 := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [whole]; unfold Sys.field nat4; dsimp only; rw [show 16 * (o.length / 16) + 4 * j = o.length + 4 * j by omega]; simp only [Nat.add_assoc, g, Nat.add_zero]
  refine ⟨o.length / 16, by rw [whole, List.length_append]; omega, by rw [e 3 (by decide)]; exact k, by rw [e 0 (by decide)], by rw [e 1 (by decide), e 2 (by decide)]⟩
theorem writes_order {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (k : nat4 r 12 = 6) : Sys.Order t (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) := writes_at H.whole H.even k
/-- **one record, moment by moment**: only blocks that the disks themselves allowed at the start are written -/
theorem step_allowed {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (H : Head s d c t o r p) : Flows (S := allowed s.disk) (Steps s t r.length d) d (behind Code.loop) c :=
  step (S := allowed s.disk) b box H (fun _ => trivial) (fun k => Sys.sent_allowed b ⟨t, H.rounds, writes_order H k⟩ (by unfold Sys.Near; omega)) (fun _ _ _ _ => trivial) fun _ => trivial
/-- only the blocks for which there is an order in the round that begins in `t` -/
@[reducible] def orders (t : Sys.State) : Scope := ⟨fun _ _ => True, fun e q => Sys.Order t e q, fun _ _ _ => True, True⟩
/-- **one record, moment by moment**: only blocks are written for which this round has an order -/
theorem step_orders {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (H : Head s d c t o r p) : Flows (S := orders t) (Steps s t r.length d) d (behind Code.loop) c :=
  step (S := orders t) b box H (fun _ => trivial) (fun k => writes_order H k) (fun _ _ _ _ => trivial) fun _ => trivial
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
end Sand
