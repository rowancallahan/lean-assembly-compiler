-- SPDX-License-Identifier: GPL-2.0-only
import Kin
/-! # The promises can be broken
A theorem that ends with `or it has stopped` may be true of every run, if that second part says too little: `kraken_never` was like that up to e284b6283. So here stands for each promise a bad outcome, and that the promise is false for it. (For the runs on Kraken: `Until.fails` in code/Sand86.lean. `kraken_never` has no such second part any more: what comes after a stop is in proofs/Stops.lean.)
What this does not show: that the assumptions of the theorems can be met. -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- disks without our mark and without limits: all their blocks are empty -/
def bare : Disks := fun _ _ => []
/-- the same, but in one block of disk 0 stands something -/
def spoilt (q : Nat) : Disks := fun e b => if e = 0 ∧ b = q then [1] else []
theorem spoilt_block (q : Nat) : spoilt q 0 q ≠ bare 0 q := by unfold spoilt bare; rw [if_pos ⟨rfl, rfl⟩]; decide
/-- `Kept`, the promise of `machine_never`, `machine_always`, `kraken_never` -/
theorem kept_fails (q : Nat) (h : ¬ Sys.Allowed [] [] q) : ¬ Kept bare (spoilt q) := fun k => (k 0 q).elim (spoilt_block q) h
/-- `Within`, the promise of `machine_typed`, `kraken_typed`: rights without that block, on a disk of ours or not -/
theorem within_fails (b0 : Disks) (K : Sandbox.Rights) (q : Nat) (h : ¬ Sandbox.may K.write q) : ¬ Within b0 K bare (spoilt q) := fun k => (k 0 q).elim (spoilt_block q) fun x => h x.2
/-- after any number of records it is as false as at once: a stop does not help -/
theorem safe_fails {I : Disks → Prop} {d : Disks} (h : ¬ I d) (n : Nat) (l : List Ins) (c : Cpu) : ¬ Safe I n d l c := by
  cases n with
  | zero => exact h
  | succ n => exact fun s => h s.1
theorem till_fails {s : Sys.State} {I : Disks → Prop} {d : Disks} (h : ¬ I d) (n : Nat) (l : List Ins) (c : Cpu) : ¬ Till s I n d l c := by
  cases n with
  | zero => exact h
  | succ n => exact fun s => h s.1
theorem kin_fails {s : Sys.State} {K : Sandbox.Rights} {i : Nat} {d e : Disks} (h : ¬ Agree K i d e) (n : Nat) (l : List Ins) (c : Cpu) : ¬ Kin s K i n d e l c := by
  cases n with
  | zero => exact h
  | succ n => exact fun s => h s.1
/-- `Agree`, the promise of `machine_blind` for the disks: a block that may be read is not the same -/
theorem agree_fails (K : Sandbox.Rights) (q : Nat) (h : Sandbox.may K.read q) : ¬ Agree K 0 (spoilt q) bare := fun k => spoilt_block q (k q h)
/-- a disk without our mark allows no block -/
theorem no_mark (q : Nat) : ¬ Sys.Allowed [] [] q := fun h => absurd h.1.1 (by decide)
/-- so all of these are false, after any number of records, whatever the machine does then -/
theorem never_fails (q n : Nat) (l : List Ins) (c : Cpu) : ¬ Safe (Kept bare) n (spoilt q) l c := safe_fails (kept_fails q (no_mark q)) n l c
/-- **what the machine is told matters, too**: where the firmware is asked to write a block that is not allowed, `Flows` is false, whatever would come after -/
theorem write_fails [S : Scope] {T : Disks → List Ins → Cpu → Prop} {d : Disks} {c : Cpu} (far : F.gate ≠ F.boss) (away : ∀ (n : Nat), isPlace n → c.reg 14 ≠ place n) (prog : ∀ (k : Nat), c.reg 14 ≠ P.at' k) (g : c.reg 14 = F.gate) (no : ¬ Asks S.may S.put c)
    (not : ∀ (d : Disks) (c : Cpu), ¬ T d [.jr 14] c) : ¬ Flows T d [.jr 14] c := by
  have stay : ∀ {U : List Ins → Cpu → Prop} {l : List Ins} {c' : Cpu}, Leads U l c' → l = [.jr 14] → c' = c → U [.jr 14] c := by
    intro U l c' h; induction h with
    | now u => exact fun a b => by rw [← a, ← b]; exact u
    | @goes l' rest c1 n c2 e _ _ _ =>
      intro a _; rcases l' with _ | ⟨i, l'⟩
      · exact absurd e (by simp [exec])
      · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at a; obtain ⟨rfl, rfl, _⟩ := a; exact absurd e (by simp [exec])
    | @through l' rest c1 c2 e _ ih =>
      intro a b; rcases l' with _ | ⟨i, l'⟩
      · simp only [exec, Out.through.injEq] at e; subst e; exact ih a b
      · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at a; obtain ⟨rfl, rfl, _⟩ := a; exact absurd e (by simp [exec])
    | back e p _ _ => intro a b; cases a; subst b; exact absurd e (away _ p)
    | run k n o _ _ e => intro a b; cases a; subst b; exact absurd e (prog k)
  intro h; generalize hl : ([.jr 14] : List Ins) = l at h; generalize hc : c = c' at h
  induction h with
  | now t => subst hl; exact not _ _ t
  | code L _ ih => subst hl hc; exact ih _ _ (stay L rfl rfl) rfl rfl
  | call _ _ _ a _ _ => subst hc; exact no a
  | far _ _ _ _ => cases hl
  | ring a b e _ _ _ _ _ _ _ _ => subst hc; cases hl; exact far (g.symm.trans e)
end Sand
