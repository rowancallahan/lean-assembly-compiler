/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Second`: the second run exists on the moving-clock machine. The second real run is built
stretch by stretch beside the first; before each stretch box.S is walked so that the alarm is the
first run's (`Walk`, which is still to be proved). -/
import Link.LearnsProved
import Clock.Pair
import Restricted.AlikeKernel
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Restricted.Kernel (pc)

set_option maxRecDepth 1000000

def clockRegs : List Register := [.mtime, .mcycle, .mip]

def Clocked (r : Mc) : Prop := ∀ q ∈ clockRegs, r.s.regs.contains q = true

/-- NOT PROVED. From box.S's door the real machine gets to the program with any alarm `c` that we
like (by choosing the clock that box.S reads). -/
def Walk (v : Driver) (u : Setup) : Prop :=
  ∀ program m0 (Q : Mc → Prop) (d x : Mc) (c : BitVec 64), Fits image u → BootFor MisaOk image u program m0 →
    (∀ q ∈ clockRegs, m0.s.regs.contains q = true) →
    Reach image v u.blocks m0 d → Door v u Q d → Inv x d → (∀ z, Q z → User z.s) →
    ∃ x' y, Q y ∧ RanReal image v u.blocks x [] x' ∧ Inv x' y ∧
      x'.s.regs.get? .mtimecmp = some c ∧ Clocked x'

/- Real runs. -/

section
variable {v : Driver} {blocks : UInt64}

theorem RanReal.append {x y z : Mc} {l l' : List (Option Tick)}
    (a : RanReal image v blocks x l y) (b : RanReal image v blocks y l' z) :
    RanReal image v blocks x (l ++ l') z := by
  induction b with
  | here => simpa using a
  | instr k _ u h e ih => rw [← List.append_assoc]; exact .instr k ih u h e
  | wait k _ u h e ih => rw [← List.append_assoc]; exact .wait k ih u h e
  | skip k _ u h t ih => rw [← List.append_assoc]; exact .skip k ih u h t
  | system _ nu st ih => exact .system ih nu st

theorem RanReal.head {x y : Mc} {l : List (Option Tick)} (r : RanReal image v blocks x l y)
    (nu : ¬ User x.s) :
    (y = x ∧ l = []) ∨ ∃ s, StepReal image v blocks x s ∧ RanReal image v blocks s l y := by
  induction r with
  | here => exact .inl ⟨rfl, rfl⟩
  | instr k _ u h e ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .instr k b u h e⟩
  | wait k _ u h e ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .wait k b u h e⟩
  | skip k _ u h t ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .skip k b u h t⟩
  | @system l y w _ nu' st ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨s, a, b⟩
    · exact .inr ⟨w, st, .here⟩
    · exact .inr ⟨s, a, .system b nu' st⟩

/-- one stretch of the program: from User mode until it is left -/
inductive Stretch : List (Option Tick) → Mc → Mc → Prop
  | now {x s' b} (k : Tick) : User x.s → (∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      try_step 0 true (ticked x.s k.1 k.2.1 k.2.2.1) = .ok b s' → ¬ User s' →
      Stretch [some k, none] x { x with s := s' }
  | later {l x y s' b} (k : Tick) : User x.s →
      (∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      try_step 0 true (ticked x.s k.1 k.2.1 k.2.2.1) = .ok b s' → User s' →
      Stretch l { x with s := s' } y → Stretch (some k :: none :: l) x y
  | idle {l x y w} (k : Tick) : User x.s → (∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      StepTo (ticked x.s k.1 k.2.1 k.2.2.1) (idle (ticked x.s k.1 k.2.1 k.2.2.1) w) →
      User (idle (ticked x.s k.1 k.2.1 k.2.2.1) w) →
      Stretch l { x with s := idle (ticked x.s k.1 k.2.1 k.2.2.1) w } y → Stretch (some k :: l) x y
  | skip {l x y} (k : Tick) : User x.s → (∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      (∀ q ∈ [Register.mtime, .mcycle, .mip], x.s.regs.contains q = true) →
      Stretch l x y → Stretch (some k :: l) x y

theorem Stretch.not_nil {x y : Mc} {l : List (Option Tick)} (s : Stretch l x y) : l ≠ [] := by
  cases s <;> simp

theorem Stretch.ran {x y : Mc} {l : List (Option Tick)} (s : Stretch l x y) :
    RanReal image v blocks x l y := by
  induction s with
  | now k u h e _ => exact .instr k .here u h e
  | later k u h e _ _ ih => exact (RanReal.instr k .here u h e).append ih
  | idle k u h e _ _ ih => exact (RanReal.wait k .here u h e).append ih
  | skip k u h t _ ih => exact (RanReal.skip k .here u h t).append ih

theorem idle_user {s : St} (u : User s) (a b c : BitVec 64) (w : Bool) :
    User (idle (ticked s a b c) w) := by
  refine (idle_get _ w _ (by decide)).trans ?_
  show (((s.regs.insert .mtime a).insert .mcycle b).insert .mip c).get? _ = _
  rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
  exact u

/-- the program's part of a real run: still in User mode at `y`, or one stretch and the rest -/
theorem real_user {x y : Mc} {l : List (Option Tick)} (r : RanReal image v blocks x l y)
    (u : User x.s) :
    (User y.s ∧ ∀ l' w, Stretch l' y w → Stretch (l ++ l') x w) ∨
    ∃ a b x2, l = a ++ b ∧ Stretch a x x2 ∧ ¬ User x2.s ∧ RanReal image v blocks x2 b y := by
  induction r with
  | here => exact .inl ⟨u, fun _ _ h => h⟩
  | @instr l y s' c k _ uy h e ih =>
    rcases ih with ⟨_, pre⟩ | ⟨a, b, x2, eq, sc, nu, rest⟩
    · by_cases us : User s'
      · refine .inl ⟨us, fun l' w t => ?_⟩
        rw [List.append_assoc]
        exact pre _ _ (.later k uy h e us t)
      · exact .inr ⟨l ++ [some k, none], [], _, by simp, pre _ _ (.now k uy h e us), us, .here⟩
    · exact .inr ⟨a, b ++ [some k, none], x2, by rw [eq, List.append_assoc], sc, nu,
        .instr k rest uy h e⟩
  | @wait l y w k _ uy h e ih =>
    rcases ih with ⟨_, pre⟩ | ⟨a, b, x2, eq, sc, nu, rest⟩
    · have ui := idle_user uy k.1 k.2.1 k.2.2.1 w
      refine .inl ⟨ui, fun l' z t => ?_⟩
      rw [List.append_assoc]
      exact pre _ _ (.idle k uy h e ui t)
    · exact .inr ⟨a, b ++ [some k], x2, by rw [eq, List.append_assoc], sc, nu,
        .wait k rest uy h e⟩
  | @skip l y k _ uy h t ih =>
    rcases ih with ⟨_, pre⟩ | ⟨a, b, x2, eq, sc, nu, rest⟩
    · refine .inl ⟨uy, fun l' z s => ?_⟩
      rw [List.append_assoc]
      exact pre _ _ (.skip k uy h t s)
    · exact .inr ⟨a, b ++ [some k], x2, by rw [eq, List.append_assoc], sc, nu,
        .skip k rest uy h t⟩
  | @system l y w _ nu st ih =>
    rcases ih with ⟨uy, _⟩ | ⟨a, b, x2, eq, sc, nx, rest⟩
    · exact absurd uy nu
    · exact .inr ⟨a, b, x2, eq, sc, nx, .system rest nu st⟩

end

/- Real beside today's. -/

/-- the alarm of the program's step: today's time step with it makes the real state -/
theorem same_tick [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {x y : Mc} (i : Inv x y) (u : User x.s) (k : Tick)
    (h : ∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) :
    User y.s ∧ tick y.s k = ticked x.s k.1 k.2.1 k.2.2.1 ∧
      y.s.regs.contains .minstret_increment = true ∧
      x.s.regs.get? .mtimecmp = some k.2.2.2 := by
  obtain ⟨uy, eq, inc⟩ := program_state i u k h
  have c := i.has .mtimecmp (by simp [needed])
  have ag : Agree loose y.s x.s := by
    rcases i.alike with a | ⟨⟨q, -⟩, -, -⟩
    · exact a
    rw [show _ = _ from uy] at q; cases q
  have cx := ag.regs.there _ c
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at cx
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 cx
  exact ⟨uy, eq, inc, by rw [h m hm]; exact hm⟩

/-- after the program's instruction both have the same state -/
theorem inv_same [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {x y : Mc} (i : Inv x y) {k : Tick} {s' : St} {n : Nat} {w b : Bool}
    (u : User x.s) (e : try_step n w (ticked x.s k.1 k.2.1 k.2.2.1) = .ok b s')
    (inc : y.s.regs.contains .minstret_increment = true) :
    Inv { x with s := s' } { y with s := s' } ∧
      ((∀ q ∈ clockRegs, s'.regs.contains q = true)) := by
  have uu : User (ticked x.s k.1 k.2.1 k.2.2.1) := by
    show (((x.s.regs.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).get? _ = _
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
    exact u
  have p := (@step_spec Scope.all HooksOk.all n w b _ _ (Start.all uu) e).2.1.2.2.1
  have kept : ∀ q, (ticked x.s k.1 k.2.1 k.2.2.1).regs.contains q = true →
      s'.regs.contains q = true := fun q h => present_contains p q h
  have there : ∀ q, x.s.regs.contains q = true → s'.regs.contains q = true := fun q h =>
    kept q (by
      show (((x.s.regs.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).contains q = true
      simp [Std.ExtDHashMap.contains_insert, h])
  have x_has : ∀ q, y.s.regs.contains q = true → x.s.regs.contains q = true := by
    rcases i.alike with a | ⟨_, a, _⟩ <;> exact a.regs.there
  refine ⟨⟨.inl (agree_refl _ _), i.disk, i.out, i.round,
    fun q h => there q (x_has q (i.has q h)), .inl (there _ (x_has _ inc))⟩, fun q h => kept q ?_⟩
  simp only [clockRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  show (((x.s.regs.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).contains q = true
  rcases h with rfl | rfl | rfl <;> simp [Std.ExtDHashMap.contains_insert]

/-- time passes on today's machine while the real one does nothing -/
theorem inv_tick [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {x y : Mc} (i : Inv x y) (u : User x.s) (k : Tick) (has : Clocked x)
    (h : ∀ c, x.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) :
    Inv x { y with s := tick y.s k } := by
  obtain ⟨uy, eq, -, -⟩ := same_tick i u k h
  have a : Agree loose y.s x.s := by
    rcases i.alike with a | ⟨⟨q, -⟩, -, -⟩
    · exact a
    rw [show _ = _ from uy] at q; cases q
  refine ⟨.inl ⟨⟨fun r h => ?_, fun r c => ?_⟩, a.mem, a.rest⟩, i.disk, i.out, i.round,
    fun r h => ?_, ?_⟩
  · have ne : ∀ q ∈ loose, r ≠ q := fun q m e => h (e ▸ m)
    show x.s.regs.get? r = (tick y.s k).regs.get? r
    rw [tick_get _ k r (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide))]
    exact a.regs.same r h
  · change (tick y.s k).regs.contains r = true at c
    rw [eq] at c
    simp only [ticked, Std.ExtDHashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at c
    rcases c with rfl | rfl | rfl | c
    · exact has _ (by simp [clockRegs])
    · exact has _ (by simp [clockRegs])
    · exact has _ (by simp [clockRegs])
    exact c
  · show (tick y.s k).regs.contains r = true
    simp [tick, Restricted.Kernel.clocked, Std.ExtDHashMap.contains_insert, i.has r h]
  · rcases i.counts with c | ⟨q, -⟩
    · exact .inl (by simp [tick, Restricted.Kernel.clocked, Std.ExtDHashMap.contains_insert, c])
    rw [show _ = _ from uy] at q; cases q

/-- today's alarm after a User step is what it was -/
theorem keeps_alarm [QuietHooks] [QuietMemory] [QuietDevices] {lo hi : Nat} {t y w : St}
    (r : Restricted.Ran lo hi t y) (one : StepTo y w) (u : User w) :
    w.regs.get? .mtimecmp = y.regs.get? .mtimecmp :=
  UserRun.devices (.cons r.user one (.nil u)) r.noMPRV r.confined r.away _ (by simp [devRegs])

/-- the first run's stretch is a schedule of today's machine, all with one alarm -/
theorem stretch_sched [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {lo hi : Nat}
    {x x2 : Mc} {a : List (Option Tick)} (sc : Stretch a x x2) (nu : ¬ User x2.s) :
    ∀ (y : Mc) (t : St) (c : BitVec 64), Inv x y → Restricted.Ran lo hi t y.s →
      x.s.regs.get? .mtimecmp = some c →
      ∃ ws, Restricted.Sched a y.s ws ∧ Inv x2 { y with s := ws } ∧
        ∀ k, some k ∈ a → k.2.2.2 = c := by
  induction sc with
  | @now x s' b k u h e out =>
    intro y t c i ran hc
    obtain ⟨uy, eq, inc, _⟩ := same_tick i u k h
    refine ⟨s', .time k (.now (by rw [eq]; exact e) out), (inv_same i u e inc).1, fun k' m => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Option.some.injEq] at m
    subst m
    exact h c hc
  | @later l x x3 s' b k u h e us _ ih =>
    intro y t c i ran hc
    obtain ⟨uy, eq, inc, _⟩ := same_tick i u k h
    have kc : k.2.2.2 = c := h c hc
    have ran1 := ran.time k.1 k.2.1 k.2.2.1 k.2.2.2
    have one : StepTo (tick y.s k) s' := ⟨0, true, b, by rw [eq]; exact e⟩
    have al : s'.regs.get? .mtimecmp = some c := by
      rw [keeps_alarm ran1 one us, ← kc]
      show (clocked y.s k.1 k.2.1 k.2.2.1 k.2.2.2).regs.get? .mtimecmp = _
      unfold clocked
      simp [Std.ExtDHashMap.get?_insert]
    obtain ⟨ws, sch, i2, all⟩ := ih nu { y with s := s' } t c (inv_same i u e inc).1
      (ran1.step one us) al
    refine ⟨ws, .time k (.later (by rw [eq]; exact e) us sch), i2, fun k' m => ?_⟩
    simp only [List.mem_cons, reduceCtorEq, Option.some.injEq, false_or] at m
    rcases m with rfl | m
    · exact kc
    · exact all k' m
  | @idle l x x3 w k u h e ui _ ih =>
    intro y t c i ran hc
    obtain ⟨uy, eq, inc, _⟩ := same_tick i u k h
    have kc : k.2.2.2 = c := h c hc
    have ran1 := ran.time k.1 k.2.1 k.2.2.1 k.2.2.2
    obtain ⟨n, f, b, e'⟩ := id e
    have one : StepTo (tick y.s k) (idle (ticked x.s k.1 k.2.1 k.2.2.1) w) := by rw [eq]; exact e
    have al : (idle (ticked x.s k.1 k.2.1 k.2.2.1) w).regs.get? .mtimecmp = some c := by
      rw [keeps_alarm ran1 one ui, ← kc]
      show (clocked y.s k.1 k.2.1 k.2.2.1 k.2.2.2).regs.get? .mtimecmp = _
      unfold clocked
      simp [Std.ExtDHashMap.get?_insert]
    obtain ⟨ws, sch, i2, all⟩ := ih nu { y with s := idle (ticked x.s k.1 k.2.1 k.2.2.1) w } t c
      (inv_same i u e' inc).1 (ran1.step one ui) al
    have cnt : Counts (tick y.s k) := by rw [eq]; exact counts_of_ok e'
    refine ⟨ws, .time k (sched_idle sch (tick y.s k) w (by rw [eq]) cnt), i2, fun k' m => ?_⟩
    simp only [List.mem_cons, Option.some.injEq] at m
    rcases m with rfl | m
    · exact kc
    · exact all k' m
  | @skip l x x3 k u h there _ ih =>
    intro y t c i ran hc
    have kc : k.2.2.2 = c := h c hc
    obtain ⟨ws, sch, i2, all⟩ := ih nu { y with s := tick y.s k } t c
      (inv_tick i u k (fun q m => there q (by simpa [clockRegs] using m)) h)
      (ran.time k.1 k.2.1 k.2.2.1 k.2.2.2) hc
    refine ⟨ws, .time k sch, i2, fun k' m => ?_⟩
    simp only [List.mem_cons, Option.some.injEq] at m
    rcases m with rfl | m
    · exact kc
    · exact all k' m

/-- the second real run does the same stretch beside today's schedule -/
theorem sched_stretch [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {lo hi : Nat}
    {x x2 : Mc} {a : List (Option Tick)} (sc : Stretch a x x2) (nu : ¬ User x2.s) :
    ∀ (y x' : Mc) (t ws : St) (c : BitVec 64), Restricted.Sched a y.s ws → Inv x' y →
      Restricted.Ran lo hi t y.s → x'.s.regs.get? .mtimecmp = some c → Clocked x' →
      (∀ k, some k ∈ a → k.2.2.2 = c) →
      ∃ x2', Stretch a x' x2' ∧ Inv x2' { y with s := ws } ∧ ¬ User x2'.s := by
  have user' : ∀ (x' y : Mc), Inv x' y → User y.s → User x'.s := fun x' y i u => by
    have e := i.alike.get .cur_privilege priv_loose.1 priv_loose.2
    exact e.trans u
  induction sc with
  | @now x s' b k _ _ _ _ =>
    intro y x' t ws c sch i ran hc has all
    have u' := user' x' y i ran.user
    have al : ∀ m, x'.s.regs.get? .mtimecmp = some m → k.2.2.2 = m := fun m hm => by
      rw [all k (by simp)]; exact Option.some.inj (hc.symm.trans hm)
    obtain ⟨_, eq, inc, _⟩ := same_tick i u' k al
    cases sch with
    | time _ sch =>
      cases sch with
      | @now _ _ b' e out =>
        rw [eq] at e
        exact ⟨{ x' with s := ws }, .now k u' al e out, (inv_same i u' e inc).1, out⟩
      | later _ _ rest => exact absurd rfl (Sched.not_nil rest)
  | @later l x x3 s' b k _ _ _ _ rest ih =>
    intro y x' t ws c sch i ran hc has all
    have u' := user' x' y i ran.user
    have kc : k.2.2.2 = c := all k (by simp)
    have al : ∀ m, x'.s.regs.get? .mtimecmp = some m → k.2.2.2 = m := fun m hm => by
      rw [kc]; exact Option.some.inj (hc.symm.trans hm)
    obtain ⟨_, eq, inc, _⟩ := same_tick i u' k al
    cases sch with
    | time _ sch =>
      cases sch with
      | @later _ s1 _ b' _ e us sch =>
        have ran1 := ran.time k.1 k.2.1 k.2.2.1 k.2.2.2
        have one : StepTo (tick y.s k) s1 := ⟨0, true, b', e⟩
        have al1 : s1.regs.get? .mtimecmp = some c := by
          rw [keeps_alarm ran1 one us, ← kc]
          show (clocked y.s k.1 k.2.1 k.2.2.1 k.2.2.2).regs.get? .mtimecmp = _
          unfold clocked
          simp [Std.ExtDHashMap.get?_insert]
        rw [eq] at e
        obtain ⟨i1, has1⟩ := inv_same i u' e inc
        obtain ⟨x2', st, i2, out⟩ := ih nu { y with s := s1 } { x' with s := s1 } t ws c sch i1
          (ran1.step one us) al1 has1 (fun k' m => all k' (by simp [m]))
        exact ⟨x2', .later k u' al e (user' { x' with s := s1 } { y with s := s1 } i1 us) st, i2, out⟩
      | now _ _ => exact absurd rfl (Stretch.not_nil rest)
  | @idle l x x3 w k _ _ _ _ _ ih =>
    intro y x' t ws c sch i ran hc has all
    have u' := user' x' y i ran.user
    have kc : k.2.2.2 = c := all k (by simp)
    have al : ∀ m, x'.s.regs.get? .mtimecmp = some m → k.2.2.2 = m := fun m hm => by
      rw [kc]; exact Option.some.inj (hc.symm.trans hm)
    cases sch with
    | time _ sch =>
      obtain ⟨x2', st, i2, out⟩ := ih nu { y with s := tick y.s k } x' t ws c sch
        (inv_tick i u' k has al) (ran.time k.1 k.2.1 k.2.2.1 k.2.2.2) hc has
        (fun k' m => all k' (by simp [m]))
      exact ⟨x2', .skip k u' al (fun q m => has q (by simpa [clockRegs] using m)) st, i2, out⟩
  | @skip l x x3 k _ _ _ _ ih =>
    intro y x' t ws c sch i ran hc has all
    have u' := user' x' y i ran.user
    have kc : k.2.2.2 = c := all k (by simp)
    have al : ∀ m, x'.s.regs.get? .mtimecmp = some m → k.2.2.2 = m := fun m hm => by
      rw [kc]; exact Option.some.inj (hc.symm.trans hm)
    cases sch with
    | time _ sch =>
      obtain ⟨x2', st, i2, out⟩ := ih nu { y with s := tick y.s k } x' t ws c sch
        (inv_tick i u' k has al) (ran.time k.1 k.2.1 k.2.2.1 k.2.2.2) hc has
        (fun k' m => all k' (by simp [m]))
      exact ⟨x2', .skip k u' al (fun q m => has q (by simpa [clockRegs] using m)) st, i2, out⟩

/- Along today's paths. -/

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver} (good : v.Good)
  {u : Setup} {program : List UInt8} {m0 : Mc} (fit : Fits image u)
  (boot : BootFor MisaOk image u program m0)
include good fit boot

/-- one step of the real system is one of today's -/
theorem one_down {x s m : Mc} (r : Reach image v u.blocks m0 m) (i : Inv x m) (nu : ¬ User m.s)
    (st : StepReal image v u.blocks x s) : ∃ m', Step image v u.blocks m m' ∧ Inv s m' := by
  have priv : m.s.regs.get? .cur_privilege = some .Machine := by
    rcases priv_of_reach good fit boot r with h | h
    · exact h
    exact absurd h nu
  have nux : ¬ User x.s := fun h => nu <| by
    have e := i.alike.get .cur_privilege priv_loose.1 priv_loose.2
    exact e.symm.trans h
  /- the simulation, on a run of one step -/
  by_cases driver : ∃ d ∈ [image.blkInit, image.blkIo, image.putn], atM m.s d
  · obtain ⟨d, hd, at_⟩ := driver
    exact driver_step good fit boot r i d hd at_ st
  have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM m.s d :=
    fun d hd h => driver ⟨d, hd, h⟩
  have nd' : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM x.s d :=
    fun d hd h => nd d hd ((i.alike.at_ d).1 h)
  cases st with
  | cpu a b c s' h _ round counts keeps =>
    obtain ⟨t, step, alike, there, inc⟩ := ours_step good fit boot r priv i.alike nd h
    refine ⟨{ m with s := t, round := round },
      .cpu m t step nd round (fun q => ?_) (fun q => ?_), alike, i.disk, i.out, rfl,
      fun q h => there q (i.has q h), .inl inc⟩
    · rw [← i.round]; exact counts ((i.alike.at_ _).2 q)
    · rw [← i.round]; exact keeps (fun h => q ((i.alike.at_ _).1 h))
  | init _ a _ => exact absurd a (nd' _ (by simp))
  | io _ a _ => exact absurd a (nd' _ (by simp))
  | put _ a _ => exact absurd a (nd' _ (by simp))

/-- the first run: it has not passed the path's end, or goes through a state beside one of it -/
theorem along_real {Q : Mc → Prop} {m : Mc} (p : Path image (Step image v u.blocks) Q m) :
    ∀ (x z : Mc) (l : List (Option Tick)), Reach image v u.blocks m0 m → Inv x m →
      RanReal image v u.blocks x l z → Arrived image z.s →
      ∃ w xw, Q w ∧ Reach image v u.blocks m0 w ∧ Inv xw w ∧ RanReal image v u.blocks xw l z := by
  induction p with
  | here m q => exact fun x z l r i run _ => ⟨m, x, q, r, i, run⟩
  | step m nu na _ _ ih =>
    intro x z l r i run arr
    have nux : ¬ User x.s := fun h => nu <| by
      have e := i.alike.get .cur_privilege priv_loose.1 priv_loose.2
      exact e.symm.trans h
    rcases run.head nux with ⟨rfl, _⟩ | ⟨s, st, rest⟩
    · refine absurd ?_ na
      unfold Arrived at arr ⊢
      rcases arr with a | a | a
      · exact .inl ((i.alike.at_ _).1 a)
      · exact .inr (.inl ((i.alike.at_ _).1 a))
      · exact .inr (.inr ((i.alike.at_ _).1 a))
    obtain ⟨m', step, i'⟩ := one_down good fit boot r i nu st
    exact ih m' step s z l (.more _ _ r step) i' rest arr

/-- the second run can be driven along a path of today's machine -/
theorem drive {Q : Mc → Prop} {m : Mc} (p : Path image (Step image v u.blocks) Q m) :
    ∀ (x : Mc), Reach image v u.blocks m0 m → Inv x m →
      ∃ w xw, Q w ∧ Reach image v u.blocks m0 w ∧ Inv xw w ∧ RanReal image v u.blocks x [] xw := by
  induction p with
  | here m q => exact fun x r i => ⟨m, x, q, r, i, .here⟩
  | step m nu _ some_ _ ih =>
    intro x r i
    have priv : m.s.regs.get? .cur_privilege = some .Machine := by
      rcases priv_of_reach good fit boot r with h | h
      · exact h
      exact absurd h nu
    have nux : ¬ User x.s := fun h => nu <| by
      have e := i.alike.get .cur_privilege priv_loose.1 priv_loose.2
      exact e.symm.trans h
    obtain ⟨m', step⟩ := some_
    obtain ⟨x', one, i', _⟩ := pair_machine good fit boot r i priv step 0#64 0#64 0#64
    obtain ⟨w, xw, q, rw_, iw, run⟩ := ih m' step x' (.more _ _ r step) i'
    have first : RanReal image v u.blocks x [] x' := .system .here nux one
    exact ⟨w, xw, q, rw_, iw, first.append run⟩

end

/- The rounds. -/

section
variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
  [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)]
  {v : Driver} (good : v.Good) {u : Setup} {program : List UInt8} {m0 m0' : Mc}
  (fit : Fits image u) (starts : TwoStartsFor MisaOk image u program m0 m0') (walk : Walk v u)
  (clocks' : ∀ q ∈ clockRegs, m0'.s.regs.contains q = true)
include good fit starts walk clocks'

/-- what is wanted of the second run from `x'` -/
def Goes (v : Driver) (blocks : UInt64) (x' : Mc) (l : List (Option Tick)) (pl : Place) : Prop :=
  ∃ z', RanReal image v blocks x' l z' ∧ atM z'.s (pl.addr image)

/-- two moments at which the program runs, the real machines beside them, with one alarm -/
def Main (v : Driver) (u : Setup) (m0 m0' : Mc) (pl : Place) (b : List (Option Tick)) : Prop :=
  ∀ (y y' x x' z : Mc), AtK u v m0 m0' y y' → Inv x y → Inv x' y' →
    x'.s.regs.get? .mtimecmp = x.s.regs.get? .mtimecmp → Clocked x' →
    RanReal image v u.blocks x b z → atM z.s (pl.addr image) → Goes v u.blocks x' b pl

omit good fit starts walk clocks' in
theorem Goes.after {blocks : UInt64} {x' y' : Mc} {a b : List (Option Tick)} {pl : Place}
    (r : RanReal image v blocks x' a y') (g : Goes v blocks y' b pl) :
    Goes v blocks x' (a ++ b) pl := by
  obtain ⟨z', run, h⟩ := g
  exact ⟨z', r.append run, h⟩

/-- from two round ends that match, on with the same log -/
theorem after_round (pl : Place) (l : List (Option Tick))
    (rec : ∀ b : List (Option Tick), b.length ≤ l.length → Main v u m0 m0' pl b)
    {p0 : Place} {w w' x x' z : Mc} (E : EndK u v m0 m0' p0 w w') (i : Inv x w) (i' : Inv x' w')
    (run : RanReal image v u.blocks x l z) (h : atM z.s (pl.addr image)) :
    Goes v u.blocks x' l pl := by
  have at' : atM x'.s (p0.addr image) := (i'.alike.at_ _).2 E.there'
  have atx : atM x.s (p0.addr image) := (i.alike.at_ _).2 E.there
  have arr : Arrived image z.s := arrived_of pl h
  have nux : ¬ User x.s := not_user atx
  have nuw : ¬ User w.s := not_user E.there
  rcases run.head nux with ⟨rfl, rfl⟩ | ⟨s, st, rest⟩
  · obtain rfl := Restricted.Kernel.apart h atx
    exact ⟨x', .here, at'⟩
  by_cases isRun : p0 = .run
  case neg =>
    /- today's run from here goes nowhere -/
    obtain ⟨m, mran, im⟩ := simulation good fit starts.boot E.reach i
      ((RanReal.system .here nux st).append rest)
    have atm : atM m.s (pl.addr image) := (im.alike.at_ _).1 h
    obtain ⟨rfl, e⟩ := (ran_leads (E.ended isRun).1 _ _ (by simpa using mran)).2 (arrived_of pl atm)
    subst e
    obtain rfl := Restricted.Kernel.apart atm E.there
    exact ⟨x', .here, at'⟩
  subst isRun
  obtain ⟨-, top, top'⟩ := E.run rfl
  have side := door_k (v := v) fit starts.boot E.reach top E.there
  have side' := door_k (v := v) fit starts.boot' E.reach' top' E.there'
  /- the first run: to the program -/
  obtain ⟨m1, step, i1⟩ := one_down good fit starts.boot E.reach i nuw st
  obtain ⟨y, xy, q, ry, iy, run2⟩ := along_real good fit starts.boot
    ((side.2 m1 step).bind (fun d hd => hd.1.2)) s z l (.more _ _ E.reach step) i1 rest arr
  have uy : User y.s := by
    obtain ⟨_, _, _, ran, _⟩ := q.1.way
    exact ran.user
  have uxy : User xy.s := (iy.alike.get _ priv_loose.1 priv_loose.2).trans uy
  /- its alarm -/
  obtain ⟨c, hc⟩ : ∃ c, xy.s.regs.get? .mtimecmp = some c := by
    have has := iy.has .mtimecmp (by simp [needed])
    rcases iy.alike with a | ⟨⟨q', -⟩, -, -⟩
    · have c := a.regs.there _ has
      rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
      exact Option.isSome_iff_exists.1 c
    rw [show _ = _ from uy] at q'; cases q'
  /- the second run: through box.S's door, with that alarm -/
  obtain ⟨m1', step'⟩ := side'.1
  have priv' : w'.s.regs.get? .cur_privilege = some .Machine := E.there'.2
  obtain ⟨x1, one, i1', _⟩ := pair_machine good fit starts.boot' E.reach' i' priv' step' 0#64 0#64 0#64
  obtain ⟨d, xd, door, rd, idd, run'⟩ := drive good fit starts.boot' (side'.2 m1' step') x1
    (.more _ _ E.reach' step') i1'
  have qu : ∀ z : Mc, (InUser u m0'.disk z ∧ Reach image v u.blocks m0' z ∧
      Sys image v u.blocks w' z) → User z.s := fun z h => by
    obtain ⟨_, _, _, ran, _⟩ := h.1.way
    exact ran.user
  obtain ⟨x2, y', q', run'', i2, al, has⟩ :=
    walk program m0' _ d xd c fit starts.boot' clocks' rd door.1 idd qu
  have at_ : AtK u v m0 m0' y y' :=
    at_of good fit starts Restricted.Kernel.next_start E q q'
  have goes := rec l (Nat.le_refl _) y y' xy x2 z at_ iy i2 (al.trans hc.symm) has run2 h
  have nux' : ¬ User x'.s := not_user at'
  have first : RanReal image v u.blocks x' [] x1 := .system .here nux' one
  simpa using Goes.after ((first.append run').append run'') goes

/-- the program's stretch, then the system's rest of the round -/
theorem main_round (pl : Place) : ∀ n (l : List (Option Tick)), l.length = n →
    Main v u m0 m0' pl l := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l len y y' x x' z at_ i i' alarm has run h
    obtain ⟨my, my', started⟩ := at_
    have uy : User y.s := my.ready.user
    have ux : User x.s := (i.alike.get _ priv_loose.1 priv_loose.2).trans uy
    rcases real_user run ux with ⟨uz, _⟩ | ⟨a, b, x2, eq, sc, nu, rest⟩
    · exact absurd uz (not_user h)
    have short : b.length < n := by
      have := List.length_pos_iff.2 (Stretch.not_nil sc)
      rw [← len, eq, List.length_append]; omega
    obtain ⟨t, lo, hi, ran, _⟩ := my.inuser.way
    obtain ⟨t', lo', hi', ran', _⟩ := my'.inuser.way
    obtain ⟨c, hc⟩ : ∃ c, x.s.regs.get? .mtimecmp = some c := by
      have has_ := i.has .mtimecmp (by simp [needed])
      rcases i.alike with al | ⟨⟨q', -⟩, -, -⟩
      · have c := al.regs.there _ has_
        rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c
        exact Option.isSome_iff_exists.1 c
      rw [show _ = _ from uy] at q'; cases q'
    obtain ⟨ws, sch, i2, all⟩ := stretch_sched sc nu y t c i ran hc
    obtain ⟨ws', sch', agw⟩ := (sched_cut Restricted.Kernel.window
      (Restricted.Kernel.window + winSize) sch _ my.ready started.agree).1
    obtain ⟨x2', sc', i2', nu'⟩ := sched_stretch sc nu y' x' t' ws' c sch' i' ran'
      (alarm.trans hc) has all
    obtain ⟨p0, Q, Q', P, P', fin⟩ := trap_k good fit Link.nanoDoes starts ⟨my, my', started⟩
      sch sch' agw
    have rw_ : Reach image v u.blocks m0 { y with s := ws } :=
      reach_of_ran my.reach (Kernel.Ran.of_sched sch y rfl uy)
    have rw_' : Reach image v u.blocks m0' { y' with s := ws' } :=
      reach_of_ran my'.reach (Kernel.Ran.of_sched sch' y' rfl my'.ready.user)
    obtain ⟨v0, xv, q, -, iv, run2⟩ := along_real good fit starts.boot P x2 z b rw_ i2 rest
      (arrived_of pl h)
    obtain ⟨v0', xv', q', -, iv', run2'⟩ := drive good fit starts.boot' P' x2' rw_' i2'
    have goes := after_round good fit starts walk clocks' pl b
      (fun b' le => ih b'.length (by omega) b' rfl) (fin _ _ q q') iv iv' run2 h
    rw [eq]
    have := Goes.after ((Stretch.ran (v := v) (blocks := u.blocks) sc').append run2') goes
    simpa using this

end

/-- the real start beside today's start without clocks -/
theorem inv_start {u : Setup} {program : List UInt8} {x : Mc} (boot : BootFor MisaOk image u program x)
    (mcycle : x.s.regs.contains .mcycle = true) : Inv x (noClock x) := by
  have boot' := boot_noClock boot
  obtain ⟨a, ⟨body, -⟩, -⟩ := boot.machine
  refine ⟨.inl ⟨⟨fun q h => ?_, fun q h => ?_⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    boot_needed boot', .inr (boot_counts boot')⟩
  · simp only [loose, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    show x.s.regs.get? q =
      (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).get? q
    rw [get_put _ _ _ _ (Ne.symm h.2.2.1), get_put _ _ _ _ (Ne.symm h.2.1),
      get_put _ _ _ _ (Ne.symm h.1)]
  · change (((x.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).contains q = true
      at h
    simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl | rfl | h
    · exact boot.has _ (contains_of_get body.mip)
    · exact mcycle
    · exact boot.has _ (contains_of_get body.mtime)
    · exact h

/-- THE SECOND RUN EXISTS, given the walk through box.S -/
theorem second [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)]
    (walk : ∀ (v : Driver), v.Good → ∀ u, Walk v u) : Second image := by
  intro v good u program x x' l y _ p fit t run h _ _
  have starts : TwoStartsFor MisaOk image u program (noClock x) (noClock x') :=
    ⟨boot_noClock t.boot.ok, boot_noClock t.boot'.ok, t.regs, t.disk⟩
  have clocks : ∀ q ∈ clockRegs, (noClock x').s.regs.contains q = true := fun q h => by
    show (((x'.s.regs.insert .mtime 0#64).insert .mcycle 0#64).insert .mip 0#64).contains q = true
    simp only [clockRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Std.ExtDHashMap.contains_insert]
  obtain ⟨Q, Q', P, P', first⟩ := start_k (v := v) fit starts
  obtain ⟨w, xw, q, -, iw, run2⟩ := along_real good fit starts.boot P x y l .here
    (inv_start t.boot.ok t.mcycle) run (arrived_of p h)
  obtain ⟨w', xw', q', -, iw', run2'⟩ := drive good fit starts.boot' P' x' .here
    (inv_start t.boot'.ok t.mcycle')
  have goes := after_round good fit starts (walk v good u) clocks p l
    (fun b _ => main_round good fit starts (walk v good u) clocks p b.length b rfl) (first _ _ q q')
    iw iw' run2 h
  have := Goes.after run2' goes
  simpa [Goes] using this

/-- the program learns nothing on the moving-clock machine, given the walk through box.S -/
theorem learns_nothing_of_walk [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Restricted.Kernel.window (Restricted.Kernel.window + winSize)]
    (walk : ∀ (v : Driver), v.Good → ∀ u, Walk v u) : LearnsNothingReal image :=
  learns_nothing_of_second (second walk)

end ClockReal
