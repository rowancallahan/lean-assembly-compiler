/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `userSame` with time passing in between (`Step.time`). Two runs under the SAME schedule of time
end alike. Not shown: anything about two runs whose times differ. -/
import Restricted.AlikeUser
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted
open Restricted.Kernel (clocked)

/-- what the clock brings: `mtime`, `mcycle`, `mip` -/
abbrev Tick := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

def tick (s : St) (k : Tick) : St := clocked s k.1 k.2.1 k.2.2.1 k.2.2.2

/-- A run until it leaves User mode at `w`, with any arguments of `try_step` and time passing
whenever it likes. -/
inductive Timely : St → St → Prop
  | now {s w n x b} : User s → try_step n x s = .ok b w → ¬ User w → Timely s w
  | later {s t w n x b} : User s → try_step n x s = .ok b t → User t → Timely t w → Timely s w
  | time {s w} (k : Tick) : Timely (tick s k) w → Timely s w

/-- The same, with the schedule written out: `none` is an instruction (`try_step 0 true`; idle
steps of a waiting hart are not counted), `some k` is the clock. -/
inductive Sched : List (Option Tick) → St → St → Prop
  | now {s w b} : try_step 0 true s = .ok b w → ¬ User w → Sched [none] s w
  | later {s t w b l} : try_step 0 true s = .ok b t → User t → Sched l t w → Sched (none :: l) s w
  | time {s w l} (k : Tick) : Sched l (tick s k) w → Sched (some k :: l) s w

theorem tick_get (s : St) (k : Tick) (r : Register) (h1 : r ≠ .mtime) (h2 : r ≠ .mcycle)
    (h3 : r ≠ .mip) (h4 : r ≠ .mtimecmp) : (tick s k).regs.get? r = s.regs.get? r := by
  have p : ∀ (m : Std.ExtDHashMap Register RegisterType) (q : Register) (v : RegisterType q),
      r ≠ q → (m.insert q v).get? r = m.get? r := fun m q v h => by
    rw [Std.ExtDHashMap.get?_insert, dif_neg]
    simpa using Ne.symm h
  unfold tick clocked
  rw [p _ _ _ h4, p _ _ _ h3, p _ _ _ h2, p _ _ _ h1]

theorem tick_idle (s : St) (k : Tick) (v : Bool) : tick (idle s v) k = idle (tick s k) v := by
  unfold tick clocked idle
  congr 1
  refine Std.ExtDHashMap.ext_get? (fun q => ?_)
  simp only [Std.ExtDHashMap.get?_insert]
  by_cases d : q = .mtimecmp
  · subst d; simp
  by_cases a : q = .mip
  · subst a; simp
  by_cases b : q = .mcycle
  · subst b; simp
  by_cases c : q = .mtime
  · subst c; simp
  simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

/-- the privilege and the counting rule of `s` can be read -/
def Counts (s : St) : Prop :=
  ∃ p i, s.regs.get? .cur_privilege = some p ∧ should_inc_minstret p s = .ok i s

theorem read_some (u : St) (r : Register) (x : RegisterType r) (h : u.regs.get? r = some x) :
    (readReg r : SailM (RegisterType r)) u = .ok x u := by
  simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h,
    pure, EStateM.pure]

/-- then `try_step` does not see the "count this one" flag -/
theorem idle_same {s : St} (h : Counts s) (v : Bool) :
    try_step 0 true (idle s v) = try_step 0 true s := by
  obtain ⟨p, i, hp, hi⟩ := h
  have pi : (idle s v).regs.get? .cur_privilege = some p := (idle_get s v _ (by decide)).trans hp
  have w1 : (writeReg .minstret_increment i : SailM Unit) s = .ok () (idle s i) := rfl
  have w2 : (writeReg .minstret_increment i : SailM Unit) (idle s v) =
      .ok () (idle (idle s v) i) := rfl
  rw [try_step_eq]
  rw [Kernel.bind_ok _ _ _ _ _ (read_some s .cur_privilege p hp),
    Kernel.bind_ok _ _ _ _ _ (read_some _ .cur_privilege p pi), Kernel.bind_ok _ _ _ _ _ hi,
    Kernel.bind_ok _ _ _ _ _ (inc_idle p s v i hi), Kernel.bind_ok _ _ _ _ _ w1,
    Kernel.bind_ok _ _ _ _ _ w2, idle_idle]

theorem counts_of_ok {s t : St} {n : Nat} {x b : Bool} (h : try_step n x s = .ok b t) :
    Counts s := by
  rw [try_step_eq] at h
  cases hp : s.regs.get? .cur_privilege with
  | none =>
    have e : (readReg .cur_privilege : SailM Privilege) s = .error .Unreachable s := by
      simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        hp, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    rw [bind_err _ _ _ _ _ e] at h
    cases h
  | some p =>
    rw [Kernel.bind_ok _ _ _ _ _ (read_some s .cur_privilege p hp)] at h
    cases ei : should_inc_minstret p s with
    | error er u => rw [bind_err _ _ _ _ _ ei] at h; cases h
    | ok i u =>
      have q : u = s := inc_frozen p _ _ _ ei
      rw [q] at ei
      exact ⟨p, i, hp, ei⟩

theorem counts_tick {s : St} (h : Counts s) (k : Tick) : Counts (tick s k) := by
  obtain ⟨p, i, hp, hi⟩ := h
  have g := fun r a b c d => tick_get s k r a b c d
  refine ⟨p, i, (g _ (by decide) (by decide) (by decide) (by decide)).trans hp, ?_⟩
  have read : ∀ (u : St) (r : Register), (readReg r : SailM (RegisterType r)) u =
      (match u.regs.get? r with | some x => .ok x u | none => .error .Unreachable u) := fun u r => by
    unfold readReg PreSail.readReg
    cases e : u.regs.get? r <;>
      simp [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, e, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, pure, EStateM.pure]
  have a := g .mcountinhibit (by decide) (by decide) (by decide) (by decide)
  have b := g .minstretcfg (by decide) (by decide) (by decide) (by decide)
  unfold should_inc_minstret andM at hi ⊢
  simp only [bind, EStateM.bind, read, a, b, ToBool.toBool, pure, EStateM.pure] at hi ⊢
  cases c : s.regs.get? .mcountinhibit with
  | none => simp [c] at hi
  | some ci =>
    simp only [c] at hi ⊢
    cases e : (_get_Counterin_IR ci == 0#1) with
    | false =>
      simp only [e, EStateM.pure] at hi ⊢
      cases hi; rfl
    | true =>
      simp only [e, EStateM.bind, read, b] at hi ⊢
      cases d : s.regs.get? .minstretcfg with
      | none => simp [d] at hi
      | some cf =>
        simp only [d, EStateM.pure] at hi ⊢
        cases hi; rfl

/-- an idle step before a run changes nothing of its schedule -/
theorem sched_idle {l : List (Option Tick)} {u w : St} (r : Sched l u w) :
    ∀ s v, u = idle s v → Counts s → Sched l s w := by
  induction r with
  | now st out => intro s v e c; subst e; exact .now (idle_same c v ▸ st) out
  | later st us rest _ => intro s v e c; subst e; exact .later (idle_same c v ▸ st) us rest
  | @time u w l k _ ih =>
    intro s v e c
    subst e
    exact .time k (ih (tick s k) v (tick_idle s k v) (counts_tick c k))

/-- every run has a schedule -/
theorem sched_of {s w : St} (r : Timely s w) : ∃ l, Sched l s w := by
  induction r with
  | now us e out =>
    rcases step_cases e with c | ⟨v, rfl, _⟩
    · exact ⟨_, .now c out⟩
    · exact absurd ((idle_get _ v _ (by decide)).trans us) out
  | @later s t w n x b _ e ut _ ih =>
    obtain ⟨l, rest⟩ := ih
    rcases step_cases e with c | ⟨v, rfl, _⟩
    · exact ⟨_, .later c ut rest⟩
    · exact ⟨l, sched_idle rest s v rfl (counts_of_ok e)⟩
  | time k _ ih =>
    obtain ⟨l, rest⟩ := ih
    exact ⟨_, .time k rest⟩

/-- `l` says when time passed and to which values: two executions are compared under the same such
schedule, with the same clock values. -/
theorem sched_same [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi]
    {l : List (Option Tick)} {s w : St} (r : Sched l s w) : ∀ t w', User s → NoMPRV s →
    Confined lo hi s → (∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1) →
    Agree lo hi s t → Sched l t w' → Agree lo hi w w' := by
  induction r with
  | @now s w b e out =>
    intro t w' us mprv region sse ag r'
    have h := same_step lo hi s t us mprv region sse ag 0 true
    rw [e] at h
    cases r' with
    | @now _ _ b' e' _ => rw [e'] at h; exact h.2
    | later e' u1 rest => cases rest
  | @later s s1 w b l e u1 rest ih =>
    intro t w' us mprv region sse ag r'
    have h := same_step lo hi s t us mprv region sse ag 0 true
    rw [e] at h
    have keep := step_keeps us ⟨0, true, b, e⟩ mprv region
    have regs := (user_step_rights 0 true b _ _ us e).1
    cases r' with
    | now => cases rest
    | @later _ t1 _ b' _ e' _ rest' =>
      rw [e'] at h
      exact ih t1 w' u1 keep.1 keep.2
        (fun v hv => sse v ((regs _ (by simp [rightsRegs])).symm.trans hv)) h.2 rest'
  | @time s w l k _ ih =>
    intro t w' us mprv region sse ag r'
    cases r' with
    | time _ rest' =>
      have g := fun r a b c d => tick_get s k r a b c d
      refine ih (tick t k) w' ((g _ (by decide) (by decide) (by decide) (by decide)).trans us)
        (fun m hm => mprv m ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans hm))
        (region.move (g _ (by decide) (by decide) (by decide) (by decide))
          (g _ (by decide) (by decide) (by decide) (by decide)))
        (fun v hv => sse v ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans hv))
        ((((ag.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).insert .mtimecmp
          k.2.2.2) rest'

end Restricted
