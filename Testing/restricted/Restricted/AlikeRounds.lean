/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- ALIKE_PLAN.md, row 8: the induction over the rounds, for any system step `m`
(`learns_of_turns`). What it needs from the kernel is `Turns` and a first path to the loop;
nothing here shows that the kernel has them. -/
import Restricted.AlikeStatement
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- every way of the system from `x` gets to `Q` and is never stuck; before `Q` the processor is
not the program's and no round ends -/
inductive Path (I : Image) (m : Mc → Mc → Prop) (Q : Mc → Prop) : Mc → Prop where
  | here (x : Mc) : Q x → Path I m Q x
  | step (x : Mc) : ¬ User x.s → ¬ Arrived I x.s → (∃ y, m x y) → (∀ y, m x y → Path I m Q y) →
      Path I m Q x

section
variable {I : Image} {m : Mc → Mc → Prop}

theorem Ran.append {x y z : Mc} {l l' : List (Option Tick)} (a : Ran m x l y) (b : Ran m y l' z) :
    Ran m x (l ++ l') z := by
  induction b with
  | here => simpa using a
  | instr _ u st ih => rw [← List.append_assoc]; exact .instr ih u st
  | wait _ u st ih => exact .wait ih u st
  | time k _ u ih => rw [← List.append_assoc]; exact .time k ih u
  | system _ nu st ih => exact .system ih nu st

/-- a system state: the execution stops here, or takes a system step first -/
theorem Ran.head {x y : Mc} {l : List (Option Tick)} (r : Ran m x l y) (nu : ¬ User x.s) :
    (y = x ∧ l = []) ∨ ∃ s, m x s ∧ Ran m s l y := by
  induction r with
  | here => exact .inl ⟨rfl, rfl⟩
  | instr _ u st ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .instr b u st⟩
  | wait _ u st ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .wait b u st⟩
  | time k _ u ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨s, a, b⟩
    · exact absurd u nu
    · exact .inr ⟨s, a, .time k b u⟩
  | @system l y w _ nu' st ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨s, a, b⟩
    · exact .inr ⟨w, st, .here⟩
    · exact .inr ⟨s, a, .system b nu' st⟩

/-- what is shown only grows -/
theorem Ran.out_mono {J : Mc → Prop} (keeps : ∀ a l b, J a → Ran m a l b → J b)
    (out : ∀ a b, J a → m a b → a.out <+: b.out) {x y : Mc} {l : List (Option Tick)} (j : J x)
    (r : Ran m x l y) : x.out <+: y.out := by
  induction r with
  | here => exact List.prefix_rfl
  | instr _ _ _ ih => exact ih
  | wait _ _ _ ih => exact ih
  | time _ _ _ ih => exact ih
  | system r _ st ih => exact ih.trans (out _ _ (keeps _ _ _ j r) st)

/-- the end of a path is reached -/
theorem Path.reached {Q : Mc → Prop} {x : Mc} (path : Path I m Q x) : ∃ z, Q z ∧ Ran m x [] z := by
  induction path with
  | here x q => exact ⟨x, q, .here⟩
  | step x nu _ some_ _ ih =>
    obtain ⟨y, st⟩ := some_
    obtain ⟨z, q, r⟩ := ih y st
    exact ⟨z, q, (Ran.system (.here : Ran m x [] x) nu st).append r⟩

/-- an execution from `x` has not yet passed the end of the path, or it goes through a state `z` of
the end -/
theorem Ran.along {Q : Mc → Prop} {x y : Mc} {l : List (Option Tick)}
    (path : Path I m Q x) (r : Ran m x l y) :
    (l = [] ∧ Path I m Q y ∧ ¬ User y.s ∧ ¬ Arrived I y.s) ∨
      ∃ z, Q z ∧ Ran m x [] z ∧ Ran m z l y := by
  induction path generalizing l with
  | here x q => exact .inr ⟨x, q, .here, r⟩
  | step x nu na some_ next ih =>
    rcases r.head nu with ⟨rfl, rfl⟩ | ⟨s, st, rest⟩
    · exact .inl ⟨rfl, .step _ nu na some_ next, nu, na⟩
    · rcases ih s st rest with h | ⟨z, q, a, b⟩
      · exact .inl h
      · exact .inr ⟨z, q, (Ran.system (.here : Ran m x [] x) nu st).append a, b⟩

/-- the program's part of an execution: it is still in User mode at `y`, or it has left at `w` -/
theorem Ran.user {x y : Mc} {l : List (Option Tick)} (r : Ran m x l y) (u : User x.s) :
    (User y.s ∧ y = { x with s := y.s } ∧
      ∀ l' w, Restricted.Sched l' y.s w → Restricted.Sched (l ++ l') x.s w) ∨
    ∃ a b ws, l = a ++ b ∧ Restricted.Sched a x.s ws ∧ Ran m x a { x with s := ws } ∧
      Ran m { x with s := ws } b y := by
  induction r with
  | here => exact .inl ⟨u, rfl, fun _ _ h => h⟩
  | @instr l y s' c before uy st ih =>
    rcases ih with ⟨_, same, pre⟩ | ⟨a, b, ws, e, sc, r1, r2⟩
    · by_cases us : User s'
      · refine .inl ⟨us, by rw [same], fun l' w h => ?_⟩
        rw [List.append_assoc]
        exact pre _ _ (.later st us h)
      · refine .inr ⟨l ++ [none], [], s', by simp, pre _ _ (.now st us), ?_, ?_⟩
        · have := Ran.instr before uy st
          rw [same] at this; exact this
        · rw [same]; exact .here
    · exact .inr ⟨a, b ++ [none], ws, by rw [e, List.append_assoc], sc, r1, .instr r2 uy st⟩
  | @wait l y v before uy st ih =>
    rcases ih with ⟨_, same, pre⟩ | ⟨a, b, ws, e, sc, r1, r2⟩
    · refine .inl ⟨(idle_get _ v _ (by decide)).trans uy, by rw [same], fun l' w h => ?_⟩
      obtain ⟨n, ww, c, e⟩ := st
      exact pre _ _ (sched_idle h y.s v rfl (counts_of_ok e))
    · exact .inr ⟨a, b, ws, e, sc, r1, .wait r2 uy st⟩
  | @time l y k before uy ih =>
    rcases ih with ⟨_, same, pre⟩ | ⟨a, b, ws, e, sc, r1, r2⟩
    · refine .inl ⟨(tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans uy, by rw [same],
        fun l' w h => ?_⟩
      rw [List.append_assoc]
      exact pre _ _ (.time k h)
    · exact .inr ⟨a, b ++ [some k], ws, by rw [e, List.append_assoc], sc, r1, .time k r2 uy⟩
  | @system l y w before nu st ih =>
    rcases ih with ⟨uy, _⟩ | ⟨a, b, ws, e, sc, r1, r2⟩
    · exact absurd uy nu
    · exact .inr ⟨a, b, ws, e, sc, r1, .system r2 nu st⟩

theorem Sched.not_nil {l : List (Option Tick)} {s w : St} (r : Restricted.Sched l s w) :
    l ≠ [] := by
  cases r <;> simp

/-- a schedule is an execution -/
theorem Ran.of_sched {l : List (Option Tick)} {s w : St} (r : Restricted.Sched l s w) :
    ∀ x : Mc, x.s = s → User s → Ran m x l { x with s := w } := by
  induction r with
  | now st _ =>
    intro x e u; subst e
    exact .instr .here u st
  | later st us _ ih =>
    intro x e u; subst e
    exact (Ran.instr (.here : Ran m x [] x) u st).append (ih { x with s := _ } rfl us)
  | @time s w l k _ ih =>
    intro x e u; subst e
    have uk : User (tick x.s k) := (tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans u
    exact (Ran.time k (.here : Ran m x [] x) u).append (ih { x with s := _ } rfl uk)

end

/-- what the program's run needs of a state -/
structure Ready (lo hi : Nat) (s : St) : Prop where
  user : User s
  mprv : NoMPRV s
  region : Confined lo hi s
  sse : ∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1

/-- from states that agree, a schedule of one is a schedule of the other, as far as it goes: they
leave User mode at the same place of it, in states that agree -/
theorem sched_cut [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi]
    {a : List (Option Tick)} {s w : St} (r : Restricted.Sched a s w) : ∀ t, Ready lo hi s →
    Agree lo hi s t →
    (∃ w', Restricted.Sched a t w' ∧ Agree lo hi w w') ∧
    ∀ a' w' b b', Restricted.Sched a' t w' → a ++ b = a' ++ b' → a = a' ∧ Agree lo hi w w' := by
  induction r with
  | @now s w c e out =>
    intro t ready ag
    have h := same_step lo hi s t ready.user ready.mprv ready.region ready.sse ag 0 true
    rw [e] at h
    cases et : try_step 0 true t with
    | error _ _ => rw [et] at h; exact h.elim
    | ok c' w2 =>
      rw [et] at h
      obtain ⟨rfl, ag2⟩ := h
      have out2 : ¬ User w2 := fun u => out (by unfold User at u ⊢; rw [ag2.regs]; exact u)
      refine ⟨⟨w2, .now et out2, ag2⟩, fun a' w' b b' r' eq => ?_⟩
      cases r' with
      | now e' _ => rw [et] at e'; cases e'; exact ⟨rfl, ag2⟩
      | later e' u' _ => rw [et] at e'; cases e'; exact absurd u' out2
      | time _ _ => simp at eq
  | @later s s1 w c l e u1 rest ih =>
    intro t ready ag
    have h := same_step lo hi s t ready.user ready.mprv ready.region ready.sse ag 0 true
    rw [e] at h
    have keep := step_keeps ready.user ⟨0, true, c, e⟩ ready.mprv ready.region
    have regs := (user_step_rights 0 true c _ _ ready.user e).1
    have ready1 : Ready lo hi s1 := ⟨u1, keep.1, keep.2,
      fun v hv => ready.sse v ((regs _ (by simp [rightsRegs])).symm.trans hv)⟩
    cases et : try_step 0 true t with
    | error _ _ => rw [et] at h; exact h.elim
    | ok c' t1 =>
      rw [et] at h
      obtain ⟨rfl, ag1⟩ := h
      have ut : User t1 := by unfold User at u1 ⊢; rw [← ag1.regs]; exact u1
      obtain ⟨some_, all⟩ := ih t1 ready1 ag1
      refine ⟨?_, fun a' w' b b' r' eq => ?_⟩
      · obtain ⟨w', s', g⟩ := some_
        exact ⟨w', .later et ut s', g⟩
      · cases r' with
        | now e' o' => rw [et] at e'; cases e'; exact absurd ut o'
        | later e' _ rest' =>
          rw [et] at e'; cases e'
          obtain ⟨eq1, g⟩ := all _ _ b b' rest' (by simpa using eq)
          exact ⟨by rw [eq1], g⟩
        | time _ _ => simp at eq
  | @time s w l k _ ih =>
    intro t ready ag
    have g := fun r a b c d => tick_get s k r a b c d
    have ready1 : Ready lo hi (tick s k) :=
      ⟨(g _ (by decide) (by decide) (by decide) (by decide)).trans ready.user,
        fun v hv => ready.mprv v ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans hv),
        ready.region.move (g _ (by decide) (by decide) (by decide) (by decide))
          (g _ (by decide) (by decide) (by decide) (by decide)),
        fun v hv => ready.sse v ((g _ (by decide) (by decide) (by decide) (by decide)).symm.trans hv)⟩
    obtain ⟨some_, all⟩ := ih (tick t k) ready1
      ((((ag.insert .mtime k.1).insert .mcycle k.2.1).insert .mip k.2.2.1).insert .mtimecmp
        k.2.2.2)
    refine ⟨?_, fun a' w' b b' r' eq => ?_⟩
    · obtain ⟨w', s', ag'⟩ := some_
      exact ⟨w', .time k s', ag'⟩
    · cases r' with
      | now _ _ => simp at eq
      | later _ _ _ => simp at eq
      | time k' rest' =>
        have k1 : k = k' := by simpa using congrArg List.head? eq
        subst k1
        obtain ⟨eq1, g⟩ := all _ _ b b' rest' (by simpa using eq)
        exact ⟨by rw [eq1], g⟩

/-- WHAT THE KERNEL HAS TO GIVE. `At`: two moments at which the program runs, in the two
executions. `End p`: two moments at which a round ends at `p`. `J`: what holds all along an
execution (the system's step is sensible only at states that can be reached). -/
structure Turns (I : Image) (u : Setup) (m : Mc → Mc → Prop) (lo hi : Nat) (J : Mc → Prop)
    (At : Mc → Mc → Prop) (End : Place → Mc → Mc → Prop) : Prop where
  keeps : ∀ a l b, J a → Ran m a l b → J b
  out : ∀ a b, J a → m a b → a.out <+: b.out
  at_ : ∀ y y', At y y' → Ready lo hi y.s ∧ Agree lo hi y.s y'.s ∧ User y'.s ∧ y.out = y'.out ∧
    J y ∧ J y'
  /-- the program leaves User mode: the system does the rest of the round, alike -/
  trap : ∀ y y' a ws ws', At y y' → Restricted.Sched a y.s ws → Restricted.Sched a y'.s ws' →
    Agree lo hi ws ws' → ∃ p Q Q', Path I m Q { y with s := ws } ∧
      Path I m Q' { y' with s := ws' } ∧ ∀ v v', Q v → Q' v' → End p v v'
  ends : ∀ p v v', End p v v' →
    atM v.s (p.addr I) ∧ atM v'.s (p.addr I) ∧ v.out = v'.out ∧ SameEnd I u p v v' ∧ J v ∧ J v'
  /-- from the top of the loop to the program -/
  again : ∀ v v', End .run v v' → ¬ User v.s ∧ ¬ User v'.s ∧ (∃ s, m v s) ∧ (∃ s, m v' s) ∧
    ∃ Q Q', (∀ s, m v s → Path I m Q s) ∧ (∀ s, m v' s → Path I m Q' s) ∧
      ∀ y y', Q y → Q' y' → At y y'
  /-- after the end nothing more is shown and no round ends -/
  halted : ∀ p v v', End p v v' → p ≠ .run → ∀ w, w = v ∨ w = v' → ∀ l z, Ran m w l z →
    z.out = w.out ∧ ∀ p', atM z.s (p'.addr I) → p' = p ∧ z = w ∧ l = []
  apart : ∀ s (p p' : Place), atM s (p.addr I) → atM s (p'.addr I) → p = p'

section
variable {I : Image} {u : Setup} {m : Mc → Mc → Prop} {lo hi : Nat} {At : Mc → Mc → Prop}
  {End : Place → Mc → Mc → Prop} {J : Mc → Prop}

theorem Turns.mono (T : Turns I u m lo hi J At End) {x y : Mc} {l : List (Option Tick)}
    (j : J x) (r : Ran m x l y) : x.out <+: y.out :=
  Ran.out_mono T.keeps T.out j r

/-- what is to be shown of two moments with the same log -/
def Same (I : Image) (u : Setup) (z z' : Mc) : Prop :=
  (z.out <+: z'.out ∨ z'.out <+: z.out) ∧
    ∀ p p' : Place, atM z.s (p.addr I) → atM z'.s (p'.addr I) → p = p' ∧ SameEnd I u p z z'

theorem arrived_of {s : St} (p : Place) (h : atM s (p.addr I)) : Arrived I s := by
  cases p
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem not_user {s : St} {a : BitVec 64} (h : atM s a) : ¬ User s := fun u => by
  have := h.2.symm.trans u
  cases this

/-- two paths of the system whose ends are program moments, from the shorter logs -/
theorem same_paths (T : Turns I u m lo hi J At End) {R : Mc → Mc → Prop}
    (hR : ∀ y y', R y y' → y.out = y'.out) {Q Q' : Mc → Prop} {s s' z z' : Mc}
    {l : List (Option Tick)} (P : Path I m Q s) (P' : Path I m Q' s') (j : J s) (j' : J s')
    (both : ∀ y y', Q y → Q' y' → R y y') (r : Ran m s l z) (r' : Ran m s' l z')
    (rec : ∀ y y', R y y' → Ran m y l z → Ran m y' l z' → Same I u z z') : Same I u z z' := by
  rcases r.along P with ⟨rfl, path, _, na⟩ | ⟨y, q, toY, rest⟩ <;>
    rcases r'.along P' with ⟨e, path', _, na'⟩ | ⟨y', q', toY', rest'⟩
  · obtain ⟨y, q, a⟩ := path.reached
    obtain ⟨y', q', a'⟩ := path'.reached
    have o := hR _ _ (both _ _ q q')
    exact ⟨List.prefix_or_prefix_of_prefix (T.mono (T.keeps _ _ _ j r) a) (o ▸ T.mono (T.keeps _ _ _ j' r') a'),
      fun p _ h _ => absurd (arrived_of p h) na⟩
  · obtain ⟨y, q, a⟩ := path.reached
    have o := hR _ _ (both _ _ q q')
    exact ⟨.inl ((T.mono (T.keeps _ _ _ j r) a).trans (o ▸ T.mono (T.keeps _ _ _ j' toY') rest')),
      fun p _ h _ => absurd (arrived_of p h) na⟩
  · subst e
    obtain ⟨y', q', a'⟩ := path'.reached
    have o := hR _ _ (both _ _ q q')
    exact ⟨.inr ((T.mono (T.keeps _ _ _ j' r') a').trans (o ▸ T.mono (T.keeps _ _ _ j toY) rest)),
      fun _ p' _ h => absurd (arrived_of p' h) na'⟩
  · exact rec _ _ (both _ _ q q') rest rest'

/-- with no instruction of the program since a system state on a path, no round has ended -/
theorem no_end {Q : Mc → Prop} {s z : Mc} (P : Path I m Q s) (user : ∀ y, Q y → User y.s)
    (r : Ran m s [] z) (p : Place) : ¬ atM z.s (p.addr I) := by
  intro h
  rcases r.along P with ⟨_, _, _, na⟩ | ⟨y, q, _, last⟩
  · exact na (arrived_of p h)
  rcases last.user (user y q) with ⟨uz, _⟩ | ⟨a, b, _, e, sc, _⟩
  · exact not_user h uz
  · exact Sched.not_nil sc (List.append_eq_nil_iff.1 e.symm).1

/-- from two round ends that match, on with the same log -/
theorem after_end (T : Turns I u m lo hi J At End) {p : Place} {v v' z z' : Mc}
    {b : List (Option Tick)} (E : End p v v') (after : Ran m v b z) (after' : Ran m v' b z')
    (rec : ∀ y y', At y y' → Ran m y b z → Ran m y' b z' → Same I u z z') : Same I u z z' := by
    obtain ⟨atv, atv', ov, sv, jv, jv'⟩ := T.ends _ _ _ E
    by_cases run : p = .run
    case neg =>
      have h := T.halted _ _ _ E run _ (.inl rfl) _ _ after
      have h' := T.halted _ _ _ E run _ (.inr rfl) _ _ after'
      refine ⟨.inl (by rw [h.1, h'.1, ov]; exact List.prefix_rfl), fun p1 p2 a1 a2 => ?_⟩
      obtain ⟨rfl, rfl, _⟩ := h.2 _ a1
      obtain ⟨rfl, rfl, _⟩ := h'.2 _ a2
      exact ⟨rfl, sv⟩
    subst run
    obtain ⟨nu, nu', ⟨s, st⟩, ⟨s', st'⟩, Q2, Q2', P2, P2', next⟩ := T.again _ _ E
    have user2 : ∀ y, Q2 y → User y.s := fun y q => by
      obtain ⟨y', q', _⟩ := (P2' s' st').reached (m := m)
      exact (T.at_ _ _ (next y y' q q')).1.user
    have user2' : ∀ y, Q2' y → User y.s := fun y' q' => by
      obtain ⟨y, q, _⟩ := (P2 s st).reached (m := m)
      exact (T.at_ _ _ (next y y' q q')).2.2.1
    /- each side is still at the end of the round, or has taken a system step -/
    have split : ∀ (v z : Mc), ¬ User v.s → Ran m v b z → (z = v ∧ b = []) ∨
        ∃ s, m v s ∧ Ran m s b z := fun _ _ nu r => r.head nu
    rcases split v z nu after with ⟨rfl, eb⟩ | ⟨s1, st1, r1⟩ <;>
      rcases split v' z' nu' after' with ⟨e', eb'⟩ | ⟨s1', st1', r1'⟩
    · subst e'
      refine ⟨.inl (ov ▸ List.prefix_rfl), fun p1 p2 a1 a2 => ?_⟩
      obtain rfl := T.apart _ _ _ a1 atv
      obtain rfl := T.apart _ _ _ atv' a2
      exact ⟨rfl, sv⟩
    · refine ⟨.inl (ov ▸ (T.out _ _ jv' st1').trans (T.mono (T.keeps _ _ _ jv' (.system .here nu' st1')) r1')), fun _ p2 _ a2 => ?_⟩
      exact absurd a2 (no_end (P2' s1' st1') user2' (eb ▸ r1') p2)
    · subst e'
      refine ⟨.inr (ov ▸ (T.out _ _ jv st1).trans (T.mono (T.keeps _ _ _ jv (.system .here nu st1)) r1)), fun p1 _ a1 _ => ?_⟩
      exact absurd a1 (no_end (P2 s1 st1) user2 (eb' ▸ r1) p1)
    · exact same_paths T (fun _ _ h => (T.at_ _ _ h).2.2.2.1) (P2 s1 st1) (P2' s1' st1')
        (T.keeps _ _ _ jv (.system .here nu st1)) (T.keeps _ _ _ jv' (.system .here nu' st1'))
        next r1 r1' rec

theorem same_rounds [QuietHooks] [QuietMemory] [LocalHooks lo hi] (T : Turns I u m lo hi J At End) :
    ∀ n l, l.length = n → ∀ y y' z z', At y y' → Ran m y l z → Ran m y' l z' → Same I u z z' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l len y y' z z' at_ r r'
    obtain ⟨ready, ag, uy', o, jy, jy'⟩ := T.at_ _ _ at_
    rcases r.user ready.user with ⟨uz, same, _⟩ | ⟨a, b, ws, e, sc, toW, rest⟩
    · have oz : z.out = y.out := by rw [same]
      exact ⟨.inl (by rw [oz, o]; exact T.mono jy' r'), fun _ _ h _ => absurd uz (not_user h)⟩
    rcases r'.user uy' with ⟨uz, same, _⟩ | ⟨a', b', ws', e', sc', toW', rest'⟩
    · have oz : z'.out = y'.out := by rw [same]
      exact ⟨.inr (by rw [oz, ← o]; exact T.mono jy r), fun _ _ _ h => absurd uz (not_user h)⟩
    obtain ⟨rfl, agw⟩ := (sched_cut lo hi sc _ ready ag).2 _ _ b b' sc' (e.symm.trans e')
    obtain rfl : b = b' := List.append_cancel_left (e.symm.trans e')
    have short : b.length < n := by
      have := List.length_pos_iff.2 (Sched.not_nil sc)
      rw [← len, e, List.length_append]; omega
    obtain ⟨p, Q, Q', P, P', fin⟩ := T.trap _ _ _ _ _ at_ sc sc' agw
    have jw := T.keeps _ _ _ jy toW
    have jw' := T.keeps _ _ _ jy' toW'
    rcases rest.along P with ⟨rfl, path, _, na⟩ | ⟨v, q, _, after⟩ <;>
      rcases rest'.along P' with ⟨eb, path', _, na'⟩ | ⟨v', q', _, after'⟩
    · obtain ⟨v, q, c⟩ := path.reached
      obtain ⟨v', q', c'⟩ := path'.reached
      have ov := (T.ends _ _ _ (fin _ _ q q')).2.2.1
      exact ⟨List.prefix_or_prefix_of_prefix (T.mono (T.keeps _ _ _ jw rest) c) (ov ▸ T.mono (T.keeps _ _ _ jw' rest') c'),
        fun p _ h _ => absurd (arrived_of p h) na⟩
    · obtain ⟨v, q, c⟩ := path.reached
      have ov := (T.ends _ _ _ (fin _ _ q q')).2.2.1
      exact ⟨.inl ((T.mono (T.keeps _ _ _ jw rest) c).trans (ov ▸ T.mono (T.ends _ _ _ (fin _ _ q q')).2.2.2.2.2 after')),
        fun p _ h _ => absurd (arrived_of p h) na⟩
    · subst eb
      obtain ⟨v', q', c'⟩ := path'.reached
      have ov := (T.ends _ _ _ (fin _ _ q q')).2.2.1
      exact ⟨.inr ((T.mono (T.keeps _ _ _ jw' rest') c').trans (ov ▸ T.mono (T.ends _ _ _ (fin _ _ q q')).2.2.2.2.1 after)),
        fun _ p' _ h => absurd (arrived_of p' h) na'⟩
    exact after_end T (fin _ _ q q') after after'
      (fun y y' a2 r2 r2' => ih _ short _ rfl _ _ _ _ a2 r2 r2')

/-- the other execution can do the same, along two paths whose ends are program moments -/
theorem follow_paths {R : Mc → Mc → Prop} {Q Q' : Mc → Prop} {s s' z : Mc}
    {l : List (Option Tick)} {p : Place} (P : Path I m Q s) (P' : Path I m Q' s')
    (both : ∀ y y', Q y → Q' y' → R y y') (r : Ran m s l z) (h : atM z.s (p.addr I))
    (rec : ∀ y y', R y y' → Ran m y l z → ∃ z', Ran m y' l z' ∧ atM z'.s (p.addr I)) :
    ∃ z', Ran m s' l z' ∧ atM z'.s (p.addr I) := by
  rcases r.along P with ⟨_, _, _, na⟩ | ⟨y, q, _, rest⟩
  · exact absurd (arrived_of p h) na
  obtain ⟨y', q', a'⟩ := P'.reached (m := m)
  obtain ⟨z', r', h'⟩ := rec _ _ (both _ _ q q') rest
  exact ⟨z', a'.append r', h'⟩

/-- the same for the other execution's existence -/
theorem after_end_follow (T : Turns I u m lo hi J At End) {p0 p : Place} {v v' z : Mc}
    {b : List (Option Tick)} (E : End p0 v v') (after : Ran m v b z) (h : atM z.s (p.addr I))
    (rec : ∀ y y', At y y' → Ran m y b z → ∃ z', Ran m y' b z' ∧ atM z'.s (p.addr I)) :
    ∃ z', Ran m v' b z' ∧ atM z'.s (p.addr I) := by
  obtain ⟨atv, atv', _⟩ := T.ends _ _ _ E
  by_cases run : p0 = .run
  case neg =>
    obtain ⟨rfl, _, rfl⟩ := (T.halted _ _ _ E run _ (.inl rfl) _ _ after).2 _ h
    exact ⟨v', .here, atv'⟩
  subst run
  obtain ⟨nu, nu', _, ⟨s', st'⟩, Q2, Q2', P2, P2', next⟩ := T.again _ _ E
  rcases after.head nu with ⟨rfl, eb⟩ | ⟨s1, st1, r1⟩
  · obtain rfl := T.apart _ _ _ h atv
    rw [eb]
    exact ⟨v', .here, atv'⟩
  obtain ⟨z', r', h'⟩ := follow_paths (P2 s1 st1) (P2' s' st') next r1 h rec
  have := (Ran.system (.here : Ran m v' [] v') nu' st').append r'
  exact ⟨z', this, h'⟩

theorem follow [QuietHooks] [QuietMemory] [LocalHooks lo hi] (T : Turns I u m lo hi J At End) :
    ∀ n l, l.length = n → ∀ y y' z (p : Place), At y y' → Ran m y l z → atM z.s (p.addr I) →
      ∃ z', Ran m y' l z' ∧ atM z'.s (p.addr I) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l len y y' z p at_ r h
    obtain ⟨ready, ag, uy', _⟩ := T.at_ _ _ at_
    rcases r.user ready.user with ⟨uz, _⟩ | ⟨a, b, ws, e, sc, _, rest⟩
    · exact absurd uz (not_user h)
    have short : b.length < n := by
      have := List.length_pos_iff.2 (Sched.not_nil sc)
      rw [← len, e, List.length_append]; omega
    obtain ⟨ws', sc', agw⟩ := (sched_cut lo hi sc _ ready ag).1
    have run' := Ran.of_sched (m := m) sc' y' rfl uy'
    obtain ⟨p0, Q, Q', P, P', fin⟩ := T.trap _ _ _ _ _ at_ sc sc' agw
    rcases rest.along P with ⟨_, _, _, na⟩ | ⟨v, q, _, after⟩
    · exact absurd (arrived_of p h) na
    obtain ⟨v', q', c'⟩ := P'.reached (m := m)
    obtain ⟨z', r', h'⟩ := after_end_follow T (fin _ _ q q') after h
      (fun y y' a2 r2 => ih _ short _ rfl _ _ _ _ a2 r2 h)
    have to' := run'.append c'
    rw [List.append_nil] at to'
    have all := to'.append r'
    rw [← e] at all
    exact ⟨z', all, h'⟩

end

/-- THE INDUCTION. A system whose rounds go as `Turns` says, from starts that lead to the first
round ends alike, lets the program learn nothing. -/
theorem learns_of_turns [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi] {I : Image}
    {sys : Driver → UInt64 → Mc → Mc → Prop}
    (kernel : ∀ (v : Driver), v.Good → ∀ u program x x', Fits I u → TwoStartsFor MisaOk I u program x x' →
      ∃ J At End, J x ∧ J x' ∧ Turns I u (sys v u.blocks) lo hi J At End ∧
        ∃ Q Q', Path I (sys v u.blocks) Q x ∧ Path I (sys v u.blocks) Q' x' ∧
          ∀ y y', Q y → Q' y' → End .run y y') :
    LearnsNothingFor MisaOk I sys := by
  have two : ∀ (v : Driver), v.Good → ∀ u program x x' l y y', Fits I u →
      TwoStartsFor MisaOk I u program x x' → Ran (sys v u.blocks) x l y → Ran (sys v u.blocks) x' l y' →
      Same I u y y' := by
    intro v good u program x x' l y y' fit starts r r'
    obtain ⟨J, At, End, j, j', T, Q, Q', P, P', first⟩ := kernel v good u program x x' fit starts
    exact same_paths T (fun a b h => (T.ends _ _ _ h).2.2.1) P P' j j' first r r' (fun a b E r2 r2' =>
      after_end T E r2 r2' (fun c d h r3 r3' => same_rounds T _ l rfl _ _ _ _ h r3 r3'))
  refine ⟨fun v good u program x x' l y y' fit starts r r' =>
      (two v good u program x x' l y y' fit starts r r').1,
    fun v good u program x x' l y y' p p' fit starts r r' h h' =>
      (two v good u program x x' l y y' fit starts r r').2 p p' h h',
    fun v good u program x x' l y p fit starts r h => ?_⟩
  obtain ⟨_, At, End, _, _, T, Q, Q', P, P', first⟩ := kernel v good u program x x' fit starts
  exact follow_paths P P' first r h (fun a b E r2 =>
    after_end_follow T E r2 h (fun c d h3 r3 => follow T _ l rfl _ _ _ _ h3 r3 h))

end Restricted.Kernel
