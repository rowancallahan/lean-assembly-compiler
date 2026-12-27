/- Nano/Lexer/TypWf: what holds of every state of the rules (`Wf`): an argument list is never directly in another one, a type is
complete only outside of an argument list, a condition expects a plain type. -/
import Nano.Lexer.TypStep
namespace TypSound
open C DsSpec TypSpec
variable {ss : List S} {ds : List D}

def argOk (st : List Fr) : K → Prop | .args ps _ _ => ps ≠ [] ∧ topArg st = false | .cond | .thn | .els _ | .letv _ _ | .arm _ _ _ | .letp _ _ => topArg st = false | _ => True
/-- the parts, the innermost one with the expected type `e` -/
def WfS : Nat → List Fr → Prop
  | _, [] => True
  | e, f :: fs => (f.k = .cond → e = 1) ∧ argOk fs f.k ∧ WfS f.e fs
def Wf (s : St) : Prop := WfS s.e s.stk ∧ (s.c ≠ 0 → topArg s.stk = false)

theorem push_wf {s : St} (h : Wf s) {k : K} {e : Nat} {l : Nat} (h1 : k = .cond → e = 1) (h2 : argOk s.stk k) : Wf (push s k e l) :=
  ⟨⟨h1, h2, h.1⟩, fun h => absurd rfl h⟩
theorem back_wf {s : St} {f : Fr} {fs : List Fr} (h : WfS s.e (f :: fs)) : Wf (back s f fs) := ⟨h.2.2, fun h => absurd rfl h⟩
theorem done_wf {s : St} (h : Wf s) {c : Nat} {w : W} {s' : St} (H : done s c = some (w, s')) : Wf s' := by
  obtain ⟨env, stk, e, c0, l⟩ := s
  unfold done at H
  split at H
  · cases H
  · split at H
    · rename_i p ps res mk e1 n l1 r hs
      simp only at hs; subst hs
      split at H
      · rename_i hp
        injection H with H; injection H with _ H; subst H
        exact ⟨⟨by simp, ⟨hp, h.1.2.1.2⟩, h.1.2.2⟩, fun h => absurd rfl h⟩
      · split at H
        · cases H
        · injection H with H; injection H with _ H; subst H
          exact ⟨h.1.2.2, fun _ => h.1.2.1.2⟩
    · rename_i hn
      injection H with H; injection H with _ H; subst H
      refine ⟨h.1, fun _ => ?_⟩
      rcases stk with _ | ⟨⟨k, e1, n, l1⟩, r⟩
      · rfl
      · cases k with
        | args ps res mk =>
          have h2 := h.1.2.1.1
          cases ps with
          | nil => exact absurd rfl h2
          | cons p ps => exact absurd rfl (hn p ps res mk e1 n l1 r)
        | _ => rfl
theorem fin_wf {s : St} (h : Wf s) {c : Nat} {w : W} {r : W} {w' : W} {s' : St} {r' : W}
    (H : ((done s c).map fun (w', s2) => (w ++ w', s2, r)) = some (w', s', r')) : Wf s' := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at H
  obtain ⟨a, b, h1, -, rfl, -⟩ := H
  exact done_wf h h1

/-- (`split` works on the whole term and exceeds its step bound in `opnd`) -/
theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : Option α} {c : α} (h : (if p then a else b) = some c) : (p ∧ a = some c) ∨ (¬ p ∧ b = some c) := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact .inl ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; exact .inr ⟨hp, h⟩
theorem opnd_wf (hne : ∀ c s, row ss c = some s → isE ss c = false → s.flds ≠ []) {s : St} (h : Wf s) {ts w r : W} {s' : St} (H : opnd ss ds s ts = some (w, s', r)) : Wf s' := by
  have e1 : ∀ {α : Type} {p : W × α × W} {w r : W} {s' : α}, some p = some (w, s', r) → p.2.1 = s' := fun h => by injection h with h; rw [h]
  unfold opnd at H
  obtain ⟨⟨a, r0⟩, -, H⟩ := Option.bind_eq_some_iff.1 H
  simp only at H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    · rename_i hi
      have hi : topArg s.stk = false := by rw [← inArgs_top]; simp only [not_or] at hi; simpa using hi.1
      have L : ∀ {x : W} {m l c : Nat} {w w' r r' : W} {s' : St}, some (w', push s (.letv x m) c l, r') = some (w, s', r) → Wf s' := fun H => by
        cases e1 H; exact push_wf h (by simp) hi
      split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, -, H⟩ := H
        split at H
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, -, H⟩ := H
          split at H
          · split at H
            · cases H
            · cases e1 H; exact push_wf h (by simp) hi
          · cases H
        · cases H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, -, H⟩ := H
        split at H
        · cases H
        split at H
        · exact L H
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, -, c, -, H⟩ := H
          split at H
          · split at H <;> exact L H
          · cases H
        · cases H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    · rename_i hi
      have hi : topArg s.stk = false := by rw [← inArgs_top]; simp only [not_or] at hi; simpa using hi.1
      split at H
      · split at H
        · cases H
        · simp only [Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨_, _, -, H⟩ := H
          split at H
          · injection H with _ H; injection H with H _; subst H; exact h
          · injection H with _ H; injection H with H _; subst H; exact push_wf h (by simp) hi
      · cases H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · cases H
    · rename_i hi; cases e1 H; exact push_wf h (fun _ => rfl) (by rw [argOk, ← inArgs_top]; simpa using hi)
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · split at H
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
        obtain ⟨_, -, _, -, H⟩ := H; injection H with _ H; injection H with H _; subst H; exact push_wf h (by simp) trivial
      split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, -, H⟩ := H
        split at H
        · cases H
        · cases e1 H; exact push_wf h (by simp) trivial
      split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, -, _, -, H⟩ := H
        split at H
        · cases H
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨_, -, _, _, _, -, H⟩ := H; injection H with _ H; injection H with H _; subst H; exact push_wf h (by simp) trivial
      · cases e1 H; exact push_wf h (by simp) trivial
    · cases H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · exact fin_wf h H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · exact fin_wf h H
    · cases H
  rcases ite_some H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · exact fin_wf h H
    · split at H
      · exact fin_wf h H
      split at H
      · split at H
        · cases H
        · simp only [Option.bind_eq_some_iff] at H
          obtain ⟨d, -, H⟩ := H
          split at H
          · exact fin_wf h H
          · rename_i hp
            split at H
            · cases H
            · rename_i hi; cases e1 H; exact push_wf h (by simp) ⟨hp, by rw [← inArgs_top]; simpa using hi⟩
      · split at H
        · cases H
        · rename_i hi
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
          obtain ⟨c, -, H⟩ := H
          split at H
          · cases H
          rename_i hE
          obtain ⟨t, ht, H⟩ := Option.map_eq_some_iff.1 H; injection H with _ H; injection H with H _; subst H
          simp only [not_or] at hi
          exact push_wf h (by simp) ⟨by simpa using hne _ _ ht (by simpa using hE), by rw [← inArgs_top]; simpa using hi.2.2⟩
      · cases H
  · split at H
    · simp only [Option.bind_eq_some_iff] at H
      obtain ⟨n, -, H⟩ := H
      split at H
      · exact fin_wf h H
      · rename_i hn
        split at H
        · cases H
        · rename_i hi; cases e1 H; exact push_wf h (by simp) ⟨by simpa using hn, by rw [← inArgs_top]; simpa using hi⟩
    · cases H

theorem close_wf : ∀ (st : List Fr) {s s' : St}, s.stk = st → Wf s → close st s = some s' → Wf s'
  | [], s, s', _, h, H => by injection H with H; subst H; exact h
  | ⟨k, e, n, l⟩ :: r, s, s', hs, h, H => by
    cases k
    case els t =>
      simp only [close] at H
      split at H
      · refine close_wf r rfl ?_ H
        have h1 := h.1; rw [hs] at h1
        exact ⟨h1.2.2, fun _ => h1.2.1⟩
      · cases H
    all_goals (injection H with H; subst H; exact h)

theorem oper_wf {s : St} (h : Wf s) {k : UInt64} {ts w r : W} {s' : St} (H : oper ss s k ts = some (w, s', r)) : Wf s' := by
  have e1 : ∀ {α : Type} {p : W × α × W} {w r : W} {s' : α}, some p = some (w, s', r) → p.2.1 = s' := fun h => by injection h with h; rw [h]
  unfold oper at H
  split at H
  · split at H
    · rename_i hc; cases e1 H
      refine ⟨?_, fun h => absurd rfl h⟩
      obtain ⟨env, stk, e, c, l⟩ := s
      rcases stk with _ | ⟨f, fs⟩
      · trivial
      · exact ⟨fun _ => rfl, h.1.2⟩
    · cases H
  simp only [Option.bind_eq_some_iff] at H
  obtain ⟨s1, h1, H⟩ := H
  have W1 := close_wf _ rfl h h1
  obtain ⟨env, stk, e, c, l⟩ := s1
  rcases stk with _ | ⟨⟨k, e2, n, l2⟩, st⟩
  · cases H
  have B := back_wf W1.1
  have A : ∀ x, Wf (after (back ⟨env, ⟨k, e2, n, l2⟩ :: st, e, c, l⟩ ⟨k, e2, n, l2⟩ st) x) := fun x => by
    refine ⟨?_, fun h => absurd rfl h⟩
    have := W1.1.2.2
    rcases st with _ | ⟨f, fs⟩
    · trivial
    · refine ⟨fun h => ?_, this.2⟩
      have := this.1 h; simp only at this; simp [after, back, this]
  simp only at H
  have P1 := W1.1.2.1
  cases k <;> simp only at H <;> simp only [argOk] at P1
  case anon c i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · cases e1 H; exact push_wf B (by simp) trivial
      · cases H
    · repeat' split at H
      all_goals first
        | (cases H; done)
        | exact fin_wf B H
  case recd c i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, -, H⟩ := H
        split at H
        · cases e1 H; exact push_wf B (by simp) trivial
        · cases H
      · cases H
    · repeat' split at H
      all_goals first
        | (cases H; done)
        | exact fin_wf B H
  case wth c i p =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · simp only [Option.bind_eq_some_iff, Prod.exists] at H
      obtain ⟨_, _, _, -, H⟩ := H
      split at H
      · cases e1 H; exact push_wf B (by simp) trivial
      · cases H
    · repeat' split at H
      all_goals first
        | (cases H; done)
        | exact fin_wf B H
  case arm c seen ty =>
    split at H
    · cases H
    split at H
    · cases e1 H; exact push_wf B (by simp) P1
    · simp only [Option.map_eq_some_iff, Prod.exists] at H
      obtain ⟨_, _, -, H⟩ := H
      split at H <;> (injection H with _ H; injection H with H _; subst H; exact push_wf B (by simp) P1)
  all_goals repeat' split at H
  all_goals first
    | (cases H; done)
    | exact fin_wf B H
    | (cases e1 H; exact A _)
    | (cases e1 H; exact push_wf B (by simp) (by first | exact P1 | trivial))
    | (cases e1 H; exact ⟨⟨W1.1.1, P1, W1.1.2.2⟩, fun h => absurd rfl h⟩)
    | (cases e1 H; exact ⟨⟨fun _ => rfl, trivial, W1.1.2.2⟩, fun h => absurd rfl h⟩)
end TypSound
