/- HiddenLoop.lean: a hidden def whose state is a STRUCTURE is Lean's `for`, although its term is another one (Testing/notes/FOR_TODAY.md).  `loop`, `list_loop`, `for_range` are Loop.lean's (keep_round1_attacks).
`hidden_loop` is proved once, for all programs; `bitLength_eq` and `find_eq` (an early `return`) show that it is enough for a whole program.  By hand, `Nano.*` is what the new stage would write.
UNPROVEN part: that the stage writes this.  Run: lean HiddenLoop.lean (prints the axioms: the three standard ones). -/
/-- the loop that nano would make: `n` rounds are left, `i` is the number of this one -/
def loop (f : Nat → σ → ForInStep σ) (step : Nat) : Nat → Nat → σ → σ
  | 0, _, s => s
  | n + 1, i, s => match f i s with
    | .done s => s
    | .yield s => loop f step n (i + step) s

theorem list_loop (f : Nat → σ → ForInStep σ) (step : Nat) : ∀ (n i : Nat) (s : σ),
    (forIn (m := Id) (List.range' i n step) s fun i s => pure (f i s)).run = loop f step n i s
  | 0, _, _ => rfl
  | n + 1, i, s => by
    rw [List.range'_succ, List.forIn_cons, loop]
    cases h : f i s with
    | done s' => simp
    | yield s' => simpa using list_loop f step n (i + step) s'

/-- `for i in [a:b] do ..`: the fuel is `b - a` -/
theorem for_range (f : Nat → σ → ForInStep σ) (a b : Nat) (s : σ) :
    (forIn (m := Id) [a:b] s fun i s => pure (f i s)).run = loop f 1 (b - a) a s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; simpa [Std.Legacy.Range.size] using list_loop f 1 (b - a) a s

/-- **one lemma for every loop that nano writes**: `L` is the hidden def (its state taken apart into parameters, or a structure as its result), `e` puts Lean's state into nano's.  If `L` does in
each round what Lean's body `f` does, `L` is Lean's loop, with `e` around the result. -/
theorem hidden_loop (f : Nat → σ → ForInStep σ) (L : Nat → Nat → σ → τ) (e : σ → τ) (P : σ → Prop) (h0 : ∀ i s, P s → L 0 i s = e s)
    (h1 : ∀ n i s, P s → L (n + 1) i s = match f i s with | .done s => e s | .yield s => L n (i + 1) s) (hP : ∀ i s s', P s → f i s = .yield s' → P s') :
    ∀ n i s, P s → L n i s = e (loop f 1 n i s)
  | 0, i, s, h => h0 i s h
  | n + 1, i, s, h => by
    rw [h1 n i s h, loop]; cases hf : f i s with
    | done s' => rfl
    | yield s' => exact hidden_loop f L e P h0 h1 hP n (i + 1) s' (hP i s s' h hf)

namespace User
def bitLength (n : Nat) : Nat := Id.run do
  let mut v := n
  let mut bits : Nat := 0
  for _ in [0:64] do
    if v != 0 then
      v := v / 2
      bits := bits + 1
  return bits
def find (n : Nat) (t : UInt64) : UInt64 := Id.run do
  let mut x := t
  for _ in [0:n] do
    if x > 100 then return x + 7
    x := x * 3 + 1
  return x
end User
namespace Nano   -- what the new stage would write
structure St1 where
  v : Nat
  bits : Nat
def l1 : Nat → Nat → Nat → Nat → St1
  | 0, _, v, bits => ⟨v, bits⟩
  | n + 1, i, v, bits => if v != 0 then l1 n (i + 1) (v / 2) (bits + 1) else l1 n (i + 1) v bits
def bitLength (n : Nat) : Nat := let s := l1 (64 - 0) 0 n 0; s.bits
structure St2 where
  r : Option UInt64
  x : UInt64
def l2 : Nat → Nat → UInt64 → St2
  | 0, _, x => ⟨none, x⟩
  | n + 1, i, x => if x > 100 then ⟨some (x + 7), x⟩ else l2 n (i + 1) (x * 3 + 1)
def find (n : Nat) (t : UInt64) : UInt64 := let s := l2 (n - 0) 0 t; match s.r with | some r => r | none => s.x
end Nano

theorem bitLength_eq (n : Nat) : Nano.bitLength n = User.bitLength n := by
  have H := hidden_loop (fun _ (s : Nat × Nat) => if (s.1 != 0) = true then .yield (s.1 / 2, s.2 + 1) else .yield (s.1, s.2)) (fun n i s => Nano.l1 n i s.1 s.2) (fun s => ⟨s.1, s.2⟩)
    (fun _ => True) (fun _ _ _ => rfl) (fun n i s _ => by show Nano.l1 (n + 1) i s.1 s.2 = _; rw [Nano.l1]; split <;> rfl) (fun _ _ _ _ _ => trivial) (64 - 0) 0 (n, 0) trivial
  show (Nano.l1 (64 - 0) 0 n 0).bits = _
  rw [show Nano.l1 (64 - 0) 0 n 0 = _ from H, ← for_range]
  show _ = Prod.snd _
  congr 1
theorem find_eq (n : Nat) (t : UInt64) : Nano.find n t = User.find n t := by
  have H := hidden_loop (fun _ (s : Option UInt64 × UInt64) => if s.2 > 100 then .done (some (s.2 + 7), s.2) else .yield (none, s.2 * 3 + 1)) (fun n i s => Nano.l2 n i s.2)
    (fun s => (⟨s.1, s.2⟩ : Nano.St2)) (fun s => s.1 = none) (fun _ s h => by show Nano.l2 0 _ s.2 = _; rw [Nano.l2, h])
    (fun n i s _ => by show Nano.l2 (n + 1) i s.2 = _; rw [Nano.l2]; split <;> rfl)
    (fun _ s s' _ h => by split at h <;> cases h; rfl) (n - 0) 0 (none, t) rfl
  have K : (forIn (m := Id) [0:n] ((none, t) : Option UInt64 × UInt64) fun _ s => if s.2 > 100 then pure (.done (some (s.2 + 7), s.2)) else pure (.yield (none, s.2 * 3 + 1))).run =
      (forIn (m := Id) [0:n] ((none, t) : Option UInt64 × UInt64) fun _ s => pure (if s.2 > 100 then .done (some (s.2 + 7), s.2) else .yield (none, s.2 * 3 + 1))).run := by
    congr 1
  have U : User.find n t = match ((forIn (m := Id) [0:n] ((none, t) : Option UInt64 × UInt64) fun _ s => if s.2 > 100 then pure (.done (some (s.2 + 7), s.2)) else pure (.yield (none, s.2 * 3 + 1))).run) with
      | (some r, _) => r | (none, x) => x := by
    show (Id.run _) = _; simp only [Id.run]; split <;> simp_all <;> rfl
  rw [U, K, for_range]
  show (match (Nano.l2 (n - 0) 0 t).r with | some r => r | none => (Nano.l2 (n - 0) 0 t).x) = _
  rw [show Nano.l2 (n - 0) 0 t = _ from H]
  generalize loop _ 1 (n - 0) 0 (none, t) = q
  rcases q with ⟨_ | r, x⟩ <;> rfl
#print axioms bitLength_eq
#print axioms find_eq
