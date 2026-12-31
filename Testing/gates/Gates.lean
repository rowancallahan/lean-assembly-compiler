/- A Lean sorting function as a list of gates, with a proof for every input. Only core Lean. -/
namespace Gates

/-- A gate reads two wires. Wires 0 .. k-1 are the inputs, each gate makes the next wire. -/
inductive Gate | and (a b : Nat) | xor (a b : Nat)

def Gate.out (wires : List Bool) : Gate → Bool
  | .and a b => wires.getD a false && wires.getD b false
  | .xor a b => wires.getD a false ^^ wires.getD b false

/-- The meaning of a circuit: the values of all wires. -/
def eval (wires : List Bool) : List Gate → List Bool
  | [] => wires
  | g :: rest => eval (wires ++ [g.out wires]) rest

/-! ## The circuit -/

/-- Is `x < y`? Bits from the lowest on; `c` is the answer for the lower bits. -/
def ltC (n c : Nat) : List Nat → List Nat → List Gate × Nat
  | x :: xs, y :: ys =>
    let r := ltC (n + 4) (n + 3) xs ys
    (.xor x y :: .xor c y :: .and n (n + 1) :: .xor c (n + 2) :: r.1, r.2)
  | _, _ => ([], c)

/-- (if s then y else x, if s then x else y), bit by bit -/
def swapC (n s : Nat) : List Nat → List Nat → List Gate × List Nat × List Nat
  | x :: xs, y :: ys =>
    let r := swapC (n + 4) s xs ys
    (.xor x y :: .and s n :: .xor x (n + 1) :: .xor y (n + 1) :: r.1, (n + 2) :: r.2.1, (n + 3) :: r.2.2)
  | _, _ => ([], [], [])

/-- (smaller, larger) -/
def orderC (n : Nat) (x y : List Nat) : List Gate × List Nat × List Nat :=
  let l := ltC (n + 1) n y x
  let s := swapC (n + 1 + l.1.length) l.2 x y
  (.xor 0 0 :: l.1 ++ s.1, s.2)

def insertC (n : Nat) (x : List Nat) : List (List Nat) → List Gate × List (List Nat)
  | [] => ([], [x])
  | y :: ys =>
    let o := orderC n x y
    let r := insertC (n + o.1.length) o.2.2 ys
    (o.1 ++ r.1, o.2.1 :: r.2)

def sortC (n : Nat) : List (List Nat) → List Gate × List (List Nat)
  | [] => ([], [])
  | x :: xs =>
    let s := sortC n xs
    let i := insertC (n + s.1.length) x s.2
    (s.1 ++ i.1, i.2)

/-- The circuit for `count` bytes: 8 * count input wires, lowest bit first. -/
def sortCircuit (count : Nat) : List Gate × List (List Nat) :=
  sortC (8 * count) ((List.range count).map fun i => (List.range 8).map (8 * i + ·))

/-! ## What the wires say -/

def number : List Bool → Nat
  | [] => 0
  | b :: r => b.toNat + 2 * number r

def bits (x : UInt8) : List Bool := (List.range 8).map x.toNat.testBit

/-- The wires `ws` carry the bits `bs`. -/
def Carry (E : List Bool) (ws : List Nat) (bs : List Bool) : Prop := ws.map (E[·]?) = bs.map some

def CarryAll (E : List Bool) (ws : List (List Nat)) (bs : List (List Bool)) : Prop :=
  ws.map (·.map (E[·]?)) = bs.map (·.map some)

theorem eval_append (E : List Bool) (a b : List Gate) : eval E (a ++ b) = eval (eval E a) b := by
  induction a generalizing E with
  | nil => rfl
  | cons g r ih => exact ih _

theorem eval_grows (gs : List Gate) : ∀ E, ∃ F, eval E gs = E ++ F ∧ F.length = gs.length := by
  induction gs with
  | nil => exact fun E => ⟨[], by simp [eval]⟩
  | cons g r ih =>
    intro E
    obtain ⟨F, h, l⟩ := ih (E ++ [g.out E])
    exact ⟨g.out E :: F, by simp [eval, h], by simp [l]⟩

theorem keep1 {E F : List Bool} {w : Nat} {b : Bool} (h : E[w]? = some b) : (E ++ F)[w]? = some b := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem?_append_left lt]; exact h

theorem Carry.keep {E F ws bs} (h : Carry E ws bs) : Carry (E ++ F) ws bs := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp_all [Carry]
  | cons w r ih =>
    cases bs with
    | nil => simp [Carry] at h
    | cons b t =>
      simp only [Carry, List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨keep1 h.1, ih h.2⟩

theorem CarryAll.keep {E F ws bs} (h : CarryAll E ws bs) : CarryAll (E ++ F) ws bs := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp_all [CarryAll]
  | cons w r ih =>
    cases bs with
    | nil => simp [CarryAll] at h
    | cons b t =>
      simp only [CarryAll, List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨Carry.keep h.1, ih h.2⟩

theorem getD_of {E : List Bool} {w : Nat} {b : Bool} (h : E[w]? = some b) : E.getD w false = b := by
  simp [List.getD, h]

/-- one more gate -/
theorem last (E : List Bool) (b : Bool) : (E ++ [b])[E.length]? = some b := by simp

/-! ## Every part does what it says -/

/-- One gate more: `E1` is `E` with the wire that `g` makes. -/
theorem step (E : List Bool) (g : Gate) (rest : List Gate) (b : Bool) (h : g.out E = b) :
    ∃ E1, eval E (g :: rest) = eval E1 rest ∧ E1.length = E.length + 1 ∧ E1[E.length]? = some b ∧
      (∀ (w : Nat) (v : Bool), E[w]? = some v → E1[w]? = some v) ∧ (∀ ws bs, Carry E ws bs → Carry E1 ws bs) :=
  ⟨E ++ [b], by rw [eval, h], by simp, last E b, fun _ _ k => keep1 k, fun _ _ k => Carry.keep k⟩

theorem and_out {E a b p q} (ha : E[a]? = some p) (hb : E[b]? = some q) : Gate.out E (.and a b) = (p && q) := by
  simp only [Gate.out, getD_of ha, getD_of hb]
theorem xor_out {E a b p q} (ha : E[a]? = some p) (hb : E[b]? = some q) : Gate.out E (.xor a b) = (p ^^ q) := by
  simp only [Gate.out, getD_of ha, getD_of hb]

theorem lt_bit (m n : Nat) (p q c : Bool) :
    decide (m < n ∨ (m = n ∧ (c ^^ ((p ^^ q) && (c ^^ q))) = true)) =
      decide (p.toNat + 2 * m < q.toNat + 2 * n ∨ (p.toNat + 2 * m = q.toNat + 2 * n ∧ c = true)) := by
  apply decide_eq_decide.2
  cases p <;> cases q <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.xor_true, Bool.xor_false, Bool.true_and,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_xor, and_true, and_false, or_false, reduceCtorEq] <;> omega

theorem ltC_ok : ∀ (xs ys : List Nat) (bx by' : List Bool) (E : List Bool) (c : Nat) (bc : Bool),
    Carry E xs bx → Carry E ys by' → bx.length = by'.length → E[c]? = some bc →
    (eval E (ltC E.length c xs ys).1)[(ltC E.length c xs ys).2]? =
      some (decide (number bx < number by' ∨ (number bx = number by' ∧ bc = true))) := by
  intro xs
  induction xs with
  | nil =>
    intro ys bx b E c bc hx hy len hc
    cases bx with
    | cons => simp [Carry] at hx
    | nil => cases b with
      | cons => simp at len
      | nil => simpa [ltC, eval, number] using hc
  | cons x xs ih =>
    intro ys bx b E c bc hx hy len hc
    cases bx with
    | nil => simp [Carry] at hx
    | cons p bx => cases b with
      | nil => simp at len
      | cons q b => cases ys with
        | nil => simp [Carry] at hy
        | cons y ys =>
          simp only [Carry, List.map_cons, List.cons.injEq] at hx hy
          simp only [ltC]
          obtain ⟨E1, e1, l1, w1, k1, K1⟩ := step E (.xor x y) _ _ (xor_out hx.1 hy.1)
          rw [e1]
          obtain ⟨E2, e2, l2, w2, k2, K2⟩ := step E1 (.xor c y) _ _ (xor_out (k1 _ _ hc) (k1 _ _ hy.1))
          rw [e2]
          rw [l1] at w2
          obtain ⟨E3, e3, l3, w3, k3, K3⟩ := step E2 (.and E.length (E.length + 1)) _ _ (and_out (k2 _ _ w1) w2)
          rw [e3]
          rw [l2, l1] at w3
          obtain ⟨E4, e4, l4, w4, k4, K4⟩ := step E3 (.xor c (E.length + 2)) _ _ (xor_out (k3 _ _ (k2 _ _ (k1 _ _ hc))) w3)
          rw [e4]
          rw [l3, l2, l1] at w4
          have r := ih ys bx b E4 (E.length + 3) _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ hx.2))))
            (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ hy.2)))) (by simpa using len) w4
          rw [l4, l3, l2, l1] at r
          refine r.trans ?_
          exact congrArg some (lt_bit _ _ p q bc)

theorem swapC_ok : ∀ (xs ys : List Nat) (bx b : List Bool) (E : List Bool) (s : Nat) (t : Bool),
    Carry E xs bx → Carry E ys b → bx.length = b.length → E[s]? = some t →
    Carry (eval E (swapC E.length s xs ys).1) (swapC E.length s xs ys).2.1 (if t then b else bx) ∧
    Carry (eval E (swapC E.length s xs ys).1) (swapC E.length s xs ys).2.2 (if t then bx else b) := by
  intro xs
  induction xs with
  | nil =>
    intro ys bx b E s t hx hy len hs
    cases bx with
    | cons => simp [Carry] at hx
    | nil => cases b with
      | cons => simp at len
      | nil => simp [swapC, Carry]
  | cons x xs ih =>
    intro ys bx b E s t hx hy len hs
    cases bx with
    | nil => simp [Carry] at hx
    | cons p bx => cases b with
      | nil => simp at len
      | cons q b => cases ys with
        | nil => simp [Carry] at hy
        | cons y ys =>
          simp only [Carry, List.map_cons, List.cons.injEq] at hx hy
          simp only [swapC]
          obtain ⟨E1, e1, l1, w1, k1, K1⟩ := step E (.xor x y) _ _ (xor_out hx.1 hy.1)
          rw [e1]
          obtain ⟨E2, e2, l2, w2, k2, K2⟩ := step E1 (.and s E.length) _ _ (and_out (k1 _ _ hs) w1)
          rw [e2]
          rw [l1] at w2
          obtain ⟨E3, e3, l3, w3, k3, K3⟩ := step E2 (.xor x (E.length + 1)) _ _ (xor_out (k2 _ _ (k1 _ _ hx.1)) w2)
          rw [e3]
          rw [l2, l1] at w3
          obtain ⟨E4, e4, l4, w4, k4, K4⟩ := step E3 (.xor y (E.length + 1)) _ _
            (xor_out (k3 _ _ (k2 _ _ (k1 _ _ hy.1))) (k3 _ _ w2))
          rw [e4]
          rw [l3, l2, l1] at w4
          have r := ih ys bx b E4 s t (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ hx.2)))) (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ hy.2))))
            (by simpa using len) (k4 _ _ (k3 _ _ (k2 _ _ (k1 _ _ hs))))
          rw [l4, l3, l2, l1] at r
          obtain ⟨F, grow, _⟩ := eval_grows (swapC (E.length + 4) s xs ys).1 E4
          have a3 := keep1 (F := F) (k4 _ _ w3)
          have a4 := keep1 (F := F) w4
          rw [← grow] at a3 a4
          have m : (if t then q :: b else p :: bx) = (p ^^ (t && (p ^^ q))) :: (if t then b else bx) := by
            cases t <;> cases p <;> cases q <;> rfl
          have M : (if t then p :: bx else q :: b) = (q ^^ (t && (p ^^ q))) :: (if t then bx else b) := by
            cases t <;> cases p <;> cases q <;> rfl
          rw [m, M]
          simp only [Carry, List.map_cons, List.cons.injEq]
          exact ⟨⟨a3, r.1⟩, ⟨a4, r.2⟩⟩

theorem orderC_ok (E : List Bool) (x y : List Nat) (bx b : List Bool) (hx : Carry E x bx) (hy : Carry E y b)
    (len : bx.length = b.length) :
    let o := orderC E.length x y
    Carry (eval E o.1) o.2.1 (if number b < number bx then b else bx) ∧
    Carry (eval E o.1) o.2.2 (if number b < number bx then bx else b) := by
  intro o
  have g : Gate.out E (.xor 0 0) = false := by simp [Gate.out]
  let E1 := E ++ [false]
  have l1 : E1.length = E.length + 1 := by simp [E1]
  have lt := ltC_ok y x b bx E1 E.length false hy.keep hx.keep len.symm (last _ _)
  obtain ⟨F, grow, lF⟩ := eval_grows (ltC (E.length + 1) E.length y x).1 E1
  rw [l1] at lt
  have sw := swapC_ok x y bx b (eval E1 (ltC (E.length + 1) E.length y x).1) _ _
    (by rw [grow]; exact hx.keep.keep) (by rw [grow]; exact hy.keep.keep) len lt
  have l2 : (eval E1 (ltC (E.length + 1) E.length y x).1).length
      = E.length + 1 + (ltC (E.length + 1) E.length y x).1.length := by rw [grow, List.length_append, l1, lF]
  rw [l2] at sw
  have all : eval E o.1 = eval (eval E1 (ltC (E.length + 1) E.length y x).1)
      (swapC (E.length + 1 + (ltC (E.length + 1) E.length y x).1.length) (ltC (E.length + 1) E.length y x).2 x y).1 := by
    simp only [o, orderC, List.cons_append, eval, g, eval_append, E1]
  rw [all]; simpa [o, orderC] using sw

/-! ## The function in ordinary Lean -/

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y < x then y :: insert x ys else x :: insert y ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

theorem insertC_ok (w : Nat) : ∀ (ys : List (List Nat)) (bys : List (List Bool)) (E : List Bool) (x : List Nat) (bx : List Bool),
    Carry E x bx → CarryAll E ys bys → bx.length = w → (∀ b ∈ bys, b.length = w) →
    ∃ out, CarryAll (eval E (insertC E.length x ys).1) (insertC E.length x ys).2 out ∧
      out.map number = insert (number bx) (bys.map number) ∧ ∀ b ∈ out, b.length = w := by
  intro ys
  induction ys with
  | nil =>
    intro bys E x bx hx hy lx ly
    cases bys with
    | cons => simp [CarryAll] at hy
    | nil => exact ⟨[bx], by simpa [insertC, eval, CarryAll, Carry] using hx, rfl, by simpa using lx⟩
  | cons y ys ih =>
    intro bys E x bx hx hy lx ly
    cases bys with
    | nil => simp [CarryAll] at hy
    | cons b bys =>
      simp only [CarryAll, List.map_cons, List.cons.injEq] at hy
      have lb : b.length = w := ly b (by simp)
      have o := orderC_ok E x y bx b hx hy.1 (by omega)
      obtain ⟨F, grow, lF⟩ := eval_grows (orderC E.length x y).1 E
      have rest : CarryAll (eval E (orderC E.length x y).1) ys bys := by rw [grow]; exact CarryAll.keep hy.2
      obtain ⟨out, c, e, l⟩ := ih bys _ _ _ o.2 rest (by split <;> omega) (fun b h => ly b (by simp [h]))
      have l2 : (eval E (orderC E.length x y).1).length = E.length + (orderC E.length x y).1.length := by
        rw [grow, List.length_append, lF]
      rw [l2] at c
      obtain ⟨G, grow2, _⟩ := eval_grows (insertC (E.length + (orderC E.length x y).1.length) (orderC E.length x y).2.2 ys).1
        (eval E (orderC E.length x y).1)
      refine ⟨(if number b < number bx then b else bx) :: out, ?_, ?_, ?_⟩
      · simp only [insertC, eval_append, CarryAll, List.map_cons, List.cons.injEq]
        exact ⟨by rw [grow2]; exact Carry.keep o.1, c⟩
      · simp only [List.map_cons, e, insert]; split <;> rfl
      · intro z h
        rcases List.mem_cons.1 h with rfl | h
        · split <;> omega
        · exact l z h

theorem sortC_ok (w : Nat) (E : List Bool) : ∀ (xs : List (List Nat)) (bs : List (List Bool)), CarryAll E xs bs →
    (∀ b ∈ bs, b.length = w) →
    ∃ out, CarryAll (eval E (sortC E.length xs).1) (sortC E.length xs).2 out ∧
      out.map number = sort (bs.map number) ∧ ∀ b ∈ out, b.length = w := by
  intro xs
  induction xs with
  | nil =>
    intro bs h _
    cases bs with
    | cons => simp [CarryAll] at h
    | nil => exact ⟨[], by simp [sortC, CarryAll], rfl, by simp⟩
  | cons x xs ih =>
    intro bs h lb
    cases bs with
    | nil => simp [CarryAll] at h
    | cons b bs =>
      simp only [CarryAll, List.map_cons, List.cons.injEq] at h
      obtain ⟨out, c, e, l⟩ := ih bs h.2 (fun z m => lb z (by simp [m]))
      obtain ⟨F, grow, lF⟩ := eval_grows (sortC E.length xs).1 E
      obtain ⟨out2, c2, e2, l2⟩ := insertC_ok w _ _ (eval E (sortC E.length xs).1) x b (by rw [grow]; exact Carry.keep h.1) c
        (lb b (by simp)) l
      have len : (eval E (sortC E.length xs).1).length = E.length + (sortC E.length xs).1.length := by
        rw [grow, List.length_append, lF]
      rw [len] at c2
      exact ⟨out2, by simpa only [sortC, eval_append] using c2, by rw [e2, e]; rfl, l2⟩

/-! ## The theorem for bytes -/

/-- What stands on the output wires, read as numbers. -/
def result (count : Nat) (input : List UInt8) : List Nat :=
  (sortCircuit count).2.map fun ws => number (ws.map ((eval (input.flatMap bits) (sortCircuit count).1).getD · false))

theorem number_bits (x : UInt8) : number (bits x) = x.toNat := by
  have low : ∀ (k n : Nat), n < 2 ^ k → number ((List.range k).map n.testBit) = n := by
    intro k
    induction k with
    | zero => intro n h; simp at h; simp [number, h]
    | succ k ih =>
      intro n h
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have half : (List.range k).map (n.testBit ∘ Nat.succ) = (List.range k).map (n / 2).testBit := by
        apply List.map_congr_left; intro i _; simp [Nat.testBit_succ]
      rw [number, half, ih (n / 2) (by rw [Nat.pow_succ] at h; omega)]
      have : (n.testBit 0).toNat = n % 2 := by
        rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
      omega
  exact low 8 _ x.toNat_lt

theorem byte_at (before after bs : List Bool) (k : Nat) (hk : bs.length = k) :
    Carry (before ++ (bs ++ after)) ((List.range k).map (before.length + ·)) bs := by
  subst hk
  unfold Carry
  apply List.ext_getElem? ; intro i
  by_cases h : i < bs.length
  · simp [h, List.getElem?_append_right, List.getElem?_append_left]
  · simp [h, Nat.le_of_not_lt h]

theorem inputs : ∀ (input : List UInt8) (before : List Bool),
    CarryAll (before ++ input.flatMap bits) ((List.range input.length).map fun i => (List.range 8).map (before.length + 8 * i + ·))
      (input.map bits) := by
  intro input
  induction input with
  | nil => intro b; simp [CarryAll]
  | cons x xs ih =>
    intro b
    have lb : (bits x).length = 8 := by simp [bits]
    have r := ih (b ++ bits x)
    have one := byte_at b (xs.flatMap bits) (bits x) 8 lb
    generalize List.range 8 = R at r one ⊢
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [CarryAll, List.map_cons, List.cons.injEq, Nat.mul_zero, Nat.add_zero]
    refine ⟨one, ?_⟩
    rw [List.append_assoc] at r
    refine Eq.trans ?_ r
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro i _
    simp only [Function.comp, List.length_append, lb]
    rw [show b.length + 8 * i.succ = b.length + 8 + 8 * i by omega]

theorem getD_all {E : List Bool} {ws bs} (h : Carry E ws bs) : ws.map (E.getD · false) = bs := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp_all [Carry]
  | cons w r ih =>
    cases bs with
    | nil => simp [Carry] at h
    | cons b t => simp only [Carry, List.map_cons, List.cons.injEq] at h ⊢; exact ⟨getD_of h.1, ih h.2⟩

/-- For every input of `count` bytes the gates give what the Lean function `sort` gives. -/
theorem circuit_sorts (count : Nat) (input : List UInt8) (len : input.length = count) :
    result count input = sort (input.map UInt8.toNat) := by
  subst len
  have start := inputs input []
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at start
  have size : (input.flatMap bits).length = 8 * input.length := by
    induction input with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih (by simpa using inputs xs []), bits]; omega
  obtain ⟨out, c, e, _⟩ := sortC_ok 8 (input.flatMap bits) _ _ start (by simp [bits])
  rw [size] at c
  have vals : ∀ (ws : List (List Nat)) (bs : List (List Bool)) (E : List Bool), CarryAll E ws bs →
      ws.map (fun w => number (w.map (E.getD · false))) = bs.map number := by
    intro ws
    induction ws with
    | nil => intro bs E h; cases bs <;> simp_all [CarryAll]
    | cons w r ih =>
      intro bs E h
      cases bs with
      | nil => simp [CarryAll] at h
      | cons b t =>
        simp only [CarryAll, List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨by rw [getD_all h.1], ih t E h.2⟩
  rw [result, sortCircuit, vals _ _ _ c, e, List.map_map]
  congr 1; apply List.map_congr_left; intro x _; exact number_bits x

/-! ## `sort` sorts: the output is in order and has the same elements -/

theorem insert_perm (x : Nat) (ys : List Nat) : (insert x ys).Perm (x :: ys) := by
  induction ys generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insert; split
    · exact ((ih x).cons y).trans (.swap x y ys)
    · exact (ih y).cons x

theorem insert_sorted (x : Nat) (ys : List Nat) (h : ys.Pairwise (· ≤ ·)) : (insert x ys).Pairwise (· ≤ ·) := by
  induction ys generalizing x with
  | nil => simp [insert]
  | cons y ys ih =>
    have ⟨a, b⟩ := List.pairwise_cons.1 h
    unfold insert; split
    · refine List.pairwise_cons.2 ⟨fun z m => ?_, ih x b⟩
      rcases List.mem_cons.1 ((insert_perm x ys).mem_iff.1 m) with rfl | m
      · omega
      · exact a z m
    · refine List.pairwise_cons.2 ⟨fun z m => ?_, ih y b⟩
      rcases List.mem_cons.1 ((insert_perm y ys).mem_iff.1 m) with rfl | m
      · omega
      · have := a z m; omega

theorem sort_ok (xs : List Nat) : (sort xs).Perm xs ∧ (sort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact ⟨.refl _, .nil⟩
  | cons x xs ih => exact ⟨(insert_perm x _).trans (ih.1.cons x), insert_sorted x _ ih.2⟩

/-- The circuit as Verilog text. NOT proved: only the gate list above it is. -/
def verilog (k : Nat) : String :=
  let c := sortCircuit k
  let w (i : Nat) := "w" ++ toString i
  let ins := (List.range (8 * k)).map fun i => "  wire " ++ w i ++ " = in[" ++ toString i ++ "];"
  let g := (List.range c.1.length).zip c.1 |>.map fun (i, g) => "  wire " ++ w (8 * k + i) ++ " = " ++ match g with
    | .and a b => w a ++ " & " ++ w b ++ ";"
    | .xor a b => w a ++ " ^ " ++ w b ++ ";"
  let o := (List.range (8 * k)).zip c.2.flatten |>.map fun (i, x) => "  assign out[" ++ toString i ++ "] = " ++ w x ++ ";"
  let r := "[" ++ toString (8 * k - 1) ++ ":0]"
  String.intercalate "\n" (["module sort(input " ++ r ++ " in, output " ++ r ++ " out);"] ++ ins ++ g ++ o ++ ["endmodule"])

#print axioms circuit_sorts
#print axioms sort_ok
#eval (sortCircuit 4).1.length
#eval result 4 [200, 7, 255, 7]
-- #eval IO.println (verilog 4)
end Gates
