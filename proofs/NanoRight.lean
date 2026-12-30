-- SPDX-License-Identifier: GPL-2.0-only
import NanoEqual
/-! # nano = Lean, 32: all rounds together -/
namespace Files
open Fat (Vol)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
theorem paths_end (B : Base n D V op) (fine : op.path.all fineB = true) (ofine : ∀ p q, op = .rename p q → fineB (q.getLastD []) = true) {r} (k : Nat) : ∀ (x : List UInt8) (i t : Nat) (done list R : List Nat),
    Paths x n D V op i t done list R → rounds Change.m D data k x = some (.ok r) → ∃ x' k' w, Agrees x' n D V op w ∧ rounds Change.m D data k' x' = some (.ok r) := by
  induction k with
  | zero => intro x _ _ _ _ _ _ h; simp [rounds] at h
  | succ k ih =>
    intro x i t done list R P h; rcases path_next B P h with ⟨x', _, _, _, _, _, a, b⟩ | ⟨b, mine, G⟩
    · exact ih x' _ _ _ _ _ a b
    · by_cases en : i + 1 = op.path.length
      · exact chosen_last B fine ofine G en h
      · obtain ⟨x', _, _, _, a, b⟩ := chosen_next B fine G en h
        exact ih x' _ _ _ _ _ a b
/-- **nano = Lean: whenever the program gives orders, they are the orders of Lean's library.** `begin' n op` is the first input, `k` how many rounds are allowed at most.
Not said here: that it gives orders whenever Lean does, and that a refusal has the same reason; that is tested -/
theorem nano_orders (hD : Full D) (h : Sent n op) {k : Nat} {os : List Order} (hr : rounds Change.m D op.data k (begin' n op) = some (.ok os)) : change n D op = .ok os := by
  cases k with
  | zero => simp [rounds] at hr
  | succ k =>
    obtain ⟨size, _, r1⟩ := round_zero h hr
    cases k with
    | zero => simp [rounds] at r1
    | succ k =>
      obtain ⟨V, C, S, r2⟩ := round_one hD h r1
      have B : Base n D V op := ⟨hD, h, C, fun i hi => S.low i (by revert hi; revert i; decide), size⟩
      obtain ⟨x, d, k, W, r3⟩ := to_path B S r2
      obtain ⟨N, list, marks, rest, S, cN⟩ := W.ex
      have hx := W.small
      have g10 : (Change.g x 10).toNat = V.root := (S.nr (by omega) (i := 10) (by decide)).trans cN.val.2.2.2.2.2.2.2.2.2.1
      obtain ⟨mine, l, H⟩ := here_of B W.sound (d := []) (t := V.root) (by simp) rfl
      obtain ⟨x, list, R, P, r4⟩ := look_next B S hx cN (i := 0) (List.length_pos_iff.2 W.path) (by rw [List.take_zero]; rfl) (by rw [List.take_zero]; exact H) W.long W.nums rfl g10 W.next r3
      obtain ⟨x, k, w, A, r5⟩ := paths_end B W.fine.1 W.fine.2.2 _ x _ _ _ _ _ P r4
      cases k with
      | zero => simp [rounds] at r5
      | succ k =>
        have T := (last_round hD C.vol W.sound A.seek A.ends A.size A.all A.rest).answer (k := k)
        have r5 := Option.some.inj (T.symm.trans r5)
        have ne := W.path
        have ea : early op = none := by
          unfold early; cases op with
          | write p data => dsimp only; rw [if_neg (by have := size rfl; exact Nat.not_lt.2 this)]
          | rename p q => obtain ⟨o1, o2, _⟩ := h.other p q rfl; dsimp only; rw [if_neg (by rintro (h | h | h); exact h o1; exact ne h; exact o2 h)]
          | _ => rfl
        have tp : ¬ wide < V.top := Nat.not_lt.2 C.top
        unfold change; rw [ea]; dsimp only; rw [C.vol]; dsimp only; rw [if_neg tp, if_neg (by rw [W.sound]; simp), if_neg (by rw [W.fine.2.1]; simp), A.seek]; dsimp only
        cases hw : writes D V op w with
        | error r => rw [hw] at r5; cases r5
        | ok gs => rw [hw] at r5; exact r5
/-- so what is proved for the library holds for the program: one operation, from the first input on, with at most `k` rounds -/
theorem nano_right (hD : Full D) (h : Sent n op) {k : Nat} {os : List Order} (hr : rounds Change.m D op.data k (begin' n op) = some (.ok os)) :
    -- (1) afterwards the reader sees what the operation says; (2) wherever it stops, the old tree or the new one, (2b) on a disk that is sound
    (op.legal (tree D) ∧ tree (done D os) = op.after (tree D)) ∧ (∀ D', Stop D os D' → (tree D' = tree D ∨ tree D' = op.after (tree D)) ∧ Sound n D') ∧
    -- the last order is a flush; (3) and each write is one whole sector of the range, never the first
    (∃ t, os = t ++ [.flush]) ∧ ∀ s b, .write s b ∈ os → 0 < s ∧ s < n ∧ b.length = 512 :=
  have c := nano_orders hD h hr
  ⟨right.does n D op os hD c, fun D' s => ⟨right.safe n D op os D' hD c s, right.goes_on n D op os D' hD c s⟩, right.settled n D op os hD c, fun s b m => right.inside n D op os s b hD c m⟩
/-! ## The assumption can be met: the program runs here, on the small disk of proofs/Inside.lean and on the disks after it. Computed by Lean's interpreter at each check, not by the kernel, for which it is too long -/
def nA : Name := [65, 32, 32, 32, 32, 32, 32, 32, 84, 88, 84]
def nB : Name := [66, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
/-- the program and the library give the same orders: how many; then the disk after them -/
def both (D : Disk) (op : Op) : Option (Nat × Disk) := match rounds Change.m D op.data 20 (begin' 6 op), change 6 D op with
  | some (.ok os), .ok os' => if os.map (fun | .write s b => (s, b) | .flush => (0, [])) = os'.map (fun | .write s b => (s, b) | .flush => (0, [])) then some (os.length, done D os) else none
  | _, _ => none
/-- one operation after the other: how many orders each -/
def all' (D : Disk) : List Op → List Nat
  | [] => []
  | op :: l => match both D op with | none => [0] | some (k, D') => k :: all' D' l
#guard all' tiny [.write [nA] [66], .append [nA] [67], .rename [nA] [nB], .delete [nB], .mkdir [nB], .write [nB, nA] [], .delete [nB, nA], .rmdir [nB]] = [5, 4, 2, 4, 5, 2, 2, 4]
end Files
