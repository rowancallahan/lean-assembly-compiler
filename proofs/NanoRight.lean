-- SPDX-License-Identifier: GPL-2.0-only
import NanoEqual
import NanoCalm
/-! # nano = Lean, 32: all rounds together -/
namespace Files
open Fat (Vol)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
theorem paths_end (B : Base n D V op) (fine : op.path.all fineB = true) (ofine : ∀ p q, op = .rename p q → fineB (q.getLastD []) = true) {Run : Nat → List UInt8 → Prop} [Runs D data Run] (k : Nat) : ∀ (x : List UInt8) (i t : Nat) (done list R : List Nat),
    Paths x n D V op i t done list R → Run k x → ∃ x' k' w op', SameAs D V op op' ∧ Agrees x' n D V op' w ∧ Run k' x' := by
  induction k with
  | zero => intro x _ _ _ _ _ _ h; exact run_zero h
  | succ k ih =>
    intro x i t done list R P h; rcases path_next B P h with ⟨x', _, _, _, _, _, a, b⟩ | ⟨b, mine, G⟩
    · exact ih x' _ _ _ _ _ a b
    · by_cases en : i + 1 = op.path.length
      · exact chosen_last B fine ofine G en h
      · obtain ⟨x', _, _, _, a, b⟩ := chosen_next B fine G en h
        exact ih x' _ _ _ _ _ a b
/-- the operation that the last round does has the same orders in Lean's library -/
theorem SameAs.same {op op' : Op} (T : SameAs D V op op') {w : Spot} (hw : seek D V op'.path = .ok w) : op'.path = op.path ∧ op'.data = op.data ∧ writes D V op w = writes D V op' w := by
  rcases T with rfl | ⟨p, rfl, rfl, f⟩
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩; unfold writes; rw [f w hw]; dsimp only; rw [if_pos rfl]
/-- each run that is not a refusal comes to the last round: the name was found, or a place for it -/
theorem run_comes {Run : Nat → List UInt8 → Prop} [Runs D op.data Run] (hD : Full D) (h : Sent n op) {k : Nat} (hr : Run k (begin' n op)) : ∃ x k V w op', Checked n D V ∧ sound n D V = true ∧ op.path ≠ [] ∧ op.typed = true ∧ (op.code = 0 → op.data.length ≤ most) ∧ SameAs D V op op' ∧ Agrees x n D V op' w ∧ Run (k + 1) x := by
  cases k with
  | zero => exact run_zero hr
  | succ k =>
    obtain ⟨size, _, r1⟩ := round_zero h hr
    cases k with
    | zero => exact run_zero r1
    | succ k =>
      obtain ⟨V, C, S, r2⟩ := round_one hD h r1
      have B : Base n D V op := ⟨hD, h, C, fun i hi => S.low i (by revert hi; revert i; decide), size⟩
      obtain ⟨x, d, k, W, r3⟩ := to_path B S r2
      obtain ⟨N, list, marks, rest, S, cN⟩ := W.ex
      have hx := W.small
      have g10 : (Change.g x 10).toNat = V.root := (S.nr (by omega) (i := 10) (by decide)).trans cN.val.2.2.2.2.2.2.2.2.2.1
      obtain ⟨mine, l, H⟩ := here_of B W.sound (d := []) (t := V.root) (by simp) rfl
      obtain ⟨x, list, R, P, r4⟩ := look_next B S hx cN (i := 0) (List.length_pos_iff.2 W.path) (by rw [List.take_zero]; rfl) (by rw [List.take_zero]; exact H) W.long W.nums rfl g10 W.next r3
      obtain ⟨x, k, w, op', tu, A, r5⟩ := paths_end B W.fine.1 W.fine.2.2 _ x _ _ _ _ _ P r4
      cases k with
      | zero => exact run_zero r5
      | succ k => exact ⟨x, k, V, w, op', C, W.sound, W.path, W.fine.2.1, size, tu, A, r5⟩
/-- **Each run that is not a refusal comes to a round whose answer is Lean's orders and the end** -/
theorem run_ends {Run : Nat → List UInt8 → Prop} [Runs D op.data Run] (hD : Full D) (h : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} (hr : Run k (begin' n op)) : ∃ x k gs, Run (k + 1) x ∧ Tell D op.data (Change.m x) (.ok gs) ∧ change n D op = .ok (orders gs) := by
  obtain ⟨x, k, V, w, op', C, sound, ne, typed, size, tu, A, r5⟩ := run_comes hD h hr
  obtain ⟨tp', td, tw⟩ := tu.same A.seek
  have n6 : op'.code ≠ 6 := by rcases tu with rfl | ⟨p, rfl, rfl, _⟩; exact nr6; simp [Op.code]
  have T := (last_round hD C.vol sound A.seek A.ends A.size A.all A.there n6 (A.rest n6))
  rw [td, ← tw] at T
  have sk := A.seek; rw [tp'] at sk
  have ea : early op = none := by
    unfold early; cases op with
    | read p => exact absurd rfl nr6
    | write p data => dsimp only; rw [if_neg (by have := size rfl; exact Nat.not_lt.2 this)]
    | rename p q => obtain ⟨o1, o2, _⟩ := h.other p q rfl; dsimp only; rw [if_neg (by rintro (h | h | h); exact h o1; exact ne h; exact o2 h)]
    | _ => rfl
  have tp : ¬ wide < V.top := Nat.not_lt.2 C.top
  cases hw : writes D V op w with
  | error r =>
    rw [hw] at T; exfalso; rcases A.rest n6 r (by rw [← tw]; exact hw) with q | q <;> subst q
    · exact stop_not (Run := Run) T (by decide) r5
    · exact stop_not (Run := Run) T (by decide) r5
  | ok gs =>
    rw [hw] at T; refine ⟨x, k, gs, r5, T, ?_⟩
    unfold change; rw [ea]; dsimp only; rw [C.vol]; dsimp only; rw [if_neg tp, if_neg (by rw [sound]; simp), if_neg (by rw [typed]; simp), sk]; dsimp only; rw [hw]
/-! ## Two ways to run the program -/
/-- the way of `rounds` -/
def Gives (D : Disk) (data : List UInt8) (os : List Order) (k : Nat) (x : List UInt8) : Prop := rounds Change.m D data k x = some (.ok os)
instance {os : List Order} : Runs D data (Gives D data os) where
  zero x h := by unfold Gives rounds at h; cases h
  refused {x r k} h hr g := by
    have e := tells_stop (q := r.toNat - 1) (D := D) (data := data) (k := k) h (by omega) (by omega)
    have g := e.symm.trans g
    have : r.toNat - 1 = 0 ∨ r.toNat - 1 = 1 ∨ r.toNat - 1 = 2 ∨ r.toNat - 1 = 3 ∨ r.toNat - 1 = 4 ∨ r.toNat - 1 = 5 := by omega
    rcases this with q | q | q | q | q | q <;> rw [q] at g <;> cases g
  more {x st l o k} hs h w g := by
    obtain ⟨l0, tk, ob⟩ := more_obeys hs h w
    unfold Gives at g ⊢; unfold rounds at g; dsimp only at g; rw [l0, ob, tk] at g; cases l with
    | nil => cases g
    | cons s l => exact g
/-- **nano = Lean: whenever the program gives orders, they are the orders of Lean's library.** `begin' n op` is the first input, `k` how many rounds are allowed at most.
Not said here: that it gives orders whenever Lean does, and that a refusal has the same reason; that is tested -/
theorem nano_orders (hD : Full D) (h : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} {os : List Order} (hr : rounds Change.m D op.data k (begin' n op) = some (.ok os)) : change n D op = .ok os := by
  obtain ⟨x, k, gs, g, T, c⟩ := run_ends (Run := Gives D op.data os) hD h nr6 (by unfold Gives; exact hr)
  unfold Gives at g
  rw [T.answer (k := k)] at g; have g := Option.some.inj g; rw [c]; exact g
/-- a round without orders: it does not matter on which disk it is read -/
theorem act_of (n : Nat) : ∀ {b l e}, obey D data n b = some (l, [], e) → act D data n b = (l, [], match e with | none => .more | some r => .over r) := by
  induction n with
  | zero => intro b l e h; cases b with
    | nil => cases h; rfl
    | cons a b => cases h
  | succ n ih =>
    intro b l e h; cases b with
    | nil => cases h; rfl
    | cons a b =>
      unfold obey at h; unfold act; split at h
      · cases h
      · cases h
      · cases h
      · rename_i q; split at h
        · cases h; rw [q]
        · cases h
      · rename_i q; obtain ⟨⟨l', os', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2; rw [q]; dsimp only; rw [ih h1]
      · obtain ⟨⟨l', os', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
/-- the way of files/process/rounds.lean -/
def Strikes (D : Disk) (data : List UInt8) (s : List Order × After) (k : Nat) (x : List UInt8) : Prop := strikes Change.m D data k x = some s
instance {s : List Order × After} : Runs D data (Strikes D data s) where
  zero x h := by unfold Strikes strikes at h; cases h
  refused {x r k} h hr g := by
    obtain ⟨l0, ob⟩ := stop_obeys (q := r.toNat - 1) (D := D) (data := data) h (by omega) (by omega)
    unfold Strikes strikes at g; dsimp only at g; rw [l0, Nat.add_zero, act_of _ ob] at g; cases g
  more {x st l o k} hs h w g := by
    obtain ⟨l0, tk, ob⟩ := more_obeys hs h w
    unfold Strikes at g ⊢; unfold strikes at g; dsimp only at g; rw [l0, act_of _ ob, tk] at g; exact g
/-- **The same for one that carries out each record at once: the first round that writes anything writes exactly the orders of Lean's library, and then comes the end.** So nothing is written in front of an answer that makes no sense, and without writes it never says that all is done -/
theorem nano_strikes (hD : Full D) (h : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} {os : List Order} {e : After} (hr : strikes Change.m D op.data k (begin' n op) = some (os, e)) : e = .over 0 ∧ change n D op = .ok os := by
  obtain ⟨x, k, gs, g, ⟨o, fin, ⟨r, r1, r2, r3⟩⟩, c⟩ := run_ends (Run := Strikes D op.data (os, e)) hD h nr6 (by unfold Strikes; exact hr)
  obtain ⟨l0, ob⟩ := fin_obeys (D := D) (data := op.data) (m := Change.m) (x := x) (r := r) (by rw [fin]; unfold Change.fin; rw [rcd_num, r1, w4_num]; simp [four]) r2 r3
  obtain ⟨t, ne⟩ := right.settled n D op _ hD c
  have ob := fin_acts (D := D) (data := op.data) (m := Change.m) (x := x) (r := r) (by rw [fin]; unfold Change.fin; rw [rcd_num, r1, w4_num]; simp [four]) r2 r3 (change_calm hD c)
  unfold Strikes strikes at g; dsimp only at g; rw [l0, Nat.add_zero, ob] at g; rw [c]
  cases q : orders gs with
  | nil => rw [q] at ne; simp at ne
  | cons a b => rw [q] at g; cases g; exact ⟨rfl, rfl⟩
/-- so what is proved for the library holds for the program: one operation, from the first input on, with at most `k` rounds. (What rounds.lean does with the orders, and that it is `strikes`, is not proved here) -/
theorem nano_right (hD : Full D) (h : Sent n op) (nr6 : op.code ≠ 6) {k : Nat} {os : List Order} {e : After} (hr : strikes Change.m D op.data k (begin' n op) = some (os, e)) :
    -- (1) afterwards the reader sees what the operation says; (2) wherever it stops, the old tree or the new one, (2b) on a disk that is sound
    (op.legal (tree D) ∧ tree (done D os) = op.after (tree D)) ∧ (∀ D', Stop D os D' → (tree D' = tree D ∨ tree D' = op.after (tree D)) ∧ Sound n D') ∧
    -- the last order is a flush; (3) and each write is one whole sector of the range, never the first
    (∃ t, os = t ++ [.flush]) ∧ ∀ s b, .write s b ∈ os → 0 < s ∧ s < n ∧ b.length = 512 :=
  have c := (nano_strikes hD h nr6 hr).2
  ⟨right.does n D op os hD c, fun D' s => ⟨right.safe n D op os D' hD c s, right.goes_on n D op os D' hD c s⟩, right.settled n D op os hD c, fun s b m => right.inside n D op os s b hD c m⟩
/-! ## The assumptions can be met
The program runs here, on the small disk of proofs/Inside.lean and on the disks after it. Lean's interpreter computes it at each check; the kernel does not: 8 GB are not enough for it. So this is a test, not a theorem. -/
def nA : Name := [65, 32, 32, 32, 32, 32, 32, 32, 84, 88, 84]
def nB : Name := [66, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
def plain (os : List Order) : List (Nat × List UInt8) := os.map fun | .write s b => (s, b) | .flush => (0, [])
/-- the program, in both ways, and the library give the same orders: how many; then the disk after them -/
def both (D : Disk) (op : Op) : Option (Nat × Disk) := match rounds Change.m D op.data 20 (begin' 6 op), strikes Change.m D op.data 20 (begin' 6 op), change 6 D op with
  | some (.ok os), some (os', .over 0), .ok os'' => if plain os = plain os' ∧ plain os = plain os'' then some (os.length, done D os) else none
  | _, _, _ => none
/-- one operation after the other: how many orders each -/
def all' (D : Disk) : List Op → List Nat
  | [] => []
  | op :: l => match both D op with | none => [0] | some (k, D') => k :: all' D' l
#guard all' tiny [.append [nA] [], .append [nA] [67], .delete [nA], .write [nA] [66], .append [nA] [67], .rename [nA] [nB], .delete [nB], .mkdir [nB], .write [nB, nA] [], .delete [nB, nA], .rmdir [nB]] = [2, 5, 4, 5, 4, 2, 4, 5, 2, 2, 4]
end Files
