-- SPDX-License-Identifier: GPL-2.0-only
import Drawing
import Whole
/-! # The loop of the base, turn after turn: at each wait for a key the screen is the right one -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs}
/-- the world of the model: these programs, these devices -/
def outside (F : Firm) (P : Progs) : Outside := ⟨P.sem, F.read, F.devs, 4 * F.step, F.high⟩
theorem runs_more {O k m out} {a : State × List UInt8} (ks : List (UInt64 × Nat)) : ∀ {n b}, runs O n b ks = some a → obeys O m (pressedKey a.1 k) a.2 = some out → runs O n b (ks ++ [(k, m)]) = some out := by
  induction ks with
  | nil => intro n b h g; rw [runs] at h; rw [List.nil_append, runs, h]; exact g
  | cons x ks ih =>
    obtain ⟨k', m'⟩ := x; intro n b h g; rw [runs] at h; obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [List.cons_append, runs, h1]; exact ih h2 g
/-- the first `n` keys -/
def Firm.letters (F : Firm) (n : Nat) : List UInt64 := (List.range n).map F.letter
/-- the model comes here from the start, with at most `N` records and the keys so far: whatever it does from here on is a session -/
def Linked (O : Outside) (w0 : Mem) (F : Firm) (N j : Nat) (s : State) (r : List UInt8) : Prop :=
  ∀ m out, obeys O m s r = some out → ∃ n ks, runs O n (⟨w0, []⟩, begin1) ks = some out ∧ total n ks ≤ N + m ∧ ks.map (·.1) = F.letters j
theorem Linked.go {O w0 N j s s' r r'} (h : Linked O w0 F N j s r) (e : ∀ m, obeys O (m + 1) s r = obeys O m s' r') : Linked O w0 F (N + 1) j s' r' := fun m out g => by
  obtain ⟨n, ks, h1, h2, h3⟩ := h (m + 1) out (by rw [e]; exact g); exact ⟨n, ks, h1, by omega, h3⟩
theorem Linked.key {O w0 N j s r r'} (h : Linked O w0 F N j s r) (e : obeys O 1 s r = some (s, r')) : Linked O w0 F (N + 1) (j + 1) (pressedKey s (F.letter j)) r' := fun m out g => by
  obtain ⟨n, ks, h1, h2, h3⟩ := h 1 _ e
  exact ⟨n, ks ++ [(F.letter j, m)], runs_more ks h1 g, by unfold total at *; rw [List.map_append, List.sum_append]; simp; omega, by rw [List.map_append, h3, Firm.letters, Firm.letters, List.range_succ, List.map_append]; rfl⟩
/-- **every picture is right**: the newest one is that of the session after all keys that came before it; and so were the others -/
def Right (F : Firm) (S : Display) (disk : _root_.Disk) : List Screen → Prop
  | [] => True
  | sc :: t => (∀ Y X, Y < F.high → X < 4 * F.step → sc (Y * (4 * F.step) + X) = S.byte (_root_.shown S.screen disk (events (F.letters t.length))) Y X) ∧ Right F S disk t
/-- at the head of the loop, after `N` records -/
structure Live (F : Firm) (P : Progs) (w0 : Mem) (N : Nat) (w : World) : Prop where
  code : w.code = behind loop
  ex : ∃ s r p, At F P s r p w.cpu ∧ Shows F s.drawn w.screen ∧ Linked (outside F P) w0 F N w.seen.length s r
theorem obeys_go {O s s' r m} (h : obey O s (r.take 16) = .go s') : obeys O (m + 1) s r = obeys O m s' (r.drop 16) := by rw [obeys, h]
theorem reg_is {x : UInt64} {n : Nat} (h : x.toNat = n) (k : UInt64) : x = k ↔ n = k.toNat := by rw [← h]; exact UInt64.toNat_inj.symm
/-- **one record**, after the first instruction of the loop: the machine comes back to the head of the loop as the model goes on, and to `stop` only if the model stops here -/
theorem round {Good : List Screen → Prop} {Q : World → Prop} (A : F.Apart) {s r p c sc t} (T : At F P s r p c) (D : Shows F s.drawn sc)
    (hs : obey (outside F P) s (r.take 16) = .stop → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (go : ∀ s' p' c' sc', obey (outside F P) s (r.take 16) = .go s' → At F P s' (r.drop 16) p' c' → Shows F s'.drawn sc' → Leads F P Good Q ⟨behind loop, c', sc', t⟩)
    (again : ∀ r' p' c', obey (outside F P) s (r.take 16) = .again s r' → At F P s r' p' c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩)
    (key : obey (outside F P) s (r.take 16) = .key s → Good (sc :: t) ∧ ∀ p' c', At F P (pressedKey s (F.letter t.length)) (r.drop 16) p' c' → Leads F P Good Q ⟨behind loop, c', sc, sc :: t⟩) :
    Leads F P Good Q ⟨turnCode, c.set 11 (UInt64.ofNat Code.V), sc, t⟩ := by
  refine decode T (fun h => hs (by unfold obey; dsimp only; rw [if_pos (by rw [List.length_take]; omega)])) fun c ln G => ?_
  have l16 : ¬(r.take 16).length < 16 := by rw [List.length_take]; omega
  have k9 := reg_is G.k
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q1 q2 q3 q4 q5 => ?_⟩
  all_goals simp only [ne_eq, k9, UInt64.reduceToNat] at *
  · refine copy_ok G (fun h => hs ?_) fun c' h1 T' => go _ _ _ _ ?_ T' D
    · unfold obey; dsimp only; rw [if_neg l16, if_pos q, if_neg h]
    · unfold obey; dsimp only; rw [if_neg l16, if_pos q, if_pos h1]
  · refine poke_ok G (fun h => hs ?_) fun c' h1 T' => go _ _ _ _ ?_ T' D
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_pos q, if_neg h]
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_pos q, if_pos h1]
  · refine run_ok G (fun h => hs ?_) (fun n15 h1 c' T' => go _ _ _ _ ?_ T' ?_) (fun e15 h1 l c' e nl T' => again _ _ _ ?_ T')
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_pos q]
      rcases h with h | ⟨h, e⟩
      · rw [if_neg h]
      · by_cases b : nat4 (r.take 16) 4 ≤ 1048576 ∧ nat4 (r.take 16) 0 < MANY
        · rw [if_pos b, if_pos h]; show (match P.sem _ _ with | some (x :: l) => _ | _ => _) = _
          split
          · rename_i x l z; exact absurd z (e x l)
          · rfl
        · rw [if_neg b]
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_pos q, if_pos h1, if_neg n15]; show (match P.sem _ _ with | none => _ | some l => _) = _; split <;> simp only [*]
    · split <;> exact D
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_pos q, if_pos h1, if_pos e15]; show (match P.sem _ _ with | some (x :: l) => _ | _ => _) = _; rw [e]; cases l with | nil => exact absurd rfl nl | cons x l => rfl
  · refine load_ok A G (fun h => hs ?_) fun h1 c' T' => go _ _ _ _ ?_ T' ?_
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos q]; exact if_neg h
    · unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos q]; refine (if_pos h1).trans ?_; show (match F.read _ _ _ with | none => _ | some l => _) = _; split <;> simp only [*]
    · split <;> exact D
  · obtain ⟨g, k⟩ := key (by unfold obey; dsimp only; rw [if_neg l16, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos q])
    exact key_ok A G.at' G.own g fun c' T' => k _ _ T'
  · refine draw_ok A G (fun h => hs ?_) D fun h1 c' sc' T' D' => go _ _ _ _ ?_ T' D'
    · unfold obey; dsimp only; rw [if_neg l16, if_neg q1, if_neg q2, if_neg q3, if_neg q4, if_neg q5]; exact if_neg h
    · unfold obey; dsimp only; rw [if_neg l16, if_neg q1, if_neg q2, if_neg q3, if_neg q4, if_neg q5]; exact if_pos h1
/-- **one turn of the loop**, after its first instruction -/
theorem turn {S : Display} {devs : List Device} {w0 : Mem} (A : F.Apart) (R : Ours (outside F P)) (B : Booted (outside F P) S devs w0) (e1 : S.high = F.high) (e2 : S.step = F.step) {N : Nat} (hN : N + 1 < 2 ^ 55) {w : World} (L : Live F P w0 N w)
    (V : Right F S (theDisk (outside F P) (machine (outside F P) devs)) w.seen) :
    Leads F P (Right F S (theDisk (outside F P) (machine (outside F P) devs))) (fun w' => (Live F P w0 (N + 1) w' ∨ w'.code = behind 215) ∧ Right F S (theDisk (outside F P) (machine (outside F P) devs)) w'.seen) ⟨turnCode, w.cpu.set 11 (UInt64.ofNat Code.V), w.screen, w.seen⟩ := by
  generalize hd : theDisk (outside F P) (machine (outside F P) devs) = disk at *
  obtain ⟨code, c, sc, t⟩ := w; obtain ⟨hc, s, r, p, T, D, K⟩ := L; simp only at hc T D K V; subst hc
  refine round A T D (fun _ c h => dead A h fun c s => ⟨.inr rfl, V⟩) (fun s' p' c' sc' e T' D' => .here ⟨.inl ⟨rfl, _, _, _, T', D', K.go fun m => obeys_go e⟩, V⟩) (fun r' p' c' e T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.go fun m => by rw [obeys, e]⟩, V⟩) fun e => ?_
  have e : obeys (outside F P) 1 s r = some (s, r.drop 16) := by rw [obeys, e]
  have g : Right F S disk (sc :: t) := by
    refine ⟨fun Y X hY hX => ?_, V⟩
    obtain ⟨n, ks, h1, h2, h3⟩ := K 1 _ e
    have := whole R B ks (by omega) h1 Y X (by rw [e1]; exact hY) (by rw [e2]; exact hX)
    rw [hd, h3] at this; exact D Y X _ hY hX this
  exact ⟨g, fun p' c' T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.key e⟩, g⟩⟩
/-! ## It goes on -/
/-- the head of the loop, where the model has the state `s` and the records `r` -/
structure Head (F : Firm) (P : Progs) (s : State) (r : List UInt8) (w : World) : Prop where
  code : w.code = behind loop
  at' : ∃ p, At F P s r p w.cpu
  shows : Shows F s.drawn w.screen
/-- if the model comes to its next wait for a key, then so does the machine; and it is back at the head of the loop with the key -/
theorem next_wait {Q : World → Prop} (A : F.Apart) (m : Nat) : ∀ {s r w out}, Head F P s r w → obeys (outside F P) m s r = some out →
    (∀ w', Head F P (pressedKey out.1 (F.letter w.seen.length)) out.2 w' → w'.seen.length = w.seen.length + 1 → Leads F P (fun _ => True) Q w') → Leads F P (fun _ => True) Q w := by
  induction m with
  | zero => intro s r w out _ h; cases h
  | succ m ih =>
    intro s r w out H h k
    obtain ⟨code, c, sc, t⟩ := w; obtain ⟨hc, ⟨p, T⟩, D⟩ := H; simp only at hc T D k; subst hc
    rw [loop_first]; refine .through (l := [.num 11 Code.V]) rfl ?_
    rw [obeys] at h
    refine round A T D (fun e => by rw [e] at h; cases h) (fun s' p' c' sc' e T' D' => ?_) (fun r' p' c' e T' => ?_) fun e => ?_
    · rw [e] at h; exact ih ⟨rfl, ⟨_, T'⟩, D'⟩ h k
    · rw [e] at h; exact ih ⟨rfl, ⟨_, T'⟩, D⟩ h k
    · rw [e] at h; cases h; exact ⟨trivial, fun p' c' T' => k _ ⟨rfl, ⟨_, T'⟩, D⟩ rfl⟩
theorem obeys_more {O m s r a} (h : obeys O m s r = some a) : ∀ k, obeys O (m + k) s r = some a := by
  induction m generalizing s r with
  | zero => cases h
  | succ m ih =>
    intro k; rw [show m + 1 + k = (m + k) + 1 by omega, obeys]; rw [obeys] at h
    split at h <;> simp only [*] at h ⊢ <;> first | exact ih h k | exact h
theorem obeys_one {O m n s r a b} (h : obeys O m s r = some a) (g : obeys O n s r = some b) : a = b := by
  have x := obeys_more h n; have y := obeys_more g m; rw [Nat.add_comm n m, x] at y; exact Option.some.inj y
/-- the same keys lead to the same state, however many records are allowed for each -/
theorem runs_one {O : Outside} : ∀ (ks ks' : List (UInt64 × Nat)) {n n' b a a'}, ks.map (·.1) = ks'.map (·.1) → runs O n b ks = some a → runs O n' b ks' = some a' → a = a' := by
  intro ks; induction ks with
  | nil => intro ks' n n' b a a' e h g; cases ks' with | nil => exact obeys_one h g | cons _ _ => cases e
  | cons x ks ih =>
    intro ks' n n' b a a' e h g; cases ks' with
    | nil => cases e
    | cons y ks' =>
      obtain ⟨k, m⟩ := x; obtain ⟨k', m'⟩ := y; rw [List.map_cons, List.map_cons, List.cons.injEq] at e; obtain ⟨e1, e2⟩ := e; simp only at e1; subst e1
      rw [runs] at h g; obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨c', g1, g2⟩ := Option.bind_eq_some_iff.1 g
      have := obeys_one h1 g1; subst this; exact ih ks' e2 h2 g2
theorem runs_last {O k m} (ks : List (UInt64 × Nat)) : ∀ {n b out}, runs O n b (ks ++ [(k, m)]) = some out → ∃ a, runs O n b ks = some a ∧ obeys O m (pressedKey a.1 k) a.2 = some out := by
  induction ks with
  | nil => intro n b out h; rw [List.nil_append, runs] at h; obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨a, h1, h2⟩
  | cons x ks ih =>
    obtain ⟨k', m'⟩ := x; intro n b out h; rw [List.cons_append, runs] at h; obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, g1, g2⟩ := ih h2; exact ⟨a, by rw [runs, h1]; exact g1, g2⟩
/-- the model after `j` keys -/
def Model (O : Outside) (w0 : Mem) (F : Firm) : Nat → State → List UInt8 → Prop
  | 0, s, r => s = ⟨w0, []⟩ ∧ r = begin1
  | j + 1, s, r => ∃ n ks a, runs O n (⟨w0, []⟩, begin1) ks = some a ∧ ks.map (·.1) = F.letters j ∧ s = pressedKey a.1 (F.letter j) ∧ r = a.2
theorem model_goes {O S devs w0} (R : Ours O) (B : Booted O S devs w0) (U : Suits S) {j : Nat} (hj : j < 2 ^ 44) {s r} (M : Model O w0 F j s r) : ∃ m out, obeys O m s r = some out ∧ Model O w0 F (j + 1) (pressedKey out.1 (F.letter j)) out.2 := by
  obtain ⟨n, ks, out, e, h⟩ := always_waits R B U (F.letters j) (by simp [Firm.letters]; exact hj)
  refine ⟨?_, out, ?_, n, ks, out, h, e, rfl, rfl⟩
  · cases j with
    | zero => exact n
    | succ j => exact (ks.getLast?.map (·.2)).getD 0
  · cases j with
    | zero => obtain ⟨rfl, rfl⟩ := M; cases ks with | nil => exact h | cons _ _ => cases e
    | succ j =>
      obtain ⟨n1, ks1, a, h1, e1, rfl, rfl⟩ := M
      have l : F.letters (j + 1) = F.letters j ++ [F.letter j] := by rw [Firm.letters, List.range_succ, List.map_append]; rfl
      rw [l] at e; obtain ⟨k0, k1, rfl, e2, e3⟩ := List.map_eq_append_iff.1 e
      obtain ⟨⟨k, m⟩, rfl⟩ : ∃ x, k1 = [x] := List.length_eq_one_iff.1 (by have := congrArg List.length e3; simpa using this)
      obtain ⟨a', g1, g2⟩ := runs_last k0 h
      have := runs_one _ _ (e1.trans e2.symm) h1 g1; subst this
      have : k = F.letter j := by simpa using e3
      subst this; simpa using g2
/-- from one wait to any later one -/
theorem waits_come {S : Display} {devs : List Device} {w0 : Mem} (A : F.Apart) (R : Ours (outside F P)) (B : Booted (outside F P) S devs w0) (U : Suits S) {n : Nat} (hn : n ≤ 2 ^ 44) (i : Nat) : ∀ {w s r}, w.seen.length + i = n → Head F P s r w → Model (outside F P) w0 F w.seen.length s r →
    Leads F P (fun _ => True) (fun w' => w'.seen.length = n) w := by
  induction i with
  | zero => intro w s r e _ _; exact .here e
  | succ i ih =>
    intro w s r e H M
    obtain ⟨m, out, h, M'⟩ := model_goes R B U (by omega) M
    exact next_wait A m H h fun w' H' l => ih (by omega) H' (by rw [l]; exact M')
end Asm
