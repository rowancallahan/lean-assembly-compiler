-- SPDX-License-Identifier: GPL-2.0-only
import Drawing
import Whole
/-! # The loop of the base, turn after turn: at each wait for a key the screen is the right one -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs}
/-- the world of the model: these programs, these devices -/
def outside (F : Firm) (P : Progs) : Outside := ⟨P.sem, F.read⟩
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
/-- **one turn of the loop**, after its first instruction -/
theorem turn {S : Display} {devs : List Device} {w0 : Mem} (A : F.Apart) (R : Ours (outside F P)) (B : Booted (outside F P) S devs w0) (e1 : S.high = F.high) (e2 : S.step = F.step) {N : Nat} (hN : N + 1 < 2 ^ 55) {w : World} (L : Live F P w0 N w)
    (V : Right F S (theDisk (outside F P) (machine (outside F P) devs)) w.seen) :
    Leads F P (Right F S (theDisk (outside F P) (machine (outside F P) devs))) (fun w' => (Live F P w0 (N + 1) w' ∨ w'.code = behind 215) ∧ Right F S (theDisk (outside F P) (machine (outside F P) devs)) w'.seen) ⟨turnCode, w.cpu.set 11 (UInt64.ofNat Code.V), w.screen, w.seen⟩ := by
  generalize hd : theDisk (outside F P) (machine (outside F P) devs) = disk at *
  obtain ⟨code, c, sc, t⟩ := w; obtain ⟨hc, s, r, p, T, D, K⟩ := L; simp only at hc T D K V; subst hc
  have hs : ∀ c, Voice F c.mem → Leads F P (Right F S disk) (fun w' => (Live F P w0 (N + 1) w' ∨ w'.code = behind 215) ∧ Right F S disk w'.seen) ⟨behind stop, c, sc, t⟩ := fun c h => dead A h fun c s => ⟨.inr rfl, V⟩
  refine decode T hs fun c ln G => ?_
  have k9 := reg_is G.k
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q1 q2 q3 q4 q5 => ?_⟩
  all_goals simp only [ne_eq, k9, UInt64.reduceToNat] at *
  · refine copy_ok G hs fun c' h1 h2 T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.go fun m => obeys_go ?_⟩, V⟩
    unfold obey; dsimp only; rw [if_pos q, if_pos ⟨h1, h2⟩]
  · refine poke_ok G hs fun c' h1 T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.go fun m => obeys_go ?_⟩, V⟩
    unfold obey; dsimp only; rw [if_neg (by omega), if_pos q, if_pos h1]
  · refine run_ok G hs (fun n15 h1 c' T' => .here ⟨.inl ⟨rfl, _, _, _, T', ?_, K.go fun m => obeys_go ?_⟩, V⟩) (fun e15 h1 l c' e nl T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.go fun m => ?_⟩, V⟩)
    · split <;> exact D
    · unfold obey; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos q, if_pos h1, if_neg n15]; show (match P.sem _ _ with | none => _ | some l => _) = _; split <;> simp only [*]
    · rw [obeys, (show obey (outside F P) s (r.take 16) = (.again s l) by unfold obey; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos q, if_pos h1, if_pos e15]; show (match P.sem _ _ with | some (x :: l) => _ | _ => _) = _; rw [e]; cases l with | nil => exact absurd rfl nl | cons x l => rfl)]
  · refine load_ok A G hs fun h1 c' T' => .here ⟨.inl ⟨rfl, _, _, _, T', ?_, K.go fun m => obeys_go ?_⟩, V⟩
    · split <;> exact D
    · unfold obey; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos q, if_pos h1]; show (match F.read _ _ _ with | none => _ | some l => _) = _; split <;> simp only [*]
  · have e : obeys (outside F P) 1 s r = some (s, r.drop 16) := by rw [obeys, (show obey (outside F P) s (r.take 16) = (.key s) by unfold obey; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos q])]
    have g : Right F S disk (sc :: t) := by
      refine ⟨fun Y X hY hX => ?_, V⟩
      obtain ⟨n, ks, h1, h2, h3⟩ := K 1 _ e
      have := whole R B ks (by omega) h1 Y X (by rw [e1]; exact hY) (by rw [e2]; exact hX)
      rw [hd, h3] at this; exact D Y X _ hY hX this
    exact key_ok A G.at' G.own g fun c' T' => .here ⟨.inl ⟨rfl, _, _, _, T', D, K.key e⟩, g⟩
  · refine draw_ok A G hs D fun h1 h2 c' sc' T' D' => .here ⟨.inl ⟨rfl, _, _, _, T', D', K.go fun m => obeys_go ?_⟩, V⟩
    unfold obey; dsimp only; rw [if_neg q1, if_neg q2, if_neg q3, if_neg q4, if_neg q5, if_pos ⟨h1, h2⟩]
end Asm
