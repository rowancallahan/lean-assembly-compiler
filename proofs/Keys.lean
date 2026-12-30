-- SPDX-License-Identifier: GPL-2.0-only
import Asked
/-! # From key to key: whenever `drive` wants a key, the picture on the screen is the one of the specification -/
namespace Base
open Volumes (Volume)
open Step (kind payload state big4 call reply program around arounds)
/-- `Rest` without the screen -/
def Left' (M : Machine) (cmd : UInt64) (w : Mem) (c : Cells) : Prop :=
  ((c 31).toNat = 1 + 15 * min 254 M.vols.length ∧ slice w HED (heads M.vols).length = heads M.vols ∧ ∀ k < min 254 M.vols.length, slice w (MAP + 16 * k) 16 = word (M.dev k) ++ word (M.ends k)) ∧ c 9 = cmd ∧ Stale cmd w
theorem rest_eq (L : Look) (M : Machine) (d) (cmd : UInt64) : Rest L M d cmd = fun w c => Kept' L d w c ∧ Left' M cmd w c := by
  funext w c; exact propext ⟨fun ⟨p, F, a, b⟩ => ⟨p, ⟨F.long, F.head, F.map⟩, a, b⟩, fun ⟨p, ⟨a, b, e⟩, h, i⟩ => ⟨p, ⟨p, a, b, e⟩, h, i⟩⟩
theorem left_aside {M : Machine} {cmd : UInt64} (hv : (heads M.vols).length ≤ 4000) : ∀ w c w' c', Aside w c w' c' → Left' M cmd w c → Left' M cmd w' c' := by
  intro w c w' c' ⟨h, hc⟩ ⟨⟨a, b, e⟩, h9, S⟩
  refine ⟨⟨by rw [hc 31 (by decide)]; exact a, ?_, fun k hk => ?_⟩, by rw [hc 9 (by decide)]; exact h9, S.stay fun j _ k _ => slice_congr fun i i1 _ => h i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, ST] at *; omega))⟩
  · rw [slice_congr (w := w) fun i i1 i2 => h i (by simp only [HED] at i1; omega) (.inr (by simp only [HED, CELLS] at *; omega)) (.inl (by simp only [HED, OLD] at *; omega))]; exact b
  · rw [slice_congr (w := w) fun i i1 i2 => h i (by simp only [MAP] at i1; omega) (.inr (by simp only [MAP, CELLS] at *; omega)) (.inl (by simp only [MAP, OLD] at *; omega))]; exact e k hk
/-- **`drive` waits for a key**, `step` has said `o`: every byte of the screen is right, and all is ready for the next event -/
structure Waiting (L : Look) (M : Machine) (cmd : UInt64) (o : List UInt8) (out : State × List UInt8) : Prop where
  ready : ∃ c x, out.2 = Drive.nxt x 8 0 0 [] ∧ Holds out.1.mem c ∧ Holding (Rest L M out.1.drawn cmd) (state o) out.1.mem c
  right : ∀ Y X, Y < L.high → X < L.wide → lit out.1.drawn Y X = some (L.full (payload o) Y X)
/-- **the wait comes**, and all is so there. Before it the number of the command, `cmd`, grows by at most `i`, and by at most `n` -/
def Waits (L : Look) (M : Machine) (cmd : UInt64) (i : Nat) (n : Int) (o : List UInt8) (out : Option (State × List UInt8)) : Prop :=
  ∃ w, out = some w ∧ ∃ cmd' : UInt64, cmd'.toNat ≤ cmd.toNat + i ∧ (cmd'.toNat : Int) ≤ cmd.toNat + n ∧ Waiting L M cmd' o w
/-- there is a number for each command: `i` of them come, or `n` records -/
def Numbers (cmd : UInt64) (i : Nat) (n : Int) (out : Option (State × List UInt8)) : Prop := cmd.toNat + i < 2 ^ 55 ∨ (out.isSome ∧ cmd.toNat + n < 2 ^ 55)
/-- from an answer of `step` to the next key. That it comes is a part of it -/
theorem until_key {O L M out} (E : On O L) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (i : Nat) : ∀ {n s c v o cmd}, (∀ j, Step.Takes (theDisk O M) (arounds (theDisk O M) j o)) → Answered (Rest L M s.drawn cmd) s c v o → Goes O n out s c v → Numbers cmd i n out →
    kind (arounds (theDisk O M) i o) = 0 → Grid L (payload (arounds (theDisk O M) i o)) → Waits L M cmd i n (arounds (theDisk O M) i o) out := by
  have now : ∀ {i n s c v o cmd}, Step.Takes (theDisk O M) o → Answered (Rest L M s.drawn cmd) s c v o → Goes O n out s c v → kind o = 0 → Grid L (payload o) → Waits L M cmd i n o out := by
    intro i n s c v o cmd W A hr hk G
    rw [rest_eq] at A
    obtain ⟨s', c', x, e, H, S, J⟩ := shown_ok E W R K (by rw [← rest_eq]; exact rest_calm K hv) (left_aside hv) A hr hk G
    rw [← rest_eq] at J; subst e; exact ⟨_, rfl, cmd, by omega, by have := hr.2.pos; omega, ⟨c', x, rfl, H, J⟩, S.right⟩
  induction i with
  | zero => intro n s c v o cmd W A hr _ hk G; exact now (W 0) A hr hk G
  | succ i ih =>
    intro n s c v o cmd W A hr hb hk G
    by_cases k0 : kind o = 0
    · rw [Step.arounds_zero _ _ _ k0] at hk G ⊢; exact now (W 0) A hr hk G
    rw [arounds] at hk G ⊢
    have ps : out.isSome → 0 < n := fun q => by cases out with | none => cases q | some o => exact hr.2.pos
    have c1 : cmd.toNat + 1 < 2 ^ 55 := by rcases hb with b | ⟨b, b'⟩; omega; have := ps b; omega
    have nx : ∃ cmd' : UInt64, cmd'.toNat ≤ cmd.toNat + 1 ∧ Then O (Rest L M s.drawn cmd') n out s.drawn (around (theDisk O M) o) := by
      by_cases k1 : kind o = 1
      · exact ⟨cmd + 1, by rw [UInt64.toNat_add, show UInt64.toNat 1 = 1 from rfl]; omega, file_ok K R T hv c1 A (W 0) (W 1).output hr k1⟩
      · exact ⟨cmd, by omega, goes_on R (rest_calm K hv) _ A (W 0) (W 1).output hr k0 k1⟩
    obtain ⟨cmd', le, m, hm, s', c', v', g, A', d'⟩ := nx
    rw [← d'] at A'
    obtain ⟨w, e, cmd2, l2, l3, X⟩ := ih (fun j => W (j + 1)) A' g (hb.imp (fun b => by omega) fun ⟨b, b'⟩ => ⟨b, by omega⟩) hk G
    exact ⟨w, e, cmd2, by omega, by omega, X⟩
/-! ## The keys -/
/-- what the base does when the key `k` comes: it goes to cell 3, and the records go on -/
def pressedKey (s : State) (k : UInt64) : State := { s with mem := write s.mem (CELLS + 24) (word k) }
/-- A session: at most `n` records until the first key is wanted; then each key, with at most so many records until the next one is wanted. None: the machine stops, or does not get that far. -/
def runs (O : Outside) (n : Nat) (b : State × List UInt8) : List (UInt64 × Nat) → Option (State × List UInt8)
  | [] => obeys O n b.1 b.2
  | (k, m) :: ks => (obeys O n b.1 b.2).bind fun a => runs O m (pressedKey a.1 k, a.2) ks
/-- all records of a session -/
def total (n : Nat) (ks : List (UInt64 × Nat)) : Nat := n + (ks.map (·.2)).sum
/-- the keys that count: the others change nothing -/
def events (ks : List UInt64) : List Event := (ks.filter fun k => k ≠ 0 ∧ k.toNat ≤ 255).map UInt64.toUInt8
/-- the key `k` comes at a wait. A key that counts nothing leads back to the same picture -/
theorem key_ok {O L M cmd o out out2 n} (E : On O L) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (W : Waiting L M cmd o out) (k : UInt64) (i : Nat) (hb : Numbers cmd i n out2) (hr : Comes O n (pressedKey out.1 k) out.2 out2) :
    if k ≠ 0 ∧ k.toNat ≤ 255 then 4 + 1 + (state o).length ≤ 1048576 → (∀ j, Step.Takes (theDisk O M) (arounds (theDisk O M) j (call [k.toUInt8] (state o)))) → kind (arounds (theDisk O M) i (call [k.toUInt8] (state o))) = 0 → Grid L (payload (arounds (theDisk O M) i (call [k.toUInt8] (state o)))) →
      Waits L M cmd i n (arounds (theDisk O M) i (call [k.toUInt8] (state o))) out2 else Waits L M cmd i n o out2 := by
  obtain ⟨⟨c, x, e, H, J⟩, V⟩ := W
  have wl := word_len k
  have H1 : Holds (pressedKey out.1 k).mem (set c 3 k) := H.set 3 k
  have J1 : Holding (Rest L M out.1.drawn cmd) (state o) (pressedKey out.1 k).mem (set c 3 k) := by
    have r := J.room
    have X : ∀ q, q < CELLS ∨ CELLS + 384 ≤ q → (pressedKey out.1 k).mem q = out.1.mem q := fun q h => write_off _ _ _ _ (by rw [wl]; omega)
    obtain ⟨-, F, h9, S⟩ := J.rest
    have F1 : Fixed L M out.1.drawn (pressedKey out.1 k).mem (set c 3 k) := F.same K hv (fun q hq => X q (by simp only [HED, FONT, CELLS] at *; omega)) fun q hq => set_other _ _ _ _ fun z => by rw [z] at hq; exact absurd hq (by decide)
    exact ⟨by rw [set_other _ _ _ _ (by decide)]; exact J.long, r, by rw [slice_congr (w := out.1.mem) fun q h1 _ => X q (by simp only [ST, CELLS] at *; omega)]; exact J.state, F1.pic, F1, by rw [set_other _ _ _ _ (by decide)]; exact h9,
      S.stay fun j _ q _ => slice_congr fun q h1 _ => X q (by simp only [CACHE, CELLS] at *; omega)⟩
  rw [e] at hr
  obtain ⟨m, hm, s2, g1, g2, g3⟩ := run_nxt R.drive H1 x 8 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
  have g3 : s2.drawn = out.1.drawn := g3
  obtain ⟨H2, g⟩ := g1
  have J2 : Holding (Rest L M s2.drawn cmd) (state o) s2.mem (set (set c 3 k) 4 8) := by
    rw [g3]; exact J1.stay (rest_calm K hv) (set_other _ _ _ _ (by decide)) (fun q _ hq => set_other _ _ _ _ fun z => hq (by rw [z]; decide)) fun q h1 h2 _ => g2.at q (by omega) h2
  rw [m_key _ _ (set_same ..), g_seen _ _ 3 (by decide), show UInt64.toNat 3 = 3 from rfl, set_other _ _ _ _ (show 3 ≠ 4 by decide), set_same] at g
  have c255 : (255 < k) = (255 < k.toNat) := by rw [lt64]; rfl
  by_cases ok : k ≠ 0 ∧ k.toNat ≤ 255
  · rw [if_pos ok]
    rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, c255]; exact fun z => z.elim ok.1 fun h => by omega)] at g
    intro st W hk G
    obtain ⟨m3, hm3, s3, c3, v3, g4, A, d3⟩ := tell_ok R (rest_calm K hv) k H2 J2 ⟨by simpa using st, (W 0).output⟩ (g_seen _ _ 7 (by decide)) g
    rw [← d3] at A
    obtain ⟨w, e, cmd', l1, l2, X⟩ := until_key E K R T hv i W A g4 (hb.imp (fun b => b) fun ⟨b, b'⟩ => ⟨b, by omega⟩) hk G
    exact ⟨w, e, cmd', l1, by omega, X⟩
  · rw [if_neg ok]
    rw [if_pos (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, c255]; by_cases z : k = 0; exact .inl z; exact .inr (Nat.lt_of_not_le fun h => ok ⟨z, h⟩)), Drive.key, nxt_app, rcd_eq, nil_app] at g
    have o := run_key g; subst o
    exact ⟨_, rfl, cmd, by omega, by have := hr.pos; omega, ⟨_, _, rfl, H2, J2⟩, by rw [g3]; exact V⟩
theorem events_cons (k : UInt64) (ks : List UInt64) : events (k :: ks) = events [k] ++ events ks := by unfold events; rw [← List.map_append, ← List.filter_append]; rfl
section
open Step (play pressed gridOf)
variable {O : Outside} {L : Look} {M : Machine} (E : On O L) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (s : Screen) (hc : s.cols = L.c.toNat) (hr : s.rows = L.r.toNat) (h1 : 45 ≤ L.c.toNat) (h3 : 6 ≤ L.r.toNat) {N : Nat} (hN : 1210 ≤ N)
include E K R T hv hc hr h1 h3 hN
/-- **one key**: the next wait comes, with the picture after this key too -/
theorem key_next {done : List Event} {cmd n a out} (W : Waiting L M cmd (play (theDisk O M) N L.c L.r done) a) (k : UInt64) (hb : Numbers cmd N n out) (h : Comes O n (pressedKey a.1 k) a.2 out) : Waits L M cmd N n (play (theDisk O M) N L.c L.r (done ++ events [k])) out := by
  have hz : s.rows * (2 * s.cols + 4) ≤ 60000 := by have := K.grid; rw [hc, hr]; unfold Look.row Look.cells at this; omega
  have LS := fun es => Step.loop_shows (theDisk O M) s L.c L.r hc hr h1 K.cols h3 hz es N hN
  have GR : ∀ es, Grid L (payload (play (theDisk O M) N L.c L.r es)) := fun es => by
    rw [(LS es).2]
    exact ⟨by rw [Step.grid_len, hr, hc]; rfl, Step.grid_letters s (by omega) _⟩
  have := key_ok E K R T hv W k N hb h
  by_cases ok : k ≠ 0 ∧ k.toNat ≤ 255
  · rw [if_pos ok] at this
    obtain ⟨t1, t2⟩ := Step.never_too_long (theDisk O M) s L.c L.r hc hr h1 K.cols h3 hz done k.toUInt8 hN
    have pe : play (theDisk O M) N L.c L.r (done ++ [k.toUInt8]) = arounds (theDisk O M) N (call [k.toUInt8] (state (play (theDisk O M) N L.c L.r done))) := by unfold Step.play; rw [List.foldl_append]; rfl
    rw [show events [k] = [k.toUInt8] by simp [events, ok]]
    rw [← pe] at this; exact this t1 t2 (LS _).1 (GR _)
  · rw [if_neg ok] at this
    rw [show events [k] = [] by simp [events, ok], List.append_nil]; exact this
/-- **all keys**: if the machine comes so far, the picture is the one of the session -/
theorem keys_ok {out2} (ks : List (UInt64 × Nat)) : ∀ {n : Nat} {b : State × List UInt8} {done : List Event} {cmd : UInt64},
    (∀ out, obeys O n b.1 b.2 = some out → ∃ cmd' : UInt64, cmd'.toNat ≤ cmd.toNat + n ∧ Waiting L M cmd' (play (theDisk O M) N L.c L.r done) out) → cmd.toNat + total n ks < 2 ^ 55 → runs O n b ks = some out2 →
    ∃ cmd', Waiting L M cmd' (play (theDisk O M) N L.c L.r (done ++ events (ks.map (·.1)))) out2 := by
  induction ks with
  | nil => intro n b done cmd hb _ h; obtain ⟨c, _, W⟩ := hb _ h; exact ⟨c, by simpa [events] using W⟩
  | cons k1 ks ih =>
    obtain ⟨k, m⟩ := k1
    intro n b done cmd hb hn h
    rw [runs] at h; obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c1, l1, W⟩ := hb a ha
    simp only [total, List.map_cons, List.sum_cons] at hn ih
    rw [List.map_cons, events_cons, ← List.append_assoc]
    refine ih (cmd := c1) (b := (pressedKey a.1 k, a.2)) (fun out ho => ?_) (by omega) h
    obtain ⟨w, e, c2, -, l2, X⟩ := key_next E K R T hv s hc hr h1 h3 hN W k (n := m) (out := some out) (.inr ⟨rfl, by omega⟩) ⟨m, rfl, ho⟩
    cases e; exact ⟨c2, by omega, X⟩
/-- **it goes on**: for all keys, one after the other, the next wait comes -/
theorem keys_go (ks : List UInt64) : ∀ {b : State × List UInt8} {done : List Event} {cmd : UInt64},
    (∀ n out, Comes O n b.1 b.2 out → ∃ w, out = some w ∧ ∃ cmd' : UInt64, cmd'.toNat ≤ cmd.toNat + N ∧ Waiting L M cmd' (play (theDisk O M) N L.c L.r done) w) → cmd.toNat + N * (ks.length + 1) < 2 ^ 55 →
    ∃ n ks' out, ks'.map (·.1) = ks ∧ runs O n b ks' = some out := by
  have first : ∀ {b : State × List UInt8} {Q : State × List UInt8 → Prop}, (∀ n out, Comes O n b.1 b.2 out → ∃ w, out = some w ∧ Q w) → ∃ n a, obeys O n b.1 b.2 = some a ∧ Q a := by
    intro b Q h
    by_cases q : ∃ n a, obeys O n b.1 b.2 = some a
    · obtain ⟨n, a, q⟩ := q; obtain ⟨w, e, X⟩ := h n (some a) ⟨n, rfl, q⟩; cases e; exact ⟨n, a, q, X⟩
    · obtain ⟨w, e, -⟩ := h 0 none fun n => Option.eq_none_iff_forall_ne_some.2 fun a z => q ⟨n, a, z⟩; cases e
  induction ks with
  | nil => intro b done cmd h _; obtain ⟨n, a, q, -⟩ := first h; exact ⟨n, [], a, rfl, q⟩
  | cons k ks ih =>
    intro b done cmd h hn
    obtain ⟨n, a, q, c1, l1, W⟩ := first h
    rw [List.length_cons, Nat.mul_succ] at hn
    obtain ⟨m, ks', out, e, g⟩ := ih (b := (pressedKey a.1 k, a.2)) (cmd := c1) (done := done ++ events [k]) (fun m out ho => by
      obtain ⟨w, e, c2, l2, -, X⟩ := key_next E K R T hv s hc hr h1 h3 hN W k (.inl (by rw [Nat.mul_succ] at hn; omega)) ho
      exact ⟨w, e, c2, l2, X⟩) (by omega)
    exact ⟨n, (k, m) :: ks', out, by rw [List.map_cons, e], by rw [runs, q]; exact g⟩
end
end Base
