-- SPDX-License-Identifier: GPL-2.0-only
import Search
/-! # `drive` looks at a path: which volume, which names, and what is there -/
namespace Base
open Volumes (Volume)
/-- what is at a path, as `drive` finds it; not for the list of the volumes. `c`: the work so far, `C`: the kept sectors -/
def lookAt (O : Outside) (M : Machine) (lim : UInt64) (path : Text) (c : UInt64) (C : Cache) : Found × UInt64 × Cache :=
  match Path.which M.vols path with
    | none => (.no, c, C)
    | some (v, dir, l) => searching O M lim v dir l l.length 0 c C
/-- `path` asks for the list of the volumes -/
def Lists (M : Machine) (path : Text) : Prop := path = txt "/" ∧ Volumes.alone M.vols = false
/-- in the middle of command `cmd`: what the start left, the state of `step`, and the kept sectors `C` -/
structure During (L : Look) (M : Machine) (d : List (Nat × Nat × List UInt8)) (st : List UInt8) (cmd lim : UInt64) (C : Cache) (w : Mem) (c : Cells) : Prop where
  fixed : Fixed L M d w c
  long : (c 7).toNat = st.length
  room : st.length ≤ 1048576
  state : slice w ST st.length = st
  nine : c 9 = cmd
  most : c 11 = lim
  rel : Rel M cmd C w
theorem Reads.during {L M d st cmd lim v C w c} (h : Reads L M d st cmd lim v C w c) : During L M d st cmd lim C w c := ⟨h.fixed, h.long, h.room, h.state, h.nine, h.most, h.rel⟩
/-- the cells that a look at a path leaves alone -/
def keep : List Nat := [5, 6, 7, 9, 11, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 41]
def PTH : Nat := 0x1310000
def Off (t : Nat) (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop :=
  (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < NAM ∨ HED ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → i < CACHE → i < t ∨ t + 1048576 ≤ i → w' i = w i) ∧ ∀ i ∈ keep, c' i = c i
theorem Off.trans {t a b c d e f} (h : Off t a b c d) (h' : Off t c d e f) : Off t a b e f := ⟨fun i h1 h2 h3 h4 h5 h6 h7 => (h'.1 i h1 h2 h3 h4 h5 h6 h7).trans (h.1 i h1 h2 h3 h4 h5 h6 h7), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem Past.off {t w c w' c'} (h : Past t w c w' c') : Off t w c w' c' := ⟨fun i h1 h2 _ h4 h5 h6 h7 => h.1 i h1 h2 h4 h5 h6 h7, fun i hi => h.2 i (by revert i; decide)⟩
theorem Off.quiet {t w c w' c'} (ht : Place t) (h : Off t w c w' c') : Quiet w c w' c' := by
  have a := ht.nums
  exact ⟨fun i hi => h.1 i (by simp only [HED, FONT] at hi; omega) (by simp only [HED, FONT, CELLS] at *; omega) (.inr (by simp only [HED, FONT] at *; omega)) (by simp only [HED, FONT, SEC] at *; omega) (by simp only [SEC, EV, QUE] at *; omega) (by simp only [SEC, EV, CACHE] at *; omega) (.inl (by simp only [SEC, EV] at *; omega)), fun i hi => h.2 i (by revert i; decide)⟩
theorem During.off {L M d st cmd lim C w c w' c' t} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (h : During L M d st cmd lim C w c) (W : Off t w c w' c') (e : ∀ i, CACHE ≤ i → i < CACHE + 4194304 → w' i = w i) : During L M d st cmd lim C w' c' := by
  have q := W.quiet ht; have hr := h.room
  refine ⟨h.fixed.stay K hv q, by rw [W.2 7 (by decide)]; exact h.long, h.room, ?_, by rw [W.2 9 (by decide)]; exact h.nine, by rw [W.2 11 (by decide)]; exact h.most, h.rel.stay e⟩
  rw [slice_congr (w := w) fun i i1 i2 => q.1 i (.inr (by simp only [ST, FONT, EV] at *; omega))]; exact h.state
/-- how a look at a path ends; `t`: where the answer goes, `mx`: how long it may be, `w`: what for, `pl`: the length of the path -/
def Looked (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (n : Int) (out : Option (State × List UInt8)) (t : Nat) (mx w pl : UInt64) (s : State) (c : Cells) (r : Found × UInt64 × Cache) : Prop :=
  ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ During L M s.drawn st cmd lim r.2.2 s2.mem c2 ∧ Off t s.mem c s2.mem c2 ∧ Sees x c2 ∧ c2 12 = pl ∧ c2 13 = mx ∧ c2 14 = UInt64.ofNat t ∧ c2 15 = w ∧ match r.1 with
    | .no => Comes O m s2 (Drive.fail x r.2.1 []) out
    | .big => (c2 10 = r.2.1 ∧ Drive.g x 10 = r.2.1) ∧ Comes O m s2 (Drive.big x []) out
    | .yes a => (c2 10 = r.2.1 ∧ Drive.g x 10 = r.2.1) ∧ if mx.toNat < a.length then Comes O m s2 (Drive.big x []) out else slice s2.mem t a.length = a ∧ Comes O m s2 (Drive.found x (UInt64.ofNat a.length) []) out
/-- the list of the volumes, for `/`: it is the answer to whatever was asked -/
def Listed (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (n : Int) (out : Option (State × List UInt8)) (t : Nat) (s : State) (c : Cells) (C : Cache) : Prop :=
  ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ During L M s.drawn st cmd lim C s2.mem c2 ∧ Off t s.mem c s2.mem c2 ∧ Sees x c2 ∧ (Volumes.list M.vols).length ≤ 2097151 ∧ slice s2.mem (OUT + 1) (Volumes.list M.vols).length = Volumes.list M.vols ∧
    Comes O m s2 (if Drive.g x 32 < UInt64.ofNat (Volumes.list M.vols).length then Drive.tell x 1 [] else Drive.came x (UInt64.ofNat (Volumes.list M.vols).length) (Drive.cp x (0x200000 + 1) (0x1500000 + 1) (UInt64.ofNat (Volumes.list M.vols).length) [])) out
theorem m_meant (c : Cells) (v : List UInt8) (h : c 4 = 10) : Drive.m (seen c v) = Drive.meant (seen c v) [] := by phase h
theorem m_mapped (c : Cells) (v : List UInt8) (h : c 4 = 11) : Drive.m (seen c v) = Drive.name (seen c v) 0 (Drive.ce (seen c v) 25 (Drive.g (seen c v) 48) (Drive.ce (seen c v) 24 (Drive.g (seen c v) 49) [])) := by phase h
/-- the volume and the names are known: its device is looked up, and the names are looked for -/
theorem mapped_ok {O L M st cmd lim v n out t l C} {s : State} {cA : Cells} {ca mx w pl N df : UInt64} {x : List UInt8} (dir : Bool) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (hvv : v < min 254 M.vols.length) (D : Volume) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none)
    (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (H : Holds s.mem cA) (Dr : During L M s.drawn st cmd lim C s.mem cA) (k3 : l.length < 256) (k4 : ∀ a ∈ l, a.length = 11) (h10 : cA 10 = ca) (h2 : cA 2 = 0) (h12 : cA 12 = pl) (h13 : cA 13 = mx) (h14 : cA 14 = UInt64.ofNat t) (h15 : cA 15 = w) (hmx : mx.toNat ≤ 1048576)
    (hN : N.toNat = l.length) (hdf : df = if dir then 1 else 0) (hn : slice s.mem (OUT + 3) (asking l).length = asking l)
    (hr : Comes O n s (Drive.nxt x 11 (0x1314000 + 16 * UInt64.ofNat v) 16 (Drive.cp x (0x200000 + 3) 0x1311000 (1 + 11 * N) (Drive.ce x 16 (UInt64.ofNat v) (Drive.ce x 17 df (Drive.ce x 19 N []))))) out) :
    Looked O L M st cmd lim n out t mx w pl s cA (searching O M lim v dir l l.length 0 ca C) := by
  have fl := flat_eleven l k4
  have asl : (asking l).length = 1 + 11 * l.length := by unfold asking; rw [List.length_cons, fl]; omega
  rw [asl] at hn
  rw [nxt_app, ce_0, ce_b, ce_b, cp_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have lO : low (0x200000 + 3) = OUT + 3 := rfl
  have lN : low 0x1311000 = NAM := rfl
  have m1 : (1 + 11 * N).toNat = 1 + 11 * l.length := by rw [UInt64.toNat_add, UInt64.toNat_mul, hN]; simp; omega
  have l1 : low (1 + 11 * N) = 1 + 11 * l.length := by rw [low_of _ (by omega), m1]
  have uv : (UInt64.ofNat v).toNat = v := by simp; omega
  have m2 : (0x1314000 + 16 * UInt64.ofNat v).toNat = MAP + 16 * v := by rw [UInt64.toNat_add, UInt64.toNat_mul, uv, show UInt64.toNat 0x1314000 = 20004864 by decide, show UInt64.toNat 16 = 16 from rfl]; simp only [MAP]; omega
  have wl := word_len
  have eg : effect O (s.mem, cA) [.ce 19 N, .ce 17 df, .ce 16 (UInt64.ofNat v), .cp (0x200000 + 3) 0x1311000 (1 + 11 * N)] = (write (write (write (write s.mem (CELLS + 152) (word N)) (CELLS + 136) (word df)) (CELLS + 128) (word (UInt64.ofNat v))) NAM (asking l), set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) := by
    show effect O (write (write (write s.mem (CELLS + 152) (word N)) (CELLS + 136) (word df)) (CELLS + 128) (word (UInt64.ofNat v)), set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) [.cp (0x200000 + 3) 0x1311000 (1 + 11 * N)] = _
    simp only [effect, Act.on, lO, lN, l1]
    rw [slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), hn]
  obtain ⟨m, hm, s2, q1, q3, q4⟩ := run_part (d := s.drawn) R [.ce 19 N, .ce 17 df, .ce 16 (UInt64.ofNat v), .cp (0x200000 + 3) 0x1311000 (1 + 11 * N)] H
    ⟨⟨by show UInt64.toNat 19 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 17 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 16 < 48; decide, trivial⟩, ⟨.inl (by rw [lN]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, lN, l1]; simp only [OUT, NAM, size] at *; omega⟩, trivial⟩ x 11 (0x1314000 + 16 * UInt64.ofNat v) 16 (by rw [m2, show UInt64.toNat 16 = 16 from rfl]; simp only [MAP, size]; omega) (by decide) (.inr (by rw [m2]; simp only [MAP]; omega)) (.inr (.inr (by rw [m2]; simp only [MAP, CELLS]; omega))) hr
  have q4 : s2.drawn = s.drawn := q4
  rw [eg] at q1 q3; dsimp only at q1 q3
  have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < NAM ∨ HED ≤ i → s2.mem i = s.mem i := fun i i1 i2 i3 => by
    rw [q3.at i (by omega) i2, write_off _ _ _ _ (by rw [asl]; simp only [NAM, HED] at *; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
  have vw : slice (write (write (write (write s.mem (CELLS + 152) (word N)) (CELLS + 136) (word df)) (CELLS + 128) (word (UInt64.ofNat v))) NAM (asking l)) (0x1314000 + 16 * UInt64.ofNat v).toNat (UInt64.toNat 16) = word (M.dev v) ++ word (M.ends v) ++ [] := by
    rw [m2, show UInt64.toNat 16 = 16 from rfl, List.append_nil, slice_other _ _ _ _ _ (.inr (by rw [asl]; simp only [MAP, NAM]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [MAP, CELLS]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [MAP, CELLS]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [MAP, CELLS]; omega))]
    exact Dr.fixed.map v hvv
  rw [vw] at q1
  obtain ⟨H2, g2⟩ := q1
  obtain ⟨e1, e2⟩ := g_view (set (set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) 4 11) (M.dev v) (M.ends v) []
  rw [m_mapped _ _ (set_same ..), e1, e2, name_app, ce_0, ce_b] at g2
  simp only [List.cons_append, nil_app'] at g2
  generalize hx2 : seen (set (set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) 4 11) (word (M.dev v) ++ word (M.ends v) ++ []) = x2 at *
  obtain ⟨H3, m3, hm3, g3⟩ := run_more (d := s2.drawn) R.short (.ce 24 (M.ends v)) [.ce 25 (M.dev v)] H2 ⟨⟨by show UInt64.toNat 24 < 48; decide, trivial⟩, ⟨⟨by show UInt64.toNat 25 < 48; decide, trivial⟩, trivial⟩⟩ g2
  generalize hcB : set (set (set (set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) 4 11) 24 (M.ends v)) 25 (M.dev v) = cB
  have eh : effect O (s2.mem, set (set (set (set cA 19 N) 17 df) 16 (UInt64.ofNat v)) 4 11) [.ce 24 (M.ends v), .ce 25 (M.dev v)] = (write (write s2.mem (CELLS + 192) (word (M.ends v))) (CELLS + 200) (word (M.dev v)), cB) := by rw [← hcB]; rfl
  rw [eh] at H3 g3; dsimp only at H3 g3
  have cc : ∀ j, j ∉ [4, 16, 17, 19, 24, 25] → cB j = cA j := fun j hj => by
    rw [← hcB, set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide)]
  have c16 : cB 16 = UInt64.ofNat v := by rw [← hcB]; simp [set]
  have c17 : cB 17 = df := by rw [← hcB]; simp [set]
  have c19 : cB 19 = N := by rw [← hcB]; simp [set]
  have c24 : cB 24 = M.ends v := by rw [← hcB]; simp [set]
  have c25 : cB 25 = M.dev v := by rw [← hcB]; simp [set]
  have X2 : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < NAM ∨ HED ≤ i → write (write s2.mem (CELLS + 192) (word (M.ends v))) (CELLS + 200) (word (M.dev v)) i = s.mem i := fun i i1 i2 i3 => by
    rw [write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), X i i1 i2 i3]
  have W : Off t s.mem cA (write (write s2.mem (CELLS + 192) (word (M.ends v))) (CELLS + 200) (word (M.dev v))) cB := ⟨fun i i1 i2 i3 _ _ _ _ => X2 i i1 i2 i3, fun i hi => cc i (by revert i; decide)⟩
  have D2 := Dr.off K hv ht W fun i i1 _ => X2 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, HED] at *; omega))
  have Rd : Reads L M s.drawn st cmd lim v C _ cB := ⟨D2.fixed, D2.long, D2.room, D2.state, D2.nine, D2.most, c16, c25, c24, D2.rel⟩
  have nm : slice (write (write s2.mem (CELLS + 192) (word (M.ends v))) (CELLS + 200) (word (M.dev v))) NAM (1 + 11 * l.length) = asking l := by
    rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [NAM, CELLS]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [NAM, CELLS]; omega))]
    have e : slice s2.mem NAM (1 + 11 * l.length) = slice (write (write (write (write s.mem (CELLS + 152) (word N)) (CELLS + 136) (word df)) (CELLS + 128) (word (UInt64.ofNat v))) NAM (asking l)) NAM (1 + 11 * l.length) :=
      slice_congr fun i i1 i2 => q3.at i (by simp only [NAM] at i1; omega) (.inr (by simp only [NAM, CELLS] at *; omega))
    rw [e]
    have := slice_write (write (write (write s.mem (CELLS + 152) (word N)) (CELLS + 136) (word df)) (CELLS + 128) (word (UInt64.ofNat v))) NAM (asking l); rw [asl] at this; exact this
  have tn := ht.nums
  have nt : (UInt64.ofNat t).toNat = t := by simp; omega
  have Sx : Sees x2 cB := by
    rw [← hx2, ← hcB]; intro j hj
    rw [set_other _ _ _ _ fun z => by rw [z] at hj; exact absurd hj (by decide), set_other _ _ _ _ fun z => by rw [z] at hj; exact absurd hj (by decide)]; exact g_seen _ _ j (by have : ∀ j ∈ eyes, j < 48 := (by decide); exact this _ hj)
  have g_seen10 : ∀ {y c' u}, seen (set (set (set (set c' 19 N) 17 df) 16 (UInt64.ofNat v)) 4 11) u = y → Drive.g y 10 = c' 10 := fun h => by
    rw [← h, g_seen _ _ 10 (by decide), show UInt64.toNat 10 = 10 from rfl]; simp [set]
  have En := names_ok (ca := ca) (n := m3) (t := t) (s := ⟨write (write s2.mem (CELLS + 192) (word (M.ends v))) (CELLS + 200) (word (M.dev v)), s.drawn⟩) dir K R T hv ht hvv D hD hrf hcmd l.length 0 (by omega) H3 Rd Sx ((cc 2 (by decide)).trans h2) ((g_seen10 hx2).trans h10)
    ⟨by rw [c19, hN], k3, k4, nm⟩ (by rw [cc 14 (by decide), h14, nt]) (by rw [cc 13 (by decide), h13]; exact hmx) (by rw [c17, hdf]) (by rw [← q4]; exact g3)
  obtain ⟨m4, hm4, s5, c5, x5, f1, f2, f3, f4, f5, f6⟩ := En
  refine ⟨m4, by omega, s5, c5, x5, f1, f2, f3.during, W.trans f4.off, f5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f4.2 12 (by decide), cc 12 (by decide), h12]
  · rw [f4.2 13 (by decide), cc 13 (by decide), h13]
  · rw [f4.2 14 (by decide), cc 14 (by decide), h14]
  · rw [f4.2 15 (by decide), cc 15 (by decide), h15]
  · rw [cc 13 (by decide), h13] at f6; exact f6
theorem tail_slice {w : Mem} {a b : List UInt8} {x : UInt8} {n : Nat} (h : slice w n a.length = a) (e : a = x :: b) : slice w (n + 1) b.length = b := by
  rw [e, List.length_cons, Nat.add_comm, slice_append] at h
  exact (List.append_inj (s₁ := slice w n 1) (s₂ := [x]) h (by rw [slice_len]; rfl)).2
theorem look_ok {O L M st cmd lim n s c x ca C out t} {path : Text} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (H : Holds s.mem c) (Dr : During L M s.drawn st cmd lim C s.mem c) (h10 : c 10 = ca)
    (g31 : Drive.g x 31 = c 31) (hp : path.length < 255) (hpt : slice s.mem PTH path.length = path) (w mx tt : UInt64) (htt : tt = UInt64.ofNat t) (hmx : mx.toNat ≤ 1048576) (hr : Comes O n s (Drive.look x (UInt64.ofNat path.length) w mx tt []) out) :
    (Lists M path ∧ Listed O L M st cmd lim n out t s c C) ∨ (¬Lists M path ∧ Looked O L M st cmd lim n out t mx w (UInt64.ofNat path.length) s c (lookAt O M lim path ca C)) := by
  have hl := heads_len M.vols T.sound
  have np : (UInt64.ofNat path.length).toNat = path.length := by simp; omega
  have qe : Path.question M.vols path = heads M.vols ++ path := rfl
  unfold Drive.look at hr
  rw [nxt_app, g31, oUT_eq, hED_eq, pTH_eq, ce_0, ce_b, ce_b, ce_b, ce_b, cp_b, cp_b, run_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have h31 : (c 31).toNat = (heads M.vols).length := by rw [Dr.fixed.long, hl]
  have ql : (Path.question M.vols path).length = (heads M.vols).length + path.length := by rw [qe, List.length_append]
  have l0 : low 0 = 0 := rfl
  have l11 : low 11 = 11 := rfl
  have lH : low 0x1312000 = HED := rfl
  have lP : low 0x1310000 = PTH := rfl
  have a1 : low (c 31) = (heads M.vols).length := by rw [low_of _ (by omega), h31]
  have a2 : low (UInt64.ofNat path.length) = path.length := by rw [low_of _ (by omega), np]
  have a3 : low (c 31 + UInt64.ofNat path.length) = (heads M.vols).length + path.length := by rw [low_of _ (by rw [UInt64.toNat_add]; omega), UInt64.toNat_add, h31, np]; omega
  generalize hw5 : write (write (write (write (write s.mem (CELLS + 16) (word 0)) (CELLS + 120) (word w)) (CELLS + 112) (word tt)) (CELLS + 104) (word mx)) (CELLS + 96) (word (UInt64.ofNat path.length)) = w5
  generalize hc5 : set (set (set (set (set c 2 0) 15 w) 14 tt) 13 mx) 12 (UInt64.ofNat path.length) = c5
  have wl := word_len
  have k5 : ∀ i, i < CELLS ∨ CELLS + 384 ≤ i → w5 i = s.mem i := fun i hi => by
    rw [← hw5, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
  have H5 : Holds w5 c5 := by rw [← hw5, ← hc5]; exact ((((H.set 2 0).set 15 w).set 14 tt).set 13 mx).set 12 _
  have e1 : slice w5 HED (heads M.vols).length = heads M.vols := by rw [slice_congr (w := s.mem) fun i i1 _ => k5 i (.inr (by simp only [HED, CELLS] at *; omega))]; exact Dr.fixed.head
  have e2 : slice (write w5 0 (heads M.vols)) PTH path.length = path := by rw [slice_other _ _ _ _ _ (.inr (by simp only [PTH]; omega)), slice_congr (w := s.mem) fun i i1 _ => k5 i (.inr (by simp only [PTH, CELLS] at *; omega))]; exact hpt
  have e3 : slice (write (write w5 0 (heads M.vols)) (heads M.vols).length path) 0 ((heads M.vols).length + path.length) = Path.question M.vols path := by
    rw [slice_append, Nat.zero_add, slice_write, slice_other _ _ _ _ _ (.inl (by omega)), slice_write, qe]
  have ef : effect O (s.mem, c) [.ce 2 0, .ce 15 w, .ce 14 tt, .ce 13 mx, .ce 12 (UInt64.ofNat path.length), .cp 0x1312000 0 (c 31), .cp 0x1310000 (c 31) (UInt64.ofNat path.length), .prog 11 (c 31 + UInt64.ofNat path.length)] =
      (after (write (write w5 0 (heads M.vols)) (heads M.vols).length path) (O.program 11 (Path.question M.vols path)), ran c5 (O.program 11 (Path.question M.vols path))) := by
    show effect O (write (write (write (write (write s.mem (CELLS + 16) (word 0)) (CELLS + 120) (word w)) (CELLS + 112) (word tt)) (CELLS + 104) (word mx)) (CELLS + 96) (word (UInt64.ofNat path.length)),
      set (set (set (set (set c 2 0) 15 w) 14 tt) 13 mx) 12 (UInt64.ofNat path.length)) [.cp 0x1312000 0 (c 31), .cp 0x1310000 (c 31) (UInt64.ofNat path.length), .prog 11 (c 31 + UInt64.ofNat path.length)] = _
    rw [hw5, hc5]; simp only [effect, Act.on, l0, l11, lH, lP, a1, a2, a3, e1, e2, e3]
  obtain ⟨m, hm, s1, r1, r3, r4⟩ := run_part (d := s.drawn) R [.ce 2 0, .ce 15 w, .ce 14 tt, .ce 13 mx, .ce 12 (UInt64.ofNat path.length), .cp 0x1312000 0 (c 31), .cp 0x1310000 (c 31) (UInt64.ofNat path.length), .prog 11 (c 31 + UInt64.ofNat path.length)] H
    ⟨⟨by show UInt64.toNat 2 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 15 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 14 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 13 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 12 < 48; decide, trivial⟩, ⟨.inr (by rw [l0, a1]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lH, l0, a1]; simp only [HED, size] at *; omega⟩, ⟨.inr (by rw [a1, a2]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lP, a1, a2]; simp only [PTH, size] at *; omega⟩, ⟨by show low 11 ≠ 15 ∧ low 11 < MANY; rw [l11]; decide, by show low _ ≤ _; rw [a3]; omega⟩, trivial⟩
    x 10 0x200000 8 (by decide) (by decide) (.inr (by decide)) (.inr (.inl (by decide))) hr
  have r4 : s1.drawn = s.drawn := r4
  rw [ef] at r1 r3; dsimp only at r1 r3
  have sh := R.short 11 (Path.question M.vols path)
  have never := R.path' (Path.question M.vols path) (by have := congrArg List.length qe; rw [List.length_append] at this; omega)
  have pr := R.path (Path.question M.vols path)
  rw [Path.m_eq M.vols T.few T.sound path hp, Path.which_eq] at pr
  obtain ⟨-, b2, b3⟩ := after_holds ((H5.other 0 (heads M.vols) (.inr (by simp only [CELLS]; omega))).other (heads M.vols).length path (.inr (by simp only [CELLS]; omega))) (O.program 11 (Path.question M.vols path)) sh
  have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by
    rw [r3.at i (by omega) i2, b2.at i i1 i2, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega), k5 i i2]
  unfold Lists lookAt
  generalize O.program 11 (Path.question M.vols path) = res at *
  have rc : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → set (ran c5 res) 4 10 j = c5 j := fun j j0 j1 j4 => by
    rw [set_other _ _ _ _ j4]; cases res <;> (rw [ran, set_other _ _ _ _ j1, set_other _ _ _ _ j0])
  have c5e : ∀ j, j ∉ [2, 12, 13, 14, 15] → c5 j = c j := fun j hj => by
    rw [← hc5, set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide)]
  have W : Off t s.mem c s1.mem (set (ran c5 res) 4 10) := ⟨fun i i1 i2 _ _ _ _ _ => X i i1 i2, fun i hi => (rc i (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide))).trans (c5e i (by revert i; decide))⟩
  have D1 : During L M s.drawn st cmd lim C s1.mem (set (ran c5 res) 4 10) := Dr.off K hv ht W fun i i1 _ => X i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega))
  have v12 : c5 12 = UInt64.ofNat path.length ∧ c5 13 = mx ∧ c5 14 = tt ∧ c5 15 = w ∧ c5 2 = 0 := by rw [← hc5]; simp [set]
  generalize hvw : slice (after (write (write w5 0 (heads M.vols)) (heads M.vols).length path) res) (UInt64.toNat 0x200000) (UInt64.toNat 8) = vw at r1
  obtain ⟨H1, g1⟩ := r1
  rw [m_meant _ _ (set_same ..)] at g1; unfold Drive.meant at g1; dsimp only at g1
  have ten : set (ran c5 res) 4 10 10 = ca := by rw [rc 10 (by decide) (by decide) (by decide), c5e 10 (by decide), h10]
  have nothing : Comes O m s1 (Drive.fail (seen (set (ran c5 res) 4 10) vw) ca []) out → Looked O L M st cmd lim n out t mx w (UInt64.ofNat path.length) s c (.no, ca, C) := fun h =>
    ⟨m, hm, s1, _, _, r4, H1, D1, W, sees _ _ vw fun _ _ => rfl, by rw [rc 12 (by decide) (by decide) (by decide)]; exact v12.1, by rw [rc 13 (by decide) (by decide) (by decide)]; exact v12.2.1, by rw [rc 14 (by decide) (by decide) (by decide), v12.2.2.1]; exact htt, by rw [rc 15 (by decide) (by decide) (by decide)]; exact v12.2.2.2.1, h⟩
  rw [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 10 (by decide), show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, ten, rd_view _ vw 384 0 rfl, set_other _ _ _ _ (show 0 ≠ 4 by decide), set_other _ _ _ _ (show 1 ≠ 4 by decide)] at g1
  cases res with
  | none => exact absurd rfl never
  | some a =>
    have ae := pr a rfl; have al := sh a rfl; have ao := b3 a rfl
    have an : (UInt64.ofNat a.length).toNat = a.length := by simp; omega
    have byte : ∀ i < 8, i < a.length → vw.getD i 0 = a.getD i 0 := fun i i1 i2 => by
      rw [← hvw, show UInt64.toNat 0x200000 = OUT from rfl, show UInt64.toNat 8 = 8 from rfl, slice_get _ _ _ _ i1, ← slice_get (after (write (write w5 0 (heads M.vols)) (heads M.vols).length path) (some a)) OUT a.length i i2, ao]
    have oa : slice s1.mem OUT a.length = a := by rw [g3' r3 a.length al]; exact ao
    simp only [ran, set_same, set_other _ 1 0 _ (show 0 ≠ 1 by decide)] at g1
    rw [show set (set c5 0 0) 1 (UInt64.ofNat a.length) = ran c5 (some a) from rfl] at g1
    by_cases ls : path = txt "/" ∧ Volumes.alone M.vols = false
    · left; rw [if_pos ls] at ae
      have a0 : a.getD 0 0 = 2 := by rw [ae]; rfl
      have ll : a.length = (Volumes.list M.vols).length + 1 := by rw [ae]; rfl
      have n1 : UInt64.ofNat a.length - 1 = UInt64.ofNat (Volumes.list M.vols).length := by rw [ll]; simp
      rw [byte 0 (by decide) (by omega), a0, n1, oUT_eq, eVE_eq, if_neg (by decide), if_pos (by decide)] at g1
      exact ⟨ls, m, hm, s1, _, _, r4, H1, D1, W, sees _ _ vw fun _ _ => rfl, by omega, tail_slice oa ae, g1⟩
    · right; rw [if_neg ls] at ae
      refine ⟨ls, ?_⟩
      cases wh : Path.which M.vols path with
      | none =>
        rw [wh] at ae; have ae : a = [0] := ae
        rw [byte 0 (by decide) (by rw [ae]; decide), show a.getD 0 0 = 0 by rw [ae]; rfl, if_pos (by decide)] at g1
        dsimp only
        exact nothing g1
      | some z =>
        obtain ⟨v, dir, l⟩ := z
        have hm' : Volumes.meaning M.vols.length path = some (v, dir, l) ∧ (M.vols[v]?.bind Volumes.refused).isNone := by
          have := wh; rw [← Path.which_eq] at this; exact Option.filter_eq_some_iff.1 this
        obtain ⟨k1, k9, k2, k3, k4⟩ := Path.meaning_ok _ path hp hm'.1
        have hD := List.getElem?_eq_getElem k1
        have hrf : Volumes.refused M.vols[v] = none := by have := hm'.2; rw [hD] at this; simpa using this
        rw [wh] at ae; have ae : a = 1 :: v.toUInt8 :: (if dir then 1 else 0) :: asking l := ae
        have fl := flat_eleven l k4
        have asl : (asking l).length = 1 + 11 * l.length := by unfold asking; rw [List.length_cons, fl]; omega
        have ll : a.length = 3 + (asking l).length := by rw [ae]; simp; omega
        have u8 : ∀ i, i < 256 → (i.toUInt8.toUInt64).toNat = i := fun i hi => by rw [UInt8.toNat_toUInt64]; exact Nat.mod_eq_of_lt hi
        rw [rd_view _ vw 385 1 rfl, rd_view _ vw 386 2 rfl, rd_view _ vw 387 3 rfl, byte 0 (by decide) (by omega), byte 1 (by decide) (by omega), byte 2 (by decide) (by omega), byte 3 (by decide) (by omega),
          show a.getD 0 0 = 1 by rw [ae]; rfl, show a.getD 1 0 = v.toUInt8 by rw [ae]; rfl, show a.getD 2 0 = (if dir then 1 else 0) by rw [ae]; rfl, show a.getD 3 0 = l.length.toUInt8 by rw [ae]; rfl, if_neg (by decide), if_neg (by decide)] at g1
        have uv := u8 v (by omega); have uc := u8 l.length k3
        generalize hV : (v.toUInt8).toUInt64 = V at *; generalize hN : (l.length.toUInt8).toUInt64 = N at *
        have hV : V = UInt64.ofNat v := UInt64.toNat_inj.1 (by rw [uv]; simp; omega)
        have h1 : slice s1.mem (OUT + 1) (v.toUInt8 :: (if dir then 1 else 0) :: asking l).length = v.toUInt8 :: (if dir then 1 else 0) :: asking l := tail_slice oa ae
        have h2 : slice s1.mem (OUT + 1 + 1) ((if dir then 1 else 0) :: asking l).length = (if dir then 1 else 0) :: asking l := tail_slice h1 rfl
        have h3 : slice s1.mem (OUT + 1 + 1 + 1) (asking l).length = asking l := tail_slice h2 rfl
        rw [oUT_eq, nAM_eq, mAP_eq, hV] at g1
        have MO := mapped_ok (n := m) (ca := ca) (mx := mx) (w := w) (pl := UInt64.ofNat path.length) dir K R T hv ht (by omega) M.vols[v] hD hrf hcmd H1 (by rw [r4]; exact D1) k3 k4 ten
          (by rw [rc 2 (by decide) (by decide) (by decide)]; exact v12.2.2.2.2) (by rw [rc 12 (by decide) (by decide) (by decide)]; exact v12.1) (by rw [rc 13 (by decide) (by decide) (by decide)]; exact v12.2.1) (by rw [rc 14 (by decide) (by decide) (by decide), v12.2.2.1]; exact htt) (by rw [rc 15 (by decide) (by decide) (by decide)]; exact v12.2.2.2.1) hmx uc (by cases dir <;> rfl) h3 g1
        obtain ⟨m4, hm4, s5, c5', x5, f1, f2, f3, f4, f5⟩ := MO
        rw [r4] at f1 f3
        exact ⟨m4, by omega, s5, c5', x5, f1, f2, f3, W.trans f4, f5⟩
end Base
