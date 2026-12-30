-- SPDX-License-Identifier: GPL-2.0-only
import NanoMarks
/-! # nano = Lean, 17: the walk through the whole tree, cluster by cluster -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
theorem Kin.perm {a b : List Nat} (p : a.Perm b) : ∀ {k l}, Kin D V a k l → ∃ k' l', Kin D V b k' l' ∧ l'.Perm l := by
  induction p with
  | nil => intro k l K; exact ⟨k, l, K, .refl _⟩
  | cons c _ ih =>
    intro k l K; cases K with
    | cons h1 h2 h3 h4 h5 => obtain ⟨k', l', K', q⟩ := ih h5; exact ⟨_, _, .cons h1 h2 h3 h4 K', q.append_left _⟩
  | swap c d l0 =>
    intro k l K; cases K with
    | cons h1 h2 h3 h4 h5 => cases h5 with
      | cons g1 g2 g3 g4 g5 => exact ⟨_, _, .cons g1 g2 g3 g4 (.cons h1 h2 h3 h4 g5), by rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega⟩
  | trans _ _ i j => intro k l K; obtain ⟨_, _, K1, q1⟩ := i K; obtain ⟨_, _, K2, q2⟩ := j K1; exact ⟨_, _, K2, q2.trans q1⟩
/-! ## Chains that are not read to their end yet -/
/-- from `c` on come these clusters, and then `z` -/
def Pre (D : Disk) (V : Vol) : Nat → List Nat → Nat → Prop
  | c, [], z => z = c
  | c, d :: l, z => d = c ∧ ok V c ∧ Pre D V (Fat.after D V c) l z
theorem Pre.next : ∀ {m : List Nat} {c z}, Pre D V c m z → ok V z → Pre D V c (m ++ [z]) (Fat.after D V z)
  | [], c, z, h, o => by cases h; exact ⟨rfl, o, rfl⟩
  | d :: m, c, z, h, o => ⟨h.1, h.2.1, Pre.next h.2.2 o⟩
theorem Pre.run (tp : V.top ≤ 65536) : ∀ {m : List Nat} {c z k}, Pre D V c m z → m ≠ [] → 0x0FFFFFF8 ≤ z → m.length ≤ k → run D V k c = some m
  | [], _, _, _, _, h, _, _ => absurd rfl h
  | [d], c, z, k, h, _, e, l => by
    obtain ⟨rfl, o, r⟩ := h; obtain ⟨k, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by simp at l; omega⟩
    have r : z = Fat.after D V d := r
    unfold Files.run; rw [if_pos o, if_pos (by omega)]
  | d :: d' :: m, c, z, k, h, _, e, l => by
    obtain ⟨rfl, o, r⟩ := h; obtain ⟨k, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by simp at l; omega⟩
    have o' := r.2.1.2
    unfold Files.run; rw [if_pos o, if_neg (by omega), Pre.run tp r (by simp) e (by simp at l ⊢; omega)]; rfl
/-- a directory whose clusters are all known -/
def Whole (D : Disk) (V : Vol) (m : List Nat) : Prop := run D V 4096 (m.headD 0) = some m
/-! ## The state of the walk -/
/-- the directory that is looked at: the clusters that were looked at, those that will be, and the clusters of its files so far -/
structure Desk where (P T : List Nat) (fs : List (List Nat))
/-- its directories so far -/
def Desk.subs (D : Disk) (V : Vol) (f : Desk) : List Nat := Files.subs ((ends D V f.P).filter counts)
def heads (l : List (List Nat)) : List Nat := l.map fun g => g.headD 0
def used : Option Desk → List Nat | none => [] | some f => f.P ++ f.T ++ f.fs.flatten
def found (D : Disk) (V : Vol) : Option Desk → List Nat | none => [] | some f => f.subs D V
def begun : Option Desk → List Nat | none => [] | some f => [(f.P ++ f.T).headD 0]
def waits : Option Desk → List Nat | none => [] | some f => f.T
def dirs (o : Option Desk) (G : List (List Nat)) : List (List Nat) := (match o with | none => [] | some f => [f.P ++ f.T]) ++ G
/-- the clusters of a new directory in the list: its first one has the mark 2^31 -/
def flagged : List Nat → List Nat | [] => [] | c :: t => (c + 2 ^ 31) :: t
/-- **The walk**: `L` the clusters of finished directories and their files; `o` the one that is looked at; `G` those that were begun behind it; `Z` directories that wait; `Q` what the finished ones still owe -/
structure Walk (D : Disk) (V : Vol) (b : Buf) (L : List Nat) (o : Option Desk) (G : List (List Nat)) (Z Q : List Nat) : Prop where
  marks : Marks V b fun d => if d ∈ L ++ used o ++ G.flatten then 1 else if d ∈ Z then 2 else 0
  top : nb b 9 = V.top
  per : nb b 4 = V.per
  once : (L ++ used o ++ G.flatten ++ Z).Nodup
  okay : ∀ c ∈ L ++ used o ++ G.flatten ++ Z, ok V c
  owed : (Q ++ found D V o).Perm (heads G ++ Z)
  kin : ∀ k' l', Kin D V (begun o ++ Q) k' l' → ∃ k l, Kin D V [V.root] k l ∧ l.Perm (L ++ l')
  low : ∀ c ∈ Z, nb b 43 ≤ c
  full : ∀ g ∈ G, g ≠ []
  front : ∀ f, o = some f → f.P ++ f.T ≠ [] ∧ ((ends D V f.P).filter counts).mapM (own D V) = some f.fs ∧ nb b 13 = if ((places V f.P).map (row D)).all live then 0 else 1
  chain : (dirs o G = [] ∧ nb b 12 = 0) ∨ ∃ A m, dirs o G = A ++ [m] ∧ (∀ a ∈ A, Whole D V a) ∧ ((nb b 12 = 0 ∧ Whole D V m) ∨ (nb b 12 ≠ 0 ∧ Pre D V (m.headD 0) m (nb b 12 - 1) ∧ m.length = nb b 14 ∧ nb b 14 ≤ 4096))
  small : nb b 12 ≤ 2 ^ 28 ∧ nb b 14 ≤ 4096 ∧ nb b 43 ≤ 65536 ∧ nb b 13 ≤ 1
theorem nodup_of (a b : List Nat) (h : ∀ c, a.count c = b.count c) (s : b.Nodup) : a.Nodup := (List.perm_iff_count.2 h).nodup_iff.2 s
/-- a directory is finished -/
theorem Walk.finish {b : Buf} {L G Z Q} {f : Desk} (W : Walk D V b L (some f) G Z Q) (T : f.T = []) (w : Whole D V f.P) (e : G ≠ [] ∨ nb b 12 = 0) :
    Walk D V b (L ++ f.P ++ f.fs.flatten) none G Z (Q ++ f.subs D V) := by
  obtain ⟨ne, fl, e13⟩ := W.front f rfl
  have us : used (some f) = f.P ++ f.fs.flatten := by show f.P ++ f.T ++ _ = _; rw [T, List.append_nil]
  have eq : L ++ f.P ++ f.fs.flatten ++ used none = L ++ used (some f) := by rw [us]; simp [used]
  refine ⟨by rw [eq]; exact W.marks, W.top, W.per, by rw [eq]; exact W.once, by rw [eq]; exact W.okay, by have := W.owed; unfold found at this ⊢; rw [List.append_nil]; exact this, fun k' l' K => ?_, W.low, W.full, nofun, ?_, W.small⟩
  · rw [show begun none = [] from rfl, List.nil_append] at K
    obtain ⟨ka, la, kb, lb, Ka, Kb, rfl, rfl⟩ := Kin.split Q K
    have := Kin.cons w (all_rows _ _ _ w) fl Kb Ka
    obtain ⟨k, l, K', p⟩ := W.kin _ _ (show Kin D V (begun (some f) ++ Q) _ _ by show Kin D V ([(f.P ++ f.T).headD 0] ++ Q) _ _; rw [T, List.append_nil]; exact this)
    exact ⟨k, l, K', p.trans (by rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega)⟩
  · have d : dirs (some f) G = f.P :: G := by show [f.P ++ f.T] ++ G = _; rw [T, List.append_nil]; rfl
    have d' : dirs none G = G := by simp [dirs]
    rw [d']; rcases W.chain with ⟨a, _⟩ | ⟨A, m, a1, a2, a3⟩
    · rw [d] at a; cases a
    · rw [d] at a1; cases A with
      | nil => injection a1 with b1 b2; subst b2; subst b1; left; refine ⟨rfl, ?_⟩
               exact e.resolve_left fun h => h rfl
      | cons c A => injection a1 with b1 b2; exact .inr ⟨A, m, b2, fun a h => a2 a (by simp [h]), a3⟩
/-- the next directory comes to the desk -/
theorem Walk.start {b : Buf} {L Z Q} {g : List Nat} {G} (W : Walk D V b L none (g :: G) Z Q) : Walk D V (bset b 13 0) L (some ⟨[], g, []⟩) G Z (heads G ++ Z) := by
  have ne : g ≠ [] := W.full g (by simp)
  obtain ⟨K1, E1, e13⟩ := W.marks.num (i := 13) (by decide) 0
  have k : ∀ i < 64, i ≠ 13 → nb (bset b 13 0) i = nb b i := fun i hi h => E1.2 i hi (by simpa using h)
  have us : used (some ⟨[], g, []⟩) = g := by simp [used]
  have cnt : ∀ c, (L ++ used (some ⟨[], g, []⟩) ++ G.flatten ++ Z).count c = (L ++ used none ++ (g :: G).flatten ++ Z).count c := fun c => by rw [us]; simp only [used, List.flatten_cons, List.count_append, List.count_nil]; omega
  have mem : ∀ c, c ∈ L ++ used (some ⟨[], g, []⟩) ++ G.flatten ↔ c ∈ L ++ used none ++ (g :: G).flatten := fun c => by rw [us]; simp [used, List.flatten_cons, or_assoc]
  refine ⟨?_, by rw [k 9 (by decide) (by decide)]; exact W.top, by rw [k 4 (by decide) (by decide)]; exact W.per, nodup_of _ _ cnt W.once, fun c m => W.okay c ((List.perm_iff_count.2 cnt).mem_iff.1 m), ?_, fun k' l' K => ?_, by rw [k 43 (by decide) (by decide)]; exact W.low, fun h m => W.full h (by simp [m]), fun f h => ?_, ?_, ?_⟩
  · simp only [mem]; exact K1
  · have : found D V (some ⟨[], g, []⟩) = [] := by simp [found, Desk.subs, ends, Files.places, subs]
    rw [this, List.append_nil]
  · have o := W.owed; rw [show found D V none = [] from rfl, List.append_nil] at o
    obtain ⟨k1, l1, K1, p1⟩ := Kin.perm (b := Q) (by refine List.Perm.trans ?_ o.symm; simp [begun, heads]) K
    obtain ⟨k2, l2, K2, p2⟩ := W.kin k1 l1 K1
    exact ⟨k2, l2, K2, p2.trans (p1.append_left L)⟩
  · injection h with h; subst h; exact ⟨by simpa using ne, by simp [ends, Files.places], by simp [Files.places]; exact e13⟩
  · rw [k 12 (by decide) (by decide), k 14 (by decide) (by decide)]; have : dirs (some ⟨[], g, []⟩) G = dirs none (g :: G) := by simp [dirs]
    rw [this]; exact W.chain
  · rw [k 12 (by decide) (by decide), k 14 (by decide) (by decide), k 43 (by decide) (by decide)]; exact ⟨W.small.1, W.small.2.1, W.small.2.2.1, by have : nb (bset b 13 0) 13 = 0 := e13; omega⟩
theorem ends_append (P : List Nat) (c : Nat) : ends D V (P ++ [c]) = ends D V P ++ (if ((places V P).map (row D)).all live then ((places V [c]).map (row D)).takeWhile live else []) := by
  unfold ends; rw [places_append, List.map_append]; generalize (places V P).map (row D) = a; generalize (places V [c]).map (row D) = b
  by_cases h : a.all live = true
  · rw [if_pos h, while_app h, while_all a h]
  · rw [if_neg h, List.append_nil]; induction a with
    | nil => simp at h
    | cons r a ih =>
      rw [List.cons_append]; by_cases q : live r = true
      · rw [List.takeWhile_cons_of_pos q, List.takeWhile_cons_of_pos q, ih (by simpa [q] using h)]
      · rw [List.takeWhile_cons_of_neg q, List.takeWhile_cons_of_neg q]
theorem live_append (P : List Nat) (c : Nat) : ((places V (P ++ [c])).map (row D)).all live = (((places V P).map (row D)).all live && ((places V [c]).map (row D)).all live) := by rw [places_append, List.map_append, List.all_append]
/-- **The next cluster of the directory on the desk is looked at** -/
theorem Walk.look (Vw : View x n D V) (per : V.per ≤ 128) {b : Buf} {L P T : List Nat} {c : Nat} {fs G Z Q} (W : Walk D V b L (some ⟨P, c :: T, fs⟩) G Z Q) {p e : UInt64}
    (hr : ∀ i r, ((places V [c]).map (row D))[i]? = some r → r.length = 32 ∧ At x (p.toNat + 32 * i) r) (he : e.toNat = p.toNat + 32 * ((places V [c]).map (row D)).length) (e40 : e.toNat < 2 ^ 40) :
    let b' := if bget b 13 == 1 then b else Change.ents 4096 x (Change.tAB x) p e b
    Bad b' ∨ ((∃ fs' Z', Walk D V b' L (some ⟨P ++ [c], T, fs'⟩) G Z' Q) ∧ Else b b' [13, 43]) := by
  obtain ⟨ne, fl, e13⟩ := W.front _ rfl; dsimp only at ne fl e13
  have pt : P ++ [c] ++ T = P ++ c :: T := by simp
  have ds : ∀ fs', dirs (some ⟨P ++ [c], T, fs'⟩) G = dirs (some ⟨P, c :: T, fs⟩) G := fun fs' => by simp [dirs]
  have bg : ∀ fs', begun (some ⟨P ++ [c], T, fs'⟩) = begun (some ⟨P, c :: T, fs⟩) := fun fs' => by simp only [begun, pt]
  have e9 : (bget b 13 == 1) = decide (nb b 13 = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, decide_eq_true_iff]; exact Iff.rfl
  dsimp only; rw [e9]
  by_cases al : ((places V P).map (row D)).all live = true
  · rw [if_pos al] at e13; rw [if_neg (by rw [e13]; decide)]
    have rl : ((places V [c]).map (row D)).length ≤ 4096 := by rw [List.length_map, places_len]; simp; omega
    rcases ents_marks Vw per _ 4096 p e b _ rl hr he e40 W.marks W.top W.per with a | ⟨f, F, g13⟩
    · exact .inl a
    · right
      have en : ends D V (P ++ [c]) = ends D V P ++ ((places V [c]).map (row D)).takeWhile live := by rw [ends_append, if_pos al]
      have sb : ∀ fs', found D V (some ⟨P ++ [c], T, fs'⟩) = found D V (some ⟨P, c :: T, fs⟩) ++ subs ((((places V [c]).map (row D)).takeWhile live).filter counts) := fun fs' => by
        unfold found Desk.subs; dsimp only; rw [en, List.filter_append, subs_append]
      generalize hS : subs ((((places V [c]).map (row D)).takeWhile live).filter counts) = S at sb
      have F1 := F.once; have F2 := F.free; have F3 := F.marks; have F4 := F.low; rw [hS] at F1 F2 F3 F4
      have us : used (some ⟨P ++ [c], T, fs ++ f⟩) = P ++ c :: T ++ (fs ++ f).flatten := by unfold used; dsimp only; rw [pt]
      have us0 : used (some ⟨P, c :: T, fs⟩) = P ++ c :: T ++ fs.flatten := rfl
      have nw : ∀ d ∈ f.flatten ++ S, d ∉ L ++ used (some ⟨P, c :: T, fs⟩) ++ G.flatten ∧ d ∉ Z := fun d m => by
        have := (F2 d m).2; split at this
        · cases this
        · split at this
          · cases this
          · exact ⟨by assumption, by assumption⟩
      have cnt : ∀ d, (L ++ used (some ⟨P ++ [c], T, fs ++ f⟩) ++ G.flatten ++ (Z ++ S)).count d = ((L ++ used (some ⟨P, c :: T, fs⟩) ++ G.flatten ++ Z) ++ (f.flatten ++ S)).count d := fun d => by
        rw [us, us0, List.flatten_append]; simp only [List.count_append]; omega
      have k : ∀ i < 64, i ≠ 13 → i ≠ 43 → nb (Change.ents 4096 x (Change.tAB x) p e b) i = nb b i := fun i hi h h' => F.other.2 i hi (by simp [h, h'])
      refine ⟨⟨fs ++ f, Z ++ S, ⟨F3.long, fun d hd => ?_⟩, by rw [k 9 (by decide) (by decide) (by decide)]; exact W.top, by rw [k 4 (by decide) (by decide) (by decide)]; exact W.per, ?_, fun d m => ?_, ?_, ?_, fun d m => ?_, W.full, fun f' h => ?_, ?_, ?_⟩, F.other⟩
      · rw [F3.mark d hd]
        have m1 : d ∈ L ++ used (some ⟨P ++ [c], T, fs ++ f⟩) ++ G.flatten ↔ d ∈ f.flatten ∨ d ∈ L ++ used (some ⟨P, c :: T, fs⟩) ++ G.flatten := by
          rw [us, us0, List.flatten_append]; simp only [List.mem_append]; grind
        by_cases a : d ∈ f.flatten
        · rw [if_pos a, if_pos (m1.2 (.inl a))]
        · rw [if_neg a]; by_cases a2 : d ∈ S
          · have := nw d (List.mem_append_right _ a2); rw [if_pos a2, if_neg (fun h => (m1.1 h).elim a this.1), if_pos (List.mem_append_right _ a2)]
          · rw [if_neg a2]; have m2 : d ∈ Z ++ S ↔ d ∈ Z := by simp [a2]
            simp only [m1, a, false_or, m2]
      · refine nodup_of _ _ cnt (List.nodup_append.2 ⟨W.once, F1, fun d m d' m' e => ?_⟩); subst e
        rcases List.mem_append.1 m with m | m
        · exact (nw d m').1 m
        · exact (nw d m').2 m
      · rcases List.mem_append.1 ((List.perm_iff_count.2 cnt).mem_iff.1 m) with m | m
        · exact W.okay d m
        · exact (F2 d m).1
      · rw [sb, ← List.append_assoc, ← List.append_assoc]; exact W.owed.append_right S
      · rw [bg]; exact W.kin
      · rcases List.mem_append.1 m with m | m
        · exact Nat.le_trans F4.1 (W.low d m)
        · exact F4.2 d m
      · injection h with h; subst h; dsimp only; refine ⟨by simp, ?_, ?_⟩
        · rw [en, List.filter_append, mapM_append]; exact ⟨fs, f, fl, F.files, rfl⟩
        · rw [g13, live_append, al, Bool.true_and, e13]
      · rw [ds, k 12 (by decide) (by decide) (by decide), k 14 (by decide) (by decide) (by decide)]; exact W.chain
      · rw [k 12 (by decide) (by decide) (by decide), k 14 (by decide) (by decide) (by decide)]; exact ⟨W.small.1, W.small.2.1, Nat.le_trans F4.1 W.small.2.2.1, by rw [g13, e13]; split <;> decide⟩
  · rw [if_neg al] at e13; rw [if_pos (by rw [e13]; rfl)]; right
    have en : ends D V (P ++ [c]) = ends D V P := by rw [ends_append, if_neg al, List.append_nil]
    have us : used (some ⟨P ++ [c], T, fs⟩) = used (some ⟨P, c :: T, fs⟩) := by unfold used; dsimp only; rw [pt]
    refine ⟨⟨fs, Z, by rw [us]; exact W.marks, W.top, W.per, by rw [us]; exact W.once, by rw [us]; exact W.okay, ?_, by rw [bg]; exact W.kin, W.low, W.full, fun f' h => ?_, by rw [ds]; exact W.chain, W.small⟩, .refl _ _⟩
    · have := W.owed; unfold found Desk.subs at this ⊢; dsimp only at this ⊢; rw [en]; exact this
    · injection h with h; subst h; dsimp only; refine ⟨by simp, by rw [en]; exact fl, ?_⟩
      rw [e13, live_append]; simp only [Bool.not_eq_true] at al; rw [al]; rfl
/-- the walk sees only the numbers and the marks -/
theorem Walk.same {b b' : Buf} {L o G Z Q} (W : Walk D V b L o G Z Q) (l : 64 + V.top ≤ b'.length) (h : ∀ i < 64 + V.top, nb b' i = nb b i) : Walk D V b' L o G Z Q := by
  have k : ∀ i < 64, nb b' i = nb b i := fun i hi => h i (by omega)
  refine ⟨⟨l, fun c hc => by rw [h _ (by omega)]; exact W.marks.mark c hc⟩, by rw [k 9 (by decide)]; exact W.top, by rw [k 4 (by decide)]; exact W.per, W.once, W.okay, W.owed, W.kin, by rw [k 43 (by decide)]; exact W.low, W.full, by rw [k 13 (by decide)]; exact W.front, by rw [k 12 (by decide), k 14 (by decide)]; exact W.chain, by rw [k 12 (by decide), k 14 (by decide), k 43 (by decide), k 13 (by decide)]; exact W.small⟩
/-! ## All clusters that were read -/
theorem places_one (V : Vol) (c i : Nat) (h : i < V.per * 16) : (places V [c])[i]? = some (first V c + i / 16, i % 16) := by
  unfold Files.places; rw [List.flatMap_singleton]
  have g : ∀ (k a i : Nat), i < k * 16 → ((List.range' a k).flatMap fun s => (List.range 16).map fun i => (s, i))[i]? = some (a + i / 16, i % 16) := by
    intro k; induction k with
    | zero => intro a i h; omega
    | succ k ih =>
      intro a i h; rw [List.range'_succ, List.flatMap_cons]; by_cases q : i < 16
      · rw [List.getElem?_append_left (by simpa using q), List.getElem?_map, List.getElem?_range q]; simp; omega
      · rw [List.getElem?_append_right (by simp; omega)]; simp only [List.length_map, List.length_range]; rw [ih (a + 1) (i - 16) (by omega)]; congr 2 <;> omega
  exact g V.per (first V c) i h
/-- the rows of a cluster lie one behind the other -/
theorem rows_at (hD : Full D) {p c : Nat} (h : At x p ((List.range' (first V c) V.per).flatMap D)) : ∀ i r, ((places V [c]).map (row D))[i]? = some r → r.length = 32 ∧ At x (p + 32 * i) r := by
  intro i r hr; rw [List.getElem?_map] at hr
  have il : i < V.per * 16 := by
    apply Classical.byContradiction; intro q; rw [List.getElem?_eq_none (by rw [places_len]; simp; omega)] at hr; cases hr
  rw [places_one V c i il] at hr; simp only [Option.map_some, Option.some.injEq] at hr; subst hr
  obtain ⟨l, bl⟩ := flat_blocks hD V.per (first V c)
  refine ⟨ent_len (hD _) (Nat.mod_lt _ (by decide)), ?_⟩
  have s := h.sub (512 * (i / 16)) 512 (by rw [l]; omega); rw [bl _ (by omega)] at s
  have s := s.sub (32 * (i % 16)) 32 (by rw [hD]; omega)
  rw [show p + 512 * (i / 16) + 32 * (i % 16) = p + 32 * i by omega] at s; exact s
theorem flat_nil {G : List (List Nat)} (f : ∀ g ∈ G, g ≠ []) (h : G.flatMap flagged = []) : G = [] := by
  cases G with
  | nil => rfl
  | cons g G => obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil (f g (by simp)); simp [flagged] at h
/-- the clusters in the list, and behind the table their bytes -/
structure Came (x : List UInt8) (D : Disk) (V : Vol) (list : List Nat) : Prop where
  count : nr x 15 = list.length
  few : list.length ≤ 1024
  item : ∀ i : UInt64, i.toNat < list.length → (Change.l4 x (Change.bat x + 4 * i)).toNat = list.getD i.toNat 0
  rows : ∀ i < list.length, At x ((Change.ans x).toNat + i * (512 * V.per)) ((List.range' (first V (low31 (list.getD i 0))) V.per).flatMap D)
attribute [local irreducible] Change.ents
/-- **All clusters that were read are looked at** -/
theorem seen_walk (Vw : View x n D V) (per : V.per ≤ 128) {list : List Nat} (C : Came x D V list) (m : Nat) : ∀ (i : UInt64) (rest : List Nat) (b : Buf) (L : List Nat) (o : Option Desk) (G : List (List Nat)) (Z Q : List Nat),
    rest = list.drop i.toNat → i.toNat + rest.length = list.length → rest.length ≤ m → Walk D V b L o G Z Q → rest = waits o ++ G.flatMap flagged →
    Bad (Change.seen m x (Change.tAB x) i (512 * Change.g x 4) b) ∨ ((∃ L' o' Z' Q', Walk D V (Change.seen m x (Change.tAB x) i (512 * Change.g x 4) b) L' o' [] Z' Q' ∧ waits o' = []) ∧ Else b (Change.seen m x (Change.tAB x) i (512 * Change.g x 4) b) [13, 43]) := by
  have tp := Vw.top; have hD := Vw.fits.full; have g4 : (Change.g x 4).toNat = V.per := Vw.per; have g15 : (Change.g x 15).toNat = list.length := C.count
  have few := C.few; have sm := Vw.small
  have done' : ∀ {b : Buf} {L o G Z Q}, Walk D V b L o G Z Q → [] = waits o ++ G.flatMap flagged → ∃ L' o' Z' Q', Walk D V b L' o' [] Z' Q' ∧ waits o' = [] := fun W e => by
    have e := List.append_eq_nil_iff.1 e.symm; have := flat_nil W.full e.2; subst this; exact ⟨_, _, _, _, W, e.1⟩
  induction m with
  | zero => intro i rest b L o G Z Q _ _ h W e; have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; exact .inr ⟨done' W e, .refl _ _⟩
  | succ m ih =>
    intro i rest b L o G Z Q hr hl hm W e; unfold Change.seen
    cases rest with
    | nil => rw [if_neg (by rw [Fat.lt', g15]; simp at hl; omega)]; exact .inr ⟨done' W e, .refl _ _⟩
    | cons v rest =>
      have il : i.toNat < list.length := by simp at hl; omega
      rw [if_pos (by rw [Fat.lt', g15]; exact il)]; dsimp only
      have hv : (Change.l4 x (Change.bat x + 4 * i)).toNat = v := by
        rw [C.item i il, List.getD_eq_getElem?_getD]; have := congrArg List.head? hr; rw [List.head?_cons, List.head?_drop] at this; rw [← this]; rfl
      have hv' : list.getD i.toNat 0 = v := (C.item i il).symm.trans hv
      have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have hr' : rest = list.drop (i + 1).toNat := by rw [i1, ← List.drop_drop, ← hr]; rfl
      have R := C.rows i.toNat il; rw [hv'] at R
      have pc : i.toNat * (512 * V.per) ≤ 1024 * (512 * 128) := Nat.mul_le_mul (by omega) (by omega)
      have an := (ans_ge x).2
      have z1 : (512 * Change.g x 4).toNat = 512 * V.per := by rw [UInt64.toNat_mul, g4]; simp only [UInt64.reduceToNat]; omega
      have p1 : (Change.ans x + i * (512 * Change.g x 4)).toNat = (Change.ans x).toNat + i.toNat * (512 * V.per) := by rw [UInt64.toNat_add, UInt64.toNat_mul, z1]; omega
      have p2 : (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4).toNat = (Change.ans x + i * (512 * Change.g x 4)).toNat + 512 * V.per := by rw [UInt64.toNat_add, p1, z1]; omega
      -- the cluster `c` is next on the desk, with this buffer
      have go : ∀ {b' : Buf} {L' : List Nat} {P T : List Nat} {c : Nat} {fs G' Z' Q'}, Walk D V b' L' (some ⟨P, c :: T, fs⟩) G' Z' Q' → low31 v = c → rest = T ++ G'.flatMap flagged → (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) = b' →
          Bad (if bget (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) 13 == 1 then Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) else Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (Change.ents 4096 x (Change.tAB x) (Change.ans x + i * (512 * Change.g x 4)) (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b))) ∨
          ((∃ L' o' Z' Q', Walk D V (if bget (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) 13 == 1 then Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) else Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (Change.ents 4096 x (Change.tAB x) (Change.ans x + i * (512 * Change.g x 4)) (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b))) L' o' [] Z' Q' ∧ waits o' = []) ∧ Else b (if bget (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) 13 == 1 then Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) else Change.seen m x (Change.tAB x) (i + 1) (512 * Change.g x 4) (Change.ents 4096 x (Change.tAB x) (Change.ans x + i * (512 * Change.g x 4)) (Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b))) [13, 43]) := by
        intro b' L' P T c fs G' Z' Q' W' hc er eb
        have E0 : Else b b' [13, 43] := by rw [← eb]; split; exact ⟨set_len _ _ _, fun i _ h => nb_other _ (by rintro rfl; exact h (by decide)) _⟩; exact .refl _ _
        rw [eb]; rw [hc, ← p1] at R
        have K := W'.look Vw per (p := Change.ans x + i * (512 * Change.g x 4)) (e := Change.ans x + i * (512 * Change.g x 4) + 512 * Change.g x 4) (rows_at hD R) (by rw [p2, List.length_map, places_len]; simp; omega) (by have := R.1; rw [p2]; omega)
        dsimp only at K; split
        · rename_i h; rw [if_pos h] at K; rcases K with a | ⟨⟨fs', Z'', K⟩, E1⟩
          · exact .inl (a.seen _ _ _ _ _)
          · exact (ih (i + 1) rest _ _ _ _ _ _ hr' (by rw [i1]; simp at hl; omega) (by simp at hm; omega) K er).imp id fun q => ⟨q.1, (E0.trans E1).trans q.2⟩
        · rename_i h; rw [if_neg h] at K; rcases K with a | ⟨⟨fs', Z'', K⟩, E1⟩
          · exact .inl (a.seen _ _ _ _ _)
          · exact (ih (i + 1) rest _ _ _ _ _ _ hr' (by rw [i1]; simp at hl; omega) (by simp at hm; omega) K er).imp id fun q => ⟨q.1, (E0.trans E1).trans q.2⟩
      cases hw : waits o with
      | cons c T =>
        obtain ⟨⟨P, T', fs⟩, rfl⟩ : ∃ f, o = some f := by cases o with | none => simp [waits] at hw | some f => exact ⟨f, rfl⟩
        have : T' = c :: T := hw; subst this
        rw [hw, List.cons_append] at e; injection e with e1 e2; subst e1
        have ct := (W.okay v (by simp [used])).2
        exact go W (by unfold low31; omega) e2 (by rw [if_neg (by rw [Fat.lt', hv]; simp only [UInt64.reduceToNat]; omega)])
      | nil =>
        rw [hw, List.nil_append] at e
        cases G with
        | nil => simp at e
        | cons g G =>
          obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil (W.full g (by simp))
          rw [List.flatMap_cons, flagged, List.cons_append] at e; injection e with e1 e2
          have ct := (W.okay c (by simp [List.flatten_cons])).2
          have fl : (if 0x7FFFFFFF < Change.l4 x (Change.bat x + 4 * i) then bset b 13 0 else b) = bset b 13 0 := by rw [if_pos (by rw [Fat.lt', hv, e1]; simp only [UInt64.reduceToNat]; omega)]
          have lo : low31 v = c := by rw [e1]; unfold low31; omega
          cases o with
          | none => exact go W.start lo e2 fl
          | some f =>
            obtain ⟨P, T, fs⟩ := f; have : T = [] := hw; subst this
            have w : Whole D V P := by
              rcases W.chain with ⟨a, _⟩ | ⟨A, m, a1, a2, _⟩
              · simp [dirs] at a
              · cases A with
                | nil => simp [dirs] at a1
                | cons a A => simp only [dirs, List.append_nil, List.singleton_append, List.cons_append, List.cons.injEq] at a1; rw [a1.1]; exact a2 a (by simp)
            exact go (W.finish rfl w (.inl (by simp))).start lo e2 fl
end Files
