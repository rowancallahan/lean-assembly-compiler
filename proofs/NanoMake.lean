-- SPDX-License-Identifier: GPL-2.0-only
import NanoLast
/-! # nano = Lean, 10: the last round for a new entry -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
attribute [local irreducible] Change.cut Change.zeros Change.old Change.table Change.count Change.known Change.nums Change.rcd Change.tAB Change.ans Change.w4 Change.take Change.text Change.sect Change.empty Change.ebytes
theorem op_ne' {i : UInt64} {k : UInt64} (h : nr x i ≠ k.toNat) : (Change.g x i == k) = false := by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, u64_nat]; exact h
/-- where the new entry goes: what the numbers say of `room` -/
structure Place (x : List UInt8) (D : Disk) (V : Vol) (dir : List Nat) (a : Name) : Prop where
  long : nr x 17 = if (room a (slots D V dir)).isNone then 1 else 0
  here : ∀ s q, room a (slots D V dir) = some (s, q) → (s.sector, s.at') = (nr x 19, nr x 20) ∧ nr x 20 < 16 ∧ (nr x 27 = 1 ↔ s.e.getD 0 0 = 0) ∧
    (s.e.getD 0 0 = 0 → match q with
      | some q => nr x 33 = 1 ∧ nr x 34 = q.sector ∧ nr x 35 = q.at' ∧ q.at' < 16 ∧ nr x 36 = (q.e.getD 0 0).toNat ∧ (q.sector = s.sector → q.at' ≠ s.at')
      | none => nr x 33 ≠ 1)
  full : room a (slots D V dir) = none → nr x 37 = (slots D V dir).length ∧ dir.getLast? = some (nr x 39)
/-- a new entry, from the name in the path -/
theorem new_entry (W : View x n D V) {a : Name} (al : a.length = 11) {p : UInt64} (ha : At x p.toNat a) {b : Buf} {w : Nat → Nat} {r q s : Nat} (T : Took x V b w r q s) (m c z : UInt64) (hm : m ≠ 0) :
    Entry x V (Change.ebytes 32 x m p 0 c z b) w q (fresh a m.toUInt8 c.toNat z.toNat) := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have l : (a ++ [m.toUInt8, 0, 0, 0, 0, 0x21, 0, 0x21, 0, 0, 0, 0, 0, 0x21, 0, 0, 0, 0, 0, 0, 0]).length = 32 := by simp [al]
  refine T.entry (points_len l _ _) fun i hi => ebyte_eq l hi fun h1 h2 => ?_
  have m0 : (m == 0) = false := by simpa using hm
  rw [m0, Bool.false_or, get_app, al]; by_cases q : i.toNat < 11
  · rw [if_pos (by rw [decide_eq_true_eq, Fat.lt']; exact q), if_pos q]; exact at_byte ha hx i (by rw [al]; exact q)
  · rw [if_neg (by rw [decide_eq_true_eq, Fat.lt']; exact q), if_neg q]; simp only [Fat.eq', UInt64.reduceToNat]
    generalize hj : i.toNat = j at *
    have : j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 := by omega
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> rfl
/-- the entry and the zero behind it, in one sector -/
theorem entry_end (W : View x n D V) (F : Four x D V) (a0 : Change.ans x ≠ 0) (h16 : nr x 20 < 16) (z16 : nr x 35 < 16) (ne : nr x 35 ≠ nr x 20) {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) (o : List UInt8) :
    (patch (patch (D (nr x 19)) (32 * nr x 20) e) (32 * nr x 35) [0]).length = 512 ∧ Change.sect 512 x (Change.ans x) 0 (32 * Change.g x 20) (32 * Change.g x 35) b o = o ++ patch (patch (D (nr x 19)) (32 * nr x 20) e) (32 * nr x 35) [0] := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full
  have pl : (patch (D (nr x 19)) (32 * nr x 20) e).length = 512 := by rw [patch_len (by rw [hD, E.len]; omega), hD]
  have pl2 : (patch (patch (D (nr x 19)) (32 * nr x 20) e) (32 * nr x 35) [0]).length = 512 := by rw [patch_len (by rw [pl]; simp; omega), pl]
  have a : (32 * Change.g x 20).toNat = 32 * nr x 20 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; show 32 * nr x 20 % _ = _; omega
  have a' : (32 * Change.g x 35).toNat = 32 * nr x 35 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; show 32 * nr x 35 % _ = _; omega
  refine ⟨pl2, sect_eq hx W.top W.below E (hD _) pl2 (.inr ⟨a0, F.one⟩) o (by rw [a]; omega) fun j hj => ?_⟩
  rw [a, a']; by_cases z : j = 32 * nr x 35
  · rw [if_neg (by omega), if_pos z]; have := patch_in (b := patch (D (nr x 19)) (32 * nr x 20) e) (new := [0]) (i := 32 * nr x 35) (j := 0) (by rw [pl]; simp; omega) (by simp)
    rw [z]; simpa using this
  · rw [patch_get (by rw [pl]; simp; omega) (by simp; omega)]
    by_cases q : 32 * nr x 20 ≤ j ∧ j < 32 * nr x 20 + 32
    · rw [if_pos q]; have := patch_in (b := D (nr x 19)) (new := e) (i := 32 * nr x 20) (j := j - 32 * nr x 20) (by rw [hD, E.len]; omega) (by rw [E.len]; omega)
      rwa [show 32 * nr x 20 + (j - 32 * nr x 20) = j by omega] at this
    · rw [if_neg q, patch_get (by rw [hD, E.len]; omega) (by rw [E.len]; omega), if_neg z]
/-- the end of the directory goes to the next sector -/
theorem next_end (W : View x n D V) (F : Four x D V) (a0 : Change.ans x + 512 ≠ 0) {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) (o : List UInt8) :
    (patch (D (nr x 34)) 0 [0]).length = 512 ∧ Change.sect 512 x (Change.ans x + 512) 0 999 0 b o = o ++ patch (D (nr x 34)) 0 [0] := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full
  have pl : (patch (D (nr x 34)) 0 [0]).length = 512 := by rw [patch_len (by rw [hD]; simp), hD]
  refine ⟨pl, sect_eq hx W.top W.below E (hD _) pl (.inr ⟨a0, F.two⟩) o (by decide) fun j hj => ?_⟩
  simp only [UInt64.reduceToNat]; rw [if_neg (by omega)]; by_cases z : j = 0
  · subst z; have := patch_in (b := D (nr x 34)) (new := [0]) (i := 0) (j := 0) (by rw [hD]; simp) (by simp); simpa using this
  · rw [if_neg z, patch_get (by rw [hD]; simp) (by simp; omega)]
/-- does the end mark go to another sector -/
def moves (x : List UInt8) : Bool := Change.g x 27 == 1 && Change.g x 33 == 1 && Change.g x 34 != Change.g x 19 && Change.g x 36 != 0
def stays (x : List UInt8) : Bool := Change.g x 27 == 1 && Change.g x 33 == 1 && Change.g x 34 == Change.g x 19
def group1 (x : List UInt8) (c : Buf) : List UInt8 := if moves x then Change.sect 512 x (Change.ans x + 512) 0 999 0 c (Change.rcd (prep x c) 2 (Change.g x 34) 0) else prep x c
def switch2 (x : List UInt8) (k : UInt64) (c : Buf) : List UInt8 :=
  Change.rcd (Change.sect 512 x (Change.ans x) 0 (32 * Change.g x 20) (if stays x then 32 * Change.g x 35 else 999) c (Change.rcd (if k == 0 && Change.known x (Change.ans x + 1024) == 0 && !moves x then group1 x c else Change.rcd (group1 x c) 4 0 0) 2 (Change.g x 19) 0)) 4 0 0
/-- the buffer with the new entry -/
def withEntry (x : List UInt8) (e : Buf) : Buf := Change.ebytes 32 x (if Change.g x 47 == 4 then 16 else 32) (256 + 11 * Change.g x 16) 0 (bget e 46) (if Change.g x 47 == 4 then 0 else Change.g x 2) e
theorem last_new (x : List UInt8) (k : UInt64) (b : Buf) (g18 : (Change.g x 18 == 1) = false) (g17 : (Change.g x 17 == 1) = false) :
    Change.last x (Change.tAB x) k b = if bget (Change.take 65536 x (Change.tAB x) 2 k 0 (Change.g x 17) b) 44 < k then Change.stop 4 else Change.fin (switch2 x k (withEntry x (Change.take 65536 x (Change.tAB x) 2 k 0 (Change.g x 17) b))) := by
  unfold Change.last; dsimp only; rw [g18, g17]; simp only [Bool.false_and, Bool.false_eq_true, if_false]
  unfold switch2 group1 withEntry prep stays
  have m : (Change.g x 27 == 1 && Change.g x 33 == 1 && Change.g x 34 != Change.g x 19 && Change.g x 36 != 0) = moves x := rfl
  rw [m]; cases moves x
  · simp only [Bool.false_eq_true, if_false, Nat.reduceBEq, Bool.not_false, Bool.and_true]
  · simp only [if_true, Nat.reduceBEq, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
/-- the size and the mark of a new entry -/
structure Kind (x : List UInt8) (mark : UInt8) (size : Nat) : Prop where
  mark : (if Change.g x 47 == 4 then (16 : UInt64) else 32).toUInt8 = mark
  size : (if Change.g x 47 == 4 then (0 : UInt64) else Change.g x 2).toNat = size
theorem flush_group {o o' : List UInt8} {g : Writes} (h : Says D data o o' (wr g)) {c : Bool} (e : c = decide (g = [])) : Says D data o (if c then o' else Change.rcd o' 4 0 0) (if g = [] then [] else wr g ++ [.flush]) := flush_says h e
/-- **a new entry in a place that is there** -/
theorem last_place (W : View x n D V) (F : Four x D V) (per : V.per ≤ 128) (a0 : Change.ans x ≠ 0) (a1 : Change.ans x + 512 ≠ 0) (z44 : nr x 44 = 0) (z45 : nr x 45 = 0) (z46 : nr x 46 = 0) (g18 : nr x 18 ≠ 1)
    {dir : List Nat} {a : Name} (L : Place x D V dir a) {s : Slot} {q : Option Slot} (rm : room a (slots D V dir) = some (s, q)) (al : a.length = 11) (ha : At x (256 + 11 * Change.g x 16).toNat a) {mark : UInt8} {size : Nat} (M : Kind x mark size)
    {dat : Nat → List UInt8} {k : UInt64} (k32 : k.toNat < 2 ^ 32) {I} (T : Text x D V data (dat ((spare D V k.toNat).headD 0)) (spare D V k.toNat) I) :
    Tell D data (Change.last x (Change.tAB x) k (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew))) (make D V dir a mark size k.toNat dat) := by
  have tp := W.top; have fit := W.fits; have n32 := W.n32; have hD := fit.full
  have Z := Took.zero W; rw [z44, z45, z46] at Z
  have g17 : nr x 17 = 0 := by rw [L.long, rm]; rfl
  have g17' : Change.g x 17 = 0 := (u64_nat _ _).2 g17
  have K := take_chain W 65536 k 2 0 _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega) Z (by decide) (by omega) fun h => absurd rfl h
  rw [if_pos rfl, if_pos rfl, List.nil_append, Nat.zero_add, show frees D V (UInt64.toNat 2) k.toNat = spare D V k.toNat from rfl] at K
  rw [last_new x k _ (op_ne' g18) (by rw [g17']; rfl), g17']
  generalize Change.take 65536 x (Change.tAB x) 2 k 0 0 (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) = e at K ⊢
  unfold make; dsimp only; rw [rm]; simp only [Option.isNone_some, Bool.false_eq_true, if_false]
  generalize hn : spare D V k.toNat = new at K T
  have nk : new.length ≤ k.toNat := by rw [← hn]; exact List.length_take_le ..
  have b44 : (bget e 44).toNat = new.length := K.got
  by_cases sh : new.length < k.toNat
  · rw [if_pos (by rw [Fat.lt', b44]; exact sh), if_pos sh]; rfl
  have nk : new.length = k.toNat := by omega
  rw [if_neg (by rw [Fat.lt', b44]; exact sh), if_neg sh]
  have nok : ∀ c ∈ new, ok V c := fun c m => spare_ok (hn ▸ m)
  have keys := links_nodup new; have none' : new.Nodup := hn ▸ spare_single D V _
  have P := (plan_old (V := V) (old := []) (new := links new) (by rw [keys]; exact none') (fun y m => ⟨(nok _ (links_fst new y m)).2, links_snd (by omega) new nok y m⟩) List.nodup_nil (by simp) (by simp))
  have E := new_entry W al ha K (if Change.g x 47 == 4 then 16 else 32) (bget e 46) (if Change.g x 47 == 4 then 0 else Change.g x 2) (by split <;> decide)
  rw [M.mark, M.size, show (bget e 46).toNat = new.headD 0 from K.file] at E
  rw [show Change.ebytes 32 x _ _ 0 (bget e 46) _ e = withEntry x e from rfl] at E
  generalize withEntry x e = c at E ⊢
  simp only [List.not_mem_nil, if_false] at P
  have F1 := P.first W E.words
  have sub : new.Sublist (List.range' 2 (V.top - 2)) := hn ▸ (List.take_sublist _ _).trans List.filter_sublist
  have pr : Says D data (Change.w4 [] 0) (prep x c) _ := prep_says W F per E.words F1 T sub (fun d hd => by
    rw [E.dir]; constructor
    · rintro ⟨h, _⟩; apply Classical.byContradiction; intro m; rw [wl_out fun a m' => m (links_fst new _ m')] at h; cases h
    · intro m; obtain ⟨a, m'⟩ := key_mem.2 (show d ∈ (links new).map (·.1) by rw [keys]; exact m)
      rw [wl_in (by rw [keys]; exact none') m']; exact ⟨by omega, by have := (nok _ m).1; omega⟩) (Change.w4 [] 0)
  have pn := prep_none fit nok (dat (new.headD 0))
  have kn : (k == 0 && Change.known x (Change.ans x + 1024) == 0) = decide (content V new (dat (new.headD 0)) ++ table D V (links new) ++ unknown D V = []) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, pn, unknown_none W F, Bool.and_eq_true, beq_iff_eq, u64_nat, known_zero, ← nk]; simp
  generalize hg : content V new (dat (new.headD 0)) ++ table D V (links new) ++ unknown D V = g at pr kn
  obtain ⟨r1, h16, r27, r33⟩ := L.here s q rm
  have h1 : s.sector = nr x 19 := congrArg Prod.fst r1; have h2 : s.at' = nr x 20 := congrArg Prod.snd r1
  -- the second group from the first
  have go : ∀ (g' : Writes) (z : UInt64) (new' : List UInt8), stays x = false ∧ z = 999 ∧ new' = patch (D (nr x 19)) (32 * nr x 20) (fresh a mark (new.headD 0) size) ∨ stays x = true ∧ z = 32 * Change.g x 35 ∧ nr x 35 < 16 ∧ nr x 35 ≠ nr x 20 ∧ new' = patch (patch (D (nr x 19)) (32 * nr x 20) (fresh a mark (new.headD 0) size)) (32 * nr x 35) [0] →
      Says D data (Change.w4 [] 0) (group1 x c) (wr g') → (k == 0 && Change.known x (Change.ans x + 1024) == 0 && !moves x) = decide (g' = []) → Tell D data (Change.fin (switch2 x k c)) (.ok [g', [(s.sector, new')]]) := by
    intro g' z new' hz h e
    refine ⟨_, rfl, ?_⟩
    rw [orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (by simp : ¬ [(s.sector, _)] = ([] : Writes)), h1]
    unfold switch2; have fl := flush_says h e; revert fl
    generalize (if k == 0 && Change.known x (Change.ans x + 1024) == 0 && !moves x then group1 x c else Change.rcd (group1 x c) 4 0 0) = o; intro fl
    rcases hz with ⟨st, _, rfl⟩ | ⟨st, _, z16, ne, rfl⟩
    · rw [st]; simp only [Bool.false_eq_true, if_false]
      have se := entry_sector W F a0 h16 E (Change.rcd o 2 (Change.g x 19) 0)
      rw [se.2]; exact fl.trans ((Says.sector (nr_lt x 19) se.1).trans (.flush _))
    · rw [st]; simp only [if_true]
      have se := entry_end W F a0 h16 z16 ne E (Change.rcd o 2 (Change.g x 19) 0)
      rw [se.2]; exact fl.trans ((Says.sector (nr_lt x 19) se.1).trans (.flush _))
  have b27 : (Change.g x 27 == 1) = decide (s.e.getD 0 0 = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, decide_eq_true_iff]; exact r27
  -- no end mark moves
  have plain : moves x = false → stays x = false → Tell D data (Change.fin (switch2 x k c)) (.ok [g, [(s.sector, patch (D s.sector) (32 * s.at') (fresh a mark (new.headD 0) size))]]) := fun m st =>
    go g 999 _ (.inl ⟨st, rfl, by rw [h1, h2]⟩) (by unfold group1; rw [m]; exact pr) (by rw [m, Bool.not_false, Bool.and_true]; exact kn)
  unfold enter; dsimp only; rw [rm, hg]; dsimp only
  by_cases e0 : s.e.getD 0 0 = 0
  · rw [if_pos e0]; have r33 := r33 e0
    cases q with
    | none => exact plain (by unfold moves; rw [b27, op_ne' (i := 33) (k := 1) r33]; simp) (by unfold stays; rw [b27, op_ne' (i := 33) (k := 1) r33]; simp)
    | some q =>
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r33; dsimp only
      have b33 : (Change.g x 33 == 1) = true := by rw [beq_iff_eq, u64_nat]; exact q1
      have b34 : (Change.g x 34 == Change.g x 19) = decide (q.sector = s.sector) := by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, decide_eq_true_iff, ← q2, h1]; exact Iff.rfl
      have b36 : (Change.g x 36 != 0) = decide (q.e.getD 0 0 ≠ 0) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, u64_nat, decide_eq_true_iff, show (Change.g x 36).toNat = (q.e.getD 0 0).toNat from q5]; exact not_congr (UInt8.toNat_inj (b := 0))
      by_cases sm : q.sector = s.sector
      · rw [if_pos sm]
        have m : moves x = false := by unfold moves; rw [bne, b34]; simp [sm]
        have st : stays x = true := by unfold stays; rw [b27, b33, b34, decide_eq_true e0, decide_eq_true sm]; rfl
        exact go g (32 * Change.g x 35) _ (.inr ⟨st, rfl, by rw [q3]; exact q4, by rw [q3, ← h2]; exact q6 sm, by rw [h1, h2, q3]⟩) (by unfold group1; rw [m]; exact pr) (by rw [m, Bool.not_false, Bool.and_true]; exact kn)
      · rw [if_neg sm]
        have st : stays x = false := by unfold stays; rw [b34]; simp [sm]
        by_cases z : q.e.getD 0 0 = 0
        · rw [if_pos z, List.append_nil]; exact plain (by unfold moves; rw [b36, decide_eq_false (Decidable.not_not.2 z)]; simp) st
        · rw [if_neg z]
          have m : moves x = true := by unfold moves; rw [b27, b33, bne, b34, b36, decide_eq_true e0, decide_eq_false sm, decide_eq_true z]; rfl
          refine go (g ++ [(q.sector, patch (D q.sector) 0 [0])]) 999 _ (.inl ⟨st, rfl, by rw [h1, h2]⟩) ?_ (by rw [m]; simp)
          have ne := next_end W F a1 E (Change.rcd (prep x c) 2 (Change.g x 34) 0)
          unfold group1; rw [m]; simp only [if_true]; rw [ne.2, wr_append, ← q2]; exact pr.trans (Says.sector (nr_lt x 34) ne.1)
  · rw [if_neg e0]; exact plain (by unfold moves; rw [b27, decide_eq_false e0]; simp) (by unfold stays; rw [b27, decide_eq_false e0]; simp)
/-! ## The directory is full: it gets one cluster more -/
theorem Entry.set {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) (t : V.top ≤ 65536) {c : UInt64} (h : c.toNat < V.top) (v : UInt64) : Entry x V (bset b (64 + c) v) (fun d => if d = c.toNat then v.toNat else w d) m e := by
  have q : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have k : ∀ i, i ≠ 64 + c.toNat → (bset b (64 + c) v).getD i 0 = b.getD i 0 := fun i hi => by unfold bset; rw [q, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  exact ⟨E.words.set t h v, by unfold nb; rw [k _ (by omega)]; exact E.dir, E.len, fun i hi => by rw [k _ (by omega)]; exact E.bytes i hi⟩
/-- the buffer with the link from the last cluster of the directory -/
def linked (x : List UInt8) (c : Buf) : Buf := bset c (64 + Change.g x 39) (8 * bget c 45 + 6)
def grown (x : List UInt8) (c : Buf) : List UInt8 :=
  Change.rcd (Change.table x (Change.tAB x) 2 (linked x c) (Change.rcd (Change.count x (Change.ans x + 1024) (Change.table x (Change.tAB x) 1 (linked x c) (Change.text 65536 x (Change.tAB x) 2 0 (Change.g x 21) (linked x c)
    (Change.empty 128 x (Change.g x 8 + (bget c 45 - 2) * Change.g x 4) (Change.g x 4) 0 (linked x c) (Change.w4 [] 0))))) 4 0 0)) 4 0 0
theorem last_long (x : List UInt8) (k : UInt64) (b : Buf) (g18 : (Change.g x 18 == 1) = false) (g17 : (Change.g x 17 == 1) = true) :
    Change.last x (Change.tAB x) k b = if bget (Change.take 65536 x (Change.tAB x) 2 k 0 (Change.g x 17) b) 44 < k then Change.stop 4 else if 65536 < Change.g x 37 + 16 * Change.g x 4 then Change.stop 5 else Change.fin (grown x (withEntry x (Change.take 65536 x (Change.tAB x) 2 k 0 (Change.g x 17) b))) := by
  unfold Change.last; dsimp only; rw [g18, g17]; simp only [Bool.true_and, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  unfold grown withEntry linked; rfl
theorem last_grow (W : View x n D V) (F : Four x D V) (per : V.per ≤ 128) (z44 : nr x 44 = 0) (z45 : nr x 45 = 0) (z46 : nr x 46 = 0) (g18 : nr x 18 ≠ 1)
    {dir : List Nat} (dok : ∀ c ∈ dir, ok V c ∧ Fat.after D V c ≠ 0) {a : Name} (L : Place x D V dir a) (rm : room a (slots D V dir) = none) (al : a.length = 11) (ha : At x (256 + 11 * Change.g x 16).toNat a) {mark : UInt8} {size : Nat} (M : Kind x mark size)
    {dat : Nat → List UInt8} {k : UInt64} {k0 : Nat} (hk : k.toNat = k0 + 1) (k32 : k.toNat < 2 ^ 32) {I} (T : Text x D V data (dat (((spare D V k.toNat).drop 1).headD 0)) ((spare D V k.toNat).drop 1) I) :
    Tell D data (Change.last x (Change.tAB x) k (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew))) (make D V dir a mark size k0 dat) := by
  have tp := W.top; have fit := W.fits; have n32 := W.n32; have hD := fit.full
  have Z := Took.zero W; rw [z44, z45, z46] at Z
  have g17 : nr x 17 = 1 := by rw [L.long, rm]; rfl
  have g17' : Change.g x 17 = 1 := (u64_nat _ _).2 g17
  have K := take_first W 65536 k 2 _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega) Z (by decide) (by omega) (by omega)
  dsimp only at K; rw [show frees D V (UInt64.toNat 2) k.toNat = spare D V k.toNat from rfl] at K
  rw [last_long x k _ (op_ne' g18) (by rw [g17']; rfl), g17']
  obtain ⟨r37, r39⟩ := L.full rm
  have lm := dok _ (List.mem_of_getLast? r39)
  generalize Change.take 65536 x (Change.tAB x) 2 k 0 1 (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) = e at K ⊢
  unfold make; dsimp only; rw [rm]; simp only [Option.isNone_none, if_true]; rw [← hk]
  generalize hn : spare D V k.toNat = new at K T
  have nk : new.length ≤ k.toNat := by rw [← hn]; exact List.length_take_le ..
  have b44 : (bget e 44).toNat = new.length := by
    cases new with
    | nil => exact K.got
    | cons g new => rw [List.length_cons, ← Nat.zero_add (new.length + 1)]; exact K.got
  by_cases sh : new.length < k.toNat
  · rw [if_pos (by rw [Fat.lt', b44]; exact sh), if_pos sh]; rfl
  rw [if_neg (by rw [Fat.lt', b44]; exact sh), if_neg sh]
  have g4 : (Change.g x 4).toNat = V.per := W.per
  have g8 : (Change.g x 8).toNat = V.data := W.data
  have l37 := nr_lt x 37
  have cr : (Change.g x 37 + 16 * Change.g x 4).toNat = (slots D V dir).length + 16 * V.per := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, g4, show (Change.g x 37).toNat = _ from r37]; rw [r37] at l37; simp only [UInt64.reduceToNat]; omega
  have nok : ∀ c ∈ new, ok V c := fun c m => spare_ok (hn ▸ m)
  have nfree : ∀ c ∈ new, Fat.after D V c = 0 := fun c m => spare_free (hn ▸ m)
  have none' : new.Nodup := hn ▸ spare_single D V _
  have sub : new.Sublist (List.range' 2 (V.top - 2)) := hn ▸ (List.take_sublist _ _).trans List.filter_sublist
  have EG : ∀ gs, enter D V dir a (fresh a mark ((new.drop 1).headD 0) size) new (dat ((new.drop 1).headD 0)) = .ok gs → Groups n gs := fun gs h => enter_good fit (fun c m => (dok c m).1) (fresh_len al _ _ _) nok h
  revert EG; unfold enter; dsimp only; rw [rm]; dsimp only; intro EG
  by_cases big : 65536 < (slots D V dir).length + 16 * V.per
  · rw [if_pos (by rw [Fat.lt', cr]; exact big), if_pos big]; rfl
  rw [if_neg (by rw [Fat.lt', cr]; exact big), if_neg big]; rw [if_neg big] at EG
  rw [r39]; rw [r39] at EG
  cases new with
  | nil => simp at sh; omega
  | cons g new =>
    simp only [List.drop_succ_cons, List.drop_zero] at *
    have G := EG _ rfl _ List.mem_cons_self
    have gok := nok g (by simp); have nok' := fun c m => nok c (List.mem_cons_of_mem g m)
    have keys : (links [g] ++ links new).map (·.1) = g :: new := by rw [List.map_append, links_nodup, links_nodup]; rfl
    have low : ∀ y ∈ links [g] ++ links new, y.1 < V.top ∧ y.2 < 2 ^ 28 := fun y m => by
      rcases List.mem_append.1 m with m | m
      · exact ⟨by rw [show y.1 = g by simpa using links_fst [g] y m]; exact gok.2, links_snd (V := V) (by omega) [g] (by simpa using gok) y m⟩
      · exact ⟨(nok' _ (links_fst new y m)).2, links_snd (by omega) new nok' y m⟩
    have P := plan_link (V := V) (new := links [g] ++ links new) (last := nr x 39) (g := g) (by rw [keys]; exact none') low lm.1.2 (by have := gok.2; omega) (fun y m e => lm.2 (by
      rw [← e]; exact nfree _ (by rw [← keys]; exact List.mem_map.2 ⟨y, m, rfl⟩)))
    have E := new_entry W al ha K (if Change.g x 47 == 4 then 16 else 32) (bget e 46) (if Change.g x 47 == 4 then 0 else Change.g x 2) (by split <;> decide)
    rw [M.mark, M.size, show (bget e 46).toNat = new.headD 0 from K.file] at E
    rw [show Change.ebytes 32 x _ _ 0 (bget e 46) _ e = withEntry x e from rfl] at E
    generalize withEntry x e = c at E ⊢
    have b45 : (bget c 45).toNat = g := E.dir
    have v : (8 * bget c 45 + 6).toNat = 8 * g + 6 := by rw [UInt64.toNat_add, UInt64.toNat_mul, b45]; have := gok.2; simp only [UInt64.reduceToNat]; omega
    have E' := E.set tp (c := Change.g x 39) lm.1.2 (8 * bget c 45 + 6); rw [v] at E'
    rw [show bset c (64 + Change.g x 39) (8 * bget c 45 + 6) = linked x c from rfl] at E'
    have F1 := P.first W E'.words
    have en := fit.end' g gok
    have sg : (Change.g x 8 + (bget c 45 - 2) * Change.g x 4).toNat = first V g := by
      have c2 : (bget c 45 - 2).toNat = g - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, b45]; exact gok.1), b45]; rfl
      have cp : (g - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by have := gok.2; omega) per
      unfold first at en ⊢; rw [UInt64.toNat_add, UInt64.toNat_mul, c2, g4, g8]; omega
    have em := empty_says (data := data) W E' (s := Change.g x 8 + (bget c 45 - 2) * Change.g x 4) (by rw [sg]; omega) (Change.g x 4) g4 per (Change.w4 [] 0)
    rw [sg] at em
    have pr := prep_says W F per E'.words F1 T ((List.sublist_cons_self g new).trans sub) (fun d hd => by
      rw [E'.dir]; have gn := (List.nodup_cons.1 none').1; constructor
      · rintro ⟨h, dg⟩; apply Classical.byContradiction; intro m; split at h
        · omega
        · rw [wl_out fun a m' => by have := key_mem.1 ⟨a, m'⟩; rw [keys] at this; rcases List.mem_cons.1 this with r | r; exact dg r; exact m r] at h; cases h
      · intro m; obtain ⟨a, m'⟩ := key_mem.2 (show d ∈ (links [g] ++ links new).map (·.1) by rw [keys]; simp [m])
        rw [if_neg (fun e => lm.2 (by rw [← show d = nr x 39 from e]; exact nfree d (by simp [m]))), wl_in (by rw [keys]; exact none') m']; exact ⟨by omega, fun e => gn (e ▸ m)⟩) (Change.empty 128 x (Change.g x 8 + (bget c 45 - 2) * Change.g x 4) (Change.g x 4) 0 (linked x c) (Change.w4 [] 0))
    have one := em.trans pr; rw [← wr_append, ← List.append_assoc, ← List.append_assoc] at one
    have F2 := P.second W E'.words G (fun w m => by simp only [List.mem_append]; exact .inl (.inr (by simpa using m))) fun w m => by
      rcases List.mem_append.1 m with m | m
      · rcases List.mem_append.1 m with m | m
        · rcases List.mem_append.1 m with m | m
          · obtain ⟨s, s1, rfl⟩ := List.mem_map.1 m; rw [List.mem_range'_1] at s1; have := fit.behind g; exact .inr (.inr (by dsimp only; omega))
          · exact .inr (content_aside fit _ _ w m)
        · exact .inl m
      · exact .inr (unknown_aside w m)
    refine ⟨_, rfl, ?_⟩
    rw [orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (fun h => by
      have pos := fit.per; have := congrArg List.length h; simp only [List.length_append, List.length_map, List.length_range', List.length_nil] at this; omega), if_neg (fun h => by
      have := (table_none (carry_zero G) fit (new := [(nr x 39, g)]) (fun y m => by rw [List.mem_singleton.1 m]; exact lm.1.2)).1 h; simp at this)]
    unfold grown; exact (one.trans (.flush _)).trans ((table_says (data := data) W F2 E'.words _).trans (.flush _))
end Files
