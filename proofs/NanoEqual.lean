-- SPDX-License-Identifier: GPL-2.0-only
import NanoGoes
import Reasons
/-! # nano = Lean, 31: **whenever the program gives orders, they are Lean's orders** -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-- the last round begins, and Lean's library has come to the same place `w`; from here on it refuses only if the disk or the directory is full -/
structure Agrees (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (w : Spot) : Prop where
  ends : Ends x n D V op w
  seek : seek D V op.path = .ok w
  size : ∀ s i p m, w.found = some (s, i) → op = .append p m → le s.e 28 4 + m.length ≤ most
  all : op.data.length ≤ most
  rest : op.code ≠ 6 → ∀ r, writes D V op w = .error r → r = .full ∨ r = .crowded
  there : ∀ p, op = .append p [] → w.found ≠ none
  text : op.code = 6 → ∃ s i, w.found = some (s, i) ∧ ¬ isDir s.e ∧ le s.e 28 4 ≤ most
/-- which operation the last round does: the same one; but if nothing shall go behind a file that is not there, it is `write` of nothing -/
def SameAs (D : Disk) (V : Vol) (op op' : Op) : Prop := op' = op ∨ ∃ p, op = .append p [] ∧ op' = .write p [] ∧ ∀ w, seek D V p = .ok w → w.found = none
theorem make_err {dir : List Nat} {a : Name} {mark : UInt8} {size k : Nat} {dat : Nat → List UInt8} {r : Reason} (h : make D V dir a mark size k dat = .error r) : r = .full ∨ r = .crowded := by
  have en : ∀ {e new data}, enter D V dir a e new data = .error r → r = .full ∨ r = .crowded := fun {e new data} h => by
    unfold enter at h; dsimp only at h; split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · split at h
      · injection h with h; exact .inr h.symm
      · split at h
        · cases h
        · injection h with h; exact .inl h.symm
  unfold make at h; dsimp only at h; split at h <;> split at h
  all_goals first | (injection h with h; exact .inl h.symm) | exact en h
theorem swap_err {s : Slot} {old : List Nat} {dat : List UInt8} {r : Reason} (h : swap D V s old dat = .error r) : r = .full ∨ r = .crowded := by
  unfold swap at h; dsimp only at h; split at h
  · injection h with h; exact .inl h.symm
  · cases h
/-- the clusters of the entry that was found are there -/
theorem own_some {d : Path} {t : Nat} {mine l : List Nat} (H : Here n D V d t mine l) {a : Name} (da : a ∉ dots) {s : Slot} {i : Nat} (em : named D V mine a = [(s, i)]) : own D V s.e ≠ none := by
  have U := named_alone (D := D) (V := V) da em
  have me := (List.mem_filter.1 (show s.e ∈ those a _ by rw [U]; simp)).1
  obtain ⟨_, _, _, _, _, _, _, g1, _⟩ := H.at; obtain ⟨_, _, g⟩ := mapM_mem _ _ _ g1 s.e me; rw [g]; simp
/-- the name is not there: then the numbers of the last hit do not matter -/
theorem Scan.free {a c P b b'} (H : Scan D a c P b) (h : nb b 18 = 0) (dk : ∀ j ∈ moved, j ≠ 54 → nb b' j = nb b j) : Scan D a c P b' := by
  have hits : ∀ {X}, Hits D a c X b → Hits D a c X b' := fun {X} h' => by
    refine ⟨(dk 18 (by decide) (by decide)).trans h'.often, (dk 55 (by decide) (by decide)).trans h'.other, fun X1 p X2 e i _ => ?_⟩
    have o := h'.often; rw [h, e, List.filter_append, List.filter_cons_of_pos i, List.length_append, List.length_cons] at o; omega
  have rooms : ∀ {C}, Rooms a C b → Rooms a C b' := fun h => h.keep fun j hj => dk j (by revert hj; revert j; decide) (by rintro rfl; revert hj; decide)
  rcases H with L | ⟨X, z, Y, e, O⟩
  · exact .inl ⟨L.lives, by rw [dk 32 (by decide) (by decide), dk 33 (by decide) (by decide)]; exact L.on, by rw [dk 37 (by decide) (by decide)]; exact L.count, by rw [dk 38 (by decide) (by decide)]; exact L.piece, by rw [dk 48 (by decide) (by decide)]; exact L.runs, hits L.hits, rooms L.rooms⟩
  · exact .inr ⟨X, z, Y, e, O.lives, O.zero, by rw [dk 32 (by decide) (by decide)]; exact O.on, hits O.hits, rooms O.rooms, by rw [dk 33 (by decide) (by decide), dk 34 (by decide) (by decide), dk 35 (by decide) (by decide), dk 36 (by decide) (by decide)]; exact O.next⟩
/-- the rounds of `rmdir`, to their end -/
theorem goes_end (B : Base n D V op) {i t : Nat} {mine : List Nat} {s : Slot} {X : List (Nat × Nat)} (H : Stands D V op i mine s X) {Run : Nat → List UInt8 → Prop} [Runs D data Run] (k : Nat) : ∀ (x : List UInt8) (done list R : List Nat), Goes x n D V op i t s X done list R → Run k x →
    Bare D V s ∧ ∃ x' k', Ends x' n D V op ⟨op.path.getD i [], t, mine, some (s, X.length)⟩ ∧ Run k' x' := by
  induction k with
  | zero => intro x _ _ _ _ h; exact run_zero h
  | succ k ih =>
    intro x done list R G h; rcases goes_next B H G h with ⟨x', _, _, _, a, b⟩ | ⟨a, x', b, c⟩
    · exact ih x' _ _ _ a b
    · exact ⟨a, x', k, b, c⟩
attribute [local irreducible] Change.look Change.ask Change.ask2 Change.more Change.pick Change.same Change.g Change.tAB
/-- what `chosen` does with the last name -/
def lastName (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let w := Change.g x 47
  let d := bget b 23 &&& 16
  if bget b 18 == 0 then (if w == 0 || w == 4 then Change.ask x (Change.pick (bset b 54 0)) else if w == 1 && bget b 2 == 0 then Change.ask x (Change.pick (bset (bset b 47 0) 54 0)) else Change.stop 3) else
  if w == 4 then Change.stop 3 else
  if w == 3 then (if 1 < bget b 55 then Change.stop 2 else if bget b 55 == 1 || Change.same 11 x (256 + 11 * bget b 16) (Change.nam x) == 1 then Change.stop 3 else Change.ask2 x b) else
  if w == 5 then (if d == 0 then Change.stop 3 else Change.more x f (bset (bset (bset b 0 6) 12 (bget b 21 + 1)) 13 0)) else
  if d != 0 then Change.stop 3 else
  if w == 1 || w == 6 then (if 900000 < bget b 22 + bget b 2 then Change.stop 6 else Change.ask x (bset b 54 0)) else if w == 2 then Change.ask2 x b else Change.ask x (bset b 54 0)
/-- what the three parts of the proof have in common -/
structure Closing (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (i t : Nat) (b : Buf) (mine : List Nat) : Prop where
  small : x.length < 2 ^ 21
  ready : Ready n D V op b
  free : op.path.getD i [] ∉ dots
  seek : ∀ f : Option (Slot × Nat), (named D V mine (op.path.getD i []) = match f with | none => [] | some y => [y]) → Files.seek D V op.path = .ok ⟨op.path.getD i [], t, mine, f⟩
  size : nb b 2 = op.data.length
  code : ∀ k : UInt64, (Change.g x 47 == k) = decide (op.code = k.toNat)
  once : nb b 18 ≤ 1
  next : Change.m x = lastName x (Change.tAB x) b
theorem closing (B : Base n D V op) (fine : op.path.all fineB = true) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (en : i + 1 = op.path.length)
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : Closing x n D V op i t b mine := by
  obtain ⟨N, list, marks, rest, S, cN⟩ := G.ex
  have hx := G.small; have hx' : x.length < 2 ^ 42 := by omega
  obtain ⟨l, H⟩ := G.here; have hi := G.name; have few := B.sent.few; have bl := G.long
  have Rb : Ready n D V op b := ⟨bl, G.nums, G.lows⟩
  have pne : op.path ≠ [] := by rintro e; rw [e] at hi; simp at hi
  have tk : op.path.take i = op.path.dropLast := by rw [List.dropLast_eq_take]; congr 1; omega
  have gl : op.path.getD i [] = op.path.getLastD [] := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, show op.path.length - 1 = i by omega]
  have fa : fineB (op.path.getD i []) = true := List.all_eq_true.1 fine _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  have da := fine_dots fa
  have sk : ∀ {f}, (named D V mine (op.path.getD i []) = match f with | none => [] | some y => [y]) → seek D V op.path = .ok ⟨op.path.getD i [], t, mine, f⟩ := fun {f} e => by
    unfold Files.seek; rw [if_neg (by rw [fine]; simp [pne]), ← tk, G.go]; dsimp only; rw [H.run]; dsimp only; rw [← gl, e]; cases f <;> rfl
  have g47 : (Change.g x 47).toNat = op.code := (S.nr hx' (i := 47) (by decide)).trans cN.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have g3 : (Change.g x 3).toNat = op.path.length := (S.nr hx' (i := 3) (by decide)).trans cN.val.2.2.1
  have isk : ∀ k : UInt64, (Change.g x 47 == k) = decide (op.code = k.toNat) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, g47, decide_eq_true_iff]
  have b16 : (bget b 16).toNat = i := G.which
  have i1 : (bget b 16 + 1).toNat = i + 1 := by rw [UInt64.toNat_add, b16]; simp only [UInt64.reduceToNat]; omega
  have m := G.next; unfold Change.chosen at m; dsimp only at m
  split at m
  · exact absurd h' (stop_not m (by decide))
  rename_i k1; rw [Fat.lt', bget_nb] at k1; simp only [UInt64.reduceToNat] at k1
  rw [if_pos (by rw [beq_iff_eq, u64_nat, i1, g3]; exact en)] at m
  exact ⟨hx, Rb, da, fun f e => sk e, G.nums.val.2.1, isk, by omega, m⟩
/-- the name is not there: a place for it, and the last round begins, for the operation `op'` -/
theorem free_ends (B : Base n D V op) {op' : Op} (B' : Base n D V op') (T : SameAs D V op op') (cd : op'.code = 0 ∨ op'.code = 4) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (C : Closing x n D V op i t b mine) (en : i + 1 = op.path.length) (k0 : nb b 18 = 0)
    {c : Buf} (cl : c.length = b.length) (c47 : nb c 47 = op'.code) (kc : ∀ j, j ≠ 54 → j ≠ 47 → nb c j = nb b j) (cs : Small c) (m : Change.m x = Change.ask x (Change.pick c))
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : ∃ x' k' w, Agrees x' n D V op' w ∧ Run k' x' := by
  have pe : op'.path = op.path := by rcases T with rfl | ⟨p, rfl, rfl, _⟩ <;> rfl
  have nm : op'.names = op.names := by rcases T with rfl | ⟨p, rfl, rfl, _⟩ <;> rfl
  have sec : ∀ j, j ≠ 47 → second n D V op' j = second n D V op j := by
    rcases T with rfl | ⟨p, rfl, rfl, _⟩
    · exact fun _ _ => rfl
    · intro j hj; unfold second oneth zeroth; simp only [if_neg hj]; rfl
  have three : op'.code = 3 ↔ op.code = 3 := by rcases T with rfl | ⟨p, rfl, rfl, _⟩; exact Iff.rfl; simp [Op.code]
  obtain ⟨N, list, marks, rest, S, cN⟩ := G.ex
  obtain ⟨hx, Rb, da, sk, g2, isk, b1, _⟩ := C
  obtain ⟨l, H⟩ := G.here; have bl := G.long
  obtain ⟨o18, o55⟩ := G.scan.often
  have em : named D V mine (op.path.getD i []) = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨P, pl, pk, ps⟩ := Scan.place B.fits H.mine_single (run_ok _ _ _ H.run) (by rw [cl]; omega) (G.scan.free (b' := c) k0 fun j q h => kc j h (by rintro rfl; revert q; decide)) (by rw [kc 17 (by decide) (by decide)]; exact G.nums.val.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [kc 33 (by decide) (by decide), kc 39 (by decide) (by decide)]; exact G.last)
  generalize Change.pick c = f at P pl pk ps m
  have fk : ∀ j, j ∉ [17, 19, 20, 27, 54, 47] → nb f j = nb b j := fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [pk j (by simp [hj]), kc j hj.2.2.2.2.1 hj.2.2.2.2.2]
  have cf : Const' n D V op' (nb f) := fun j hj => by
    show (if j = 17 then 0 else nb f j) = _; by_cases q : j = 17
    · subst q; rfl
    · rw [if_neg q]; by_cases q2 : j = 47
      · subst q2; rw [pk 47 (by decide), c47]; rfl
      · rw [fk j (by revert q2; revert q; revert hj; revert j; decide), sec j q2]; exact G.nums j hj
  rw [← nm] at S
  obtain ⟨x', N', marks', S', n0, e, cN', hx2, h''⟩ := ask_out B' (by rw [pe]) three S hx cN (by rw [pl, cl]; exact bl) cf (ps cs) m h'
  have g : ∀ {j : UInt64}, j.toNat < 64 → j.toNat ≠ 0 → j.toNat ≠ 15 → nr x' j = nb f j.toNat := fun h h1 h2 => (S'.nr (by omega) h).trans (e _ h h1 h2)
  have E := one_ends B' (f := none) (mine := mine) (t := t) S' n0 cN' hx2 (by rw [pe]; exact en) (by rw [e 16 (by decide) (by decide) (by decide), fk 16 (by decide)]; exact G.which) (fun q => by cases q) (by rw [e 18 (by decide) (by decide) (by decide), fk 18 (by decide)]; exact k0)
    (by rw [e 57 (by decide) (by decide) (by decide), fk 57 (by decide)]; exact G.up) (fun _ _ q => by cases q) fun _ => by
      rw [pe]; refine ⟨by rw [g (j := 17) (by decide) (by decide) (by decide)]; exact P.long, ?_, ?_⟩
      · rw [g (j := 19) (by decide) (by decide) (by decide), g (j := 20) (by decide) (by decide) (by decide), g (j := 27) (by decide) (by decide) (by decide), g (j := 33) (by decide) (by decide) (by decide), g (j := 34) (by decide) (by decide) (by decide), g (j := 35) (by decide) (by decide) (by decide), g (j := 36) (by decide) (by decide) (by decide)]; exact P.here
      · rw [g (j := 37) (by decide) (by decide) (by decide), g (j := 39) (by decide) (by decide) (by decide)]; exact P.full
  have W := sk none em
  refine ⟨x', k, _, ⟨E, by rw [pe]; exact W, (fun _ _ _ _ q => by cases q), ?_, fun _ r q => ?_, fun p q => ?_, fun q => by omega⟩, h''⟩
  · cases op' with
    | write p dat => exact B'.size rfl
    | mkdir p => exact Nat.zero_le _
    | _ => simp [Op.code] at cd
  · cases op' with
    | write p dat => unfold writes at q; dsimp only at q; exact make_err q
    | mkdir p => unfold writes at q; dsimp only at q; exact make_err q
    | _ => simp [Op.code] at cd
  · subst q; simp [Op.code] at cd
theorem chosen_free (B : Base n D V op) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (C : Closing x n D V op i t b mine) (en : i + 1 = op.path.length) (k0 : nb b 18 = 0)
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : ∃ x' k' w op', SameAs D V op op' ∧ Agrees x' n D V op' w ∧ Run k' x' := by
  obtain ⟨hx, Rb, da, sk, g2, isk, b1, m⟩ := id C
  have R54 := Rb.set (i := 54) (v := 0) (by decide) (by decide)
  unfold lastName at m; dsimp only at m; rw [isk, isk, isk, isk, isk, isk, isk] at m; simp only [UInt64.reduceToNat] at m
  rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact k0)] at m
  have k54 : ∀ j, j ≠ 54 → nb (bset b 54 0) j = nb b j := fun j hj => nb_other _ (by simpa using hj) _
  by_cases cd : op.code = 0 ∨ op.code = 4
  · rw [if_pos (by simpa using cd)] at m
    obtain ⟨x', k', w, a, r⟩ := free_ends B B (.inl rfl) cd G C en k0 (c := bset b 54 0) (set_len ..) (by rw [k54 47 (by decide)]; exact Rb.nums.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (fun j h _ => k54 j h) R54.lows m h'
    exact ⟨x', k', w, op, .inl rfl, a, r⟩
  · rw [if_neg (by simpa using cd)] at m; split at m
    · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, u64_nat, bget_nb] at q; obtain ⟨q1, q2⟩ := q
      cases op with
      | append p dat =>
        have d0 : dat = [] := List.eq_nil_of_length_eq_zero (g2.symm.trans q2)
        subst d0
        have B' : Base n D V (.write p []) := by
          obtain ⟨a1, ⟨a2, a3, a4, a5, a6⟩, a7, a8, _⟩ := B
          refine ⟨a1, ⟨a2, a3, fun _ _ q => (by cases q), a5, a6⟩, a7, fun j hj => ?_, fun _ => Nat.zero_le _⟩
          by_cases q : j = 47
          · subst q; exact (by decide : 0 < 2 ^ 32)
          · have := a8 j hj; revert this; unfold second oneth zeroth; simp only [if_neg q]; exact id
        have em : named D V mine ((Op.append p []).path.getD i []) = [] := by
          have := G.scan.often.1; exact List.eq_nil_of_length_eq_zero (by omega)
        have T : SameAs D V (.append p []) (.write p []) := .inr ⟨p, rfl, rfl, fun w hw => by have := sk none em; cases (show seek D V p = _ from this).symm.trans hw; rfl⟩
        have n47 : nb (bset b 47 0) 47 = 0 := by simp [nbs, set_len, G.long]
        obtain ⟨x', k', w, a, r⟩ := free_ends B B' T (.inl rfl) G C en k0 (c := bset (bset b 47 0) 54 0) (by simp only [set_len]) (by rw [nb_other _ (by decide)]; exact n47) (fun j h h2 => by rw [nb_other _ (by simpa using h), nb_other _ (by simpa using h2)]) ((Rb.lows.set _ (by decide)).set _ (by decide)) m h'
        exact ⟨x', k', w, _, T, a, r⟩
      | _ => simp [Op.code] at q1
    · exact absurd h' (stop_not m (by decide))
theorem chosen_there (B : Base n D V op) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (C : Closing x n D V op i t b mine) (en : i + 1 = op.path.length) (ofine : ∀ p q, op = .rename p q → fineB (q.getLastD []) = true) (nr : op.code ≠ 5) (k18 : nb b 18 = 1)
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : ∃ x' k' w, Agrees x' n D V op w ∧ Run k' x' := by
  obtain ⟨N, list, marks, rest, S, cN⟩ := G.ex
  obtain ⟨hx, Rb, da, sk, g2, isk, b1, m⟩ := C
  obtain ⟨l, H⟩ := G.here; have bl := G.long
  obtain ⟨o18, o55⟩ := G.scan.often
  have R54 := Rb.set (i := 54) (v := 0) (by decide) (by decide)
  unfold lastName at m; dsimp only at m; rw [isk, isk, isk, isk, isk, isk, isk] at m; simp only [UInt64.reduceToNat] at m
  have k0 : ¬ nb b 18 = 0 := by omega
  rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact k0)] at m
  obtain ⟨s, X, Y, em, sl, pl, n19, n20, n21, n22, n23, n49, sp⟩ := G.scan.one k18
  have St' : Stands D V op i mine s X := ⟨en, sl, Y, pl⟩
  have K : Knows' D V op i t s X b := ⟨⟨G.which, k18, ⟨n19, n20, n21, n22⟩, n49, G.up⟩, sp⟩
  have W := sk (some (s, X.length)) em
  have hown := own_some H da em
  have d16 : (bget b 23 &&& 16 = 0) ↔ ¬ isDir s.e := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, bget_nb, show UInt64.toNat 23 = 23 from rfl, n23]
    unfold isDir; rw [Classical.not_not, ← UInt8.toNat_inj, UInt8.toNat_and]; exact Iff.rfl
  have K54 : OneB D V (op.path.getD i []) i t s X (nb (bset b 54 0)) := by
    have k : ∀ j, j ≠ 54 → nb (bset b 54 0) j = nb b j := fun j hj => nb_other _ (by simpa using hj) _
    exact ⟨(k 16 (by decide)).trans K.one.b16, (k 18 (by decide)).trans K.one.b18, by rw [k 19 (by decide), k 20 (by decide), k 21 (by decide), k 22 (by decide)]; exact K.one.at', (k 49 (by decide)).trans K.one.b49, (k 57 (by decide)).trans K.one.up⟩
  cases op with
  | mkdir p => simp only [Op.code, decide_true, if_true] at m; exact absurd h' (stop_not m (by decide))
  | rename p new =>
    simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c1; rw [Fat.lt', bget_nb] at c1; simp only [UInt64.reduceToNat] at c1
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c2; rw [Bool.or_eq_true, beq_iff_eq, u64_nat, bget_nb] at c2
    have c55 : nb b 55 = 0 := by have : nb b 55 ≠ 1 := fun q => c2 (.inl q)
                                 omega
    obtain ⟨x', E, h''⟩ := ask2_one B S hx cN St' Rb K m h'
    refine ⟨x', k, _, ⟨E, W, (fun _ _ _ _ _ q => by cases q), Nat.zero_le _, fun _ r q => ?_, fun _ _ => by simp, fun q => by cases q⟩, h''⟩
    have o : (named D V mine (new.getLastD [])).length = 0 := by rw [← c55, o55]; rfl
    unfold writes renamed at q; dsimp only at q; rw [if_neg (by rw [ofine _ _ rfl]; decide), if_neg (by omega), if_neg (by omega)] at q; cases q
  | rmdir p => exact absurd rfl nr
  | read p =>
    simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c1; rw [bne_iff_ne, ne_eq, Classical.not_not, d16] at c1
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c2
    have sz : le s.e 28 4 ≤ most := by
      rw [Fat.lt', UInt64.toNat_add, bget_nb, bget_nb, show UInt64.toNat 22 = 22 from rfl, show UInt64.toNat 2 = 2 from rfl, n22, g2] at c2
      have := Fat.le_lt s.e 4 28; have e : (Op.read p).data.length = 0 := rfl; simp only [UInt64.reduceToNat] at c2; unfold most; omega
    obtain ⟨x', E, h''⟩ := ask_one B S hx cN St' R54 K54 (by simp [Op.code]) m h'
    exact ⟨x', k, _, ⟨E, W, (fun _ _ _ _ _ q => by cases q), Nat.zero_le _, fun q => absurd rfl q, fun _ _ => by simp, fun _ => ⟨s, _, rfl, c1, sz⟩⟩, h''⟩
  | append p more =>
    simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c1; rw [bne_iff_ne, ne_eq, Classical.not_not, d16] at c1
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c2
    have sz : le s.e 28 4 + more.length ≤ most := by
      rw [Fat.lt', UInt64.toNat_add, bget_nb, bget_nb, show UInt64.toNat 22 = 22 from rfl, show UInt64.toNat 2 = 2 from rfl, n22, g2] at c2
      have := Fat.le_lt s.e 4 28; have := B.sent.data; have e : (Op.append p more).data.length = more.length := rfl; simp only [UInt64.reduceToNat] at c2; unfold most; omega
    obtain ⟨x', E, h''⟩ := ask_one B S hx cN St' R54 K54 (by simp [Op.code]) m h'
    refine ⟨x', k, _, ⟨E, W, fun s' i' p' m' q1 q2 => ?_, by show more.length ≤ _; omega, fun _ r q => ?_, fun _ _ => by simp, fun q => by cases q⟩, h''⟩
    · injection q1 with q1; injection q1 with q1 _; subst q1; injection q2 with _ q2; subst q2; exact sz
    · unfold writes at q; dsimp only at q; rw [if_neg c1] at q; split at q
      · contradiction
      · unfold longer at q; dsimp only at q; rw [if_neg (by omega)] at q; split at q
        · exact swap_err q
        · cases q
  | delete p =>
    simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c1; rw [bne_iff_ne, ne_eq, Classical.not_not, d16] at c1
    obtain ⟨x', E, h''⟩ := ask2_one B S hx cN St' Rb K m h'
    refine ⟨x', k, _, ⟨E, W, (fun _ _ _ _ _ q => by cases q), Nat.zero_le _, fun _ r q => ?_, fun _ _ => by simp, fun q => by cases q⟩, h''⟩
    unfold writes at q; dsimp only at q; rw [if_neg c1] at q; split at q
    · contradiction
    · cases q
  | write p dat =>
    simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
    split at m
    · exact absurd h' (stop_not m (by decide))
    rename_i c1; rw [bne_iff_ne, ne_eq, Classical.not_not, d16] at c1
    obtain ⟨x', E, h''⟩ := ask_one B S hx cN St' R54 K54 (by simp [Op.code]) m h'
    refine ⟨x', k, _, ⟨E, W, (fun _ _ _ _ _ q => by cases q), B.size rfl, fun _ r q => ?_, fun _ _ => by simp, fun q => by cases q⟩, h''⟩
    unfold writes at q; dsimp only at q; rw [if_neg c1] at q; split at q
    · contradiction
    · exact swap_err q
theorem chosen_rmdir {p : Path} (B : Base n D V (.rmdir p)) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V (.rmdir p) i b t mine) (C : Closing x n D V (.rmdir p) i t b mine) (en : i + 1 = (Op.rmdir p).path.length) (k18 : nb b 18 = 1)
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : ∃ x' k' w, Agrees x' n D V (.rmdir p) w ∧ Run k' x' := by
  obtain ⟨N, list, marks, rest, S, cN⟩ := G.ex
  obtain ⟨hx, Rb, da, sk, g2, isk, b1, m⟩ := C
  obtain ⟨l, H⟩ := G.here; have bl := G.long
  obtain ⟨o18, o55⟩ := G.scan.often
  have R54 := Rb.set (i := 54) (v := 0) (by decide) (by decide)
  unfold lastName at m; dsimp only at m; rw [isk, isk, isk, isk, isk, isk, isk] at m; simp only [UInt64.reduceToNat] at m
  have k0 : ¬ nb b 18 = 0 := by omega
  rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact k0)] at m
  obtain ⟨s, X, Y, em, sl, pl, n19, n20, n21, n22, n23, n49, sp⟩ := G.scan.one k18
  have St' : Stands D V (.rmdir p) i mine s X := ⟨en, sl, Y, pl⟩
  have K : Knows' D V (.rmdir p) i t s X b := ⟨⟨G.which, k18, ⟨n19, n20, n21, n22⟩, n49, G.up⟩, sp⟩
  have W := sk (some (s, X.length)) em
  have hown := own_some H da em
  have d16 : (bget b 23 &&& 16 = 0) ↔ ¬ isDir s.e := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, bget_nb, show UInt64.toNat 23 = 23 from rfl, n23]
    unfold isDir; rw [Classical.not_not, ← UInt8.toNat_inj, UInt8.toNat_and]; exact Iff.rfl
  have K54 : OneB D V ((Op.rmdir p).path.getD i []) i t s X (nb (bset b 54 0)) := by
    have k : ∀ j, j ≠ 54 → nb (bset b 54 0) j = nb b j := fun j hj => nb_other _ (by simpa using hj) _
    exact ⟨(k 16 (by decide)).trans K.one.b16, (k 18 (by decide)).trans K.one.b18, by rw [k 19 (by decide), k 20 (by decide), k 21 (by decide), k 22 (by decide)]; exact K.one.at', (k 49 (by decide)).trans K.one.b49, (k 57 (by decide)).trans K.one.up⟩
  simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, Bool.true_or, Bool.false_or, if_false, if_true] at m
  split at m
  · exact absurd h' (stop_not m (by decide))
  rename_i c1; rw [beq_iff_eq, d16, Classical.not_not] at c1
  have old : ∃ mine2, run D V 4096 (cluster s.e) = some mine2 := by
    have es := all_rows _ _ _ H.run
    have fl : (ends D V mine).filter (fun e => decide (Dir.listed e ∧ e.take 11 = (Op.rmdir p).path.getD i [])) = [s.e] := by rw [← named_those, em]; rfl
    rw [those_listed da] at fl
    obtain ⟨_, K0⟩ := H.kin; obtain ⟨_, _, K1, _⟩ := (H.way.snoc _ es fl c1).mem _ K0
    cases K1 with | cons h1 _ _ _ _ => exact ⟨_, h1⟩
  obtain ⟨mine2, hr⟩ := old
  obtain ⟨C, ne⟩ := run_chained _ hr
  have ck := run_ok _ _ _ hr (cluster s.e) (by cases hm : mine2 with | nil => exact absurd hm ne | cons a l => rw [hm] at C; rw [C.1]; simp)
  have ck2 := ck.2; have tp := H.top
  have c21 : (bget b 21 + 1).toNat = cluster s.e + 1 := by rw [UInt64.toNat_add, bget_nb, show UInt64.toNat 21 = 21 from rfl, n21]; simp only [UInt64.reduceToNat]; omega
  have R6 := ((Rb.set (i := 0) (v := 6) (by decide) (by decide)).set (i := 12) (v := bget b 21 + 1) (by decide) (by rw [c21]; omega)).set (i := 13) (v := 0) (by decide) (by decide)
  have k6 : ∀ j ∈ kept', nb (bset (bset (bset b 0 6) 12 (bget b 21 + 1)) 13 0) j = nb b j := fun j hj => by
    rw [nb_other _ (by rintro rfl; revert hj; decide), nb_other _ (by rintro rfl; revert hj; decide), nb_other _ (by rintro rfl; revert hj; decide)]
  obtain ⟨x', list', R', G', h''⟩ := goes_out B S hx cN (done := []) (R := mine2) hr ne R6 (by simp [nbs, set_len, bl]) (by simp [nbs, set_len, bl]) (K.same k6) ⟨cluster s.e, C, by rw [if_neg ne, ← c21]; simp [nbs, set_len, bl]⟩ (by simp [Files.places]) (by simp [Files.places]) m h'
  obtain ⟨⟨old, o1, o2⟩, x2, k2, E, h3⟩ := goes_end B St' k x' _ _ _ G' h''
  refine ⟨x2, k2, _, ⟨E, W, (fun _ _ _ _ _ q => by cases q), Nat.zero_le _, fun _ r q => ?_, fun _ _ => by simp, fun q => by cases q⟩, h3⟩
  unfold writes at q; dsimp only at q; rw [if_pos c1] at q; unfold emptied at q; rw [all_rows _ _ _ o1, o1] at q; dsimp only at q
  rw [if_neg] at q
  · cases q
  · rw [List.any_eq_true]; rintro ⟨r, r1, r2⟩; exact o2 r r1 (by simpa [Keeps] using r2)
theorem chosen_last (B : Base n D V op) (fine : op.path.all fineB = true) (ofine : ∀ p q, op = .rename p q → fineB (q.getLastD []) = true) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (en : i + 1 = op.path.length)
    {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) : ∃ x' k' w op', SameAs D V op op' ∧ Agrees x' n D V op' w ∧ Run k' x' := by
  have C := closing B fine G en h'
  have b1 := C.once
  by_cases k0 : nb b 18 = 0
  · exact chosen_free B G C en k0 h'
  · have same : (∃ x' k' w, Agrees x' n D V op w ∧ Run k' x') → ∃ x' k' w op', SameAs D V op op' ∧ Agrees x' n D V op' w ∧ Run k' x' := fun ⟨x', k', w, a, r⟩ => ⟨x', k', w, op, .inl rfl, a, r⟩
    apply same; cases op with
    | rmdir p => exact chosen_rmdir B G C en (by omega) h'
    | _ => exact chosen_there B G C en ofine (by simp [Op.code]) (by omega) h'
end Files
