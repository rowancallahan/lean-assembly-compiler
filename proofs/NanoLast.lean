-- SPDX-License-Identifier: GPL-2.0-only
import NanoPlan
/-! # nano = Lean, 9: the last round of write, append and mkdir -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-- the output `o` says what Lean says: its orders, or its reason -/
def Tell (D : Disk) (data o : List UInt8) : Except Reason (List Writes) → Prop
  | .ok gs => ∃ o', o = Change.fin o' ∧ Says D data (Change.w4 [] 0) o' (orders gs)
  | .error .full => o = Change.stop 4
  | .error .crowded => o = Change.stop 5
  | .error _ => False
/-- what `last` needs to know of the new content: which clusters it gets, and that each sector is written right -/
structure Text (x : List UInt8) (D : Disk) (V : Vol) (data full : List UInt8) (cs : List Nat) (I : Nat → UInt64 → Prop) : Prop where
  begins : I 0 (Change.g x 21)
  right : ∀ j c h, cs[j]? = some c → I j h → Right1 x D V data full c j h ∧ ∀ t : UInt64, t.toNat = 512 * (j * V.per) → I (j + 1) (nextOld x t h)
attribute [local irreducible] Change.cut Change.zeros Change.old Change.table Change.count Change.known Change.nums Change.rcd Change.tAB Change.ans Change.w4 Change.take Change.text Change.sect Change.empty Change.ebytes
/-- the first group: the content, the table, the count -/
theorem prep_says (W : View x n D V) (F : Four x D V) (per : V.per ≤ 128) {b : Buf} {ws : Nat → Nat} (B : Words x V b ws) {new : List (Nat × Nat)} (R : Fresh x D D V new b 1) {full : List UInt8} {cs : List Nat} {I} (T : Text x D V data full cs I)
    (sub : cs.Sublist (List.range' 2 (V.top - 2))) (S : ∀ c < V.top, (ws c % 8 = 5 ∧ c ≠ nb b 45) ↔ c ∈ cs) (o : List UInt8) :
    Says D data o (Change.count x (Change.ans x + 1024) (Change.table x (Change.tAB x) 1 b (Change.text 65536 x (Change.tAB x) 2 0 (Change.g x 21) b o))) (wr (content V cs full ++ table D V new ++ unknown D V)) := by
  have tp := W.top; have len := sub.length_le; rw [List.length_range'] at len
  have X := text_says W per B cs I (by omega) T.right S 65536 2 0 (Change.g x 21) 0 cs o (by simp only [UInt64.reduceToNat]; omega) (by decide) (by simp) (Nat.zero_le _) (by simp) (filter_sub sub (List.nodup_range' ..)).symm T.begins
  rw [Nat.zero_mul, ← content_con] at X
  rw [wr_append, wr_append]; exact (X.trans (table_says W R B _)).trans (count_says W F _)
theorem prep_none (F : Fits n D V) {cs : List Nat} (h : ∀ c ∈ cs, ok V c) (full : List UInt8) : content V cs full ++ table D V (links cs) ++ unknown D V = [] ↔ cs = [] ∧ unknown D V = [] := by
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff, table_none rfl F fun y m => (h _ (links_fst cs y m)).2]
  have l : links cs = [] ↔ cs = [] := by
    constructor
    · intro e; have := links_nodup cs; rw [e] at this; exact this.symm
    · rintro rfl; rfl
  rw [l]; constructor
  · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨rfl, b⟩; exact ⟨⟨rfl, rfl⟩, b⟩
theorem known_zero (x : List UInt8) (p : UInt64) : (Change.known x p == 0) = !(Change.known x p == 1) := by unfold Change.known; split <;> rfl
/-- a group ends with a flush, but not an empty one -/
theorem flush_says {o o' : List UInt8} {g : Writes} (h : Says D data o o' (wr g)) {c : Bool} (e : c = decide (g = [])) : Says D data o (if c then o' else Change.rcd o' 4 0 0) (if g = [] then [] else wr g ++ [.flush]) := by
  by_cases q : g = []
  · rw [e, if_pos q, if_pos (by simpa using q)]; rw [q] at h; exact h
  · rw [e, if_neg q, if_neg (by simpa using q)]; exact h.trans (.flush _)
/-- the sector with the entry in its place -/
theorem entry_sector (W : View x n D V) (F : Four x D V) (a0 : Change.ans x ≠ 0) (h16 : nr x 20 < 16) {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) (o : List UInt8) :
    (patch (D (nr x 19)) (32 * nr x 20) e).length = 512 ∧ Change.sect 512 x (Change.ans x) 0 (32 * Change.g x 20) 999 b o = o ++ patch (D (nr x 19)) (32 * nr x 20) e := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full
  have pl : (patch (D (nr x 19)) (32 * nr x 20) e).length = 512 := by rw [patch_len (by rw [hD, E.len]; omega), hD]
  have a : (32 * Change.g x 20).toNat = 32 * nr x 20 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; show 32 * nr x 20 % _ = _; omega
  refine ⟨pl, sect_eq hx W.top W.below E (hD _) pl (.inr ⟨a0, F.one⟩) o (by rw [a]; omega) fun j hj => ?_⟩
  rw [a]; by_cases q : 32 * nr x 20 ≤ j ∧ j < 32 * nr x 20 + 32
  · rw [if_pos q]; have := patch_in (b := D (nr x 19)) (new := e) (i := 32 * nr x 20) (j := j - 32 * nr x 20) (by rw [hD, E.len]; omega) (by rw [E.len]; omega)
    rwa [show 32 * nr x 20 + (j - 32 * nr x 20) = j by omega] at this
  · rw [if_neg q, patch_get (by rw [hD, E.len]; omega) (by rw [E.len]; omega), if_neg (by simp only [UInt64.reduceToNat]; omega)]
/-- the old entry with a new cluster and size -/
theorem old_entry (W : View x n D V) (F : Four x D V) (h16 : nr x 20 < 16) {b : Buf} {w : Nat → Nat} {p q r : Nat} (T : Took x V b w p q r) (c z : UInt64) :
    Entry x V (Change.ebytes 32 x 0 (Change.ans x + 32 * Change.g x 20) 0 c z b) w q (points (row D (nr x 19, nr x 20)) c.toNat z.toNat) := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have hD := W.fits.full; have l : (row D (nr x 19, nr x 20)).length = 32 := ent_len (hD _) h16
  have an := F.one.1; rw [hD] at an
  have a : (Change.ans x + 32 * Change.g x 20).toNat = (Change.ans x).toNat + 32 * nr x 20 := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; show ((Change.ans x).toNat + 32 * nr x 20 % _) % _ = _; omega
  refine T.entry (points_len l _ _) fun i hi => ebyte_eq l hi fun _ _ => ?_
  rw [beq_self_eq_true, Bool.true_or, if_pos rfl]
  have s := F.one.sub (32 * nr x 20) 32 (by rw [hD]; omega); rw [← a] at s
  exact at_byte (l := row D (nr x 19, nr x 20)) s hx i (by rw [l]; exact hi)
/-- the first group, and the second: the sector with the entry -/
def prep (x : List UInt8) (c : Buf) : List UInt8 := Change.count x (Change.ans x + 1024) (Change.table x (Change.tAB x) 1 c (Change.text 65536 x (Change.tAB x) 2 0 (Change.g x 21) c (Change.w4 [] 0)))
def switch1 (x : List UInt8) (k : UInt64) (c : Buf) : List UInt8 :=
  Change.rcd (Change.sect 512 x (Change.ans x) 0 (32 * Change.g x 20) 999 c (Change.rcd (if k == 0 && Change.known x (Change.ans x + 1024) == 0 then prep x c else Change.rcd (prep x c) 4 0 0) 2 (Change.g x 19) 0)) 4 0 0
theorem switch_says (W : View x n D V) (F : Four x D V) (a0 : Change.ans x ≠ 0) (h16 : nr x 20 < 16) {c : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V c w m e) {k : UInt64} {os : List Order}
    (h : Says D data (Change.w4 [] 0) (if k == 0 && Change.known x (Change.ans x + 1024) == 0 then prep x c else Change.rcd (prep x c) 4 0 0) os) :
    Says D data (Change.w4 [] 0) (switch1 x k c) (os ++ (wr [(nr x 19, patch (D (nr x 19)) (32 * nr x 20) e)] ++ [.flush])) := by
  unfold switch1; generalize (if k == 0 && Change.known x (Change.ans x + 1024) == 0 then prep x c else Change.rcd (prep x c) 4 0 0) = o at h ⊢
  have se := entry_sector W F a0 h16 E (Change.rcd o 2 (Change.g x 19) 0)
  rw [se.2]; exact h.trans ((Says.sector (nr_lt x 19) se.1).trans (.flush _))
/-! ## An old entry gets new clusters -/
theorem last_swap (W : View x n D V) (F : Four x D V) (per : V.per ≤ 128) (a0 : Change.ans x ≠ 0) (h16 : nr x 20 < 16) (z44 : nr x 44 = 0) (z45 : nr x 45 = 0) (z46 : nr x 46 = 0) (g17 : nr x 17 = 0) (g18 : nr x 18 = 1)
    {full : List UInt8} {k : UInt64} (hk : k.toNat = clusters V full.length) (k32 : k.toNat < 2 ^ 32) {I} (T : Text x D V data full (spare D V k.toNat) I)
    (sz : (Change.g x 2 + (if Change.g x 47 == 1 then Change.g x 22 else 0)).toNat = full.length)
    {s : Slot} (hs : (s.sector, s.at') = (nr x 19, nr x 20)) (he : s.e = row D (nr x 19, nr x 20)) {old : List Nat} (o0 : nr x 22 = 0 ↔ old = []) (ch : old ≠ [] → Chained D V (nr x 21) old) (once : old.Nodup) (busy : ∀ c ∈ old, ok V c ∧ Fat.after D V c ≠ 0) :
    Tell D data (Change.last x (Change.tAB x) k (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew))) (swap D V s old full) := by
  have tp := W.top; have fit := W.fits; have n32 := W.n32; have hD := fit.full
  have Z := Took.zero W; rw [z44, z45, z46] at Z
  have g17' : Change.g x 17 = 0 := (u64_nat _ _).2 g17
  have K := take_chain W 65536 k 2 0 _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega) Z (by decide) (by omega) fun h => absurd rfl h
  rw [if_pos rfl, if_pos rfl, List.nil_append, Nat.zero_add, show frees D V (UInt64.toNat 2) k.toNat = spare D V k.toNat from rfl] at K
  unfold Change.last; dsimp only; rw [g17']
  generalize Change.take 65536 x (Change.tAB x) 2 k 0 0 (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) = e at K ⊢
  generalize hn : spare D V k.toNat = new at K T
  have nk : new.length ≤ k.toNat := by rw [← hn]; exact List.length_take_le ..
  have b44 : (bget e 44).toNat = new.length := K.got
  unfold swap; dsimp only; rw [← hk, hn]
  by_cases sh : new.length < k.toNat
  · rw [if_pos (by rw [Fat.lt', b44]; exact sh), if_pos sh]; rfl
  have nk : new.length = k.toNat := by omega
  rw [if_neg (by rw [Fat.lt', b44]; exact sh), show ((0 : UInt64) == 1) = false from rfl, Bool.false_and, if_neg Bool.false_ne_true, if_pos (by rw [beq_iff_eq, u64_nat]; exact g18), if_neg sh]
  have nok : ∀ c ∈ new, ok V c := fun c m => spare_ok (hn ▸ m)
  have nfree : ∀ c ∈ new, Fat.after D V c = 0 := fun c m => spare_free (hn ▸ m)
  have keys := links_nodup new; have none' : new.Nodup := hn ▸ spare_single D V _
  have P : Plan V (fun d => if d ∈ old then 4 else wl (links new) (fun _ => 0) d) (links new) (old.map (·, 0)) :=
    plan_old (by rw [keys]; exact none') (fun y m => ⟨(nok _ (links_fst new y m)).2, links_snd (by omega) new nok y m⟩) once (fun c m => (busy c m).1.2) fun y m m' => (busy _ m').2 (nfree _ (links_fst new y m))
  -- the buffer behind `old`
  have K' : Took x V (if Change.g x 22 == 0 then e else Change.old 65536 x (Change.tAB x) (Change.g x 21) e) (fun d => if d ∈ old then 4 else wl (links new) (fun _ => 0) d) new.length 0 (new.headD 0) := by
    by_cases q : old = []
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact o0.2 q)]; exact K.same_words fun d _ => by rw [q, if_neg (by simp)]
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact fun h => q (o0.1 h))]
      exact old_took W 65536 old _ _ _ _ _ _ (ch q) (Fat.below 65536 old once fun a m => by have := (busy a m).1.2; omega) K
  have E := old_entry W F h16 K' (bget e 46) (Change.g x 2 + (if Change.g x 47 == 1 then Change.g x 22 else 0))
  rw [show (bget e 46).toNat = new.headD 0 from K.file, sz, ← he] at E
  generalize Change.ebytes 32 x 0 _ 0 (bget e 46) _ _ = c at E ⊢
  have F1 := P.first W E.words
  have sub : new.Sublist (List.range' 2 (V.top - 2)) := hn ▸ (List.take_sublist _ _).trans List.filter_sublist
  have pr := prep_says W F per E.words F1 T sub (fun d hd => by
    rw [E.dir]; constructor
    · rintro ⟨h, _⟩; apply Classical.byContradiction; intro m; split at h
      · cases h
      · rw [wl_out fun a m' => m (links_fst new _ m')] at h; cases h
    · intro m; obtain ⟨a, m'⟩ := key_mem.2 (show d ∈ (links new).map (·.1) by rw [keys]; exact m)
      rw [if_neg fun h => (busy _ h).2 (nfree _ m), wl_in (by rw [keys]; exact none') m']; exact ⟨by omega, by have := (nok _ m).1; omega⟩) (Change.w4 [] 0)
  have fl := flush_says pr (c := k == 0 && Change.known x (Change.ans x + 1024) == 0) (by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, prep_none fit nok, unknown_none W F, Bool.and_eq_true, beq_iff_eq, u64_nat, known_zero, ← nk]; simp)
  have two := switch_says W F a0 h16 E fl
  have G : Good n (content V new full ++ table D V (links new) ++ unknown D V) := ((content_good fit nok full).append (table_good fit hD rfl fun y m => (nok _ (links_fst new y m)).2)).append (unknown_good fit)
  have h1 : s.sector = nr x 19 := congrArg Prod.fst hs; have h2 : s.at' = nr x 20 := congrArg Prod.snd hs
  have tn : table (carry D (content V new full ++ table D V (links new) ++ unknown D V)) V (old.map (·, 0)) = [] ↔ old = [] := by
    rw [table_none (carry_zero G) fit fun y m => by obtain ⟨c, m', rfl⟩ := List.mem_map.1 m; exact (busy c m').1.2]; simp
  refine ⟨if (Change.g x 22 == 0) then switch1 x k c else Change.rcd (Change.table x (Change.tAB x) 2 c (switch1 x k c)) 4 0 0, ?_, ?_⟩
  · unfold switch1 prep; cases (Change.g x 22 == 0) <;> rfl
  · rw [orders_cons, orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (by simp : ¬ [(s.sector, _)] = ([] : Writes)), h1, h2]
    by_cases q : old = []
    · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact o0.2 q), if_pos (tn.2 q), List.append_nil]; exact two
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact fun h => q (o0.1 h)), if_neg fun h => q (tn.1 h)]
      have F2 := P.second W E.words G (fun w m => by simp [m]) fun w m => by
        rcases List.mem_append.1 m with m | m
        · rcases List.mem_append.1 m with m | m
          · exact .inr (content_aside fit _ _ w m)
          · exact .inl m
        · exact .inr (unknown_aside w m)
      have := two.trans ((table_says (data := data) W F2 E.words _).trans (.flush _))
      rw [List.append_assoc] at this; exact this
end Files
