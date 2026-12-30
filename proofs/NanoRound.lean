-- SPDX-License-Identifier: GPL-2.0-only
import NanoFits
import Others
/-! # nano = Lean, 12: the whole last round -/
namespace Files
open Fat (At le Vol ok first cluster isDir vol)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
def Op.code : Op → Nat | .write _ _ => 0 | .append _ _ => 1 | .delete _ => 2 | .rename _ _ => 3 | .mkdir _ => 4 | .rmdir _ => 5 | .read _ => 6
/-- are these pieces of the name `a` -/
def pieceB (a : Name) (s : Slot) : Bool := decide (s.e.getD 0 0 ≠ 0xE5 ∧ Dir.piece s.e = true ∧ s.e.getD 13 0 = Dir.sumOf a)
/-- **What the state says when the last round begins**: the volume, the table, the last four sectors, and the place in the directory -/
structure Ends (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (w : Spot) : Prop where
  view : View x n D V
  four : Four x D V
  round : nr x 0 = 5
  code : nr x 47 = op.code
  size : nr x 2 = op.data.length
  zero : nr x 44 = 0 ∧ nr x 45 = 0 ∧ nr x 46 = 0
  name : At x (256 + 11 * Change.g x 16).toNat w.a
  other : ∀ p q, op = .rename p q → At x (Change.nam x).toNat (q.getLastD [])
  up : nr x 57 = if w.up = V.root then 0 else w.up
  found : nr x 18 = if w.found.isSome then 1 else 0
  here : ∀ s i, w.found = some (s, i) → (s.sector, s.at') = (nr x 19, nr x 20) ∧ nr x 20 < 16 ∧ nr x 21 = cluster s.e ∧ nr x 22 = le s.e 28 4 ∧ nr x 17 = 0
  before : ∀ s i, w.found = some (s, i) → op.code = 2 ∨ op.code = 3 ∨ op.code = 5 → nr x 49 = (((slots D V w.dir).take i).reverse.takeWhile (pieceB w.a)).length ∧
    ∀ X p Y, places V w.dir = X ++ p :: Y → X.length = i → Spots X p (min 20 (nr x 49)) (nr x 34) (nr x 54)
  place : w.found = none → Place x D V w.dir w.a
theorem ans_ge (x : List UInt8) : 256 ≤ (Change.ans x).toNat ∧ (Change.ans x).toNat < 2 ^ 50 := by
  have a3 := nr_lt x 3; have a15 := nr_lt x 15; have a9 := nr_lt x 9; have a11 := nr_lt x 11; have nm := nam_nat x
  have b : (Change.bat x).toNat = 256 + 11 * nr x 3 ∨ (Change.bat x).toNat = 256 + 11 * nr x 3 + 11 := by
    unfold Change.bat; rw [UInt64.toNat_add, nm]; split <;> simp only [UInt64.reduceToNat] <;> omega
  have m : (Change.mAP x).toNat = (Change.bat x).toNat + 4 * nr x 15 := by
    unfold Change.mAP; rw [UInt64.toNat_add, UInt64.toNat_mul, show (Change.g x 15).toNat = nr x 15 from rfl]; simp only [UInt64.reduceToNat]; omega
  have t : (Change.tAB x).toNat = (Change.mAP x).toNat ∨ (Change.tAB x).toNat = (Change.mAP x).toNat + nr x 9 := by
    unfold Change.tAB; rw [UInt64.toNat_add]; split
    · left; simp only [UInt64.reduceToNat]; omega
    · right; rw [show (Change.g x 9).toNat = nr x 9 from rfl]; omega
  have t40 : 256 ≤ (Change.tAB x).toNat ∧ (Change.tAB x).toNat < 2 ^ 40 := by omega
  clear t m b nm
  unfold Change.ans; generalize (Change.tAB x) = tb at t40 ⊢; rw [UInt64.toNat_add, UInt64.toNat_mul, show (Change.g x 11).toNat = nr x 11 from rfl]; simp only [UInt64.reduceToNat]; omega
theorem pieces_take (a : Name) {mine : List Nat} {X Y : List (Nat × Nat)} {p : Nat × Nat} (h : places V mine = X ++ p :: Y) :
    pieces a (slots D V mine) X.length = (X.reverse.take (min 20 (((slots D V mine).take X.length).reverse.takeWhile (pieceB a)).length)).map (slotOf D) := by
  have tk : (slots D V mine).take X.length = X.map (slotOf D) := by rw [slots_places, h, ← List.map_take, List.take_left' rfl]; rfl
  unfold pieces; rw [tk, ← List.map_reverse]
  have : ∀ l : List Slot, l.takeWhile (pieceB a) = l.take (l.takeWhile (pieceB a)).length := fun l => by
    have := List.takeWhile_prefix (l := l) (pieceB a); exact List.prefix_iff_eq_take.1 this
  show ((X.reverse.map (slotOf D)).takeWhile (pieceB a)).take 20 = _
  conv => lhs; rw [this]
  rw [List.take_take, List.map_take]
attribute [local irreducible] Change.gone Change.fits Change.last Change.zeros Change.nums Change.tAB Change.ans Change.need
/-- which last round; `read` has its own, `round_send` in NanoSend.lean -/
theorem round_five (x : List UInt8) (h : nr x 0 = 5) (n6 : (Change.g x 47 == 6) = false) : Change.m x = if Change.g x 47 == 2 || Change.g x 47 == 3 || Change.g x 47 == 5 then Change.gone x (Change.tAB x) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) else
    if Change.g x 47 == 1 && Change.wants x == Change.need (Change.g x 22) (Change.g x 4) then Change.fits x (Change.tAB x) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) else
    Change.last x (Change.tAB x) (Change.wants x + Change.g x 17) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) := by
  have e : Change.g x 0 = 5 := (u64_nat _ _).2 h
  have k : ∀ i : UInt64, i ≠ 5 → (Change.g x 0 == i) = false := fun i hi => by rw [e, Bool.eq_false_iff, ne_eq, beq_iff_eq]; exact fun q => hi q.symm
  unfold Change.m; dsimp only; rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 6 (by decide), show (Change.g x 0 != 5) = false by rw [bne, e]; rfl, n6]; simp only [Bool.false_eq_true, if_false]
theorem vol_per {b : List UInt8} (h : vol b = some V) : V.per ≤ 128 := by
  unfold vol at h; dsimp only at h; split at h
  · rename_i c; injection h with h; subst h; dsimp only; have := c.2.2.2.2.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  · cases h
theorem own_zero {e : List UInt8} {old : List Nat} (F : Fits n D V) (nd : ¬ isDir e) (h : own D V e = some old) : old.length = clusters V (le e 28 4) ∧ (le e 28 4 = 0 ↔ old = []) ∧ (old ≠ [] → Chained D V (cluster e) old) := by
  have pos := F.per
  unfold own at h; rw [if_neg nd] at h; split at h
  · rename_i z; split at h
    · injection h with h; subst h; exact ⟨by rw [z, clusters_none pos]; rfl, by simp [z], fun h => absurd rfl h⟩
    · cases h
  · rename_i z; have := chain_chained _ h; refine ⟨this.2, ?_, fun _ => this.1⟩
    refine iff_of_false z fun nil => ?_; rw [nil] at this
    have := this.2; have k := clusters_enough pos (le e 28 4); unfold clusters at k; rw [← this] at k; simp only [List.length_nil, Nat.zero_mul] at k; omega
theorem own_once {e : List UInt8} {old : List Nat} (hV : vol (D 0) = some V) (nd : ¬ isDir e) (h : own D V e = some old) : old.Nodup := by
  unfold own at h; rw [if_neg nd] at h; split at h
  · split at h
    · injection h with h; subst h; exact List.nodup_nil
    · cases h
  · exact Fat.chain_once D V hV _ _ _ h
theorem free_text {cs : List Nat} (I : Nat → UInt64 → Prop) {data full : List UInt8} {k : Nat} (hs : cs = spare D V k ∨ cs = (spare D V k).drop 1) (tp : V.top ≤ 65536) (b : I 0 (Change.g x 21))
    (r : ∀ j c h, cs[j]? = some c → j < 65536 → ok V c → I j h → Right1 x D V data full c j h ∧ ∀ t : UInt64, t.toNat = 512 * (j * V.per) → I (j + 1) (nextOld x t h)) : Text x D V data full cs I := by
  refine ⟨b, fun j c h hj hI => ?_⟩
  have m := List.mem_of_getElem? hj
  have mem : ∀ c ∈ cs, c ∈ spare D V k := fun c m => by rcases hs with e | e <;> rw [e] at m; exact m; exact List.mem_of_mem_drop m
  have nd : cs.Nodup := by rcases hs with e | e <;> rw [e]; exact spare_single D V k; exact (spare_single D V k).sublist (List.drop_sublist _ _)
  have l := Fat.below 65536 cs nd fun a m => by have := (spare_ok (mem a m)).2; omega
  have jl := (List.getElem?_eq_some_iff.1 hj).1
  exact r j c h hj (by omega) (spare_ok (mem c m)) hI
/-- **The last round of the nano program gives the orders of Lean's library**, or the same reason: too little space, or a directory that cannot get longer -/
theorem last_round (hD : Full D) (hV : vol (D 0) = some V) (hs : sound n D V = true) {op : Op} {w : Spot} (hw : seek D V op.path = .ok w) (E : Ends x n D V op w)
    (few : ∀ s i p m, w.found = some (s, i) → op = .append p m → le s.e 28 4 + m.length ≤ most) (few' : op.data.length ≤ most) (there : ∀ p, op = .append p [] → w.found ≠ none)
    (nr6 : op.code ≠ 6) (r : ∀ r, writes D V op w = .error r → r = .full ∨ r = .crowded) : Tell D op.data (Change.m x) (writes D V op w) := by
  have W := E.view; have F := E.four; have tp := W.top; have per := vol_per hV
  obtain ⟨pe, fp, ⟨l, H⟩, fd⟩ := seek_here hD hV tp hs hw
  have fa : fineB w.a = true := fp _ (by rw [pe]; simp)
  have da := fine_dots fa; have al := fine_len fa
  have g47 : (Change.g x 47).toNat = op.code := E.code
  have g2 : (Change.g x 2).toNat = op.data.length := E.size
  have g22 : (Change.g x 22).toNat = nr x 22 := rfl; have l22 := nr_lt x 22
  have an := ans_ge x
  have a0 : Change.ans x ≠ 0 := by rw [ne_eq, u64_nat]; simp only [UInt64.reduceToNat]; omega
  have a1 : Change.ans x + 512 ≠ 0 := by rw [ne_eq, u64_nat, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  obtain ⟨z44, z45, z46⟩ := E.zero
  have ms : most = 900000 := rfl
  have isk : ∀ k : UInt64, (Change.g x 47 == k) = decide (op.code = k.toNat) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, g47, decide_eq_true_iff]
  rw [round_five x E.round (by rw [isk]; exact decide_eq_false nr6)]
  have w0 : Change.wants x = if op.code = 4 then 1 else Change.need ((if op.code = 1 then Change.g x 22 else 0) + Change.g x 2) (Change.g x 4) := by
    unfold Change.wants; rw [isk, isk]; simp only [decide_eq_true_eq, UInt64.reduceToNat]
  rw [isk, isk, isk, isk]; simp only [UInt64.reduceToNat]
  rcases fd with ⟨fn, em⟩ | ⟨s, i, fs, em⟩
  · -- the name is free
    have L := E.place fn
    have g18 : nr x 18 ≠ 1 := by rw [E.found, fn]; decide
    have dok : ∀ c ∈ w.dir, ok V c ∧ Fat.after D V c ≠ 0 := fun c m => H.busy c (H.mine_sub m)
    -- both kinds of place
    have both : ∀ {mark : UInt8} {size k0 : Nat} {dat : Nat → List UInt8} {I : Nat → UInt64 → Prop}, Kind x mark size → (Change.wants x).toNat = k0 → k0 < 2 ^ 31 → (∀ cs k, (cs = spare D V k ∧ k = k0 ∨ cs = (spare D V k).drop 1 ∧ k = k0 + 1) → Text x D V op.data (dat (cs.headD 0)) cs I) →
        Tell D op.data (Change.last x (Change.tAB x) (Change.wants x + Change.g x 17) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew))) (make D V w.dir w.a mark size k0 dat) := by
      intro mark size k0 dat I M hk k31 T
      cases rm : room w.a (slots D V w.dir) with
      | none =>
        have g17 : (Change.g x 17).toNat = 1 := by have := L.long; rw [rm] at this; exact this
        have k1 : (Change.wants x + Change.g x 17).toNat = k0 + 1 := by rw [UInt64.toNat_add, hk, g17]; omega
        exact last_grow W F per z44 z45 z46 g18 dok L rm al E.name M k1 (by omega) (T _ _ (.inr ⟨rfl, k1⟩))
      | some sq =>
        obtain ⟨s, q⟩ := sq
        have g17 : (Change.g x 17).toNat = 0 := by have := L.long; rw [rm] at this; exact this
        have k1 : (Change.wants x + Change.g x 17).toNat = k0 := by rw [UInt64.toNat_add, hk, g17]; omega
        have := last_place W F per a0 a1 z44 z45 z46 g18 L rm al E.name M (k := Change.wants x + Change.g x 17) (dat := dat) (by omega) (T _ _ (.inl ⟨rfl, k1⟩))
        rw [k1] at this; exact this
    unfold writes at r ⊢; rw [fn] at r ⊢
    cases op with
    | read p => exact absurd rfl nr6
    | write p data =>
      dsimp only at r ⊢; simp only [Op.code, Nat.reduceEqDiff, decide_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, if_false] at *
      refine both (I := fun _ _ => True) ⟨by rw [isk]; rfl, by rw [isk]; exact g2⟩ ?_ ?_ fun cs k hc => free_text _ (hc.imp And.left And.left) tp trivial fun j c h _ hj hc _ => ⟨write_right W per E.code hj hc h, fun _ _ => trivial⟩
      · rw [w0, need_nat W per (by rw [UInt64.zero_add, g2]; omega), UInt64.zero_add, g2]; rfl
      · have : clusters V data.length ≤ data.length + V.per * 512 := by unfold clusters; have := Nat.div_le_self (data.length + V.per * 512 - 1) (V.per * 512); omega
        have : data.length ≤ most := few'; omega
    | mkdir p =>
      dsimp only at r ⊢; simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.or_false, Bool.false_and, Bool.false_eq_true, if_false, if_true] at *
      refine both (I := fun _ _ => True) ⟨by rw [isk]; rfl, by rw [isk]; rfl⟩ (by rw [w0]; rfl) (by decide) fun cs k hc => free_text _ (hc.imp And.left And.left) tp trivial fun j c h hj j6 ok' _ => ⟨?_, fun _ _ => trivial⟩
      have l1 : cs.length ≤ 1 := by
        rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        · exact List.length_take_le ..
        · rw [List.length_drop]; have : (spare D V (1 + 1)).length ≤ 1 + 1 := List.length_take_le ..; omega
      have jl := (List.getElem?_eq_some_iff.1 hj).1
      have j0 : j = 0 := by omega
      subst j0
      have hc' : cs.headD 0 = c := by cases cs with
        | nil => simp at hj
        | cons a t => simpa using hj
      rw [hc', ← E.up]; exact mkdir_right W per E.code j6 ok' h
    | append p m => cases m with
      | nil => exact absurd fn (there p rfl)
      | cons => cases r _ rfl with | inl h => cases h | inr h => cases h
    | delete p => cases r _ rfl with | inl h => cases h | inr h => cases h
    | rename p q => cases r _ rfl with | inl h => cases h | inr h => cases h
    | rmdir p => cases r _ rfl with | inl h => cases h | inr h => cases h
  · -- the name is there
    obtain ⟨X, Y, Wf, Xi, se⟩ := named_found (show (s, i) ∈ named D V w.dir w.a by rw [em]; simp)
    obtain ⟨r1, h16, h21, h22, g17⟩ := E.here s i fs
    have g18 : nr x 18 = 1 := by rw [E.found, fs]; rfl
    rw [r1] at se
    have bad : ∀ {α : Prop} {q : Reason}, (q = .full ∨ q = .crowded) → q ≠ .full → q ≠ .crowded → α := fun a b c => (a.elim b c).elim
    -- delete, rename, rmdir: where the pieces are
    have old3 : op.code = 2 ∨ op.code = 3 ∨ op.code = 5 → pieces w.a (slots D V w.dir) i = (X.reverse.take (min 20 (nr x 49))).map (slotOf D) ∧ Spots X (nr x 19, nr x 20) (min 20 (nr x 49)) (nr x 34) (nr x 54) := fun h => by
      obtain ⟨c, sp⟩ := E.before s i fs h
      rw [← Xi] at c ⊢; exact ⟨by rw [pieces_take w.a Wf.places, ← c], by have := sp X _ Y Wf.places Xi; rwa [r1] at this⟩
    unfold writes at r ⊢; rw [fs] at r ⊢
    cases op with
    | read p => exact absurd rfl nr6
    | mkdir p => exact bad (r _ rfl) (by simp) (by simp)
    | rename p q =>
      simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.true_or, if_true]
      dsimp only at r ⊢; unfold renamed at r ⊢; split
      · rename_i c; rw [if_pos c] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i c1; rw [if_neg c1] at r; split
      · rename_i c; rw [if_pos c] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i c2; rw [if_neg c2] at r; split
      · rename_i c; rw [if_pos c] at r; exact bad (r _ rfl) (by simp) (by simp)
      obtain ⟨pc, sp⟩ := old3 (.inr (.inl rfl)); rw [pc]
      exact gone_renames W F sp h16 E.code (fine_len (by simpa using c1)) (E.other p q rfl) r1 _
    | rmdir p =>
      simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.true_or, if_true]
      dsimp only at r ⊢; split
      · rename_i dr; rw [if_pos dr] at r; unfold emptied at r ⊢; split
        · rename_i es old e1 e2; rw [e1, e2] at r; dsimp only at r; split
          · rename_i c; rw [if_pos c] at r; exact bad (r _ rfl) (by simp) (by simp)
          · obtain ⟨pc, sp⟩ := old3 (.inr (.inr rfl)); rw [pc]
            have ch := run_chained _ e2
            have once : old.Nodup := by
              obtain ⟨k', l', _, _, _, K', sl, _, _, _⟩ := H.at
              have U := named_alone (D := D) (V := V) da em
              obtain ⟨_, _, _, lE, _, _, K2, s2, _⟩ := K'.under (H.single.sublist sl) (all_rows _ _ _ H.run) U dr
              cases K2 with
              | cons q1 _ _ _ _ => have := e2.symm.trans q1; injection this with this; subst this; exact s2.sublist (by simp only [List.append_assoc]; exact List.sublist_append_left _ _)
            exact gone_removes W F sp h16 (.inr E.code) (iff_of_true (.inl E.code) ch.2) (fun _ => by rw [h21]; exact ch.1) once (fun c m => (run_ok _ _ _ e2 c m).2) r1
        · rename_i nn; revert r; split
          · rename_i es old e1 e2; exact (nn es old e1 e2).elim
          · intro r; exact bad (r _ rfl) (by simp) (by simp)
      · rename_i dr; rw [if_neg dr] at r; exact bad (r _ rfl) (by simp) (by simp)
    | delete p =>
      simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.or_false, Bool.or_true, Bool.true_or, if_true]
      dsimp only at r ⊢; split
      · rename_i dr; rw [if_pos dr] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i nd; rw [if_neg nd] at r; split
      · rename_i ho; rw [ho] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i old ho; obtain ⟨o1, o2, o3⟩ := own_zero W.fits nd ho
      obtain ⟨pc, sp⟩ := old3 (.inl rfl); rw [pc]
      exact gone_removes W F sp h16 (.inl E.code) (by rw [E.code, h22]; simp only [Op.code, Nat.reduceEqDiff, false_or, ne_eq]; exact not_congr o2) (fun h => by rw [h21]; exact o3 h) (own_once hV nd ho) (fun c m => (own_ok ho c m).2) r1
    | write p data =>
      simp only [Op.code, Nat.reduceEqDiff, decide_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, if_false] at *
      split
      · rename_i dr; rw [if_pos dr] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i nd; rw [if_neg nd] at r; split
      · rename_i ho; rw [ho] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i old ho; obtain ⟨o1, o2, o3⟩ := own_zero W.fits nd ho
      have k1 : (Change.wants x + Change.g x 17).toNat = clusters V data.length := by
        rw [UInt64.toNat_add, show (Change.g x 17).toNat = 0 from g17, w0, need_nat W per (by rw [UInt64.zero_add, g2]; omega), UInt64.zero_add, g2, Nat.add_zero, Nat.mod_eq_of_lt]; · rfl
        have : clusters V data.length ≤ data.length + V.per * 512 := by unfold clusters; have := Nat.div_le_self (data.length + V.per * 512 - 1) (V.per * 512); omega
        have a : data.length ≤ most := few'; show clusters V data.length < _; omega
      have k2 : clusters V data.length < 2 ^ 32 := by
        have : clusters V data.length ≤ data.length + V.per * 512 := by unfold clusters; have := Nat.div_le_self (data.length + V.per * 512 - 1) (V.per * 512); omega
        have a : data.length ≤ most := few'; omega
      exact last_swap W F per a0 h16 z44 z45 z46 g17 g18 k1 (by rw [k1]; exact k2) (free_text (fun _ _ => True) (.inl rfl) tp trivial fun j c h _ hj hc _ => ⟨write_right W per E.code hj hc h, fun _ _ => trivial⟩)
        (by rw [isk]; simp only [UInt64.reduceToNat, Nat.reduceEqDiff, decide_false, Bool.false_eq_true, if_false, UInt64.add_zero]; exact g2) r1 se (by rw [h22]; exact o2) (fun h => by rw [h21]; exact o3 h) (own_once hV nd ho) fun c m => ⟨own_ok ho c m, own_busy ho c m⟩
    | append p m =>
      simp only [Op.code, Nat.reduceEqDiff, decide_false, decide_true, Bool.or_false, Bool.true_and, Bool.false_eq_true, if_false] at *
      generalize hO : (if (Change.wants x == Change.need (Change.g x 22) (Change.g x 4)) = true then Change.fits x (Change.tAB x) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)) else Change.last x (Change.tAB x) (Change.wants x + Change.g x 17) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew))) = O
      split
      · rename_i dr; rw [if_pos dr] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i nd; rw [if_neg nd] at r; split
      · rename_i ho; rw [ho] at r; exact bad (r _ rfl) (by simp) (by simp)
      rename_i old ho; obtain ⟨o1, o2, o3⟩ := own_zero W.fits nd ho
      have fw : nr x 22 + m.length ≤ 900000 := by have := few s i p m fs rfl; rw [← h22] at this; exact this
      have g2' : (Change.g x 2).toNat = m.length := g2
      have g17' : (Change.g x 17).toNat = 0 := g17
      have sum : (Change.g x 22 + Change.g x 2).toNat = nr x 22 + m.length := by rw [UInt64.toNat_add, g22, g2']; omega
      have ws : (Change.wants x).toNat = clusters V (nr x 22 + m.length) := by rw [w0, if_pos trivial, need_nat W per (by rw [sum]; omega), sum]
      have ns : (Change.need (Change.g x 22) (Change.g x 4)).toNat = clusters V (nr x 22) := by rw [need_nat W per (by rw [g22]; omega), g22]
      have eq : (Change.wants x == Change.need (Change.g x 22) (Change.g x 4)) = decide (clusters V (nr x 22 + m.length) = old.length) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, ws, ns, decide_eq_true_iff, o1, h22]
      have sz : nr x 22 ≤ old.length * V.per * 512 := by rw [o1, h22]; exact clusters_enough W.fits.per _
      have ds : (old.flatMap (Fat.bytes D V)).take (le s.e 28 4) ++ m = joined x D V old m := by unfold joined; rw [h22]
      have jl : (joined x D V old m).length = nr x 22 + m.length := by
        unfold joined; rw [List.length_append, List.length_take, flat_two, flat_len hD, flat_range]; omega
      have ch : old ≠ [] → Chained D V (nr x 21) old := fun h => by rw [h21]; exact o3 h
      have once := own_once hV nd ho
      rw [← hO]; unfold longer; dsimp only; rw [if_neg (show ¬ most < le s.e 28 4 + m.length by rw [← h22]; have : most = 900000 := rfl; omega), ds, jl, eq, ← h22]
      by_cases ft : clusters V (nr x 22 + m.length) = old.length
      · rw [if_pos (by simpa using ft), if_neg (fun h => h ft), ← jl]
        exact fits_says hV W F per a0 h16 E.size r1 se h21 h22 ch once (own_busy ho) (by rw [o1, h22]) (by rw [show nr x 2 = m.length from E.size]; exact ft) (by rw [show nr x 2 = m.length from E.size]; omega)
      · rw [if_neg (by simpa using ft), if_pos ft]
        have k1 : (Change.wants x + Change.g x 17).toNat = clusters V (joined x D V old m).length := by rw [UInt64.toNat_add, g17', ws, jl, Nat.add_zero, Nat.mod_eq_of_lt (by rw [← ws]; exact (Change.wants x).toNat_lt)]
        have k2 : clusters V (joined x D V old m).length < 2 ^ 32 := by
          rw [jl]; have : clusters V (nr x 22 + m.length) ≤ nr x 22 + m.length + V.per * 512 := by unfold clusters; have := Nat.div_le_self (nr x 22 + m.length + V.per * 512 - 1) (V.per * 512); omega
          omega
        exact last_swap W F per a0 h16 z44 z45 z46 g17 g18 k1 (by rw [k1]; exact k2)
          (free_text (OldAt x V old) (.inl rfl) tp (fun q => by
            have ne : old ≠ [] := by rintro rfl; simp at sz; omega
            cases old with
            | nil => exact absurd rfl ne
            | cons a t => rw [show (Change.g x 21).toNat = a from (ch ne).1.symm]; rfl)
            fun j c h hm hj hc I => ⟨append_right hV W per E.code (fun c m => ⟨own_ok ho c m, own_busy ho c m⟩) sz hj hc (spare_free (List.mem_of_getElem? hm)) I, fun t ht => append_next W per E.code ch sz hj I ht⟩)
          (by rw [isk]; simp only [UInt64.reduceToNat, decide_true, if_true]; rw [UInt64.add_comm, sum, jl]) r1 se (by rw [h22]; exact o2) ch once fun c m => ⟨own_ok ho c m, own_busy ho c m⟩
/-- a refusal, as the one outside reads it -/
theorem stop_obeys {m : List UInt8 → List UInt8} {x : List UInt8} {data : List UInt8} {q : Nat} {r : UInt64} (h : m x = Change.stop r) (hr : r.toNat = q + 1) (hq : q < 6) : le (m x) 0 4 = 0 ∧ obey D data (m x).length ((m x).drop 4) = some ([], [], some (q + 1)) := by
  have e : m x = num 4 0 ++ four (q + 1) 0 0 5 := by rw [h]; unfold Change.stop; rw [rcd_num, w4_num, hr]; simp [four]
  have l0 : le (m x) 0 4 = 0 := by rw [e]; have := num_le (n := 4) 0 (by decide) [] (four (q + 1) 0 0 5) rfl; simpa using this
  have dr : (m x).drop 4 = four (q + 1) 0 0 5 := by rw [e]; exact List.drop_left' rfl
  have ln : (m x).length = 19 + 1 := by rw [e]; simp only [List.length_append, four_len, num_len]
  obtain ⟨a1, _, _, a4, a5, a6⟩ := four_get (q + 1) 0 0 5 [] (by omega) (by decide) (by decide) (by decide)
  simp only [List.append_nil] at *
  have rc : record D data (four (q + 1) 0 0 5) = some (.stop (q + 1), []) := by simp only [record, a6, if_false, a4, a1, a5]
  have ob : obey D data (19 + 1) (four (q + 1) 0 0 5) = some ([], [], some (q + 1)) := by
    cases c : four (q + 1) 0 0 5 with
    | nil => have := congrArg List.length c; simp [four_len] at this
    | cons y ys => rw [obey, ← c, rc]; · rfl
                   · simp
  rw [dr, ln]; exact ⟨l0, ob⟩
theorem tells_stop {m : List UInt8 → List UInt8} {x : List UInt8} {data : List UInt8} {k q : Nat} {r : UInt64} (h : m x = Change.stop r) (hr : r.toNat = q + 1) (hq : q < 6) : rounds m D data (k + 1) x = (reasons'[q]?).map .error := by
  obtain ⟨l0, e⟩ := stop_obeys (D := D) (data := data) h hr hq; unfold rounds; dsimp only; rw [l0, Nat.add_zero, e]
theorem Tell.answer {m : List UInt8 → List UInt8} {x data : List UInt8} {k : Nat} {r : Except Reason (List Writes)} (h : Tell D data (m x) r) : rounds m D data (k + 1) x = some (r.map orders) := by
  match r, h with
  | .ok gs, ⟨o, e, s⟩ => exact Says.fin e s
  | .error .full, h => exact tells_stop (q := 3) h rfl (by decide)
  | .error .crowded, h => exact tells_stop (q := 4) h rfl (by decide)
  | .error .damaged, h => exact h.elim
  | .error .twice, h => exact h.elim
  | .error .illegal, h => exact h.elim
  | .error .tooLong, h => exact h.elim
end Files
