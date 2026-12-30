-- SPDX-License-Identifier: GPL-2.0-only
import LookAt
/-! # What `drive` finds at a path is what the specification says -/
namespace Base
open Volumes (Volume)
theorem around_more (D : Nat → List UInt8) (p : List (List UInt8)) (r) (n : Nat) : ∀ (k : Nat) (read : List Nat), n ≤ k → Dir.around D p n read = some r → Dir.around D p k read = some r := by
  induction n with
  | zero => intro k read _ h; simp [Dir.around] at h
  | succ n ih =>
    intro k read hk h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Dir.around] at h ⊢; split at h
    · exact ih k _ (by omega) h
    · exact h
    · exact h
theorem host_more (D : Nat → List UInt8) (p : List (List UInt8)) (r) (n : Nat) : ∀ (k : Nat) (read : List Nat), n ≤ k → Fat.host D p n read = some r → Fat.host D p k read = some r := by
  induction n with
  | zero => intro k read _ h; simp [Fat.host] at h
  | succ n ih =>
    intro k read hk h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Fat.host] at h ⊢; split at h
    · exact ih k _ (by omega) h
    · exact h
    · exact h
/-- the loops of `Dir.around` and `Fat.host` in one: the program, and what it answers at last -/
inductive Asks (P : List UInt8 → List UInt8) (D : Nat → List UInt8) (p : List (List UInt8)) : Nat → List Nat → List UInt8 → Prop where
  | now (read) (l) : P (Fat.ask D p read) = l → l.getD 0 0 = 2 → l.length ≠ 0 → Asks P D p 1 read l
  | more (n read a b c d l) : P (Fat.ask D p read) = [1, a, b, c, d] → Asks P D p n (read ++ [Fat.nr a b c d]) l → Asks P D p (n + 1) read l
theorem two_head {l : List UInt8} (h : l.getD 0 0 = 2) (h0 : l.length ≠ 0) : l = 2 :: l.drop 1 := by
  cases l with | nil => simp at h0 | cons a l => have : a = 2 := h; rw [this]; rfl
theorem asks_dir {D p n read l} (h : Asks Dir.m D p n read l) : Dir.around D p n read = some (some (l.drop 1)) := by
  induction h with
  | now read l h1 h2 h3 => rw [Dir.around, h1, two_head h2 h3]; rfl
  | more n read a b c d l h1 _ ih => rw [Dir.around, h1]; exact ih
theorem ask_more (D : Nat → List UInt8) (p : List (List UInt8)) (read : List Nat) (s : Nat) : Fat.ask D p (read ++ [s]) = Fat.ask D p read ++ Fat.be4 s ++ D s := by simp [Fat.ask]
theorem num_nr (a b c d : UInt8) : (num [1, a, b, c, d]).toNat = Fat.nr a b c d := by
  have h1 := a.toNat_lt; have h2 := b.toNat_lt; have h3 := c.toNat_lt; have h4 := d.toNat_lt
  unfold num Fat.nr; simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
theorem rounds_true {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {D : Volume} (hD : M.vols[v]? = some D) (p : UInt64) (P : List UInt8 → List UInt8) (hP : ∀ x, says p x = P x) (names : List (List UInt8)) (f : Nat) :
    ∀ (read : List Nat) (k t c : UInt64) (C : Cache) (l c' C'), rounds O M lim v p f (Fat.ask D.sector names read) k t c C = (some l, c', C') → ∃ n, Asks P D.sector names n read l := by
  have hs : ∀ s, sector M v s = D.sector s.toNat := fun s => by unfold sector; rw [List.getD_eq_getElem?_getD, hD]; rfl
  induction f with
  | zero => intro read k t c C l c' C' h; simp [rounds] at h
  | succ f ih =>
    intro read k t c C l c' C' h
    rw [rounds] at h; split at h
    · simp at h
    dsimp only at h; generalize hl0 : says p (Fat.ask D.sector names read) = l0 at h
    split at h
    · simp at h
    · rename_i e
      have e3 := hl0.symm.trans (hP _); have e4 := (proper_iff l0).1 (by simpa using e)
      split at h
      · rename_i two; simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact ⟨1, .now _ _ (by rw [← h.1]; exact e3.symm) (by rw [← h.1]; exact two) (by rw [← h.1]; exact e4.1)⟩
      · rename_i two
        obtain ⟨o1, o2⟩ := e4.2.resolve_left two
        obtain ⟨a, b, c1, d, hl⟩ : ∃ a b c d, l0 = [1, a, b, c, d] := by
          match l0, o2 with
          | [z, a, b, c, d], _ => have : z = 1 := o1; exact ⟨a, b, c, d, by rw [this]⟩
        have nn : (num l0).toNat = Fat.nr a b c1 d := by rw [hl]; exact num_nr ..
        rw [hs, nn, ← ask_more] at h
        have done : ∀ {k t c C}, rounds O M lim v p f (Fat.ask D.sector names (read ++ [Fat.nr a b c1 d])) k t c C = (some l, c', C') → ∃ n, Asks P D.sector names n read l := fun h => by
          obtain ⟨n, hn⟩ := ih _ _ _ _ _ _ _ _ h; exact ⟨n + 1, .more _ _ a b c1 d _ (by rw [← e3, hl]) hn⟩
        split at h
        · exact done h
        split at h
        · exact done h
        · simp at h
theorem rounds_len {O : Outside} (M : Machine) (lim : UInt64) (v : Nat) (p : UInt64) (f : Nat) : ∀ (q : List UInt8) (k t c : UInt64) (C : Cache) (l c' C'), rounds O M lim v p f q k t c C = (some l, c', C') → l.length ≤ 2097152 := by
  induction f with
  | zero => intro q k t c C l c' C' h; simp [rounds] at h
  | succ f ih =>
    intro q k t c C l c' C' h
    rw [rounds] at h; split at h
    · simp at h
    rename_i w; dsimp only at h; split at h
    · simp at h
    · split at h
      · simp only [Prod.mk.injEq, Option.some.injEq] at h; rw [← h.1]; unfold says; split
        · exact Fat.Long.m_len _
        · exact Dir.Long.m_len _ (Nat.le_of_not_lt fun z => w (.inr z))
      · split at h
        · exact ih _ _ _ _ _ _ _ _ h
        split at h
        · exact ih _ _ _ _ _ _ _ _ h
        · simp at h
theorem asks_host {D p n read l} (h : Asks Fat.m D p n read l) (h6 : 6 ≤ l.length) : Fat.host D p n read = some (some ((Fat.join D (l.getD 1 0).toNat (l.drop 6)).take (num (l.drop 1)).toNat)) := by
  induction h with
  | now read l h1 h2 h3 =>
    match l, h6 with
    | x :: per :: a :: b :: c :: d :: t, _ =>
      have : x = 2 := h2
      subst this; rw [Fat.host, h1]
      rw [show (num (List.drop 1 (2 :: per :: a :: b :: c :: d :: t))).toNat = Fat.nr a b c d from (congrArg _ (show num (per :: a :: b :: c :: d :: t) = num [1, a, b, c, d] from rfl)).trans (num_nr a b c d)]; rfl
  | more n read a b c d l h1 _ ih => rw [Fat.host, h1]; exact ih h6
/-- both numbers of rounds give the same -/
theorem around_same {D p n m r r'} (h : Dir.around D p n [] = some r) (h' : Dir.around D p m [] = some r') : r = r' := by
  have a := around_more D p r n (max n m) [] (Nat.le_max_left _ _) h; have b := around_more D p r' m (max n m) [] (Nat.le_max_right _ _) h'
  rw [a] at b; exact Option.some.inj b
theorem host_same {D p n m r r'} (h : Fat.host D p n [] = some r) (h' : Fat.host D p m [] = some r') : r = r' := by
  have a := host_more D p r n (max n m) [] (Nat.le_max_left _ _) h; have b := host_more D p r' m (max n m) [] (Nat.le_max_right _ _) h'
  rw [a] at b; exact Option.some.inj b
theorem asking_ask (D : Nat → List UInt8) (l : List (List UInt8)) : asking l = Fat.ask D l [] := by simp [asking, Fat.ask, Nat.toUInt8]
section
variable {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {D : Volume}
/-- what `drive` gets from `dir` are the entries of the directory -/
theorem dir_true (R : Ours O) (T : Steady O M) (hD : M.vols[v]? = some D) (l : List (List UInt8)) (k3 : l.length < 256) (k4 : ∀ a ∈ l, a.length = 11) {f k t c C a c' C'} (h : rounds O M lim v 10 f (asking l) k t c C = (some a, c', C')) :
    ∃ es, Dir.inside D.sector l = some es ∧ es.flatten = a.drop 1 := by
  rw [asking_ask D.sector] at h
  obtain ⟨n, hn⟩ := rounds_true hD 10 Dir.m (fun x => rfl) l f [] k t c C a c' C' h
  have e := around_same (asks_dir hn) (Dir.dir_shows D.sector (T.sound D (List.mem_of_getElem? hD)).1 l k4 k3)
  cases q : Dir.inside D.sector l with
  | none => rw [q] at e; simp at e
  | some es => rw [q] at e; exact ⟨es, rfl, by simpa using e.symm⟩
theorem checks_true (R : Ours O) (T : Steady O M) (hD : M.vols[v]? = some D) (l : List (List UInt8)) (k3 : l.length < 256) (k4 : ∀ a ∈ l, a.length = 11) (j : Nat) : ∀ (i : Nat) (c : UInt64) (C : Cache) (c' C'), i + j = l.length → checks O M lim v l j i c C = (true, c', C') →
    ∀ m, i ≤ m → m < l.length → ∃ es, Dir.inside D.sector (l.take m) = some es ∧ Once.m (l.getD m [] ++ es.flatten) = [1] := by
  induction j with
  | zero => intro i c C c' C' hi _ m h1 h2; omega
  | succ j ih =>
    intro i c C c' C' hi h m h1 h2
    generalize hr : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C = r at h
    unfold checks at h; rw [hr] at h
    obtain ⟨r1, r2, r3⟩ := r
    cases r1 with
    | none => simp at h
    | some a =>
      dsimp only at h
      by_cases b : 1048576 < a.length + 10
      · rw [if_pos b] at h; simp at h
      rw [if_neg b] at h
      by_cases q : Once.m (l.getD i [] ++ a.drop 1) = [1]
      · rw [if_pos q] at h
        by_cases z : m = i
        · subst z
          obtain ⟨es, e1, e2⟩ := dir_true R T hD (l.take m) (by simp; omega) (fun a h => k4 a (List.mem_of_mem_take h)) hr
          exact ⟨es, e1, by rw [e2]; exact q⟩
        · exact ih (i + 1) r2 r3 c' C' (by omega) h m (by omega) h2
      · rw [if_neg q] at h; simp at h
theorem once_true (T : Steady O M) (hD : M.vols[v]? = some D) (l : List (List UInt8)) (k3 : l.length < 256) (k4 : ∀ a ∈ l, a.length = 11) (h : ∀ m, m < l.length → ∃ es, Dir.inside D.sector (l.take m) = some es ∧ Once.m (l.getD m [] ++ es.flatten) = [1]) : Volumes.once D.sector l = true := by
  have hs := (T.sound D (List.mem_of_getElem? hD)).1
  rw [← Once.loop_eq D.sector hs l k4 k3]; unfold Once.loop
  rw [List.all_eq_true]; intro i hi; have hi := List.mem_range.1 hi
  obtain ⟨es, e1, e2⟩ := h i hi
  rw [Dir.dir_shows D.sector hs (l.take i) (fun a h => k4 a (List.mem_of_mem_take h)) (by simp; omega), e1]; simpa using e2
theorem join_len {D : Nat → List UInt8} (hs : ∀ s, (D s).length = 512) (per : Nat) (k : Nat) : ∀ t : List UInt8, t.length = 4 * k → (Fat.join D per t).length = k * (per * 512) := by
  have sec : ∀ (n a : Nat), ((List.range' a n).flatMap D).length = n * 512 := fun n => by
    induction n with
    | zero => intro a; simp
    | succ n ih => intro a; rw [List.range'_succ, List.flatMap_cons, List.length_append, hs, ih]; omega
  induction k with
  | zero => intro t h; rw [List.eq_nil_of_length_eq_zero (l := t) (by omega)]; simp [Fat.join]
  | succ k ih =>
    intro t h
    match t, h with
    | a :: b :: c :: d :: t, h => rw [Fat.join, List.length_append, sec, ih t (by simp at h; omega), Nat.succ_mul]; omega
theorem number_nat (a b c d : UInt8) : low (a.toUInt64 * 16777216 + b.toUInt64 * 65536 + c.toUInt64 * 256 + d.toUInt64) = Fat.nr a b c d := by
  have h1 := a.toNat_lt; have h2 := b.toNat_lt; have h3 := c.toNat_lt; have h4 := d.toNat_lt
  have e : (a.toUInt64 * 16777216 + b.toUInt64 * 65536 + c.toUInt64 * 256 + d.toUInt64).toNat = Fat.nr a b c d := by
    unfold Fat.nr; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
  rw [low_of _ (by rw [e]; unfold Fat.nr; omega), e]
/-- the sectors that were read one after the other are those of the file -/
theorem brought_true (T : Steady O M) (hv : v < min 254 M.vols.length) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none) (per k : Nat) : ∀ t : List UInt8, t.length = 4 * k → bringsAll O (M.dev v) (per * 512) (numbers t) = true → brought O (M.dev v) (per * 512) (numbers t) = Fat.join D.sector per t := by
  induction k with
  | zero => intro t h _; rw [List.eq_nil_of_length_eq_zero (l := t) (by omega)]; rfl
  | succ k ih =>
    intro t h g
    match t, h with
    | a :: b :: c :: d :: t, h =>
      unfold bringsAll at g; rw [numbers, List.all_cons, Bool.and_eq_true, number_nat] at g
      obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 g.1
      unfold brought; rw [numbers, List.flatMap_cons, number_nat, e, Fat.join, ← T.same v hv D hD hrf _ _ l e]
      exact congrArg (l ++ ·) (ih t (by simp at h; omega) g.2)
theorem sect_size (b : UInt8) : (b.toUInt64 * 512).toNat = b.toNat * 512 := by
  have h := b.toNat_lt
  rw [UInt64.toNat_mul, UInt8.toNat_toUInt64, show UInt64.toNat 512 = 512 from rfl]; omega
theorem blocks {n s per : UInt64} (h1 : n.toNat < 2 ^ 40) (hs : s.toNat < 2 ^ 32) (hp : per.toNat < 256) (hz : per * 512 ≠ 0) (h : n = 6 + (s + per * 512 - 1) / (per * 512) * 4) :
    n.toNat = 6 + 4 * ((s.toNat + per.toNat * 512 - 1) / (per.toNat * 512)) ∧ 0 < per.toNat ∧ s.toNat ≤ (s.toNat + per.toNat * 512 - 1) / (per.toNat * 512) * (per.toNat * 512) := by
  have zz : (per * 512).toNat = per.toNat * 512 := by rw [UInt64.toNat_mul, show UInt64.toNat 512 = 512 from rfl]; omega
  have p0 : 0 < per.toNat := by
    rcases Nat.eq_zero_or_pos per.toNat with q | q
    · exact absurd (UInt64.toNat_inj.1 (by rw [zz, q]; rfl)) hz
    · exact q
  have e1 : (s + per * 512 - 1).toNat = s.toNat + per.toNat * 512 - 1 := by
    have e0 : (s + per * 512).toNat = s.toNat + per.toNat * 512 := by rw [UInt64.toNat_add, zz]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e0, show UInt64.toNat 1 = 1 from rfl]; omega), e0]; rfl
  have q1 : (s.toNat + per.toNat * 512 - 1) / (per.toNat * 512) ≤ s.toNat + per.toNat * 512 - 1 := Nat.div_le_self _ _
  have q2 := Nat.div_add_mod (s.toNat + per.toNat * 512 - 1) (per.toNat * 512)
  have q3 := Nat.mod_lt (s.toNat + per.toNat * 512 - 1) (show 0 < per.toNat * 512 by omega)
  refine ⟨?_, p0, ?_⟩
  · rw [h, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, e1, zz, show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 4 = 4 from rfl]; omega
  · rw [Nat.mul_comm]; omega
/-- what a found thing says of the path -/
def Says (vs : List Volume) (path : Text) : Found → Prop
  | .no => True
  | .big => ∃ t, Volumes.look vs path = some t ∧ 900000 < t.length
  | .yes t => ∃ u, Volumes.look vs path = some u ∧ Entries.Cut t u
theorem searching_true (R : Ours O) (T : Steady O M) (hv : v < min 254 M.vols.length) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none) (dir : Bool) (l : List (List UInt8)) (k2 : dir = false → l ≠ []) (k3 : l.length < 256) (k4 : ∀ a ∈ l, a.length = 11) (c : UInt64) (C : Cache) :
    match (searching O M lim v dir l l.length 0 c C).1 with
    | .no => True
    | .big => Volumes.once D.sector l = true ∧ ∃ t, (if dir then Dir.listing D.sector l else Fat.file D.sector l) = some t ∧ 900000 < t.length
    | .yes t => Volumes.once D.sector l = true ∧ ∃ u, (if dir then Dir.listing D.sector l else Fat.file D.sector l) = some u ∧ Entries.Cut t u := by
  have hs := (T.sound D (List.mem_of_getElem? hD)).1
  unfold searching
  generalize hc : checks O M lim v l l.length 0 c C = r
  obtain ⟨b, c1, C1⟩ := r
  cases b with
  | false => trivial
  | true =>
    have on := once_true T hD l k3 k4 fun m hm => checks_true R T hD l k3 k4 l.length 0 c C c1 C1 (by omega) hc m (by omega) hm
    dsimp only
    generalize hr : rounds O M lim v (if dir then 10 else 8) FUEL (asking l) 0 0 c1 C1 = q
    obtain ⟨a, c2, C2⟩ := q
    cases a with
    | none => trivial
    | some a =>
      dsimp only
      cases dir with
      | true =>
        obtain ⟨es, e1, e2⟩ := dir_true R T hD l k3 k4 hr
        unfold ended; rw [if_pos rfl]
        by_cases b : 1048577 < a.length
        · rw [if_pos b]; trivial
        rw [if_neg b]
        refine ⟨on, ?_⟩
        have ls := Entries.listing_shows D.sector hs l k4 k3
        rw [Dir.dir_shows D.sector hs l k4 k3, e1] at ls
        rw [if_pos rfl]; generalize Dir.listing D.sector l = r at ls ⊢
        cases r with
        | none => exact ls.elim
        | some u => exact ⟨u, rfl, by rw [← e2]; exact ls⟩
      | false =>
        rw [asking_ask D.sector] at hr
        obtain ⟨n, hn⟩ := rounds_true hD 8 Fat.m (fun x => rfl) l FUEL [] 0 0 c1 C1 a c2 C2 hr
        unfold ended; rw [if_neg (by decide)]; dsimp only
        by_cases b : a.length < 6 ∨ (a.getD 1 0).toUInt64 * 512 = 0 ∨ UInt64.ofNat a.length ≠ 6 + (num (a.drop 1) + (a.getD 1 0).toUInt64 * 512 - 1) / ((a.getD 1 0).toUInt64 * 512) * 4
        · rw [if_pos b]; trivial
        rw [if_neg b]; rw [not_or, not_or, Decidable.not_not] at b
        obtain ⟨b1, b2, b3⟩ := b
        have hl := rounds_len _ _ _ _ _ _ _ _ _ _ _ _ _ hr
        have an : (UInt64.ofNat a.length).toNat = a.length := by simp; omega
        have ns : (num (a.drop 1)).toNat < 2 ^ 32 := by
          have h1 := ((a.drop 1).getD 1 0).toNat_lt; have h2 := ((a.drop 1).getD 2 0).toNat_lt; have h3 := ((a.drop 1).getD 3 0).toNat_lt; have h4 := ((a.drop 1).getD 4 0).toNat_lt
          unfold num; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
        have np : (a.getD 1 0).toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact (a.getD 1 0).toNat_lt
        obtain ⟨u1, u2, u3⟩ := blocks (by rw [an]; omega) ns np b2 b3
        rw [an] at u1
        generalize hk : ((num (a.drop 1)).toNat + (a.getD 1 0).toUInt64.toNat * 512 - 1) / ((a.getD 1 0).toUInt64.toNat * 512) = k at u1 u3
        have dl : (a.drop 6).length = 4 * k := by rw [List.length_drop]; omega
        have fe := host_same (asks_host hn (by omega)) (Fat.host_file D.sector hs l (k2 rfl) k4 k3)
        have fe := fe.symm
        have pe : (a.getD 1 0).toUInt64.toNat = (a.getD 1 0).toNat := UInt8.toNat_toUInt64 _
        have jl := join_len hs (a.getD 1 0).toNat k (a.drop 6) dl
        have fl : ((Fat.join D.sector (a.getD 1 0).toNat (a.drop 6)).take (num (a.drop 1)).toNat).length = (num (a.drop 1)).toNat := by rw [List.length_take, jl]; rw [pe] at u3; exact Nat.min_eq_left u3
        have zz : ((a.getD 1 0).toUInt64 * 512).toNat = (a.getD 1 0).toNat * 512 := sect_size _
        have fe : (if false = true then Dir.listing D.sector l else Fat.file D.sector l) = some ((Fat.join D.sector (a.getD 1 0).toNat (a.drop 6)).take (num (a.drop 1)).toNat) := by rw [if_neg Bool.false_ne_true]; exact fe
        by_cases g : 900000 < (num (a.drop 1)).toNat
        · rw [if_pos g]; exact ⟨on, _, fe, by rw [fl]; exact g⟩
        rw [if_neg g, zz]
        by_cases w : bringsAll O (M.dev v) ((a.getD 1 0).toNat * 512) (numbers (a.drop 6)) = true
        · rw [if_pos w, brought_true T hv hD hrf _ k _ dl w]; exact ⟨on, _, fe, .inl rfl⟩
        · rw [if_neg w]; trivial
end
theorem meant {vs : List Volume} {path : Text} {v dir l} (hp : path.length < 255) (h : Path.which vs path = some (v, dir, l)) : Volumes.meaning vs.length path = some (v, dir, l) ∧ ∃ D, vs[v]? = some D ∧ Volumes.refused D = none := by
  rw [← Path.which_eq] at h; obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  have q := List.getElem?_eq_getElem (Path.meaning_ok _ path hp h1).1
  dsimp only at h2; rw [q] at h2; exact ⟨h1, _, q, by simpa using h2⟩
/-- **What `drive` finds at a path is what the specification has there.** -/
theorem look_true {O : Outside} {M : Machine} (R : Ours O) (T : Steady O M) (lim : UInt64) (path : Text) (hp : path.length < 255) (hL : ¬(path = txt "/" ∧ Volumes.alone M.vols = false)) (c : UInt64) (C : Cache) :
    Says M.vols path (lookAt O M lim path c C).1 := by
  unfold lookAt
  split
  · trivial
  rename_i v dir l wh
  obtain ⟨h1, D, hD, hrf⟩ := meant hp wh
  obtain ⟨k1, k9, k2, k3, k4⟩ := Path.meaning_ok _ path hp h1
  have e : ∀ b, Volumes.once D.sector l = true → (if dir then Dir.listing D.sector l else Fat.file D.sector l) = b → Volumes.look M.vols path = b := fun b h2 h3 => by
    unfold Volumes.look; rw [if_neg hL, h1]; dsimp only [Option.bind]; rw [hD]; dsimp only; rw [if_pos ⟨hrf, h2⟩]; exact h3
  have S := searching_true R T (by omega) hD hrf dir l k2 k3 k4 c C (lim := lim)
  generalize (searching O M lim v dir l l.length 0 c C).1 = r at S
  cases r with
  | no => trivial
  | big => obtain ⟨on, t, h, b⟩ := S; exact ⟨t, e _ on h, b⟩
  | yes t => obtain ⟨on, u, h, b⟩ := S; exact ⟨u, e _ on h, b⟩
end Base
