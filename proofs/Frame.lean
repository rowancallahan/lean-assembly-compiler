-- SPDX-License-Identifier: GPL-2.0-only
import Change
/-! # What the reader sees depends only on what the tree uses. If two disks agree on that (`Agree`), their trees are the same (`Agree.tree`), and the same clusters are used (`Agree.uses`). -/
namespace Files
open Fat
def live (e : List UInt8) : Bool := e.getD 0 0 != 0
/-! ## A directory as its list of entries: `find` looks nowhere else -/
/-- this entry has the name -/
def hits (name : Name) (e : List UInt8) : Bool := Dir.listed e && decide (e.take 11 = name)
theorem pick_eq (name : Name) (es : List (List UInt8)) : pick name es = match (es.takeWhile live).find? (hits name) with
    | some e => .here e
    | none => if es.all live then .on else .stop := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    rw [pick]
    by_cases h : e.getD 0 0 = 0
    · have l : live e = false := by unfold live; rw [h]; rfl
      rw [if_pos h, List.takeWhile_cons, List.all_cons]; simp [l]
    · have l : live e = true := by simpa [live] using h
      rw [if_neg h, List.takeWhile_cons, if_pos l, List.find?_cons, List.all_cons, l, Bool.true_and]
      have q : hits name e = decide (e.getD 0 0 ≠ 0xE5 ∧ e.getD 11 0 &&& 8 = 0 ∧ e.take 11 = name) := by
        rw [Bool.eq_iff_iff]; unfold hits Dir.listed; simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rw [q]
      by_cases k : e.getD 0 0 ≠ 0xE5 ∧ e.getD 11 0 &&& 8 = 0 ∧ e.take 11 = name
      · rw [if_pos k, decide_eq_true k]
      · rw [if_neg k, decide_eq_false k, ih]
theorem while_all (l : List (List UInt8)) (h : l.all live = true) : l.takeWhile live = l := by
  induction l with
  | nil => rfl
  | cons e t ih => simp only [List.all_cons, Bool.and_eq_true] at h; rw [List.takeWhile_cons, if_pos h.1, ih h.2]
theorem while_len (l : List (List UInt8)) : (l.takeWhile live).length < l.length ↔ l.all live = false := by
  induction l with
  | nil => simp
  | cons e t ih => cases h : live e <;> simp [h]; simpa using ih
section
variable (D : Disk) (V : Vol)
/-- one step of `Dir.all`, with fewer words -/
theorem all_succ (n c : Nat) : Dir.all D V (n + 1) c = if ok V c then
    (if (Dir.clusterEntries D V c).all live = false ∨ 0x0FFFFFF8 ≤ after D V c then some ((Dir.clusterEntries D V c).takeWhile live)
     else (Dir.all D V n (after D V c)).map (Dir.clusterEntries D V c ++ ·)) else none := by
  rw [Dir.all]; split
  · have e : (fun x : List UInt8 => x.getD 0 0 != 0) = live := rfl
    dsimp only; simp only [e, while_len]
    split
    · rfl
    · rename_i q; rw [while_all _ (by simpa using fun w => q (.inl w))]
  · rfl
theorem find_succ (name : Name) (n c : Nat) : find D V name (n + 1) c = if ok V c then
    (match ((Dir.clusterEntries D V c).takeWhile live).find? (hits name) with
     | some e => some e
     | none => if (Dir.clusterEntries D V c).all live then find D V name n (after D V c) else none) else none := by
  rw [find]; split
  · change (match pick name (Dir.clusterEntries D V c) with | .here e => some e | .stop => none | .on => find D V name n (after D V c)) = _
    rw [pick_eq]; cases List.find? (hits name) (List.takeWhile live (Dir.clusterEntries D V c)) with
    | some e => rfl
    | none => dsimp only; cases (Dir.clusterEntries D V c).all live <;> rfl
  · rfl
theorem find_all (ht : V.top ≤ 0x0FFFFFF7) (name : Name) (n : Nat) : ∀ c es, Dir.all D V n c = some es → find D V name n c = es.find? (hits name) := by
  induction n with
  | zero => intro c es h; simp [Dir.all] at h
  | succ n ih =>
    intro c es h; rw [all_succ] at h; rw [find_succ]
    split at h
    · rename_i o; rw [if_pos o]; split at h
      · rename_i q; injection h with h; subst h
        cases f : List.find? (hits name) (List.takeWhile live (Dir.clusterEntries D V c)) with
        | some e => rfl
        | none =>
          dsimp only; split
          · rename_i a; have k : 0x0FFFFFF8 ≤ after D V c := q.resolve_left (by simp [a])
            cases n with
            | zero => rw [find]
            | succ n => rw [find_succ, if_neg]; intro w; have := w.2; omega
          · rfl
      · rename_i q; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        have a : (Dir.clusterEntries D V c).all live = true := by simpa using fun w => q (.inl w)
        rw [while_all _ a, List.find?_append, ih _ _ h1, a]
        cases List.find? (hits name) (Dir.clusterEntries D V c) <;> rfl
    · simp at h
/-! ## What a sound tree uses -/
-- one step at a time, by the theorems above; else Lean counts down from 4096
attribute [local irreducible] Dir.all Fat.find run
/-- the entries that count: not deleted, no label, not `.` or `..` -/
def counts (e : List UInt8) : Bool := decide (Dir.listed e ∧ e.take 11 ∉ dots)
/-- one step of `uses` -/
theorem uses_cons (n c : Nat) (rest l : List Nat) : uses D V (n + 1) (c :: rest) = some l ↔ ∃ mine es files more, run D V 4096 c = some mine ∧ Dir.all D V 4096 c = some es ∧
    (es.filter counts).mapM (own D V) = some files ∧ uses D V n (rest ++ ((es.filter counts).filter fun e => isDir e).map cluster) = some more ∧ l = mine ++ files.flatten ++ more := by
  rw [uses]; simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  constructor
  · rintro ⟨mine, h1, es, h2, files, h3, more, h4, rfl⟩; exact ⟨mine, es, files, more, h1, h2, h3, h4, rfl⟩
  · rintro ⟨mine, es, files, more, h1, h2, h3, h4, rfl⟩; exact ⟨mine, h1, es, h2, files, h3, more, h4, rfl⟩
/-- the directory at `c` is one that `uses` looks at, and all below it lies in `l` -/
def Seen (l : List Nat) (c : Nat) : Prop := ∃ n ds l', uses D V n ds = some l' ∧ c ∈ ds ∧ l' ⊆ l
/-- what one knows of such a directory -/
structure Known (l : List Nat) (c : Nat) (mine : List Nat) (es : List (List UInt8)) : Prop where
  run : run D V 4096 c = some mine
  mine : mine ⊆ l
  all : Dir.all D V 4096 c = some es
  own : ∀ e ∈ es, counts e = true → ∃ f, own D V e = some f ∧ f ⊆ l
  dirs : ∀ e ∈ es, counts e = true → isDir e → Seen D V l (cluster e)
theorem mapM_mem {A B : Type} (f : A → Option B) : ∀ (l : List A) (r : List B), l.mapM f = some r → ∀ a ∈ l, ∃ b ∈ r, f a = some b := by
  intro l; induction l with
  | nil => intro r _ a m; simp at m
  | cons x t ih =>
    intro r h a m; rw [List.mapM_cons] at h; simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, h1, s, h2, rfl⟩ := h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨y, by simp, h1⟩
    · obtain ⟨b, b1, b2⟩ := ih s h2 a m; exact ⟨b, by simp [b1], b2⟩
theorem Seen.known {l : List Nat} {c : Nat} (h : Seen D V l c) : ∃ mine es, Known D V l c mine es := by
  obtain ⟨n, ds, l', h1, h2, h3⟩ := h
  induction n generalizing ds l' with
  | zero => cases ds with
    | nil => simp at h2
    | cons d t => simp [uses] at h1
  | succ n ih => cases ds with
    | nil => simp at h2
    | cons d t =>
      obtain ⟨mine, es, files, more, a1, a2, a3, a4, rfl⟩ := (uses_cons D V _ _ _ _).1 h1
      have m3 : more ⊆ l := fun x m => h3 (by simp [m])
      rcases List.mem_cons.1 h2 with rfl | h2
      · refine ⟨mine, es, a1, fun x m => h3 (by simp [m]), a2, fun e m k => ?_, fun e m k d => ?_⟩
        · obtain ⟨f, f1, f2⟩ := mapM_mem _ _ _ a3 e (List.mem_filter.2 ⟨m, k⟩)
          exact ⟨f, f2, fun x q => h3 (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.2 ⟨f, f1, q⟩)))⟩
        · refine ⟨n, _, more, a4, List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨List.mem_filter.2 ⟨m, k⟩, by simpa using d⟩, rfl⟩), m3⟩
      · exact ih _ _ a4 (List.mem_append_left _ h2) m3
end
/-! ## Two disks that agree on it -/
/-- `D'` agrees with `D` on what the clusters `l` hold: the first sector, the table for them, the entries of each directory, the bytes of each file -/
structure Agree (D D' : Disk) (V : Vol) (l : List Nat) : Prop where
  zero : D' 0 = D 0
  after : ∀ c ∈ l, Fat.after D' V c = Fat.after D V c
  dirs : ∀ c, Seen D V l c → Dir.all D' V 4096 c = Dir.all D V 4096 c
  files : ∀ c, Seen D V l c → ∀ es, Dir.all D V 4096 c = some es → ∀ e ∈ es, counts e = true → ∀ f, own D V e = some f → ∀ a ∈ f, bytes D' V a = bytes D V a
section
variable {D D' : Disk} {V : Vol} {l : List Nat}
theorem run_same (k : Nat) : ∀ c r, run D V k c = some r → (∀ a ∈ r, Fat.after D' V a = Fat.after D V a) → run D' V k c = some r := by
  induction k with
  | zero => intro c r h; simp [run] at h
  | succ k ih =>
    intro c r h q; rw [run] at h ⊢; split at h
    · rename_i o; rw [if_pos o]; split at h
      · rename_i z; injection h with h; subst h; rw [q c (by simp), if_pos z]
      · rename_i z; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
        rw [q c (by simp), if_neg z, ih _ _ h1 fun a m => q a (by simp [m])]; rfl
    · simp at h
theorem chain_same (k : Nat) : ∀ c r, chain D V k c = some r → (∀ a ∈ r, Fat.after D' V a = Fat.after D V a) → chain D' V k c = some r := by
  induction k with
  | zero => intro c r h _; exact h
  | succ k ih =>
    intro c r h q; rw [chain] at h ⊢; split at h
    · rename_i o; rw [if_pos o]; simp only [Option.map_eq_some_iff] at h; obtain ⟨t, h1, rfl⟩ := h
      rw [q c (by simp), ih _ _ h1 fun a m => q a (by simp [m])]; rfl
    · simp at h
theorem own_same {e : List UInt8} {r : List Nat} (h : own D V e = some r) (q : ∀ a ∈ r, Fat.after D' V a = Fat.after D V a) : own D' V e = some r := by
  unfold own at h ⊢; split at h
  · rename_i a; rw [if_pos a]; exact h
  · rename_i a; rw [if_neg a]; split at h
    · rename_i b; rw [if_pos b]; exact h
    · rename_i b; rw [if_neg b]; exact chain_same _ _ _ h q
theorem mapM_same {A B : Type} (f g : A → Option B) : ∀ (l : List A) (r : List B), l.mapM f = some r → (∀ a ∈ l, ∀ b ∈ r, f a = some b → g a = some b) → l.mapM g = some r := by
  intro l; induction l with
  | nil => intro r h _; exact h
  | cons x t ih =>
    intro r h q; rw [List.mapM_cons] at h ⊢; simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨y, h1, s, h2, rfl⟩ := h
    exact ⟨y, q x (by simp) y (by simp) h1, s, ih s h2 (fun a m b n => q a (by simp [m]) b (by simp [n])), rfl⟩
/-- the same clusters are used -/
theorem Agree.uses (A : Agree D D' V l) (n : Nat) : ∀ ds l', uses D V n ds = some l' → l' ⊆ l → uses D' V n ds = some l' := by
  induction n with
  | zero => intro ds l' h _; cases ds with
    | nil => simpa [Files.uses] using h
    | cons d t => simp [Files.uses] at h
  | succ n ih => intro ds l' h q; cases ds with
    | nil => simpa [Files.uses] using h
    | cons d t =>
      have S : Seen D V l d := ⟨_, _, _, h, by simp, q⟩
      obtain ⟨mine, es, files, more, a1, a2, a3, a4, rfl⟩ := (uses_cons D V _ _ _ _).1 h
      refine (uses_cons D' V _ _ _ _).2 ⟨mine, es, files, more, run_same _ _ _ a1 fun a m => A.after a (q (by simp [m])), (A.dirs d S).trans a2, ?_, ih _ _ a4 fun x m => q (by simp [m]), rfl⟩
      exact mapM_same _ _ _ _ a3 fun e _ f m o => own_same o fun a k => A.after a (q (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.2 ⟨f, m, k⟩))))
/-- the entry with a name in a directory that was looked at: the same on both disks -/
theorem Agree.find (A : Agree D D' V l) (ht : V.top ≤ 0x0FFFFFF7) {c : Nat} (S : Seen D V l c) (a : Name) (ha : a ∉ dots) : ∃ o : Option (List UInt8), Fat.find D V a 4096 c = o ∧ Fat.find D' V a 4096 c = o ∧
    ∀ e, o = some e → counts e = true ∧ (∃ es, Dir.all D V 4096 c = some es ∧ e ∈ es) ∧ (isDir e → Seen D V l (cluster e)) := by
  obtain ⟨mine, es, K⟩ := Seen.known D V S
  have K1 := K.all; have K2 := (A.dirs c S).trans K1
  refine ⟨es.find? (hits a), find_all D V ht a _ _ _ K1, find_all D' V ht a _ _ _ K2, fun e q => ?_⟩
  have m := List.mem_of_find?_eq_some q; have k := List.find?_some q
  simp only [hits, Bool.and_eq_true, decide_eq_true_eq] at k
  have ce : counts e = true := by simp only [counts, decide_eq_true_eq]; exact ⟨k.1, by rw [k.2]; exact ha⟩
  exact ⟨ce, ⟨es, K1, m⟩, K.dirs e m ce⟩
theorem into_cons (D : Disk) (V : Vol) (a : Name) (t : Path) (c : Nat) (o : Option (List UInt8)) (h : Fat.find D V a 4096 c = o) : Dir.into D V (a :: t) c = o.bind fun e => if isDir e then Dir.into D V t (cluster e) else none := by rw [Dir.into, h]
theorem walk_cons (D : Disk) (V : Vol) (a : Name) (t : Path) (c : Nat) (o : Option (List UInt8)) (h : Fat.find D V a 4096 c = o) : Fat.walk D V (a :: t) c = o.bind fun e => if t = [] then (if isDir e then none else some e) else if isDir e then Fat.walk D V t (cluster e) else none := by rw [Fat.walk, h]
/-- the directory at a path without `.` and `..`: the same one, and it is one that was looked at -/
theorem Agree.into (A : Agree D D' V l) (ht : V.top ≤ 0x0FFFFFF7) : ∀ (p : Path) (c : Nat), (∀ a ∈ p, a ∉ dots) → Seen D V l c →
    Dir.into D' V p c = Dir.into D V p c ∧ ∀ c', Dir.into D V p c = some c' → Seen D V l c' := by
  intro p; induction p with
  | nil => intro c _ S; exact ⟨by rw [Dir.into, Dir.into], fun c' h => by rw [Dir.into] at h; injection h with h; exact h ▸ S⟩
  | cons a t ih =>
    intro c h S; obtain ⟨o, h1, h2, h3⟩ := A.find ht S a (h a (by simp))
    rw [into_cons D V a t c o h1, into_cons D' V a t c o h2]
    cases o with
    | none => rw [Option.bind_none, Option.bind_none]; exact ⟨rfl, fun c' h => by cases h⟩
    | some e =>
      obtain ⟨_, _, k⟩ := h3 e rfl; rw [Option.bind_some, Option.bind_some]
      by_cases d : isDir e
      · rw [if_pos d, if_pos d]; exact ih (cluster e) (fun b m => h b (by simp [m])) (k d)
      · rw [if_neg d, if_neg d]; exact ⟨rfl, fun c' h => by cases h⟩
/-- a file, or none: the same -/
theorem Agree.walk (A : Agree D D' V l) (ht : V.top ≤ 0x0FFFFFF7) : ∀ (p : Path) (c : Nat), (∀ a ∈ p, a ∉ dots) → Seen D V l c →
    Fat.walk D' V p c = Fat.walk D V p c ∧ ∀ e, Fat.walk D V p c = some e → ¬isDir e ∧ ∃ c' es, Seen D V l c' ∧ Dir.all D V 4096 c' = some es ∧ e ∈ es ∧ counts e = true := by
  intro p; induction p with
  | nil => intro c _ _; exact ⟨by rw [Fat.walk, Fat.walk], fun e h => by rw [Fat.walk] at h; cases h⟩
  | cons a t ih =>
    intro c h S; obtain ⟨o, h1, h2, h3⟩ := A.find ht S a (h a (by simp))
    rw [walk_cons D V a t c o h1, walk_cons D' V a t c o h2]
    cases o with
    | none => rw [Option.bind_none, Option.bind_none]; exact ⟨rfl, fun e h => by cases h⟩
    | some e =>
      obtain ⟨ce, ⟨es, s1, s2⟩, k⟩ := h3 e rfl; rw [Option.bind_some, Option.bind_some]
      by_cases z : t = []
      · rw [if_pos z, if_pos z]; refine ⟨rfl, fun e' w => ?_⟩
        by_cases d : isDir e
        · rw [if_pos d] at w; cases w
        · rw [if_neg d] at w; injection w with w; subst w; exact ⟨d, c, es, S, s1, s2, ce⟩
      · rw [if_neg z, if_neg z]
        by_cases d : isDir e
        · rw [if_pos d, if_pos d]; exact ih (cluster e) (fun b m => h b (by simp [m])) (k d)
        · rw [if_neg d, if_neg d]; exact ⟨rfl, fun e h => by cases h⟩
theorem vol_top {b : List UInt8} (h : vol b = some V) : V.top ≤ 0x0FFFFFF7 := by
  unfold vol at h; dsimp only at h; split at h
  · injection h with h; subst h; exact Nat.min_le_right _ _
  · simp at h
/-- the entries of the directory at a path -/
theorem Agree.inside (A : Agree D D' V l) (hV : vol (D 0) = some V) (S : Seen D V l V.root) (p : Path) (h : ∀ a ∈ p, a ∉ dots) : Dir.inside D' p = Dir.inside D p := by
  obtain ⟨a, b⟩ := A.into (vol_top hV) p V.root h S
  unfold Dir.inside; rw [A.zero, hV]; simp only [Option.bind_some, a]
  generalize q : Dir.into D V p V.root = o; cases o with
  | none => rw [Option.bind_none, Option.bind_none]
  | some c => rw [Option.bind_some, Option.bind_some]; exact A.dirs c (b c q)
theorem flatMap_same {A B : Type} (f g : A → List B) : ∀ l : List A, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := by
  intro l h; induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun b m => h b (by simp [m])]
theorem Agree.file (A : Agree D D' V l) (hV : vol (D 0) = some V) (S : Seen D V l V.root) (p : Path) (h : ∀ a ∈ p, a ∉ dots) : Fat.file D' p = Fat.file D p := by
  obtain ⟨a, b⟩ := A.walk (vol_top hV) p V.root h S
  unfold Fat.file; rw [A.zero, hV]; simp only [Option.bind_some, a]
  cases q : Fat.walk D V p V.root with
  | none => rw [Option.bind_none, Option.bind_none]
  | some e =>
    obtain ⟨d, c, es, S', h1, h2, h3⟩ := b e q
    obtain ⟨mine, es', K⟩ := Seen.known D V S'
    obtain rfl : es' = es := by have := K.all.symm.trans h1; simpa using this
    obtain ⟨f, f1, f2⟩ := K.own e h2 h3
    simp only [Option.bind_some]; split
    · rfl
    · rename_i z; split
      · have ch := f1; unfold own at ch; rw [if_neg d, if_neg z] at ch
        rw [ch, chain_same _ _ _ ch fun a m => A.after a (f2 m)]
        simp only [Option.map_some, Option.some.injEq]; congr 1
        exact flatMap_same _ _ f (A.files c S' es' h1 e h2 h3 f f1)
      · rfl
/-- **The same tree.** -/
theorem Agree.tree (A : Agree D D' V l) (hV : vol (D 0) = some V) (S : Seen D V l V.root) : tree D' = tree D := by
  funext p; unfold Files.tree
  by_cases h : ∃ a ∈ p, a ∈ dots
  · rw [if_pos (.inl h), if_pos (.inl h)]
  · have h' : ∀ a ∈ p, a ∉ dots := fun a m k => h ⟨a, m, k⟩
    have o : Volumes.once D' p = Volumes.once D p := by
      unfold Volumes.once; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro w i m <;> have := w i m <;> rw [A.inside hV S _ fun a k => h' a (List.mem_of_mem_take k)] at * <;> exact this
    rw [o, A.inside hV S p h', A.file hV S p h']
/-- **And sound.** -/
theorem Agree.sound {n : Nat} (A : Agree D D' V l) (hV : vol (D 0) = some V) (hs : sound n D V = true) (hl : Files.uses D V V.top [V.root] = some l) : Files.sound n D' V = true := by
  have u := A.uses _ _ _ hl fun _ m => m
  unfold Files.sound at hs ⊢; unfold total at hs ⊢; dsimp only at hs ⊢; rw [A.zero]; rw [hl] at hs; rw [u]; exact hs
end
end Files
