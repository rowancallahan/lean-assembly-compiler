-- SPDX-License-Identifier: GPL-2.0-only
import Volumes
/-! # Changing files: what a right library does. Proved of files/Change.lean, for all six operations: all of `Right` (`right` in proofs/Others.lean).
The library gets a range of `n` sectors, numbered from 0, and an operation. It answers with a list of orders, or with a reason and no orders. What a disk means is what our proved reader says. The plan: FILES.md. -/
namespace Files
abbrev Disk := Nat → List UInt8
/-- 11 bytes, as on the disk: `A       TXT` -/
abbrev Name := List UInt8
abbrev Path := List Name
/-! ## What a disk means: a tree of names -/
inductive Node | file (bytes : List UInt8) | dir
deriving DecidableEq
abbrev Tree := Path → Option Node
/-- the names `.` and `..`: a directory's entries for itself and the one above. They are no names of the tree -/
def dots : List Name := [46 :: List.replicate 10 32, 46 :: 46 :: List.replicate 9 32]
/-- **The tree of a disk.** A name that stands twice in its directory means nothing, as in Volumes.lean. -/
def tree (D : Disk) : Tree := fun p =>
  if (∃ a ∈ p, a ∈ dots) ∨ Volumes.once D p = false then none
  else if (Dir.inside D p).isSome then some .dir else (Fat.file D p).map .file
/-! ## The operations -/
inductive Op
  | write (p : Path) (data : List UInt8)      -- the whole file, new or in place of the old one
  | append (p : Path) (more : List UInt8)
  | delete (p : Path)
  | rename (p q : Path)      -- a file or a directory, to a free name in the same directory
  | mkdir (p : Path)
  | rmdir (p : Path)
  | read (p : Path)      -- no operation of the library, which refuses it. The nano program gives the content of the file for it, for `cp`
def put (t : Tree) (p : Path) (x : Option Node) : Tree := fun q => if q = p then x else t q
/-- the tree afterwards -/
def Op.after (t : Tree) : Op → Tree
  | write p data => put t p (some (.file data))
  | append p more => match t p with | some (.file old) => put t p (some (.file (old ++ more))) | none => if more = [] then put t p (some (.file [])) else t | _ => t
  | delete p | rmdir p => put t p none
  | mkdir p => put t p (some .dir)
  | read _ => t
  | rename p q => fun r => if q <+: r then t (p ++ r.drop q.length) else if p <+: r then none else t r
/-- a letter that FAT allows in a short name: visible, no small one, and none of these 16 -/
def letter (b : UInt8) : Prop := 32 < b ∧ b < 127 ∧ ¬(97 ≤ b ∧ b ≤ 122) ∧ b ∉ txt "\"*+,./:;<=>?[\\]|"
instance (b : UInt8) : Decidable (letter b) := inferInstanceAs (Decidable (_ ∧ _))
/-- A name that the library works with: such letters, spaces only at the end of its 8 or its 3 bytes. Each can be typed (`fine_typed` in proofs/Typable.lean), but not each that can be typed is one: with a mark, `\xe5`, one can type bytes that mean something else at the beginning of an entry, 0xE5 a deleted one, 0 the end of the directory; or `\x2f`, a `/` inside of a name, which other systems call damaged. -/
def fine (a : Name) : Prop := a.length = 11 ∧ (a.take 8).head? ≠ some 32 ∧ (∀ b ∈ Dir.trim (a.take 8), letter b) ∧ ∀ b ∈ Dir.trim (a.drop 8), letter b
/-- a fine last name, in a directory that is there -/
def place (t : Tree) (p : Path) : Prop := p ≠ [] ∧ t p.dropLast = some .dir ∧ ∀ a ∈ p, fine a
/-- when an operation is allowed -/
def Op.legal (t : Tree) : Op → Prop
  | write p _ => place t p ∧ t p ≠ some .dir
  | append p more => place t p ∧ ((∃ old, t p = some (.file old)) ∨ (more = [] ∧ t p = none))      -- nothing behind a file that is not there: an empty file, as `touch` wants it
  | delete p => place t p ∧ ∃ old, t p = some (.file old)
  | rename p q => place t p ∧ place t q ∧ p.dropLast = q.dropLast ∧ t p ≠ none ∧ t q = none
  | mkdir p => place t p ∧ t p = none
  | read _ => False
  | rmdir p => place t p ∧ t p = some .dir ∧ ∀ a l, t (p ++ a :: l) = none
/-! ## A disk that may be changed: nothing in it is used twice -/
open Fat Dir in
/-- all clusters of a directory, up to the end that the table gives -/
def run (D : Disk) (V : Vol) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | n + 1, c => if ok V c then (if 0x0FFFFFF8 ≤ Fat.after D V c then some [c] else (run D V n (Fat.after D V c)).map (c :: ·)) else none
open Fat in
/-- the clusters of a file: as many as its size needs, and then the table ends it -/
def own (D : Disk) (V : Vol) (e : List UInt8) : Option (List Nat) :=
  if isDir e then some [] else if le e 28 4 = 0 then (if cluster e = 0 then some [] else none)
  else chain D V ((le e 28 4 + V.per * 512 - 1) / (V.per * 512)) (cluster e)
open Fat in
/-- the clusters of these directories and of all that is below them. `n`: at most so many directories, so a circle gives none -/
def uses (D : Disk) (V : Vol) : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | 0, _ => none
  | n + 1, c :: rest => do
    let mine ← run D V 4096 c
    let es := (← Dir.all D V 4096 c).filter fun e => Dir.listed e ∧ e.take 11 ∉ dots
    let files ← es.mapM (own D V)
    return mine ++ files.flatten ++ (← uses D V n (rest ++ (es.filter fun e => isDir e).map cluster))
/-- **Sound:** a FAT32 disk that fits into its range of `n` sectors, with one or two copies of its table; and no cluster is used twice. -/
def Sound (n : Nat) (D : Disk) : Prop := ∃ V l, Fat.vol (D 0) = some V ∧ Fat.total D ≤ n ∧ V.table ≠ 0 ∧ Fat.le (D 0) 16 1 ≤ 2 ∧ Fat.le (D 0) 40 4 = 0 ∧
  uses D V V.top [V.root] = some l ∧ l.Nodup
/-! ## Orders to the disk, and what is on it when the power goes -/
inductive Order | write (s : Nat) (b : List UInt8) | flush
def set (D : Disk) (s : Nat) (b : List UInt8) : Disk := fun i => if i = s then b else D i
/-- all orders carried out -/
def done (D : Disk) : List Order → Disk
  | [] => D
  | .write s b :: t => done (set D s b) t
  | .flush :: t => done D t
/-- **What may be on the disk if everything stops while these orders run.** The disk may keep writes back and do them in any order: of the writes since the last flush any sectors may be there and others not. ASSUMED of the disk: a sector is written wholly or not at all; behind a flush all earlier writes are there; other sectors stay. -/
inductive Stop : Disk → List Order → Disk → Prop
  | now (D os) : Stop D os D
  | some (D ws rest D') : (∀ i, D' i = D i ∨ .write i (D' i) ∈ ws) → .flush ∉ ws → Stop D (ws ++ rest) D'
  | later (D ws rest D') : .flush ∉ ws → Stop (done D ws) rest D' → Stop D (ws ++ .flush :: rest) D'
/-! ## The library -/
inductive Reason
  | damaged      -- the disk is not sound
  | twice        -- a name stands twice in its directory
  | illegal      -- no such directory, is a directory, not empty ..
  | full         -- not enough free clusters. The old file stays until the new one is there, so both need room
  | crowded      -- the directory cannot get longer
  | tooLong      -- the library cannot work with so much
abbrev Library := (n : Nat) → Disk → Op → Except Reason (List Order)
def free (D : Disk) (V : Fat.Vol) : Nat := ((List.range V.top).filter fun c => 2 ≤ c ∧ Fat.after D V c = 0).length
/-- clusters for so many bytes -/
def clusters (V : Fat.Vol) (bytes : Nat) : Nat := (bytes + V.per * 512 - 1) / (V.per * 512)
/-- how many free clusters are enough: the content, and one if the directory must get longer -/
def Op.need (D : Disk) (V : Fat.Vol) : Op → Nat
  | write _ data => clusters V data.length + 1
  | append p more => (match tree D p with | some (.file old) => clusters V (old.length + more.length) | _ => 0) + 1
  | mkdir _ => 2
  | _ => 0
/-- A reason is true. Without this a library that always refuses would be right. `most`: the bytes of a file, `wide`: the clusters of a disk that it can work with. -/
def Because (most wide n : Nat) (D : Disk) (op : Op) : Reason → Prop
  | .damaged => ¬ Sound n D
  | .twice => ∃ p es a, Dir.inside D p = some es ∧ 2 ≤ (es.filter fun e => Dir.listed e ∧ e.take 11 = a).length
  | .illegal => ¬ op.legal (tree D) ∨ ∃ p es e, op = .rmdir p ∧ Dir.inside D p = some es ∧ e ∈ es ∧ Dir.listed e ∧ e.take 11 ∉ dots      -- not empty, also if all names in it stand twice
  | .full => ∃ V, Fat.vol (D 0) = some V ∧ free D V < op.need D V
  | .crowded => ∃ p es, Dir.inside D p = some es ∧ 65535 ≤ es.length
  | .tooLong => (∃ V, Fat.vol (D 0) = some V ∧ wide < V.top) ∨ ∃ p b, (op = .write p b ∨ ∃ old m, op = .append p m ∧ tree D p = some (.file old) ∧ b = old ++ m) ∧ most < b.length
def Op.path : Op → Path | .write p _ | .append p _ | .delete p | .rename p _ | .mkdir p | .rmdir p | .read p => p
open Fat in
/-- the rows of a directory with the clusters `cs`, in their order: sector, number in it, the 32 bytes -/
def rows (D : Disk) (V : Vol) (cs : List Nat) : List (Nat × Nat × List UInt8) := cs.flatMap fun c => (List.range' (first V c) V.per).flatMap fun s => (entries (D s)).zipIdx.map fun (e, i) => (s, i, e)
/-- this is the entry with the name `a` -/
def isName (a : Name) (e : List UInt8) : Prop := Dir.listed e ∧ e.take 11 = a
/-- a piece of the long name of `a` -/
def isPiece (a : Name) (e : List UInt8) : Prop := Dir.piece e ∧ e.getD 13 0 = Dir.sumOf a
/-- **What a right library does.** For every disk whose sectors have 512 bytes, also a hostile one. -/
structure Right (most wide : Nat) (L : Library) : Prop where
  /-- (1) after it the reader gives the new content for this name, and the same as before for every other -/
  does : ∀ n D op os, (∀ i, (D i).length = 512) → L n D op = .ok os → op.legal (tree D) ∧ tree (done D os) = op.after (tree D)
  /-- (2) wherever it stops, the reader gives the old tree or the new one -/
  safe : ∀ n D op os D', (∀ i, (D i).length = 512) → L n D op = .ok os → Stop D os D' → tree D' = tree D ∨ tree D' = op.after (tree D)
  /-- (2b) and one can go on from there, without a repair -/
  goes_on : ∀ n D op os D', (∀ i, (D i).length = 512) → L n D op = .ok os → Stop D os D' → Sound n D'
  /-- (2c) and every other entry of every directory keeps its 32 bytes at its place: names, dates, marks, sizes, and the pieces of long names. Others are: the one with the name of the operation, the pieces of its long name directly in front of it, and rows that were deleted before. `y`: a row in front of the end of the directory `d` -/
  kept : ∀ n D op os D' V d c cs, (∀ i, (D i).length = 512) → L n D op = .ok os → Stop D os D' → Fat.vol (D 0) = some V → tree D d = some .dir → Dir.into D V d V.root = some c → run D V 4096 c = some cs →
    ∀ a s i e z, rows D V cs = a ++ (s, i, e) :: z → (∀ y ∈ a ++ [(s, i, e)], y.2.2.getD 0 0 ≠ 0) →
      (Fat.entries (D' s))[i]? = some e ∨ e.getD 0 0 = 0xE5 ∨
      (d = op.path.dropLast ∧ (isName (op.path.getLastD []) e ∨ (isPiece (op.path.getLastD []) e ∧ ∃ ps y z', z = ps ++ y :: z' ∧ (∀ x ∈ ps, isPiece (op.path.getLastD []) x.2.2) ∧ isName (op.path.getLastD []) y.2.2)))
  /-- when it says that it is done, it is on the disk -/
  settled : ∀ n D op os, (∀ i, (D i).length = 512) → L n D op = .ok os → ∃ t, os = t ++ [.flush]
  /-- (3) it writes only whole sectors of its range, and never the first -/
  inside : ∀ n D op os s b, (∀ i, (D i).length = 512) → L n D op = .ok os → .write s b ∈ os → 0 < s ∧ s < n ∧ b.length = 512
  /-- (4) it refuses only for a true reason; then there are no orders, so nothing is changed -/
  reasons : ∀ n D op r, (∀ i, (D i).length = 512) → L n D op = .error r → Because most wide n D op r
/-! ## Checks of these definitions -/
/-- orders carried out one after the other, and then a stop: one of the states that `Stop` allows -/
theorem done_stop (os rest : List Order) : ∀ D, Stop D (os ++ rest) (done D os) := by
  have key : ∀ (os ws : List Order) (D : Disk), .flush ∉ ws → (∀ i, done D ws i = D i ∨ .write i (done D ws i) ∈ ws) → Stop D (ws ++ (os ++ rest)) (done (done D ws) os) := by
    intro os; induction os with
    | nil => intro ws D h1 h2; exact .some D ws rest _ h2 h1
    | cons a t ih =>
      intro ws D h1 h2
      cases a with
      | flush => exact .later D ws _ _ h1 (by simpa [done] using ih [] (done D ws) (by simp) (fun i => .inl rfl))
      | write s b =>
        have e : ∀ (l : List Order) D, done D (l ++ [.write s b]) = set (done D l) s b := by
          intro l; induction l with
          | nil => intro D; rfl
          | cons c l il => intro D; cases c <;> simp [done, il]
        have := ih (ws ++ [.write s b]) D (by simp [h1]) (fun i => by
          rw [e]; unfold set; split
          · subst_vars; exact .inr (by simp)
          · rcases h2 i with h | h
            · exact .inl h
            · exact .inr (by simp [h]))
        rw [e] at this; simpa [done] using this
  intro D; simpa [done] using key os [] D (by simp) (fun i => .inl rfl)
/-- the order of two writes without a flush between them is not kept: the second may be there without the first -/
theorem reordered (D : Disk) (a b : List UInt8) : Stop D [.write 1 a, .write 2 b] (set D 2 b) :=
  .some D [.write 1 a, .write 2 b] [] _ (fun i => by unfold set; split <;> simp_all) (by simp)
/-- with the flush it is kept -/
theorem ordered (D D' : Disk) (a b : List UInt8) (h : Stop D [.write 1 a, .flush, .write 2 b] D') (h2 : D' 2 ≠ D 2) : D' 1 = a := by
  have tail : ∀ E E' : Disk, ∀ os, Stop E os E' → os = [.write 2 b] → E' 1 = E 1 := by
    intro E E' os h; induction h with
    | now => intro _; rfl
    | some D ws rest D' h _ =>
      intro e; rcases h 1 with q | q
      · exact q
      · have : Order.write 1 (D' 1) ∈ ws ++ rest := by simp [q]
        rw [e] at this; simp at this
    | later D ws rest D' _ _ _ => intro e; have : Order.flush ∈ ws ++ .flush :: rest := by simp
                                  rw [e] at this; simp at this
  generalize e : [Order.write 1 a, .flush, .write 2 b] = os at h
  cases h with
  | now => exact absurd rfl h2
  | some _ ws rest _ h nf =>
    match ws, nf, h, e with
    | [], _, h, _ => exact absurd (by simpa using h 2) h2
    | [w], _, h, e => simp at e; obtain ⟨rfl, _⟩ := e; exact absurd (by simpa using h 2) h2
    | w :: w' :: t, nf, _, e => simp at e; obtain ⟨_, rfl, _⟩ := e; simp at nf
  | later _ ws rest _ nf h =>
    match ws, nf, e, h with
    | [], _, e, _ => simp at e
    | [w], _, e, h => simp at e; obtain ⟨rfl, rfl⟩ := e; rw [tail _ _ _ h rfl]; simp [done, set]
    | w :: w' :: t, nf, e, _ => simp at e; obtain ⟨_, rfl, _⟩ := e; simp at nf
end Files
