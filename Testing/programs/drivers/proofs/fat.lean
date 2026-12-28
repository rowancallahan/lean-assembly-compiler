/-! ## What a FAT32 disk means. A disk is a function from the number of a sector to its 512 bytes. -/
/-- `n` bytes from place `i`, the low one first, as a number -/
def le (l : List UInt8) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (l.getD i 0).toNat + 256 * le l (i + 1) n
/-- sectors per cluster, first sector of the table, first sector of the clusters, all clusters are below `top`, cluster of the root directory -/
structure Vol where (per table data top root : Nat)
/-- from sector 0 -/
def vol (b : List UInt8) : Option Vol :=
  let data := le b 14 2 + le b 16 1 * le b 36 4
  if le b 510 2 = 0xAA55 ∧ le b 11 2 = 512 ∧ le b 17 2 = 0 ∧ le b 22 2 = 0 ∧ le b 13 1 ∈ [1, 2, 4, 8, 16, 32, 64, 128] ∧ data < le b 32 4 ∧ le b 16 1 ≠ 0
  then some ⟨le b 13 1, le b 14 2, data, min (min ((le b 32 4 - data) / le b 13 1 + 2) (le b 36 4 * 128)) 0x0FFFFFF7, le b 44 4⟩ else none
section
variable (D : Nat → List UInt8) (V : Vol)
def ok (c : Nat) : Prop := 2 ≤ c ∧ c < V.top
instance (c : Nat) : Decidable (ok V c) := inferInstanceAs (Decidable (_ ∧ _))
/-- the first sector of a cluster -/
def first (c : Nat) : Nat := V.data + (c - 2) * V.per
/-- the bytes of a cluster -/
def bytes (c : Nat) : List UInt8 := (List.range' (first V c) V.per).flatMap D
/-- the cluster after `c`, by the table -/
def after (c : Nat) : Nat := le (D (V.table + c / 128)) (c % 128 * 4) 4 % 2 ^ 28
/-- the `k` clusters from `c` on, if the table ends the file after them -/
def chain : Nat → Nat → Option (List Nat)
  | 0, c => if 0x0FFFFFF8 ≤ c then some [] else none
  | k + 1, c => if ok V c then (chain k (after D V c)).map (c :: ·) else none
inductive Found where | here (e : List UInt8) | stop | on
/-- the entry with that name: a 0 is the end, 0xE5 is deleted, bit 8 is a label or a piece of a long name -/
def pick (name : List UInt8) : List (List UInt8) → Found
  | [] => .on
  | e :: t => if e.getD 0 0 = 0 then .stop else if e.getD 0 0 ≠ 0xE5 ∧ e.getD 11 0 &&& 8 = 0 ∧ e.take 11 = name then .here e else pick name t
/-- the entries of a sector, 32 bytes each -/
def entries (s : List UInt8) : List (List UInt8) := (List.range 16).map fun i => (s.drop (32 * i)).take 32
/-- a name in the directory that begins at cluster `c` and has at most `n` clusters -/
def find (name : List UInt8) : Nat → Nat → Option (List UInt8)
  | 0, _ => none
  | n + 1, c => if ok V c then
      match pick name ((List.range' (first V c) V.per).flatMap fun s => entries (D s)) with
      | .here e => some e
      | .stop => none
      | .on => find name n (after D V c)
    else none
def isDir (e : List UInt8) : Prop := e.getD 11 0 &&& 16 ≠ 0
instance (e : List UInt8) : Decidable (isDir e) := inferInstanceAs (Decidable (_ ≠ _))
def cluster (e : List UInt8) : Nat := le e 26 2 + le e 20 2 * 65536
/-- a path from the directory at `c`: directories, and a file at the end; a directory has at most 4096 clusters -/
def walk : List (List UInt8) → Nat → Option (List UInt8)
  | [], _ => none
  | name :: t, c => (find D V name 4096 c).bind fun e =>
      if t = [] then (if isDir e then none else some e) else if isDir e then walk t (cluster e) else none
end
/-- **The bytes of a file**, at most 65536 clusters; none if it is not there or the disk is damaged on the way to it. -/
def file (D : Nat → List UInt8) (path : List (List UInt8)) : Option (List UInt8) :=
  (vol (D 0)).bind fun V => (walk D V path V.root).bind fun e =>
    let k := (le e 28 4 + V.per * 512 - 1) / (V.per * 512)
    if le e 28 4 = 0 then some [] else if k ≤ 65536 then (chain D V k (cluster e)).map fun l => (l.flatMap (bytes D V)).take (le e 28 4) else none

/-! ## The question to the program, and the loop around it -/
def be4 (a : Nat) : List UInt8 := [.ofNat (a / 16777216), .ofNat (a / 65536), .ofNat (a / 256), .ofNat a]
def nr (a b c d : UInt8) : Nat := a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat
/-- the path and the sectors read so far -/
def ask (D : Nat → List UInt8) (path : List (List UInt8)) (read : List Nat) : List UInt8 := .ofNat path.length :: (path.flatten ++ read.flatMap fun s => be4 s ++ D s)
/-- the bytes of `per` sectors from each of these on -/
def join (D : Nat → List UInt8) (per : Nat) : List UInt8 → List UInt8
  | a :: b :: c :: d :: t => (List.range' (nr a b c d) per).flatMap D ++ join D per t
  | _ => []
/-- What drivers.c does: start the program, read the sector it wants, start it again, at most `n` times. `none`: not finished. -/
def host (D : Nat → List UInt8) (path : List (List UInt8)) : Nat → List Nat → Option (Option (List UInt8))
  | 0, _ => none
  | n + 1, read => match m (ask D path read) with
    | [1, a, b, c, d] => host D path n (read ++ [nr a b c d])
    | 2 :: per :: a :: b :: c :: d :: t => some (some ((join D per.toNat t).take (nr a b c d)))
    | _ => some none

/-! ## Numbers -/
theorem ad (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem mu (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h
theorem lt' (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
theorem eq' (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj]
theorem rd_lt (x : List UInt8) (p : UInt64) : (rd x p).toNat < 256 := by rw [rd, UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
theorem b4_nat (x : List UInt8) (p : UInt64) : (b4 x p).toNat = (rd x p).toNat * 16777216 + (rd x (p + 1)).toNat * 65536 + (rd x (p + 2)).toNat * 256 + (rd x (p + 3)).toNat := by
  have h0 := rd_lt x p; have h1 := rd_lt x (p + 1); have h2 := rd_lt x (p + 2); have h3 := rd_lt x (p + 3)
  simp only [b4, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
theorem l2_nat (x : List UInt8) (p : UInt64) : (l2 x p).toNat = (rd x p).toNat + 256 * (rd x (p + 1)).toNat := by
  have h0 := rd_lt x p; have h1 := rd_lt x (p + 1)
  simp only [l2, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
theorem l4_nat (x : List UInt8) (p : UInt64) : (l4 x p).toNat = (l2 x p).toNat + 65536 * (l2 x (p + 2)).toNat := by
  have h0 := l2_nat x p; have h1 := l2_nat x (p + 2)
  have := rd_lt x p; have := rd_lt x (p + 1); have := rd_lt x (p + 2); have := rd_lt x (p + 2 + 1)
  simp only [l4, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
theorem be4_nr (s : Nat) (h : s < 2 ^ 32) : ∃ a b c d, be4 s = [a, b, c, d] ∧ nr a b c d = s := ⟨_, _, _, _, rfl, by simp only [nr, UInt8.toNat_ofNat']; omega⟩
theorem p4_eq (x o : List UInt8) (a : UInt64) (n : Nat) (h : a.toNat = n) : p4 x o a = o ++ be4 n := by
  subst h; simp only [p4, put, be4, List.append_assoc, List.cons_append, List.nil_append]
  congr 2
  · apply UInt8.toNat_inj.1; simp [Nat.shiftRight_eq_div_pow]
  congr 1
  · apply UInt8.toNat_inj.1; simp [Nat.shiftRight_eq_div_pow]
  congr 1
  · apply UInt8.toNat_inj.1; simp [Nat.shiftRight_eq_div_pow]
theorem and3 (r : UInt64) : (r &&& 3).toNat = r.toNat % 4 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod r.toNat 2
theorem shr2 (r : UInt64) : (r >>> 2).toNat = r.toNat / 4 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
theorem and28 (r : UInt64) : (r &&& 0x0FFFFFFF).toNat = r.toNat % 2 ^ 28 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod r.toNat 28
theorem pow2 : ∀ k : Fin 256, ((UInt64.ofNat k == 0) = false ∧ (UInt64.ofNat k &&& (UInt64.ofNat k - 1) == 0) = true) ↔ k.val ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by decide +kernel

/-! ## Pieces of the input -/
/-- the bytes `l` lie at `p` -/
def At (x : List UInt8) (p : Nat) (l : List UInt8) : Prop := p + l.length ≤ x.length ∧ (x.drop p).take l.length = l
theorem At.get {x l : List UInt8} {p : Nat} (h : At x p l) (i : Nat) (hi : i < l.length) : x[p + i]? = some l[i] := by
  have := congrArg (·[i]?) h.2; simp only [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at this; exact this
theorem At.sub {x l : List UInt8} {p : Nat} (h : At x p l) (i n : Nat) (hi : i + n ≤ l.length) : At x (p + i) ((l.drop i).take n) := by
  have q : ((l.drop i).take n).length = n := by simp; omega
  refine ⟨by rw [q]; have := h.1; omega, ?_⟩
  rw [q, ← h.2, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
theorem At.rd {x l : List UInt8} {p : UInt64} (h : At x p.toNat l) (hx : x.length < 2 ^ 42) (i : UInt64) (hi : i.toNat < l.length) : (rd x (p + i)).toNat = (l.getD i.toNat 0).toNat := by
  have h1 := h.1
  rw [_root_.rd, ad _ _ (by omega), List.getD_eq_getElem?_getD, h.get _ hi, UInt8.toNat_toUInt64, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem At.l2 {x l : List UInt8} {p : UInt64} (h : At x p.toNat l) (hx : x.length < 2 ^ 42) (i : UInt64) (hi : i.toNat + 2 ≤ l.length) : (l2 x (p + i)).toNat = le l i.toNat 2 := by
  have h1 := h.1
  rw [l2_nat, UInt64.add_assoc, h.rd hx i (by omega), h.rd hx (i + 1) (by rw [ad _ _ (by simp; omega)]; simp; omega), ad _ _ (by simp; omega)]; simp [le]
theorem At.l4 {x l : List UInt8} {p : UInt64} (h : At x p.toNat l) (hx : x.length < 2 ^ 42) (i : UInt64) (hi : i.toNat + 4 ≤ l.length) : (l4 x (p + i)).toNat = le l i.toNat 4 := by
  have h1 := h.1
  rw [l4_nat, UInt64.add_assoc, h.l2 hx i (by omega), h.l2 hx (i + 2) (by rw [ad _ _ (by simp; omega)]; simp; omega), ad _ _ (by simp; omega)]
  simp only [le, UInt64.reduceToNat, Nat.add_assoc, Nat.reduceAdd]; omega
theorem le_lt (l : List UInt8) (n : Nat) : ∀ i, le l i n < 256 ^ n := by
  induction n with
  | zero => intro i; simp [le]
  | succ n ih => intro i; have := ih (i + 1); have := (l.getD i 0).toNat_lt; rw [le, Nat.pow_succ]; omega
theorem at_cons (x l t : List UInt8) (p : Nat) (h : x.drop p = l ++ t) (hp : p ≤ x.length) : At x p l ∧ x.drop (p + l.length) = t := by
  have q := congrArg List.length h
  simp at q
  exact ⟨⟨by omega, by rw [h, List.take_left']; rfl⟩, by rw [← List.drop_drop, h, List.drop_left']; rfl⟩

/-! ## The steps, for one question -/
section
variable (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
  (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (x : List UInt8) (hq : x = ask D path read) (hx : x.length < 2 ^ 42)
include hD hr hx in
theorem at_eq (s : UInt64) (n : Nat) : ∀ (rs : List Nat) (p : UInt64), (∀ s ∈ rs, s < 2 ^ 32) → x.drop p.toNat = rs.flatMap (fun s => be4 s ++ D s) → p.toNat ≤ x.length → rs.length < n →
    ((at' n x s p).toNat = 0 ∧ s.toNat ∉ rs) ∨ (0 < (at' n x s p).toNat ∧ At x (at' n x s p).toNat (D s.toNat)) := by
  induction n with
  | zero => intro rs p _ _ _ h; omega
  | succ n ih =>
    intro rs p h32 hd hpx hn
    rw [at']
    cases rs with
    | nil =>
      have : x.length ≤ p.toNat := by have := congrArg List.length hd; simp at this; omega
      rw [if_neg (fun k => by have := (lt_len x p (by omega)).1 k; omega)]; simp
    | cons r rs =>
      rw [List.flatMap_cons, List.append_assoc] at hd
      obtain ⟨a1, d1⟩ := at_cons x _ _ _ hd hpx
      have l1 : (be4 r).length = 4 := rfl
      have b1 := a1.1
      obtain ⟨a2, d2⟩ := at_cons x _ _ _ d1 b1
      have b2 := a2.1; rw [hD, l1] at b2; rw [hD, l1] at d2
      have hr32 := h32 r (by simp)
      have e : (b4 x p).toNat = r := by
        have h0 := a1.rd hx 0 (by simp [l1]); have h1 := a1.rd hx 1 (by simp [l1]); have h2 := a1.rd hx 2 (by simp [l1]); have h3 := a1.rd hx 3 (by simp [l1])
        rw [UInt64.add_zero] at h0
        rw [b4_nat, h0, h1, h2, h3]; simp [be4]; omega
      rw [if_pos ((lt_len x p (by omega)).2 (by omega)), eq', e]
      by_cases hs : r = s.toNat
      · rw [if_pos (by simpa using hs), ad _ _ (by simp; omega)]; subst hs; exact .inr ⟨by simp, a2⟩
      · rw [if_neg (by simpa using hs)]
        have e5 : (p + 516).toNat = p.toNat + 4 + 512 := by rw [ad _ _ (by simp; omega)]; simp
        have := ih rs (p + 516) (fun s h => h32 s (by simp [h])) (by rw [e5]; exact d2) (by omega) (by simpa using hn)
        rcases this with ⟨h1, h2⟩ | h
        · exact .inl ⟨h1, by simp [h2]; exact fun q => hs q.symm⟩
        · exact .inr h
theorem flat_len (l : List (List UInt8)) (h : ∀ a ∈ l, a.length = 11) : l.flatten.length = 11 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatten_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb])]; simp; omega
include hq hp hl in
theorem hd_eq : (hd x).toNat = 1 + 11 * path.length ∧ x.drop (1 + 11 * path.length) = read.flatMap (fun s => be4 s ++ D s) ∧ x.drop 1 = path.flatten ++ read.flatMap (fun s => be4 s ++ D s) := by
  have h0 : (rd x 0).toNat = path.length := by rw [hq, ask]; simp [rd]; omega
  refine ⟨by simp only [hd, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h0]; omega, ?_, by rw [hq]; rfl⟩
  rw [hq, ask, Nat.add_comm, List.drop_succ_cons, List.drop_left' (flat_len path hp)]
include hD hp hl hr hq hx in
theorem sec_eq (s : UInt64) : ((sec x s).toNat = 0 ∧ s.toNat ∉ read) ∨ (0 < (sec x s).toNat ∧ At x (sec x s).toNat (D s.toNat)) := by
  obtain ⟨h1, h2, -⟩ := hd_eq D path hp hl read x hq
  have h3 : 1 + 11 * path.length ≤ x.length := by rw [hq, ask]; simp [flat_len path hp]; omega
  refine at_eq D hD read hr x hx s _ read _ hr (by rw [h1]; exact h2) (by omega) ?_
  have : (read.flatMap fun s => be4 s ++ D s).length = 516 * read.length := by
    clear hr hq h2; induction read with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, hD]; simp [be4]; omega
  have := congrArg List.length h2; simp only [List.length_drop] at this; simp only [len']; omega

theorem bit8 (k : UInt8) : (k.toUInt64 &&& 8 == 0) = decide (k &&& 8 = 0) :=
  (by decide : ∀ k : Fin 256, ((UInt8.ofFin k).toUInt64 &&& 8 == 0) = decide ((UInt8.ofFin k) &&& 8 = 0)) k.toFin
theorem bit16 (k : UInt8) : (k.toUInt64 &&& 16 == 0) = decide (k &&& 16 = 0) :=
  (by decide : ∀ k : Fin 256, ((UInt8.ofFin k).toUInt64 &&& 16 == 0) = decide ((UInt8.ofFin k) &&& 16 = 0)) k.toFin
theorem At.byte {x l : List UInt8} {p : UInt64} (h : At x p.toNat l) (hx : x.length < 2 ^ 42) (i : UInt64) (hi : i.toNat < l.length) : _root_.rd x (p + i) = (l.getD i.toNat 0).toUInt64 := by
  apply UInt64.toNat_inj.1; rw [h.rd hx i hi, UInt8.toNat_toUInt64]
include hx in
theorem eq_eq (n : Nat) : ∀ (a b : List UInt8) (i j : UInt64), a.length = n → b.length = n → At x i.toNat a → At x j.toNat b → (eq n x i j == 1) = decide (a = b) := by
  induction n with
  | zero => intro a b i j h1 h2 _ _; rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]; rfl
  | succ n ih =>
    intro a b i j h1 h2 h3 h4
    match a, b with
    | a :: s, b :: t =>
      have r1 := h3.byte hx 0 (by simp); have r2 := h4.byte hx 0 (by simp)
      have b1 := h3.1; have b2 := h4.1
      rw [UInt64.add_zero] at r1 r2
      simp only [UInt64.reduceToNat, List.getD_cons_zero] at r1 r2
      simp at h1 h2 b1 b2
      have t1 := h3.sub 1 n (by simp; omega); have t2 := h4.sub 1 n (by simp; omega)
      rw [List.drop_succ_cons, List.drop_zero, List.take_of_length_le (by omega)] at t1 t2
      rw [eq, r1, r2]
      by_cases q : a = b
      · rw [if_pos (by rw [q]; simp), ih s t _ _ h1 h2 (by rw [ad _ _ (by simp; omega)]; exact t1) (by rw [ad _ _ (by simp; omega)]; exact t2)]; simp [q]
      · rw [if_neg (by simpa using fun k => q ((u64_eq _ _).1 k))]; simp [q]
/-- an answer that is a place in the input: the entry `e` lies there -/
def Here (r : UInt64) (e : List UInt8) : Prop := e.length = 32 ∧ ∃ p, r.toNat = 4 * p + 2 ∧ At x p e
def Says (r : UInt64) : Found → Prop | .here e => Here x r e | .stop => r.toNat = 0 | .on => r.toNat = 3
/-- an answer that is a wish: sector `s` is wanted; it was not read before, and it lies on the disk -/
def Wants (total : Nat) (r : UInt64) : Prop := ∃ s, r.toNat = 4 * s + 1 ∧ s ∉ read ∧ s < total
include hx in
theorem en_eq (name : List UInt8) (hn : name.length = 11) (q : UInt64) (hq' : At x q.toNat name) (n : Nat) : ∀ (p : UInt64) (l : List UInt8), l.length = 32 * n → At x p.toNat l →
    Says x (en n x q p) (pick name ((List.range n).map fun i => (l.drop (32 * i)).take 32)) := by
  induction n with
  | zero => intro p l _ _; exact rfl
  | succ n ih =>
    intro p l h1 h2
    have b := h2.1
    have e32 : (l.take 32).length = 32 := by simp; omega
    have a0 : At x p.toNat (l.take 32) := by have := h2.sub 0 32 (by omega); simpa using this
    have aT := h2.sub 32 (32 * n) (by omega)
    rw [List.take_of_length_le (by simp; omega)] at aT
    have p32 : (p + 32).toNat = p.toNat + 32 := by rw [ad _ _ (by simp; omega)]; rfl
    have next := ih (p + 32) (l.drop 32) (by simp; omega) (by rw [p32]; exact aT)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have mm : (List.range n).map ((fun i => (l.drop (32 * i)).take 32) ∘ Nat.succ) = (List.range n).map fun i => ((l.drop 32).drop (32 * i)).take 32 :=
      List.map_congr_left fun i _ => by simp only [Function.comp, List.drop_drop]; congr 2; omega
    rw [mm, Nat.mul_zero, List.drop_zero, pick, en]
    generalize hF : pick name ((List.range n).map fun i => ((l.drop 32).drop (32 * i)).take 32) = F at next
    generalize he : l.take 32 = e at e32 a0
    have r0 := a0.byte hx 0 (by simp; omega); rw [UInt64.add_zero] at r0
    have r11 := a0.byte hx 11 (by simp; omega)
    have a11 : At x p.toNat (e.take 11) := by have := a0.sub 0 11 (by omega); simpa using this
    simp only [UInt64.reduceToNat] at r0 r11
    rw [r0, r11, eq_eq x hx 11 name (e.take 11) q p hn (by simp; omega) hq' a11, bit8]
    by_cases c0 : e.getD 0 0 = 0
    · rw [if_pos (by rw [c0]; rfl), if_pos c0]; exact rfl
    · rw [if_neg (by simpa using fun k => c0 ((u64_eq _ 0).1 k)), if_neg c0]
      by_cases c5 : e.getD 0 0 = 0xE5
      · rw [if_pos (by rw [c5]; rfl), if_neg (fun k => k.1 c5)]; exact next
      · rw [if_neg (by simpa using fun k => c5 ((u64_eq _ 0xE5).1 k))]
        by_cases c8 : e.getD 11 0 &&& 8 = 0
        · rw [if_pos (by simpa using c8)]
          by_cases cn : name = e.take 11
          · rw [if_pos (by simpa using cn), if_pos ⟨c5, c8, cn.symm⟩]
            exact ⟨e32, p.toNat, by rw [ad _ _ (by rw [mu _ _ (by simp; omega)]; simp; omega), mu _ _ (by simp; omega)]; simp; omega, a0⟩
          · rw [if_neg (by simpa using cn), if_neg (fun k => cn k.2.2.symm)]; exact next
        · rw [if_neg (by simpa using c8), if_neg (fun k => c8 k.2.1)]; exact next
theorem pick_append (name : List UInt8) (a b : List (List UInt8)) : pick name (a ++ b) = match pick name a with | .on => pick name b | r => r := by
  induction a with
  | nil => rfl
  | cons e t ih =>
    rw [List.cons_append, pick, pick]
    split
    · rfl
    · split
      · rfl
      · exact ih
include hD hp hl hr hq hx in
theorem se_eq (name : List UInt8) (hn : name.length = 11) (q : UInt64) (hq' : At x q.toNat name) (total : Nat) (ht : total < 2 ^ 32) (e : UInt64) (he : e.toNat ≤ total) (n : Nat) : ∀ s : UInt64, e.toNat ≤ s.toNat + n →
    Wants read total (se n x q s e) ∨ Says x (se n x q s e) (pick name ((List.range' s.toNat (e.toNat - s.toNat)).flatMap fun s => entries (D s))) := by
  induction n with
  | zero => intro s h; rw [show e.toNat - s.toNat = 0 by omega]; exact .inr rfl
  | succ n ih =>
    intro s h
    rw [se]
    by_cases c : s.toNat < e.toNat
    · rw [if_pos ((lt' _ _).2 c)]; simp only []
      rcases sec_eq D hD path hp hl read hr x hq hx s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos (by rw [eq', h1]; rfl)]
        exact .inl ⟨s.toNat, by rw [ad _ _ (by rw [mu _ _ (by simp; omega)]; simp; omega), mu _ _ (by simp; omega)]; simp; omega, h2, by omega⟩
      · rw [if_neg (by rw [eq']; simp; omega), show e.toNat - s.toNat = (e.toNat - (s.toNat + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, pick_append]
        have k := en_eq x hx name hn q hq' 16 (sec x s) (D s.toNat) (hD _) h2
        have s1 : (s + 1).toNat = s.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
        have next := ih (s + 1) (by omega); rw [s1] at next
        rw [← entries] at k
        cases hF : pick name (entries (D s.toNat)) with
        | here e => rw [hF] at k; obtain ⟨k0, w, k1, k2⟩ := k; rw [if_neg (by rw [eq', k1]; simp; omega)]; exact .inr ⟨k0, w, k1, k2⟩
        | stop => rw [hF] at k; have k : _ = 0 := k; rw [if_neg (by rw [eq', k]; simp)]; exact .inr k
        | on => rw [hF] at k; have k : _ = 3 := k; rw [if_pos (by rw [eq', k]; rfl)]; exact next
    · rw [if_neg (fun k => c ((lt' _ _).1 k)), show e.toNat - s.toNat = 0 by omega]; exact .inr rfl

def total : Nat := le (D 0) 32 4
theorem vol_some (B : List UInt8) (V : Vol) (h : vol B = some V) : V = ⟨le B 13 1, le B 14 2, le B 14 2 + le B 16 1 * le B 36 4, min (min ((le B 32 4 - (le B 14 2 + le B 16 1 * le B 36 4)) / le B 13 1 + 2) (le B 36 4 * 128)) 0x0FFFFFF7, le B 44 4⟩ ∧
    le B 13 1 ∈ [1, 2, 4, 8, 16, 32, 64, 128] ∧ le B 14 2 + le B 16 1 * le B 36 4 < le B 32 4 ∧ le B 16 1 ≠ 0 := by
  unfold vol at h; dsimp only at h; split at h
  · rename_i q; exact ⟨(Option.some.inj h).symm, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩
  · exact absurd h (by simp)
section
variable (b : UInt64) (hb : At x b.toNat (D 0))
include hD hx hb in
theorem boot : (spc x b).toNat = le (D 0) 13 1 ∧ (rsv x b).toNat = le (D 0) 14 2 ∧ (dat x b).toNat = le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 ∧
    (l4 x (b + 32)).toNat = le (D 0) 32 4 ∧ (l4 x (b + 36)).toNat = le (D 0) 36 4 ∧ (l4 x (b + 44)).toNat = le (D 0) 44 4 ∧ (rd x (b + 16)).toNat = le (D 0) 16 1 := by
  have r2 := hb.l2 hx 14 (by simp [hD])
  have r16 := hb.rd hx 16 (by simp [hD])
  have r36 := hb.l4 hx 36 (by simp [hD])
  have b2 := le_lt (D 0) 2 14; have b36 := le_lt (D 0) 4 36; have b16 := (((D 0).getD 16 0)).toNat_lt
  have hm : ((D 0).getD 16 0).toNat * le (D 0) 36 4 < 2 ^ 8 * 2 ^ 32 := Nat.mul_lt_mul'' b16 b36
  simp only [UInt64.reduceToNat] at r2 r16 r36
  have e16 : le (D 0) 16 1 = ((D 0).getD 16 0).toNat := by simp [le]
  refine ⟨by rw [spc, hb.rd hx 13 (by simp [hD])]; simp [le], r2, ?_, hb.l4 hx 32 (by simp [hD]), r36, hb.l4 hx 44 (by simp [hD]), by rw [r16, e16]⟩
  rw [dat, ad _ _ (by rw [mu _ _ (by rw [r16, r36]; omega), rsv, r2, r16, r36]; omega), mu _ _ (by rw [r16, r36]; omega), rsv, r2, r16, r36, e16]
include hD hx hb in
theorem good_eq : (good x b == 0) = (vol (D 0)).isNone := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := boot D hD x hx b hb
  have a1 := hb.l2 hx 510 (by simp [hD]); have a2 := hb.l2 hx 11 (by simp [hD]); have a3 := hb.l2 hx 17 (by simp [hD]); have a4 := hb.l2 hx 22 (by simp [hD])
  simp only [UInt64.reduceToNat] at a1 a2 a3 a4
  have p := pow2 ⟨le (D 0) 13 1, le_lt (D 0) 1 13⟩
  have es : UInt64.ofNat (le (D 0) 13 1) = spc x b := by rw [← h1]; simp
  simp only [es] at p
  have hd : dat x b < l4 x (b + 32) ↔ le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 < le (D 0) 32 4 := by rw [lt', h3, h4]
  have hn : (rd x (b + 16) == 0) = decide (le (D 0) 16 1 = 0) := by rw [eq', h7]; rfl
  unfold good vol; dsimp only
  simp only [eq' _ 0xAA55, eq' _ 512, eq' (l2 x (b + 17)), eq' (l2 x (b + 22)), a1, a2, a3, a4, UInt64.reduceToNat, hn, ← p, hd]
  by_cases c1 : le (D 0) 510 2 = 43605 <;> by_cases c2 : le (D 0) 11 2 = 512 <;> by_cases c3 : le (D 0) 17 2 = 0 <;> by_cases c4 : le (D 0) 22 2 = 0 <;>
    simp only [c1, c2, c3, c4, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, if_true, true_and, false_and, and_false, if_false, Option.isNone_none, reduceCtorEq] <;> try rfl
  cases k1 : spc x b == 0 <;> cases k2 : (spc x b &&& (spc x b - 1) == 0) <;> by_cases k3 : le (D 0) 16 1 = 0 <;> by_cases k4 : le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 < le (D 0) 32 4 <;> simp [k3, k4] <;> simp_all
variable (V : Vol) (hV : vol (D 0) = some V)
include hD hx hb hV in
theorem disk : (spc x b).toNat = V.per ∧ (rsv x b).toNat = V.table ∧ (dat x b).toNat = V.data ∧ (lim x b).toNat = V.top ∧ (l4 x (b + 44)).toNat = V.root ∧ 0 < V.per ∧ V.per ≤ 128 ∧ V.data < total D ∧ total D < 2 ^ 32 ∧ V.top < 2 ^ 33 ∧
    ∀ c, ok V c → first V c + V.per ≤ total D ∧ V.table + c / 128 < total D := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := boot D hD x hx b hb
  obtain ⟨e, m1, m2, m3⟩ := vol_some _ V hV
  have pp : 0 < le (D 0) 13 1 ∧ le (D 0) 13 1 ≤ 128 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m1; omega
  have bt := le_lt (D 0) 4 32; have b36 := le_lt (D 0) 4 36
  have dv : (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 ≤ le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4) := Nat.div_le_self _ _
  have mm := Nat.div_mul_le_self (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) (le (D 0) 13 1)
  have tab : le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.le_mul_of_pos_left _ (by omega)
  have hsub : ((l4 x (b + 32) - dat x b) / spc x b + 2).toNat = (le (D 0) 32 4 - (le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4)) / le (D 0) 13 1 + 2 := by
    rw [ad _ _ (by rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1, h3, h4]; simp; omega), UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1, h3, h4]; rfl
  have hmul : (l4 x (b + 36) * 128).toNat = le (D 0) 36 4 * 128 := by rw [mu _ _ (by rw [h5]; simp; omega), h5]; rfl
  have tb : ∀ k, k < le (D 0) 36 4 → le (D 0) 14 2 + k < le (D 0) 32 4 := fun k hk => by omega
  subst e; unfold total ok first; dsimp only
  generalize le (D 0) 14 2 + le (D 0) 16 1 * le (D 0) 36 4 = data at *
  generalize le (D 0) 13 1 = per at *; generalize le (D 0) 32 4 = tot at *; generalize le (D 0) 36 4 = fs at *
  refine ⟨h1, h2, h3, ?_, h6, by omega, by omega, m2, bt, ?_, ?_⟩
  · unfold lim; dsimp only
    have t : (if (l4 x (b + 32) - dat x b) / spc x b + 2 < l4 x (b + 36) * 128 then (l4 x (b + 32) - dat x b) / spc x b + 2 else l4 x (b + 36) * 128).toNat = min ((tot - data) / per + 2) (fs * 128) := by
      split
      · rename_i k; rw [lt', hsub, hmul] at k; rw [hsub]; omega
      · rename_i k; rw [lt', hsub, hmul] at k; rw [hmul]; omega
    generalize (if (l4 x (b + 32) - dat x b) / spc x b + 2 < l4 x (b + 36) * 128 then (l4 x (b + 32) - dat x b) / spc x b + 2 else l4 x (b + 36) * 128) = u at t
    split
    · rename_i k; rw [lt', t] at k; simp only [UInt64.reduceToNat] at k; omega
    · rename_i k; rw [lt', t] at k; simp only [UInt64.reduceToNat] at k ⊢; omega
  · omega
  · intro c hc
    have : (c - 2 + 1) * per ≤ (tot - data) / per * per := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    exact ⟨by omega, tb _ (by omega)⟩
/-- an answer about a name: nothing, or its entry -/
def Got (r : UInt64) : Option (List UInt8) → Prop | none => r.toNat = 0 | some e => Here x r e
theorem two_if (α : Type) (V : Vol) (c l : UInt64) (h : l.toNat = V.top) (no yes : α) : (if c < 2 then no else if c < l then yes else no) = if ok V c.toNat then yes else no := by
  have a := lt' c 2; have d := lt' c l; rw [h] at d; simp only [UInt64.reduceToNat] at a
  by_cases k : ok V c.toNat
  · rw [if_neg (fun q => by have := a.1 q; have := k.1; omega), if_pos (d.2 k.2), if_pos k]
  · rw [if_neg k]; by_cases q : c < 2
    · rw [if_pos q]
    · rw [if_neg q, if_neg (fun r => k ⟨by rw [a] at q; omega, d.1 r⟩)]
include hD hx hb hV in
theorem fst_eq (c : UInt64) (h : ok V c.toNat) : (fst x b c).toNat = first V c.toNat := by
  obtain ⟨h1, -, h3, -, -, -, -, h5, h6, -, h7⟩ := disk D hD x hx b hb V hV
  have := (h7 _ h).1; have h2 := h.1; unfold first at this
  have s2 : (c - 2).toNat = c.toNat - 2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h2)
  rw [fst, first, ad _ _ (by rw [mu _ _ (by rw [s2, h1]; omega), s2, h1, h3]; omega), mu _ _ (by rw [s2, h1]; omega), s2, h1, h3]
include hD hp hl hr hq hx hb hV in
theorem nx_eq (c : UInt64) (h : ok V c.toNat) : Wants read (total D) (nx x b c) ∨ (nx x b c).toNat = 4 * after D V c.toNat := by
  obtain ⟨-, h2, -, -, -, -, -, h5, h6, -, h7⟩ := disk D hD x hx b hb V hV
  have k := (h7 _ h).2
  have d1 : (c / 128).toNat = c.toNat / 128 := by rw [UInt64.toNat_div]; rfl
  have s1 : (rsv x b + c / 128).toNat = V.table + c.toNat / 128 := by rw [ad _ _ (by rw [h2, d1]; omega), h2, d1]
  have o1 : (c % 128 * 4).toNat = c.toNat % 128 * 4 := by rw [mu _ _ (by rw [UInt64.toNat_mod]; simp; omega), UInt64.toNat_mod]; rfl
  unfold nx; dsimp only
  rcases sec_eq D hD path hp hl read hr x hq hx (rsv x b + c / 128) with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [if_pos (by rw [eq', g1]; rfl)]; rw [s1] at g2
    exact .inl ⟨_, by rw [ad _ _ (by rw [mu _ _ (by rw [s1]; simp; omega), s1]; simp; omega), mu _ _ (by rw [s1]; simp; omega), s1]; simp; omega, g2, k⟩
  · rw [if_neg (by rw [eq']; simp; omega)]; rw [s1] at g2
    have r := g2.l4 hx (c % 128 * 4) (by rw [o1, hD]; omega)
    have := le_lt (D (V.table + c.toNat / 128)) 4 (c.toNat % 128 * 4)
    refine .inr ?_
    rw [mu _ _ (by rw [and28]; simp; omega), and28, r, o1, after]; simp; omega
include hD hp hl hr hq hx hb hV in
theorem dr_eq (name : List UInt8) (hn : name.length = 11) (q : UInt64) (hq' : At x q.toNat name) (n : Nat) : ∀ c : UInt64,
    Wants read (total D) (dr n x b q c) ∨ Got x (dr n x b q c) (find D V name n c.toNat) := by
  obtain ⟨h1, -, -, -, -, h0, h0', h5, h6, -, h7⟩ := disk D hD x hx b hb V hV
  induction n with
  | zero => intro c; exact .inr rfl
  | succ n ih =>
    intro c
    rw [dr, find]; dsimp only
    rw [two_if _ V c _ (disk D hD x hx b hb V hV).2.2.2.1]
    by_cases k : ok V c.toNat
    · rw [if_pos k, if_pos k]
      have f := fst_eq D hD x hx b hb V hV c k
      have g := (h7 _ k).1
      have e : (fst x b c + spc x b).toNat = first V c.toNat + V.per := by rw [ad _ _ (by rw [f, h1]; omega), f, h1]
      have := se_eq D hD path hp hl read hr x hq hx name hn q hq' (total D) h6 (fst x b c + spc x b) (by rw [e]; exact g) 128 (fst x b c) (by rw [e, f]; omega)
      rw [e, f, Nat.add_sub_cancel_left] at this
      rcases this with w | w
      · obtain ⟨s, w1, w2⟩ := w; rw [if_neg (by rw [eq', w1]; simp; omega)]; exact .inl ⟨s, w1, w2⟩
      · cases hF : pick name ((List.range' (first V c.toNat) V.per).flatMap fun s => entries (D s)) with
        | here e => rw [hF] at w; obtain ⟨k0, p, k1, k2⟩ := w; rw [if_neg (by rw [eq', k1]; simp; omega)]; exact .inr ⟨k0, p, k1, k2⟩
        | stop => rw [hF] at w; have w : _ = 0 := w; rw [if_neg (by rw [eq', w]; simp)]; exact .inr w
        | on =>
          rw [hF] at w; have w : _ = 3 := w; rw [if_pos (by rw [eq', w]; rfl)]
          rcases nx_eq D hD path hp hl read hr x hq hx b hb V hV c k with ⟨s, w1, w2⟩ | w1
          · rw [if_neg (by rw [eq', and3, w1]; simp)]; exact .inl ⟨s, w1, w2⟩
          · rw [if_pos (by rw [eq', and3, w1]; simp)]
            have := ih (nx x b c >>> 2); rwa [shr2, w1, Nat.mul_div_cancel_left _ (by omega)] at this
    · rw [if_neg k, if_neg k]; exact .inr rfl
/-- what the program reads from an entry -/
theorem entry_eq (hx : x.length < 2 ^ 42) (r : UInt64) (e : List UInt8) (h : Here x r e) : (r &&& 3 == 2) = true ∧ (rd x ((r >>> 2) + 11) &&& 16 == 0) = decide (¬ isDir e) ∧ (clu x (r >>> 2)).toNat = cluster e ∧ (l4 x ((r >>> 2) + 28)).toNat = le e 28 4 := by
  obtain ⟨h1, p, h2, h3⟩ := h
  have hp : (r >>> 2).toNat = p := by rw [shr2, h2]; omega
  rw [← hp] at h3
  have a := h3.l2 hx 26 (by rw [h1]; decide); have a' := h3.l2 hx 20 (by rw [h1]; decide)
  simp only [UInt64.reduceToNat] at a a'
  have := le_lt e 2 26; have := le_lt e 2 20
  refine ⟨by rw [eq', and3, h2]; simp, ?_, ?_, h3.l4 hx 28 (by rw [h1]; decide)⟩
  · rw [h3.byte hx 11 (by rw [h1]; decide), bit16]; simp [isDir]
  · rw [clu, ad _ _ (by rw [mu _ _ (by rw [a']; simp; omega), a, a']; simp; omega), mu _ _ (by rw [a']; simp; omega), a, a']; rfl
include hD hp hl hr hq hx hb hV in
theorem pa_eq (n : Nat) : ∀ (names : List (List UInt8)) (q c : UInt64), names ≠ [] → names.length ≤ n → (∀ a ∈ names, a.length = 11) → At x q.toNat names.flatten → q.toNat + 11 * names.length = (hd x).toNat →
    Wants read (total D) (pa n x b q c) ∨ Got x (pa n x b q c) (walk D V names c.toNat) := by
  induction n with
  | zero => intro names q c h1 h2; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h1
  | succ n ih =>
    intro names q c h1 h2 h3 h4 h5
    match names with
    | name :: t =>
      have hn := h3 name (by simp)
      have ft := flat_len t fun a h => h3 a (by simp [h])
      have a1 : At x q.toNat name := by have := h4.sub 0 11 (by simp [hn]); rw [List.flatten_cons, List.drop_zero, List.take_left' hn] at this; exact this
      have a2 : At x (q.toNat + 11) t.flatten := by have := h4.sub 11 (11 * t.length) (by simp [hn, ft]); rw [List.flatten_cons, List.drop_left' hn, List.take_of_length_le (by omega)] at this; exact this
      have b1 := a1.1
      have q11 : (q + 11).toNat = q.toNat + 11 := by rw [ad _ _ (by simp; omega)]; rfl
      have last : (q + 11 == hd x) = decide (t = []) := by
        rw [eq', q11, ← h5]; simp only [List.length_cons]; congr 1; rw [eq_iff_iff, ← List.length_eq_zero_iff]; omega
      rw [pa, walk]
      rcases dr_eq D hD path hp hl read hr x hq hx b hb V hV name hn q a1 4096 c with ⟨s, w1, w2⟩ | w
      · rw [if_neg (by rw [eq', and3, w1]; simp)]; exact .inl ⟨s, w1, w2⟩
      · cases hF : find D V name 4096 c.toNat with
        | none => rw [hF] at w; have w : _ = 0 := w; rw [if_neg (by rw [eq', and3, w]; simp)]; exact .inr w
        | some e =>
          rw [hF] at w
          obtain ⟨e1, e2, e3, -⟩ := entry_eq x hx _ e w
          rw [if_pos e1, last, e2, Option.bind_some]
          by_cases ht : t = []
          · by_cases hdir : isDir e
            · simp only [ht, hdir, if_true, decide_true, not_true, decide_false, Bool.false_eq_true, if_false]; exact .inr rfl
            · simp only [ht, hdir, if_true, decide_true, not_false_eq_true, if_false]; exact .inr w
          · by_cases hdir : isDir e
            · simp only [ht, hdir, if_true, decide_true, not_true, decide_false, Bool.false_eq_true, if_false]
              have := ih t (q + 11) (clu x (dr 4096 x b q c >>> 2)) ht (by simp at h2; omega) (fun a h => h3 a (by simp [h])) (by rw [q11]; exact a2) (by rw [q11, ← h5]; simp; omega)
              rwa [e3] at this
            · simp only [ht, hdir, decide_true, not_false_eq_true, decide_false, Bool.false_eq_true, if_false, if_true]; exact .inr rfl
theorem fin_eq (c : UInt64) (o : List UInt8) : match chain D V 0 c.toNat with | none => fin c x o = [0] | some l => fin c x o = o ++ l.flatMap (fun c => be4 (first V c)) ∧ ∀ c ∈ l, ok V c := by
  have q := lt' c 0x0FFFFFF8; simp only [UInt64.reduceToNat] at q
  rw [chain, fin]; by_cases h : 0x0FFFFFF8 ≤ c.toNat
  · rw [if_pos h, if_neg (fun k => by have := q.1 k; omega)]; exact ⟨by simp, by simp⟩
  · rw [if_neg h, if_pos (q.2 (by omega))]; rfl
include hD hp hl hr hq hx hb hV in
theorem fi_eq (n : Nat) : ∀ (c k : UInt64) (o : List UInt8), (∃ s, fi n x b c k o = 1 :: be4 s ∧ s ∉ read ∧ s < total D) ∨
    match (if k.toNat ≤ n then chain D V k.toNat c.toNat else none) with
    | none => fi n x b c k o = [0]
    | some l => fi n x b c k o = o ++ l.flatMap (fun c => be4 (first V c)) ∧ ∀ c ∈ l, ok V c := by
  induction n with
  | zero =>
    intro c k o; rw [fi]
    by_cases h : k.toNat = 0
    · rw [if_pos (by rw [eq', h]; rfl), if_pos (by omega), h]; exact .inr (fin_eq D x V c o)
    · rw [if_neg (by rw [eq']; simpa using h), if_neg (by omega)]; exact .inr rfl
  | succ n ih =>
    intro c k o; rw [fi]
    by_cases h : k.toNat = 0
    · rw [if_pos (by rw [eq', h]; rfl), if_pos (by omega), h]; exact .inr (fin_eq D x V c o)
    · rw [if_neg (by rw [eq']; simpa using h), two_if _ V c _ (disk D hD x hx b hb V hV).2.2.2.1]
      obtain ⟨j, hj⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
      rw [hj, chain]
      by_cases hc : ok V c.toNat
      · rw [if_pos hc, if_pos hc]; dsimp only
        have f := fst_eq D hD x hx b hb V hV c hc
        rcases nx_eq D hD path hp hl read hr x hq hx b hb V hV c hc with ⟨s, w1, w2⟩ | w1
        · rw [if_neg (by rw [eq', and3, w1]; simp)]
          exact .inl ⟨s, by rw [p4_eq x _ _ s (by rw [shr2, w1]; omega)]; rfl, w2⟩
        · rw [if_pos (by rw [eq', and3, w1]; simp)]
          have k2 : (k - 1).toNat = j := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hj]; simp
          have := ih (nx x b c >>> 2) (k - 1) (p4 x o (fst x b c))
          rw [shr2, w1, Nat.mul_div_cancel_left _ (by omega), k2, p4_eq x o _ _ f] at this
          rw [p4_eq x o _ _ f]
          rcases this with t | t
          · exact .inl t
          · refine .inr ?_
            by_cases jn : j ≤ n
            · rw [if_pos jn] at t; rw [if_pos (by omega)]
              cases hC : chain D V j (after D V c.toNat) with
              | none => rw [hC] at t; exact t
              | some l => rw [hC] at t; exact ⟨by rw [t.1]; simp, by simpa [hc] using t.2⟩
            · rw [if_neg jn] at t; rw [if_neg (by omega)]; exact t
      · rw [if_neg hc, if_neg hc, ite_self]; exact .inr rfl
end
end
/-- One start of the program with sectors of the disk `D`: it wants a sector that it does not have and that lies on the disk, or it says what `file` says. -/
theorem step_eq (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (h0 : path ≠ []) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
    (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (hx : (ask D path read).length < 2 ^ 42) :
    (∃ s, m (ask D path read) = 1 :: be4 s ∧ s ∉ read ∧ (s = 0 ∨ s < total D)) ∨ (m (ask D path read) = [0] ∧ file D path = none) ∨
    ∃ (per : Nat) (size : Nat) (l : List Nat), m (ask D path read) = 2 :: .ofNat per :: (be4 size ++ l.flatMap be4) ∧ per ≤ 128 ∧ size < 2 ^ 32 ∧ (∀ s ∈ l, s + per ≤ total D) ∧
      file D path = some ((l.flatMap fun s => (List.range' s per).flatMap D).take size) := by
  generalize hq : ask D path read = x at *
  have hq := hq.symm
  obtain ⟨d1, -, d3⟩ := hd_eq D path hp hl read x hq
  rw [m]; dsimp only
  rcases sec_eq D hD path hp hl read hr x hq hx 0 with ⟨h1, h2⟩ | ⟨h1, hb⟩
  · rw [if_pos (by rw [eq', h1]; rfl)]; exact .inl ⟨0, by rw [p4_eq x _ _ 0 rfl]; rfl, h2, .inl rfl⟩
  · rw [if_neg (by rw [eq']; simp; omega), good_eq D hD x hx _ hb]
    simp only [UInt64.reduceToNat] at hb
    cases hV : vol (D 0) with
    | none => exact .inr (.inl ⟨rfl, by rw [file, hV]; rfl⟩)
    | some V =>
      rw [if_neg (by simp)]
      obtain ⟨g1, -, -, -, g5, g6, g7, -, g9, -, g11⟩ := disk D hD x hx _ hb V hV
      have fl := flat_len path hp
      have a1 : At x (1 : UInt64).toNat path.flatten := by
        refine ⟨?_, by rw [show (1 : UInt64).toNat = 1 from rfl, d3, List.take_left' rfl]⟩
        have := congrArg List.length d3; simp only [List.length_drop, List.length_append] at this
        have : 0 < x.length := by rw [hq, ask]; simp
        simp only [UInt64.reduceToNat]; omega
      have hf : file D path = (walk D V path V.root).bind fun e => if le e 28 4 = 0 then some [] else if (le e 28 4 + V.per * 512 - 1) / (V.per * 512) ≤ 65536 then
          (chain D V ((le e 28 4 + V.per * 512 - 1) / (V.per * 512)) (cluster e)).map fun l => (l.flatMap (bytes D V)).take (le e 28 4) else none := by rw [file, hV]; rfl
      have := pa_eq D hD path hp hl read hr x hq hx _ hb V hV 256 path 1 (l4 x (sec x 0 + 44)) h0 (by omega) hp a1 (by rw [d1]; rfl)
      rw [g5] at this
      generalize pa 256 x (sec x 0) 1 (l4 x (sec x 0 + 44)) = r at *
      rcases this with ⟨s, w1, w2, w3⟩ | w
      · rw [if_neg (by rw [eq', and3, w1]; simp), if_pos (by rw [eq', and3, w1]; simp)]
        exact .inl ⟨s, by rw [p4_eq x _ _ s (by rw [shr2, w1]; omega)]; rfl, w2, .inr w3⟩
      · cases hW : walk D V path V.root with
        | none =>
          rw [hW] at w hf; have w : _ = 0 := w
          rw [if_neg (by rw [eq', and3, w]; simp), if_neg (by rw [eq', and3, w]; simp)]; exact .inr (.inl ⟨rfl, hf⟩)
        | some e =>
          rw [hW] at w hf
          obtain ⟨e1, -, e3, e4⟩ := entry_eq x hx r e w
          have sz := le_lt e 4 28
          rw [if_pos e1]
          have sp : (spc x (sec x 0)).toUInt8 = UInt8.ofNat V.per := by apply UInt8.toNat_inj.1; simp [g1]
          rw [Option.bind_some] at hf
          by_cases s0 : le e 28 4 = 0
          · rw [if_pos s0] at hf
            rw [if_pos (by rw [eq', e4, s0]; rfl), p4_eq x _ _ 0 rfl]
            exact .inr (.inr ⟨V.per, 0, [], by simp [put, sp], g7, by omega, by simp, by rw [hf]; rfl⟩)
          rw [if_neg s0] at hf
          rw [if_neg (by rw [eq', e4]; simpa using s0)]
          have k512 : (spc x (sec x 0) * 512).toNat = V.per * 512 := by rw [mu _ _ (by rw [g1]; simp; omega), g1]; rfl
          have kk : ((l4 x (r >>> 2 + 28) + spc x (sec x 0) * 512 - 1) / (spc x (sec x 0) * 512)).toNat = (le e 28 4 + V.per * 512 - 1) / (V.per * 512) := by
            have t : (l4 x (r >>> 2 + 28) + spc x (sec x 0) * 512).toNat = le e 28 4 + V.per * 512 := by rw [ad _ _ (by rw [e4, k512]; omega), e4, k512]
            rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [t]; simp; omega)), t, k512]; rfl
          have := fi_eq D hD path hp hl read hr x hq hx _ hb V hV 65536 (clu x (r >>> 2)) ((l4 x (r >>> 2 + 28) + spc x (sec x 0) * 512 - 1) / (spc x (sec x 0) * 512)) (p4 x (put (put [] 2) (spc x (sec x 0))) (l4 x (r >>> 2 + 28)))
          rw [kk, e3, p4_eq x _ _ _ e4] at this
          rw [p4_eq x _ _ _ e4]
          rcases this with ⟨s, w1, w2, w3⟩ | t
          · exact .inl ⟨s, w1, w2, .inr w3⟩
          · by_cases kn : (le e 28 4 + V.per * 512 - 1) / (V.per * 512) ≤ 65536
            · rw [if_pos kn] at t hf
              cases hC : chain D V ((le e 28 4 + V.per * 512 - 1) / (V.per * 512)) (cluster e) with
              | none => rw [hC] at t hf; exact .inr (.inl ⟨t, hf⟩)
              | some l =>
                rw [hC] at t hf
                refine .inr (.inr ⟨V.per, le e 28 4, l.map (first V), ?_, g7, by omega, ?_, ?_⟩)
                · rw [t.1, List.flatMap_map]; simp [put, sp]
                · intro s hs; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs; exact (g11 c (t.2 c hc)).1
                · rw [hf, List.flatMap_map]; rfl
            · rw [if_neg kn] at t hf; exact .inr (.inl ⟨t, hf⟩)
theorem below (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a < n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with | nil => simp | cons a t => exact absurd (h a (by simp)) (by omega)
  | succ n ih =>
    intro l h1 h2
    have := ih (l.erase n) (h1.erase n) fun a h => by have := (h1.mem_erase_iff.1 h); have := h2 a this.2; omega
    rw [List.length_erase] at this; split at this <;> omega
theorem join_eq (D : Nat → List UInt8) (per : Nat) (l : List Nat) (h : ∀ s ∈ l, s < 2 ^ 32) : join D per (l.flatMap be4) = l.flatMap fun s => (List.range' s per).flatMap D := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨a, b, c, d, e, f⟩ := be4_nr s (h s (by simp))
    rw [List.flatMap_cons, e, List.flatMap_cons, ← ih fun s hs => h s (by simp [hs]), ← f]; rfl
/-- **The program, started again with each sector it wants, finds the bytes of the file, or says that there is none:** for every disk, also a damaged one, and every path,
    after at most as many starts as the disk has sectors, and two. It never wants a sector twice, and none behind the end of the disk (`step_eq`). -/
theorem host_file (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (h0 : path ≠ []) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256) :
    host D path (total D + 2) [] = some (file D path) := by
  have ht : total D < 2 ^ 32 := le_lt _ 4 _
  have go : ∀ (n : Nat) (read : List Nat), read.Nodup → (∀ s ∈ read, s < total D + 1) → total D + 2 ≤ n + read.length → host D path n read = some (file D path) := by
    intro n
    induction n with
    | zero => intro read h1 h2 h3; have := below _ read h1 h2; omega
    | succ n ih =>
      intro read h1 h2 h3
      have len := below _ read h1 h2
      have h32 : ∀ s ∈ read, s < 2 ^ 32 := fun s h => by have := h2 s h; omega
      have hx : (ask D path read).length < 2 ^ 42 := by
        have : ∀ l : List Nat, (l.flatMap fun s => be4 s ++ D s).length = 516 * l.length := by
          intro l; induction l with
          | nil => rfl
          | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, hD]; simp [be4]; omega
        rw [ask, List.length_cons, List.length_append, this, flat_len path hp]; omega
      rw [host]
      rcases step_eq D hD path h0 hp hl read h32 hx with ⟨s, w1, w2, w3⟩ | ⟨w1, w2⟩ | ⟨per, size, l, w1, w2, w3, w4, w5⟩
      · obtain ⟨a, b, c, d, e, f⟩ := be4_nr s (by omega)
        rw [w1, e]; refine Eq.trans (b := host D path n (read ++ [nr a b c d])) rfl ?_; rw [f]
        refine ih _ ((List.perm_append_singleton s read).nodup_iff.2 (List.nodup_cons.2 ⟨w2, h1⟩)) ?_ (by simp; omega)
        intro t h; rw [List.mem_append, List.mem_singleton] at h; rcases h with h | rfl
        · exact h2 t h
        · omega
      · rw [w1, w2]; rfl
      · obtain ⟨a, b, c, d, e, f⟩ := be4_nr size w3
        rw [w1, e, w5]
        refine Eq.trans (b := some (some ((join D (UInt8.ofNat per).toNat (l.flatMap be4)).take (nr a b c d)))) rfl ?_
        rw [join_eq D _ l fun s h => by have := w4 s h; omega, f, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact go _ [] List.nodup_nil (by simp) (by simp)

/-- **No circle:** on every disk, no cluster of a file comes twice. -/
theorem chain_once (D : Nat → List UInt8) (V : Vol) (h : vol (D 0) = some V) (k : Nat) : ∀ (c : Nat) (l : List Nat), chain D V k c = some l → l.Nodup := by
  have hV : V.top ≤ 0x0FFFFFF7 := by rw [(vol_some _ V h).1]; dsimp only; omega
  clear h
  have one : ∀ (j k c : Nat) (a b : List Nat), chain D V j c = some a → chain D V k c = some b → j = k := by
    intro j; induction j with
    | zero =>
      intro k c a b h1 h2; cases k with
      | zero => rfl
      | succ k => simp only [chain] at h1 h2; split at h1 <;> split at h2 <;> simp_all [ok]; omega
    | succ j ih =>
      intro k c a b h1 h2; cases k with
      | zero => simp only [chain] at h1 h2; split at h1 <;> split at h2 <;> simp_all [ok]; omega
      | succ k =>
        rw [chain] at h1 h2; split at h1
        · rename_i h; rw [if_pos h] at h2
          obtain ⟨a', h1, -⟩ := Option.map_eq_some_iff.1 h1; obtain ⟨b', h2, -⟩ := Option.map_eq_some_iff.1 h2; rw [ih k _ a' b' h1 h2]
        · exact absurd h1 (by simp)
  have rest : ∀ (k c : Nat) (l : List Nat), chain D V k c = some l → ∀ e ∈ l, ∃ j t, j ≤ k ∧ chain D V j e = some t := by
    intro k; induction k with
    | zero => intro c l h; rw [chain] at h; split at h <;> simp_all
    | succ k ih =>
      intro c l h e he; have h' := h; rw [chain] at h; split at h
      · obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, _, Nat.le_refl _, h'⟩
        · obtain ⟨j, t', h2, h3⟩ := ih _ t h1 e he; exact ⟨j, t', by omega, h3⟩
      · exact absurd h (by simp)
  induction k with
  | zero => intro c l h; rw [chain] at h; split at h <;> simp_all
  | succ k ih =>
    intro c l h; have h' := h; rw [chain] at h; split at h
    · obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      refine List.nodup_cons.2 ⟨fun hc => ?_, ih _ t h1⟩
      obtain ⟨j, t', h2, h3⟩ := rest _ _ t h1 c hc; have := one _ _ _ _ _ h' h3; omega
    · exact absurd h (by simp)
