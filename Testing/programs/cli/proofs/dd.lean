-- uses: Text Lit Skip CellList Print Cell
/-- the value of the last operand that starts with `name` -/
def valueIn (name : List UInt8) (args : List (List UInt8)) (r : Option (List UInt8)) : Option (List UInt8) := args.foldl (fun r a => if name.isPrefixOf a then some (a.drop name.length) else r) r
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def decimalOf (l : List UInt8) : Nat := l.foldl (fun v c => v * 10 + (c.toNat - 48)) 0
/-- `k` (107) and `b` (98) behind a number -/
def unitIn : List UInt8 → Nat × List UInt8
  | 107 :: r => (1024, r)
  | 98 :: r => (512, r)
  | r => (1, r)
/-- numbers, each with k or b behind it or nothing, with `x` (120) between: their product. `n` is more than the length -/
def productOf : Nat → List UInt8 → Option Nat
  | 0, _ => none
  | n + 1, l =>
    let ds := l.takeWhile isDigit
    if ds = [] then none else
    let u := unitIn (l.dropWhile isDigit)
    match u.2 with
    | [] => some (decimalOf ds * u.1)
    | 120 :: t => (productOf n t).map (decimalOf ds * u.1 * ·)
    | _ => none
def orD (d : Nat) : Option (List UInt8) → Option Nat
  | none => some d
  | some a => productOf (a.length + 1) a
def numberIn (name : List UInt8) (d : Nat) (args : List (List UInt8)) : Option Nat := orD d (valueIn name args none)
def names : List (List UInt8) := ["bs=", "ibs=", "obs=", "cbs=", "skip=", "seek=", "count=", "conv="].map text
def known (a : List UInt8) : Bool := names.any (·.isPrefixOf a) || a = text "iflags=fullblock"
/-- the words of conv=, with their numbers in the program -/
def words' : List (List UInt8 × UInt64) := [(text "lcase", 1), (text "ucase", 2), (text "swab", 4), (text "sync", 8), (text "noerror", 16), (text "notrunc", 32), (text "block", 64), (text "unblock", 128), (text "ascii", 256), (text "ebcdic", 512), (text "ibm", 1024)]
/-- the words between the commas -/
def wordsOf : Option (List UInt8) → List (List UInt8)
  | none => []
  | some a => cells (· == 44) [] a
/-- XCU dd, conv=ebcdic: what stands for the ASCII byte at that place -/
def ebcdicTable : List UInt8 := [
  0, 1, 2, 3, 55, 45, 46, 47, 22, 5, 37, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 60, 61, 50, 38, 24, 25, 63, 39, 28, 29, 30, 31,
  64, 90, 127, 123, 91, 108, 80, 125, 77, 93, 92, 78, 107, 96, 75, 97,
  240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 122, 94, 76, 126, 110, 111,
  124, 193, 194, 195, 196, 197, 198, 199, 200, 201, 209, 210, 211, 212, 213, 214,
  215, 216, 217, 226, 227, 228, 229, 230, 231, 232, 233, 173, 224, 189, 154, 109,
  121, 129, 130, 131, 132, 133, 134, 135, 136, 137, 145, 146, 147, 148, 149, 150,
  151, 152, 153, 162, 163, 164, 165, 166, 167, 168, 169, 192, 79, 208, 95, 7,
  32, 33, 34, 35, 36, 21, 6, 23, 40, 41, 42, 43, 44, 9, 10, 27,
  48, 49, 26, 51, 52, 53, 54, 8, 56, 57, 58, 59, 4, 20, 62, 225,
  65, 66, 67, 68, 69, 70, 71, 72, 73, 81, 82, 83, 84, 85, 86, 87,
  88, 89, 98, 99, 100, 101, 102, 103, 104, 105, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 128, 138, 139, 140, 141, 142, 143, 144, 106, 155, 156, 157, 158,
  159, 160, 170, 171, 172, 74, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183,
  184, 185, 186, 187, 188, 161, 190, 191, 202, 203, 204, 205, 206, 207, 218, 219,
  220, 221, 222, 223, 234, 235, 236, 237, 238, 239, 250, 251, 252, 253, 254, 255]
def toEbcdic (b : UInt8) : UInt8 := ebcdicTable.getD b.toNat 0
/-- conv=ascii: the way back -/
def fromEbcdic (b : UInt8) : UInt8 := (ebcdicTable.idxOf b).toUInt8
/-- conv=ibm differs in five places -/
def toIbm (b : UInt8) : UInt8 := (([(94, 95), (126, 161), (203, 154), (213, 173), (229, 189)] : List (UInt8 × UInt8)).lookup b).getD (toEbcdic b)
theorem from_to : ∀ b : UInt8, fromEbcdic (toEbcdic b) = b := allBytes (by decide +kernel)
def small (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
def large (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
/-- what conv= asks for -/
structure Conv where
  lcase : Bool
  ucase : Bool
  swab : Bool
  sync : Bool
  block : Bool
  unblock : Bool
  ascii : Bool
  ebcdic : Bool
  ibm : Bool
def Conv.byte (c : Conv) (a : UInt8) : UInt8 :=
  let b := if c.ascii then fromEbcdic a else a
  if c.lcase ∧ 65 ≤ b ∧ b ≤ 90 then b + 32 else if c.ucase ∧ 97 ≤ b ∧ b ≤ 122 then b - 32 else b
/-- `ascii` asks for `unblock`, `ebcdic` and `ibm` for `block` -/
def convOf (w : List (List UInt8)) : Conv := ⟨w.contains (text "lcase"), w.contains (text "ucase"), w.contains (text "swab"), w.contains (text "sync"),
  w.contains (text "block") || (w.contains (text "ebcdic") || w.contains (text "ibm")), w.contains (text "unblock") || w.contains (text "ascii"), w.contains (text "ascii"), w.contains (text "ebcdic"), w.contains (text "ibm")⟩
/-- what is written for a byte of a block -/
def Conv.out (c : Conv) (b : UInt8) : UInt8 := if c.ibm then toIbm b else if c.ebcdic then toEbcdic b else b
/-- every two bytes change places; an odd one stays -/
def swapPairs : List UInt8 → List UInt8
  | a :: b :: l => b :: a :: swapPairs l
  | l => l
/-- the pieces of `n` bytes; the last one may be shorter -/
def chunks (n : Nat) (l : List UInt8) : List (List UInt8) :=
  if h : l = [] ∨ n = 0 then [] else l.take n :: chunks n (l.drop n)
termination_by l.length
decreasing_by (have := List.length_pos_iff.2 (fun e => h (.inl e)); have := Nat.pos_of_ne_zero (fun e => h (.inr e)); simp; omega)
/-- one input block: filled up with sync (with blanks for block and unblock, else NUL), swapped with swab, then the case -/
def oneBlock (c : Conv) (ibs : Nat) (b : List UInt8) : List UInt8 :=
  let p := if c.sync then b ++ List.replicate (ibs - b.length) (if c.block ∨ c.unblock then 32 else 0) else b
  (if c.swab then swapPairs p else p).map c.byte
/-- conv=block: every line cut or filled up with blanks to `w` bytes -/
def blocked (w : Nat) (y : List UInt8) : List UInt8 := (linesOf [] y).flatMap fun l => l.take w ++ List.replicate (w - l.length) 32
def trim (l : List UInt8) : List UInt8 := (l.reverse.dropWhile (· == 32)).reverse
/-- conv=unblock: every `w` bytes without the blanks at their end, and a newline -/
def unblocked (w : Nat) (y : List UInt8) : List UInt8 := (chunks w y).flatMap fun r => trim r ++ [10]
/-- a first `--` is dropped -/
def operands (args : List (List UInt8)) : List (List UInt8) := if args.head? = some (text "--") then args.tail else args
def limit : Nat := 16777216
/-- how many lines are longer than `w`; `k` bytes of the first one are before `l` -/
def longLines (w : Nat) : Nat → List UInt8 → Nat
  | _, [] => 0
  | k, c :: l => if c = 10 then longLines w 0 l else (if k = w then 1 else 0) + longLines w (k + 1) l
/-- `W+P`: how many whole blocks of `size` bytes `total` bytes are, and 0 or 1 partial one -/
def countText (size total : Nat) : List UInt8 := digits (total / size) ++ [43] ++ digits (if total % size = 0 then 0 else 1)
/-- what goes to stderr: `read` bytes in blocks of `ibs`, `written` in blocks of `obs`, `cut` lines were truncated -/
def reportText (read ibs written obs cut : Nat) : List UInt8 :=
  countText ibs read ++ text " records in\n" ++ countText obs written ++ text " records out\n" ++
    if cut = 0 then [] else digits cut ++ text " truncated record" ++ (if cut = 1 then [] else [115]) ++ [10]
/-- status, stdout, stderr -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  let a := operands args
  let w := wordsOf (valueIn (text "conv=") a none)
  let c := convOf w
  match numberIn (text "ibs=") 512 a, numberIn (text "obs=") 512 a, numberIn (text "cbs=") 0 a, numberIn (text "skip=") 0 a, numberIn (text "seek=") 0 a, numberIn (text "count=") 1099511627776 a with
  | some ib, some ob, some cbs, some skip, some seek, some count =>
    match numberIn (text "bs=") ib a, numberIn (text "bs=") ob a with
    | some ibs, some obs =>
      if a.all known ∧ 1 ≤ ib ∧ ib ≤ limit ∧ 1 ≤ ob ∧ ob ≤ limit ∧ 1 ≤ ibs ∧ ibs ≤ limit ∧ 1 ≤ obs ∧ obs ≤ limit ∧ cbs ≤ limit ∧ seek * obs ≤ limit ∧
          w.all (fun v => (words'.lookup v).isSome) ∧ ¬ (c.lcase ∧ c.ucase) ∧ ¬ (c.block ∧ c.unblock) ∧ ¬ (c.ebcdic ∧ c.ibm) ∧ ((c.block ∨ c.unblock) → cbs ≠ 0) then
        let data := inp.drop (skip * ibs)
        let y := ((chunks ibs data).take count).flatMap (oneBlock c ibs)
        let converted := if c.block then (blocked cbs y).map c.out else if c.unblock then unblocked cbs y else y
        (0, List.replicate (seek * obs) 0 ++ converted,
          reportText (data.take (count * ibs)).length ibs converted.length obs (if c.block then longLines cbs 0 y else 0))
      else (1, [], [])
    | _, _ => (1, [], [])
  | _, _, _, _, _, _ => (1, [], [])
/-- what `valueAt` gives for a value that is there or not -/
def Found (x : List UInt8) (r : UInt64) (o : Option (List UInt8)) : Prop := match o with | none => r = 0 | some a => r ≠ 0 ∧ IsAt x r a
theorem starts {x i a} (h : IsAt x i a) (s : UInt64) (w : List UInt8) (hs : 0 ∉ unpack 8 s ∧ unpack 8 s = w) : (lit 8 x i s == 1) = w.isPrefixOf a := by
  obtain ⟨h0, j, h1, h2⟩ := h; rw [lit_eq 8 x i j s a h0 hs.1 h1 h2, hs.2]; cases w.isPrefixOf a <;> rfl
theorem valueAt_eq {x e} (s z : UInt64) (w : List UInt8) (hs : 0 ∉ unpack 8 s ∧ unpack 8 s = w) (hz : z.toNat = w.length) (as : List (List UInt8)) : ∀ (n : Nat) (i r : UInt64) (o : Option (List UInt8)), Seg x i e (words as) → (∀ a ∈ as, 0 ∉ a) → 0 < i.toNat → as.length ≤ n → Found x r o →
    Found x (valueAt n x i e s z r) (valueIn w as o) := by
  induction as with
  | nil => intro n i r o h _ _ _ hr; cases n <;> simpa [valueAt, h.nil, valueIn] using hr
  | cons a as ih =>
    intro n i r o h ha hi hn hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := arg_step h (ha a (by simp))
    have a0 := ha a (by simp)
    have le := g1.le
    rw [valueAt, if_pos g4, starts ⟨a0, _, g1, g2⟩ s w hs]
    show Found x _ (valueIn w as (if w.isPrefixOf a then some (a.drop w.length) else o))
    refine ih n _ _ _ g3 (fun b hb => ha b (by simp [hb])) (by rw [num_succ _ (by omega)]; omega) (by simpa using hn) ?_
    by_cases q : w.isPrefixOf a
    · have wl : z.toNat ≤ a.length := by rw [hz]; exact (List.isPrefixOf_iff_prefix.1 q).length_le
      have k := g1.skip z wl
      rw [if_pos q, if_pos q]
      refine ⟨fun r => ?_, fun r => a0 (List.mem_of_mem_drop r), _, hz ▸ k, g2⟩
      have := k.le; rw [r] at this; simp at this; have := UInt64.toNat_add i z; rw [r] at this; simp at this; omega
    · rw [if_neg q, if_neg q]; exact hr
/-! ## The operands -/
theorem lit_seg (n : Nat) : ∀ (x : List UInt8) (i j s : UInt64) (l : List UInt8), 0 ∉ unpack n s → Seg x i j l → l.length = (unpack n s).length → lit n x i s = if l = unpack n s then 1 else 0 := by
  induction n with
  | zero => intro x i j s l _ _ hl; have : l = [] := List.eq_nil_of_length_eq_zero (by simpa [unpack] using hl); subst this; rfl
  | succ n ih =>
    intro x i j s l h0 h hl
    rw [lit]
    by_cases z : s = 0
    · subst z; simp [unpack] at hl ⊢; subst hl; rfl
    have e : unpack (n + 1) s = (s &&& 255).toUInt8 :: unpack n (s >>> 8) := by rw [unpack, if_neg (by simpa using z)]
    rw [e] at h0 hl ⊢
    cases l with
    | nil => simp at hl
    | cons c l =>
      obtain ⟨_, g2, g3, _⟩ := h.cons
      simp only [List.mem_cons, not_or] at h0
      have bt : ((s &&& 255).toUInt8).toUInt64 = s &&& 255 := by
        apply UInt64.toNat_inj.1
        have : (s &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Nat.lt_succ_of_le (Nat.and_le_right)
        simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; omega
      rw [if_neg (by simpa using z), g2]
      have q : (c.toUInt64 == s &&& 255) = decide (c = (s &&& 255).toUInt8) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← u64_eq, bt]
      rw [q]; simp only [decide_eq_true_eq, List.cons.injEq]
      by_cases r : c = (s &&& 255).toUInt8
      · rw [if_pos r, ih x _ j _ l h0.2 g3 (by simpa using hl)]; simp [r]
      · rw [if_neg r, if_neg (fun q => r q.1)]
theorem full_eq {x i a} (h : IsAt x i a) :
    (lit 8 x i 0x663d7367616c6669 == 1 && lit 8 x (i + 8) 0x6b636f6c626c6c75 == 1 && rd x (i + 16) == 0) = decide (a = text "iflags=fullblock") := by
  obtain ⟨a0, j, h1, h2⟩ := h
  have s1 := starts ⟨a0, j, h1, h2⟩ 0x663d7367616c6669 (text "iflags=f") (by decide)
  rw [s1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have split : text "iflags=fullblock" = text "iflags=f" ++ text "ullblock" := by decide
  constructor
  · rintro ⟨⟨p, q⟩, r⟩
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 p
    have k := h1.skip 8 (by rw [← ht, List.length_append]; have : (text "iflags=f").length = 8 := by decide
                            simp; omega)
    have dt : a.drop 8 = t := by rw [← ht]; rfl
    rw [show (8 : UInt64).toNat = 8 from rfl, dt] at k
    have q' : (lit 8 x (i + 8) 0x6b636f6c626c6c75 == 1) = true := by rw [q]; rfl
    rw [starts ⟨fun m => a0 (by rw [← ht]; simp [m]), j, k, h2⟩ _ (text "ullblock") (by decide)] at q'
    obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.1 q'
    have u0 : u = [] := by
      cases u with
      | nil => rfl
      | cons c u =>
        rw [← hu] at k
        have k2 := k.skip 8 (by simp; have : (text "ullblock").length = 8 := by decide
                                omega)
        have dr : (text "ullblock" ++ c :: u).drop (8 : UInt64).toNat = c :: u := rfl
        rw [dr, show i + 8 + 8 = i + 16 by rw [UInt64.add_assoc]; rfl] at k2
        rw [k2.cons.2.1] at r
        have c0 : c ≠ 0 := fun z => a0 (by rw [← ht, ← hu, z]; simp)
        exact absurd ((u8c c 0).mp r) c0
    rw [split, ← ht, ← hu, u0, List.append_nil]
  · intro e
    subst e
    have k := h1.skip 8 (by decide)
    have dr : (text "iflags=fullblock").drop (8 : UInt64).toNat = text "ullblock" := by decide
    rw [dr] at k
    have k2 := h1.skip 16 (by decide)
    have dr2 : (text "iflags=fullblock").drop (16 : UInt64).toNat = [] := by decide
    rw [dr2] at k2
    refine ⟨⟨by decide, ?_⟩, by rw [k2.nil_eq, h2]⟩
    have : (lit 8 x (i + 8) 0x6b636f6c626c6c75 == 1) = true := by
      rw [starts ⟨by decide, j, k, h2⟩ _ (text "ullblock") (by decide)]; decide
    simpa using this
theorem strange_eq {x e} (as : List (List UInt8)) : ∀ (n : Nat) (i : UInt64), Seg x i e (words as) → (∀ a ∈ as, 0 ∉ a) → as.length ≤ n → strange n x i e = if as.all known then 0 else 1 := by
  induction as with
  | nil => intro n i h _ _; cases n <;> simp [strange, h.nil]
  | cons a as ih =>
    intro n i h ha hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := arg_step h (ha a (by simp))
    have at_ : IsAt x i a := ⟨ha a (by simp), _, g1, g2⟩
    have f := full_eq at_
    rw [strange, if_neg (by simp [g4])]
    simp only [f, starts at_ 0x3d7362 (text "bs=") (by decide), starts at_ 0x3d736269 (text "ibs=") (by decide), starts at_ 0x3d73626f (text "obs=") (by decide), starts at_ 0x3d736263 (text "cbs=") (by decide), starts at_ 0x3d70696b73 (text "skip=") (by decide), starts at_ 0x3d6b656573 (text "seek=") (by decide), starts at_ 0x3d746e756f63 (text "count=") (by decide), starts at_ 0x3d766e6f63 (text "conv=") (by decide), ih n _ g3 (fun b hb => ha b (by simp [hb])) (by simpa using hn), List.all_cons]
    have k : known a = ((text "bs=").isPrefixOf a || (text "ibs=").isPrefixOf a || (text "obs=").isPrefixOf a || (text "cbs=").isPrefixOf a || (text "skip=").isPrefixOf a || (text "seek=").isPrefixOf a || (text "count=").isPrefixOf a || (text "conv=").isPrefixOf a || decide (a = text "iflags=fullblock")) := by
      simp [known, names, Bool.or_assoc]
    have t1 : ∀ c : Bool, ((if c then 1 else 0 : UInt64) == 1) = c := by decide
    simp only [t1, k]
    generalize ((text "bs=").isPrefixOf a || (text "ibs=").isPrefixOf a || (text "obs=").isPrefixOf a || (text "cbs=").isPrefixOf a || (text "skip=").isPrefixOf a || (text "seek=").isPrefixOf a || (text "count=").isPrefixOf a || (text "conv=").isPrefixOf a) = p
    cases p <;> cases decide (a = text "iflags=fullblock") <;> simp
/-! ## Numbers -/
def cap : Nat := 1099511627776
theorem times_eq (a b : UInt64) (ha : a.toNat ≤ cap) (hb : b.toNat ≤ cap) : (times a b).toNat = min (a.toNat * b.toNat) cap := by
  have c : (1099511627776 : UInt64).toNat = cap := rfl
  have bz : (b != 0) = decide (b.toNat ≠ 0) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  rw [times, bz]
  by_cases z : b.toNat = 0
  · simp [z, UInt64.toNat_mul]
  have q : (1099511627776 / b < a) ↔ cap < a.toNat * b.toNat := by
    rw [lt64, UInt64.toNat_div, c, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero z)]
  simp only [ne_eq, z, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq, q]
  by_cases r : cap < a.toNat * b.toNat
  · rw [if_pos r, c]; omega
  · rw [if_neg r, UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt r) (by decide))]; omega
theorem min_mul (x y : Nat) : min (min x cap * min y cap) cap = min (x * y) cap := by
  by_cases a : x ≤ cap
  · by_cases b : y ≤ cap
    · rw [Nat.min_eq_left a, Nat.min_eq_left b]
    · rw [Nat.min_eq_left a, Nat.min_eq_right (show cap ≤ y by omega)]
      by_cases z : x = 0
      · simp [z]
      have p : 1 ≤ x := by omega
      have h1 : cap ≤ x * cap := Nat.le_mul_of_pos_left _ p
      have h2 : x * cap ≤ x * y := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [Nat.min_eq_right (show cap ≤ x by omega)]
    by_cases z : y = 0
    · simp [z]
    have p : 1 ≤ min y cap := by have : 0 < cap := by decide
                                 omega
    have h1 : cap ≤ cap * min y cap := Nat.le_mul_of_pos_right _ p
    have h2 : x ≤ x * y := Nat.le_mul_of_pos_right _ (by omega)
    omega
theorem digit_test (c : UInt8) : (decide ((48 : UInt64) ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = isDigit c :=
  allBytes (P := fun c => (decide ((48 : UInt64) ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = isDigit c) (by decide) c
theorem digits_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j w : UInt64) (V : Nat), Seg x i j l → rd x j = 0 → l.length ≤ n → w.toNat = min V cap →
    (digitsAt n x i w).v.toNat = min ((l.takeWhile isDigit).foldl (fun v c => v * 10 + (c.toNat - 48)) V) cap ∧ Seg x (digitsAt n x i w).to j (l.dropWhile isDigit) ∧
    (digitsAt n x i w).to.toNat = i.toNat + (l.takeWhile isDigit).length := by
  have zero : ¬ (decide ((48 : UInt64) ≤ 0) && decide ((0 : UInt64) ≤ 57)) = true := by decide
  induction l with
  | nil =>
    intro n x i j w V h hj _ hw
    have e : rd x i = 0 := by rw [h.nil_eq, hj]
    have : digitsAt n x i w = { v := w, to := i } := by
      cases n with
      | zero => rfl
      | succ n => rw [digitsAt, e, if_neg zero]
    rw [this]; exact ⟨hw, h, rfl⟩
  | cons c l ih =>
    intro n x i j w V h hj hn hw
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [digitsAt, g2, digit_test, List.takeWhile_cons, List.dropWhile_cons]
      cases hd : isDigit c with
      | false => simp only [Bool.false_eq_true, if_false]; exact ⟨hw, h, rfl⟩
      | true =>
        simp only [if_true]
        have cv : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
          simp [isDigit, UInt8.le_iff_toNat_le] at hd; exact hd
        have dv : (c.toUInt64 - 48).toNat = c.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        have wc : w.toNat ≤ cap := by omega
        have cc : cap = 1099511627776 := rfl
        have uv : (w * 10 + (c.toUInt64 - 48)).toNat = w.toNat * 10 + (c.toNat - 48) := by rw [UInt64.toNat_add, UInt64.toNat_mul, dv, show (10 : UInt64).toNat = 10 from rfl]; omega
        have nv : (if 1099511627776 < w * 10 + (c.toUInt64 - 48) then 1099511627776 else w * 10 + (c.toUInt64 - 48) : UInt64).toNat = min (V * 10 + (c.toNat - 48)) cap := by
          have big : (1099511627776 : UInt64).toNat = cap := rfl
          split <;> rename_i z <;> rw [lt64, uv, big] at z
          · rw [big]; omega
          · rw [uv]; omega
        obtain ⟨r1, r2, r3⟩ := ih n x (i + 1) j _ _ g3 hj (by simpa using hn) nv
        exact ⟨r1, r2, by rw [r3, g4]; simp; omega⟩
/-- what `product` gives for `o`, with `A` before it -/
def Means (r : UInt64) (A : Nat) : Option Nat → Prop
  | none => r = 9223372036854775808
  | some n => r.toNat = min (A * n) cap
theorem product_eq : ∀ (m : Nat) (l : List UInt8), l.length < m → ∀ (n : Nat) (x : List UInt8) (i j a : UInt64) (A : Nat), 0 ∉ l → Seg x i j l → rd x j = 0 → l.length < n → a.toNat = min A cap →
    Means (product n x i a) A (productOf m l) := by
  intro m
  induction m with
  | zero => intro l h; omega
  | succ m ih =>
    intro l hl n x i j a A h0 h hj hn ha
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨d1, d2, d3⟩ := digits_eq l (len' x) x i j 0 0 h hj h.fuel rfl
      rw [product, productOf]
      generalize digitsAt (len' x) x i 0 = d at d1 d2 d3 ⊢
      have dn : (d.to == i) = decide (l.takeWhile isDigit = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, d3, ← List.length_eq_zero_iff]; omega
      rw [dn]; simp only [decide_eq_true_eq]
      by_cases ds : l.takeWhile isDigit = []
      · rw [if_pos ds, if_pos ds]; rfl
      rw [if_neg ds, if_neg ds]
      have sub : ∀ c ∈ l.dropWhile isDigit, c ∈ l := fun c m => (List.dropWhile_suffix _).subset m
      have dl : (l.takeWhile isDigit).length + (l.dropWhile isDigit).length = l.length := by rw [← List.length_append, List.takeWhile_append_dropWhile]
      have tl : 0 < (l.takeWhile isDigit).length := List.length_pos_iff.2 ds
      change d.v.toNat = min (decimalOf (l.takeWhile isDigit)) cap at d1
      generalize decimalOf (l.takeWhile isDigit) = V at d1 ⊢
      generalize rr : l.dropWhile isDigit = r at d2 sub dl ⊢
      have r0 : 0 ∉ r := fun m => h0 (sub _ m)
      -- the unit
      have unit : ∃ (U : Nat) (rest : List UInt8) (at_ : UInt64), unitIn r = (U, rest) ∧
          (if rd x d.to == 107 then 1024 else if rd x d.to == 98 then 512 else 1 : UInt64).toNat = U ∧ U ≤ 1024 ∧ 1 ≤ U ∧
          (if (if rd x d.to == 107 then 1024 else if rd x d.to == 98 then 512 else 1 : UInt64) == 1 then d.to else d.to + 1) = at_ ∧ Seg x at_ j rest ∧ 0 ∉ rest ∧ rest.length ≤ r.length := by
        cases r with
        | nil =>
          have e : rd x d.to = 0 := by rw [d2.nil_eq, hj]
          refine ⟨1, [], d.to, rfl, by rw [e]; rfl, by omega, by omega, by rw [e]; rfl, d2, by simp, by simp⟩
        | cons c r =>
          obtain ⟨_, c2, c3, _⟩ := d2.cons
          simp only [List.mem_cons, not_or] at r0
          have k : (rd x d.to == 107) = decide (c = 107) := by rw [c2]; exact allBytes (P := fun c => (c.toUInt64 == 107) = decide (c = 107)) (by decide) c
          have b : (rd x d.to == 98) = decide (c = 98) := by rw [c2]; exact allBytes (P := fun c => (c.toUInt64 == 98) = decide (c = 98)) (by decide) c
          simp only [k, b, decide_eq_true_eq]
          by_cases c1 : c = 107
          · subst c1
            exact ⟨1024, r, d.to + 1, rfl, rfl, by omega, by omega, rfl, c3, r0.2, by simp⟩
          by_cases c2' : c = 98
          · subst c2'
            exact ⟨512, r, d.to + 1, rfl, rfl, by omega, by omega, rfl, c3, r0.2, by simp⟩
          refine ⟨1, c :: r, d.to, ?_, by rw [if_neg c1, if_neg c2']; rfl, by omega, by omega, by rw [if_neg c1, if_neg c2']; rfl, d2, by simp only [List.mem_cons, not_or]; exact r0, by simp⟩
          unfold unitIn; split <;> simp_all
      obtain ⟨U, rest, at_, u1, u2, u3, u4, u5, u6, u7, u8_⟩ := unit
      simp only [u5, u1]
      generalize (if rd x d.to == 107 then 1024 else if rd x d.to == 98 then 512 else 1 : UInt64) = u at u2 ⊢
      have cc : cap = 1099511627776 := rfl
      have dv : d.v.toNat ≤ cap := by omega
      have t1 : (times d.v u).toNat = min (V * U) cap := by
        rw [times_eq d.v u dv (by omega), d1, u2, ← min_mul V U, Nat.min_eq_left (show U ≤ cap by omega)]
      have t2 : (times a (times d.v u)).toNat = min (A * (V * U)) cap := by
        rw [times_eq a _ (by omega) (by rw [t1]; exact Nat.min_le_right ..), ha, t1, min_mul]
      cases rest with
      | nil =>
        have e : rd x at_ = 0 := by rw [u6.nil_eq, hj]
        simp only [e, beq_self_eq_true, if_true]; exact t2
      | cons c rest =>
        obtain ⟨_, c2, c3, _⟩ := u6.cons
        simp only [List.mem_cons, not_or] at u7
        have cz : (rd x at_ == 0) = false := by rw [c2]; simp [zero8, Ne.symm u7.1]
        have cx : (rd x at_ == 120) = decide (c = 120) := by rw [c2]; exact allBytes (P := fun c => (c.toUInt64 == 120) = decide (c = 120)) (by decide) c
        simp only [cz, cx, Bool.false_eq_true, if_false, decide_eq_true_eq]
        by_cases q : c = 120
        · subst q
          simp only [if_true]
          simp only [List.length_cons] at u8_
          have := ih rest (by omega) n x (at_ + 1) j _ (A * (V * U)) u7.2 c3 hj (by omega) t2
          cases hp : productOf m rest with
          | none => rw [hp] at this; exact this
          | some p =>
            rw [hp] at this
            show (product n x (at_ + 1) (times a (times d.v u))).toNat = min (A * (V * U * p)) cap
            rw [this, Nat.mul_assoc]
        · rw [if_neg q]
          have : (match c :: rest with
              | [] => some (V * U)
              | 120 :: t => Option.map (fun y => V * U * y) (productOf m t)
              | _ => none) = none := by split <;> simp_all
          rw [this]; rfl
/-- the number of an operand: `n`, or more than any input and any limit -/
def Is (r : UInt64) : Option Nat → Prop
  | none => r = 9223372036854775808
  | some n => r.toNat = min n cap
theorem numberAt_eq {x r o} (d : UInt64) (hd : d.toNat ≤ cap) (h : Found x r o) : Is (numberAt x r d) (orD d.toNat o) := by
  cases o with
  | none => rw [numberAt, if_pos (by simpa [Found] using h)]; exact (Nat.min_eq_left hd).symm
  | some a =>
    obtain ⟨h0, a0, j, h1, h2⟩ := h
    rw [numberAt, if_neg (by simpa using h0)]
    have := product_eq (a.length + 1) a (by omega) (len' x) x r j 1 1 a0 h1 h2 (by
      have := h1.le; have := h1.2.2.2; have : a.length < x.length := by
        have := h1.2.2.1
        have r0 : 0 < r.toNat := Nat.pos_of_ne_zero fun z => h0 (UInt64.toNat_inj.1 z)
        omega
      exact this) rfl
    show Is _ (productOf (a.length + 1) a)
    cases hp : productOf (a.length + 1) a with
    | none => rw [hp] at this; exact this
    | some n => rw [hp] at this; simpa [Means, Is] using this
/-! ## conv= -/
/-- the bit of a word, 2048 if it is none -/
def bitOf' (w : List UInt8) : UInt64 := (words'.lookup w).getD 2048
theorem word_eq' {x k i w} (h : Seg x k i w) : word x k (i - k) = bitOf' w := by
  have wl : (i - k).toNat = w.length := h.size
  have one : ∀ (n : UInt64) (s : UInt64) (name : List UInt8), 0 ∉ unpack 8 s → unpack 8 s = name → n.toNat = name.length → ((i - k == n && lit 8 x k s == 1) = decide (w = name)) := by
    intro n s name h0 hs hn
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩
      have len : w.length = (unpack 8 s).length := by rw [hs, ← wl, a, hn]
      rw [lit_seg 8 x k i s w h0 h len] at b
      split at b
      · rename_i z; rw [z, hs]
      · exact absurd b (by decide)
    · intro e
      have len : w.length = (unpack 8 s).length := by rw [hs, e]
      refine ⟨UInt64.toNat_inj.1 (by rw [wl, hn, e]), ?_⟩
      rw [lit_seg 8 x k i s w h0 h len, if_pos (by rw [hs, e])]
  unfold word bitOf'
  rw [one 5 0x657361636c (text "lcase") (by decide) (by decide) (by decide),
    one 5 0x6573616375 (text "ucase") (by decide) (by decide) (by decide),
    one 4 0x62617773 (text "swab") (by decide) (by decide) (by decide),
    one 4 0x636e7973 (text "sync") (by decide) (by decide) (by decide),
    one 7 0x726f7272656f6e (text "noerror") (by decide) (by decide) (by decide),
    one 7 0x636e7572746f6e (text "notrunc") (by decide) (by decide) (by decide),
    one 5 0x6b636f6c62 (text "block") (by decide) (by decide) (by decide),
    one 7 0x6b636f6c626e75 (text "unblock") (by decide) (by decide) (by decide),
    one 5 0x6969637361 (text "ascii") (by decide) (by decide) (by decide),
    one 6 0x636964636265 (text "ebcdic") (by decide) (by decide) (by decide),
    one 3 0x6d6269 (text "ibm") (by decide) (by decide) (by decide)]
  by_cases a : w = text "lcase"; · subst a; decide
  by_cases b : w = text "ucase"; · subst b; decide
  by_cases c : w = text "swab"; · subst c; decide
  by_cases d : w = text "sync"; · subst d; decide
  by_cases e : w = text "noerror"; · subst e; decide
  by_cases f : w = text "notrunc"; · subst f; decide
  by_cases g : w = text "block"; · subst g; decide
  by_cases u : w = text "unblock"; · subst u; decide
  by_cases v : w = text "ascii"; · subst v; decide
  by_cases y : w = text "ebcdic"; · subst y; decide
  by_cases z : w = text "ibm"; · subst z; decide
  simp [words', List.lookup, beq_eq_false_iff_ne.2 v, beq_eq_false_iff_ne.2 y, beq_eq_false_iff_ne.2 z, v, y, z, beq_eq_false_iff_ne.2 a, beq_eq_false_iff_ne.2 b, beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 d, beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 f, beq_eq_false_iff_ne.2 g, beq_eq_false_iff_ne.2 u, a, b, c, d, e, f, g, u]
theorem flags_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j k f : UInt64) (cur : List UInt8), 0 ∉ l → Seg x k i cur → Seg x i j l → rd x j = 0 → l.length < n →
    flags n x i k f = (cells (· == 44) cur l).foldl (fun f w => f ||| bitOf' w) f := by
  induction l with
  | nil =>
    intro n x i j k f cur _ hc h hj hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [flags, if_pos (by rw [h.nil_eq, hj]; rfl), word_eq' hc]; rfl
  | cons c l ih =>
    intro n x i j k f cur h0 hc h hj hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    simp only [List.mem_cons, not_or] at h0; simp only [List.length_cons] at hn
    have c0 : (rd x i == 0) = false := by rw [g2]; simp [zero8, Ne.symm h0.1]
    have c44 : (rd x i == 44) = decide (c = 44) := by rw [g2]; exact allBytes (P := fun c => (c.toUInt64 == 44) = decide (c = 44)) (by decide) c
    have hx := h.1
    have x1 : Seg x (i + 1) (i + 1) [] := Seg.none hx (by rw [g4]; have a := h.2.2.1; have := h.2.2.2; rw [List.length_cons] at a; omega)
    rw [flags]; simp only [c0, c44, Bool.false_eq_true, if_false, decide_eq_true_eq, cells]
    by_cases q : c = 44
    · rw [if_pos q, if_pos (by simp [q]), word_eq' hc, List.foldl_cons]
      exact ih n x _ j _ _ [] h0.2 x1 g3 hj (by omega)
    · rw [if_neg q, if_neg (by simp [q])]
      have one : Seg x i (i + 1) [c] := by
        have := h.of_eq (show c :: l = [c] ++ l from rfl)
        obtain ⟨m, m1, m2⟩ := this.append
        have : m = i + 1 := UInt64.toNat_inj.1 (by have a := m1.2.2.1; simp at a; omega)
        exact this ▸ m1
      exact ih n x _ j k _ (cur ++ [c]) h0.2 (hc.join one) g3 hj (by omega)
/-! ## The blocks -/
theorem byteOf_eq {x i j l} (h : Seg x i j l) (k : UInt64) (p : UInt8) (n : Nat) (hk : k.toNat < l.length + n) :
    byteOf x i j k p.toUInt64 = ((l ++ List.replicate n p).getD k.toNat 0).toUInt64 := by
  have s : (j - i).toNat = l.length := h.size
  rw [byteOf]
  by_cases q : k.toNat < l.length
  · rw [if_pos (by rw [lt64, s]; exact q)]
    have hx := h.1; have le := h.le; have e := h.2.2.2
    have ik : (i + k).toNat = i.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    rw [rd_at x _ (by omega)]
    have : x[(i + k).toNat]'(by omega) = l[k.toNat] := by
      have d := h.2.1
      have : (x.drop i.toNat)[k.toNat]'(by simp; omega) = l[k.toNat] := by
        simp only [d, List.getElem_append_left q]
      rw [← this]; simp [ik]
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_left q, List.getElem?_eq_getElem q]; rfl
  · rw [if_neg (by rw [lt64, s]; exact q), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]; rfl
theorem ebc_byte : ∀ b : UInt8, ebcOf b.toUInt64 = (toEbcdic b).toUInt64 := allBytes (by decide +kernel)
theorem asc_byte : ∀ b : UInt8, ascOf b.toUInt64 = (fromEbcdic b).toUInt64 := allBytes (by decide +kernel)
theorem ibm_byte : ∀ b : UInt8, ibmOf b.toUInt64 = (toIbm b).toUInt64 := allBytes (by decide +kernel)
theorem out_eq (c : Conv) (f : UInt64) (h1 : (f &&& 1024 != 0) = c.ibm) (h2 : (f &&& 512 != 0) = c.ebcdic) (b : UInt8) : outOf f b.toUInt64 = (c.out b).toUInt64 := by
  rw [outOf, h1, h2, Conv.out, ibm_byte, ebc_byte]; cases c.ibm <;> cases c.ebcdic <;> rfl
theorem conv_eq (c : Conv) (f : UInt64) (h1 : (f &&& 1 != 0) = c.lcase) (h2 : (f &&& 2 != 0) = c.ucase) (ha : (f &&& 256 != 0) = c.ascii) (b : UInt8) : conv f b.toUInt64 = (c.byte b).toUInt64 := by
  have k : ∀ (l u : Bool) (b : UInt8), (if l && decide ((65 : UInt64) ≤ b.toUInt64) && decide (b.toUInt64 ≤ 90) then b.toUInt64 + 32 else if u && decide ((97 : UInt64) ≤ b.toUInt64) && decide (b.toUInt64 ≤ 122) then b.toUInt64 - 32 else b.toUInt64)
      = (if l = true ∧ 65 ≤ b ∧ b ≤ 90 then b + 32 else if u = true ∧ 97 ≤ b ∧ b ≤ 122 then b - 32 else b).toUInt64 := by
    intro l u; cases l <;> cases u <;> exact allBytes (by decide)
  have e : (if (f &&& 256 != 0) = true then ascOf b.toUInt64 else b.toUInt64) = (if c.ascii then fromEbcdic b else b).toUInt64 := by
    rw [ha]; cases c.ascii
    · rfl
    · exact asc_byte b
  simp only [conv, e, h1, h2, Conv.byte]; exact k _ _ _
theorem piece_eq (c : Conv) (f : UInt64) (h1 : (f &&& 1 != 0) = c.lcase) (h2 : (f &&& 2 != 0) = c.ucase) (h4 : (f &&& 4 != 0) = c.swab) (ha : (f &&& 256 != 0) = c.ascii)
    {x i j blk} (h : Seg x i j blk) (p : UInt8) (r : Nat) (l : UInt64) (hl : l.toNat = blk.length + r) (hb : l.toNat ≤ 16777216) :
    ∀ (n : Nat) (k : UInt64) (o t : List UInt8), t = (blk ++ List.replicate r p).drop k.toNat → t.length ≤ n → k.toNat ≤ l.toNat →
      piece n x i j k l p.toUInt64 f o = o ++ (if c.swab then swapPairs t else t).map c.byte := by
  have len : (blk ++ List.replicate r p).length = l.toNat := by simp [hl]
  have nil : (if c.swab then swapPairs [] else []).map c.byte = [] := by cases c.swab <;> rfl
  have byt : ∀ k : UInt64, ∀ hk : k.toNat < l.toNat, conv f (byteOf x i j k p.toUInt64) = (c.byte ((blk ++ List.replicate r p)[k.toNat]'(by omega))).toUInt64 := by
    intro k hk
    rw [byteOf_eq h k p r (by omega), conv_eq c f h1 h2 ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  intro n; induction n with
  | zero =>
    intro k o t _ hn _
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [nil]; simp [piece]
  | succ n ih =>
    intro k o t ht hn hk
    have tl : t.length = l.toNat - k.toNat := by rw [ht, List.length_drop, len]
    rw [piece]
    by_cases q : k < l
    case neg =>
      have : t = [] := List.eq_nil_of_length_eq_zero (by rw [lt64] at q; omega)
      subst this; rw [nil, if_pos (by simpa using q)]; simp
    rw [if_neg (by simpa using q)]
    rw [lt64] at q
    have k1 : (k + 1).toNat = k.toNat + 1 := num_succ k (by omega)
    have t1 : t = (blk ++ List.replicate r p)[k.toNat]'(by omega) :: (blk ++ List.replicate r p).drop (k.toNat + 1) := by rw [ht, List.drop_eq_getElem_cons (show k.toNat < (blk ++ List.replicate r p).length by omega)]
    have two : (k + 1 < l) = (k.toNat + 1 < l.toNat) := by rw [lt64, k1]
    have sw : (f &&& 4 != 0 && decide (k + 1 < l)) = (c.swab && decide (k.toNat + 1 < l.toNat)) := by rw [h4]; simp only [two]
    rw [sw]
    by_cases s : (c.swab && decide (k.toNat + 1 < l.toNat)) = true
    · rw [if_pos s]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at s
      have k2 : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; omega
      have t2 : t = (blk ++ List.replicate r p)[k.toNat]'(by omega) :: (blk ++ List.replicate r p)[k.toNat + 1]'(by omega) :: (blk ++ List.replicate r p).drop (k.toNat + 2) := by
        rw [t1]; congr 1; rw [List.drop_eq_getElem_cons (show k.toNat + 1 < (blk ++ List.replicate r p).length by omega)]
      have a := byt (k + 1) (by omega)
      simp only [k1] at a
      rw [ih (k + 2) _ ((blk ++ List.replicate r p).drop (k.toNat + 2)) (by rw [k2]) (by rw [List.length_drop, len]; omega) (by omega), a, byt k q]
      conv => rhs; rw [t2]
      simp only [s.1, if_true, swapPairs, List.map_cons]
      simp [put]
    · rw [if_neg s]
      rw [ih (k + 1) _ ((blk ++ List.replicate r p).drop (k.toNat + 1)) (by rw [k1]) (by rw [List.length_drop, len]; omega) (by omega), byt k q]
      conv => rhs; rw [t1]
      have e : (if c.swab then swapPairs (((blk ++ List.replicate r p)[k.toNat]'(by omega)) :: (blk ++ List.replicate r p).drop (k.toNat + 1)) else ((blk ++ List.replicate r p)[k.toNat]'(by omega)) :: (blk ++ List.replicate r p).drop (k.toNat + 1)) =
          ((blk ++ List.replicate r p)[k.toNat]'(by omega)) :: (if c.swab then swapPairs ((blk ++ List.replicate r p).drop (k.toNat + 1)) else (blk ++ List.replicate r p).drop (k.toNat + 1)) := by
        cases hs : c.swab with
        | false => rfl
        | true =>
          rw [hs] at s; simp at s
          have : (blk ++ List.replicate r p).drop (k.toNat + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [this]; rfl
      rw [e]; simp [put]
theorem chunks_nil (n : Nat) : chunks n [] = [] := by rw [chunks]; simp
theorem chunks_more (n : Nat) (l : List UInt8) (h : l ≠ []) (hn : 0 < n) : chunks n l = l.take n :: chunks n (l.drop n) := by
  rw [chunks, dif_neg]; rintro (e | e)
  · exact h e
  · omega
theorem blocks_eq (c : Conv) (f : UInt64) (h1 : (f &&& 1 != 0) = c.lcase) (h2 : (f &&& 2 != 0) = c.ucase) (h4 : (f &&& 4 != 0) = c.swab) (h8 : (f &&& 8 != 0) = c.sync) (ha : (f &&& 256 != 0) = c.ascii)
    (h192 : (f &&& 192 != 0) = (c.block || c.unblock)) (b : UInt64) (hb : 1 ≤ b.toNat ∧ b.toNat ≤ 16777216) : ∀ (n : Nat) (x : List UInt8) (i e k : UInt64) (l o : List UInt8), Seg x i e l → l.length ≤ n →
    blocks n x i e b k f o = o ++ ((chunks b.toNat l).take k.toNat).flatMap (oneBlock c b.toNat) := by
  intro n; induction n with
  | zero =>
    intro x i e k l o _ hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [blocks, chunks_nil]
  | succ n ih =>
    intro x i e k l o h hn
    rw [blocks]
    by_cases z : k = 0
    · subst z; simp
    have kp : 0 < k.toNat := Nat.pos_of_ne_zero fun q => z (UInt64.toNat_inj.1 q)
    by_cases l0 : l = []
    · subst l0; rw [if_pos (by simp [h.nil]), chunks_nil]; simp
    have lp := List.length_pos_iff.2 l0
    rw [if_neg (by simp [z, h.pos l0])]
    simp only []
    obtain ⟨j, j1, j2⟩ := (h.of_eq (List.take_append_drop b.toNat l).symm).append
    have hs := h.size; have hle := h.le
    have tl : (l.take b.toNat).length = min b.toNat l.length := List.length_take ..
    have short : (e - i < b) = (l.length < b.toNat) := by rw [lt64, hs]
    have hj : (if e - i < b then e else i + b) = j := by
      have a := j1.2.2.1; rw [tl] at a
      apply UInt64.toNat_inj.1; simp only [short]; split
      · omega
      · have := h.2.2.2; have := h.1; rw [UInt64.toNat_add]; omega
    rw [hj]
    have ji : (j - i).toNat = (l.take b.toNat).length := j1.size
    have sy : (f &&& 8 != 0) = c.sync := h8
    have pad : (if f &&& 192 != 0 then 32 else 0 : UInt64) = (if c.block ∨ c.unblock then 32 else 0 : UInt8).toUInt64 := by
      rw [h192]; cases c.block <;> cases c.unblock <;> rfl
    have ll : (if f &&& 8 != 0 then b else j - i).toNat = (l.take b.toNat).length + (if c.sync then b.toNat - (l.take b.toNat).length else 0) := by
      rw [sy]; cases c.sync <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
    rw [pad, piece_eq c f h1 h2 h4 ha j1 _ (if c.sync then b.toNat - (l.take b.toNat).length else 0) _ ll (by rw [ll]; split <;> omega) 16777216 0 o _ rfl (by simp; split <;> omega) (by simp)]
    have k1 : (k - 1).toNat = k.toNat - 1 := (pred_nat k z).1
    rw [ih x j e (k - 1) (l.drop b.toNat) _ j2 (by simp; omega), k1, chunks_more b.toNat l l0 (by omega)]
    conv => rhs; rw [show k.toNat = (k.toNat - 1) + 1 by omega, List.take_succ_cons, List.flatMap_cons]
    have one : (if c.swab then swapPairs (List.drop (UInt64.toNat 0) (l.take b.toNat ++ List.replicate (if c.sync then b.toNat - (l.take b.toNat).length else 0) (if c.block ∨ c.unblock then 32 else 0)))
        else List.drop (UInt64.toNat 0) (l.take b.toNat ++ List.replicate (if c.sync then b.toNat - (l.take b.toNat).length else 0) (if c.block ∨ c.unblock then 32 else 0))).map c.byte = oneBlock c b.toNat (l.take b.toNat) := by
      rw [oneBlock, show (0 : UInt64).toNat = 0 from rfl]
      cases c.sync <;> simp
    rw [one, List.append_assoc]
theorem fill_zeros (x : List UInt8) (k b : UInt64) (o : List UInt8) (h : k.toNat ≤ 16777216) : fill 16777216 x k b o = o ++ List.replicate k.toNat b.toUInt8 := fill_eq 16777216 x b k o h
/-! ## block and unblock -/
theorem block_eq (x y : List UInt8) (hy : y.length < 2 ^ 39) (w : UInt64) (hw : w.toNat ≤ 16777216) (f : UInt64) (g : UInt8 → UInt8) (hg : ∀ b : UInt8, outOf f b.toUInt64 = (g b).toUInt64) : ∀ (t : List UInt8) (n : Nat) (i k : UInt64) (cur o : List UInt8), y.drop i.toNat = t → i.toNat ≤ y.length → t.length < n → k.toNat = cur.length → cur.length ≤ i.toNat →
    toBlocks n x y i w k f (o ++ (cur.take w.toNat).map g) = o ++ ((linesOf cur t).flatMap fun l => l.take w.toNat ++ List.replicate (w.toNat - l.length) 32).map g := by
  have ly : (len y).toNat = y.length := len_nat y (by omega)
  have blank : outOf f 32 = (g 32).toUInt64 := hg 32
  have padding : ∀ (k : UInt64) (cur : List UInt8), k.toNat = cur.length → ∀ o, fill 16777216 x (if k < w then w - k else 0) (outOf f 32) (o ++ (cur.take w.toNat).map g) = o ++ (cur.take w.toNat ++ List.replicate (w.toNat - cur.length) 32).map g := by
    intro k cur hk o
    have e : (if k < w then w - k else 0 : UInt64).toNat = w.toNat - cur.length := by
      split <;> rename_i z <;> rw [lt64] at z
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hk]
      · simp; omega
    rw [fill_zeros _ _ _ _ (by omega), e, blank, List.append_assoc, List.map_append, List.map_replicate]; simp
  intro t
  induction t with
  | nil =>
    intro n i k cur o ht hi hn hk _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have ie : ¬ i < len y := by rw [lt64, ly]; have := congrArg List.length ht; simp at this; omega
    have kz : (0 < k) = (cur ≠ []) := by
      rw [lt64, hk]; exact propext ⟨fun a b => by rw [b] at a; simp at a, fun a => List.length_pos_iff.2 a⟩
    rw [toBlocks, if_neg ie, linesOf]
    simp only [kz]
    by_cases c : cur = []
    · subst c; simp
    · rw [if_pos c, if_neg c, padding k cur hk]; simp
  | cons b t ih =>
    intro n i k cur o ht hi hn hk hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    have il : i.toNat < y.length := by have := congrArg List.length ht; simp at this; omega
    have i1 : (i + 1).toNat = i.toNat + 1 := num_succ i (by omega)
    have d : y[i.toNat] = b ∧ y.drop (i + 1).toNat = t := by
      rw [List.drop_eq_getElem_cons il] at ht
      rw [i1]; exact List.cons.inj ht
    have r : rd y i = b.toUInt64 := by rw [rd_at y i il, d.1]
    have nl : (rd y i == 10) = decide (b = 10) := by rw [r]; exact allBytes (P := fun b => (b.toUInt64 == 10) = decide (b = 10)) (by decide) b
    simp only [List.length_cons] at hn
    rw [toBlocks, if_pos (by rw [lt64, ly]; exact il), linesOf, nl]
    simp only [decide_eq_true_eq]
    by_cases q : b = 10
    · rw [if_pos q, if_pos q, padding k cur hk, List.flatMap_cons]
      have := ih n (i + 1) 0 [] (o ++ (cur.take w.toNat ++ List.replicate (w.toNat - cur.length) 32).map g) d.2 (by omega) (by omega) rfl (by simp)
      simp only [List.take_nil, List.map_nil, List.append_nil] at this
      rw [this]; simp only [List.map_append, List.append_assoc]
    · rw [if_neg q, if_neg q]
      have k1 : (k + 1).toNat = (cur ++ [b]).length := by rw [num_succ k (by omega), hk]; simp
      have step : (if k < w then put (o ++ (cur.take w.toNat).map g) (outOf f (rd y i)) else o ++ (cur.take w.toNat).map g) = o ++ ((cur ++ [b]).take w.toNat).map g := by
        by_cases z : k < w
        · rw [if_pos z, r, hg b]; rw [lt64, hk] at z
          rw [List.take_of_length_le (Nat.le_of_lt z), List.take_of_length_le (show (cur ++ [b]).length ≤ w.toNat by simp; omega)]; simp [put]
        · rw [if_neg z]; rw [lt64, hk] at z
          rw [List.take_append_of_le_length (by omega)]
      rw [step]
      exact ih n (i + 1) (k + 1) (cur ++ [b]) o d.2 (by omega) (by omega) k1 (by simp; omega)
theorem trim_space (l : List UInt8) : trim (l ++ [32]) = trim l := by simp [trim]
theorem trim_other (l : List UInt8) (c : UInt8) (h : c ≠ 32) : trim (l ++ [c]) = l ++ [c] := by simp [trim, h]
theorem unblock_eq (x y : List UInt8) (hy : y.length < 2 ^ 39) (w : UInt64) (hw : 1 ≤ w.toNat ∧ w.toNat ≤ 16777216) : ∀ (t : List UInt8) (n : Nat) (i k s : UInt64) (cur o : List UInt8), y.drop i.toNat = t → i.toNat ≤ y.length → t.length < n → k.toNat = cur.length → cur.length < w.toNat →
    cur = trim cur ++ List.replicate s.toNat 32 →
    toLines n x y i w k s (o ++ trim cur) = o ++ (chunks w.toNat (cur ++ t)).flatMap fun r => trim r ++ [10] := by
  have ly : (len y).toNat = y.length := len_nat y (by omega)
  have short : ∀ cur : List UInt8, cur ≠ [] → cur.length ≤ w.toNat → chunks w.toNat cur = [cur] := by
    intro cur c l
    rw [chunks_more _ _ c (by omega), List.take_of_length_le l, List.drop_eq_nil_of_le l, chunks_nil]
  intro t
  induction t with
  | nil =>
    intro n i k s cur o ht hi hn hk hc _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have ie : ¬ i < len y := by rw [lt64, ly]; have := congrArg List.length ht; simp at this; omega
    have kz : (0 < k) = (cur ≠ []) := by
      rw [lt64, hk]; exact propext ⟨fun a b => by rw [b] at a; simp at a, fun a => List.length_pos_iff.2 a⟩
    rw [toLines, if_neg ie, List.append_nil]
    simp only [kz]
    by_cases c : cur = []
    · subst c; simp [chunks_nil, trim]
    · rw [if_pos c, short cur c (by omega)]; simp [put]
  | cons b t ih =>
    intro n i k s cur o ht hi hn hk hc inv
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    have il : i.toNat < y.length := by have := congrArg List.length ht; simp at this; omega
    have i1 : (i + 1).toNat = i.toNat + 1 := num_succ i (by omega)
    have d : y[i.toNat] = b ∧ y.drop (i + 1).toNat = t := by
      rw [List.drop_eq_getElem_cons il] at ht
      rw [i1]; exact List.cons.inj ht
    have r : rd y i = b.toUInt64 := by rw [rd_at y i il, d.1]
    have sp : (rd y i == 32) = decide (b = 32) := by rw [r]; exact allBytes (P := fun b => (b.toUInt64 == 32) = decide (b = 32)) (by decide) b
    have sl : s.toNat ≤ cur.length := by have := congrArg List.length inv; simp at this; omega
    simp only [List.length_cons] at hn
    rw [toLines, if_pos (by rw [lt64, ly]; exact il)]
    simp only [sp, decide_eq_true_eq]
    -- the record with b
    generalize hu : (if b = 32 then s + 1 else 0 : UInt64) = u
    have out : (if b = 32 then o ++ trim cur else put (fill 16777216 x s 32 (o ++ trim cur)) (rd y i)) = o ++ trim (cur ++ [b]) := by
      by_cases q : b = 32
      · subst q; rw [if_pos rfl, trim_space]
      · rw [if_neg q, trim_other cur b q, fill_zeros _ _ _ _ (by omega), r]
        conv => rhs; rw [inv]
        simp [put, show (32 : UInt64).toUInt8 = 32 from rfl]
    have inv' : cur ++ [b] = trim (cur ++ [b]) ++ List.replicate u.toNat 32 := by
      subst hu
      by_cases q : b = 32
      · subst q; rw [if_pos rfl, trim_space, num_succ s (by omega), List.replicate_succ', ← List.append_assoc, ← inv]
      · rw [if_neg q, trim_other cur b q]; simp
    rw [out]
    have k1 : (k + 1).toNat = cur.length + 1 := by rw [num_succ k (by omega), hk]
    have full : (k + 1 == w) = decide (cur.length + 1 = w.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, k1]
    have app : cur ++ b :: t = (cur ++ [b]) ++ t := by simp
    rw [full, app]; simp only [decide_eq_true_eq]
    by_cases q : cur.length + 1 = w.toNat
    · rw [if_pos q]
      have cw : (cur ++ [b]).length = w.toNat := by simpa using q
      rw [chunks_more _ ((cur ++ [b]) ++ t) (by simp) (by omega), ← cw, List.take_left, List.drop_left, List.flatMap_cons, cw]
      have := ih n (i + 1) 0 0 [] (put (o ++ trim (cur ++ [b])) 10) d.2 (by omega) (by omega) rfl (by simp; omega) rfl
      simp only [trim, List.reverse_nil, List.dropWhile_nil, List.append_nil, List.nil_append] at this
      refine this.trans ?_
      simp [put, trim]
    · rw [if_neg q]
      exact ih n (i + 1) (k + 1) u (cur ++ [b]) o d.2 (by omega) (by omega) (by rw [k1]; simp) (by simp; omega) inv'
/-! ## The bits of conv= -/
theorem or_bit (a b m : UInt64) : ((a ||| b) &&& m != 0) = (a &&& m != 0 || b &&& m != 0) := by
  have z : ∀ r : UInt64, (r != 0) = decide (r.toNat ≠ 0) := fun r => by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  simp only [z, UInt64.toNat_and, UInt64.toNat_or, Nat.and_or_distrib_right]
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq, Nat.or_eq_zero_iff]
  by_cases h : a.toNat &&& m.toNat = 0 <;> simp [h]
theorem fold_bit (m : UInt64) (W : List (List UInt8)) : ∀ f, ((W.foldl (fun f w => f ||| bitOf' w) f) &&& m != 0) = (f &&& m != 0 || W.any (fun w => bitOf' w &&& m != 0)) := by
  induction W with
  | nil => simp
  | cons w W ih => intro f; rw [List.foldl_cons, ih, or_bit, List.any_cons, Bool.or_assoc]
theorem any_one (W : List (List UInt8)) (n : List UInt8) (p : List UInt8 → Bool) (h : ∀ w, p w = decide (w = n)) : W.any p = W.contains n := by
  rw [Bool.eq_iff_iff]; simp [h]
/-- the facts about the bit of one word -/
theorem bit_of (w : List UInt8) : (bitOf' w &&& 1 != 0) = decide (w = text "lcase") ∧ (bitOf' w &&& 2 != 0) = decide (w = text "ucase") ∧ (bitOf' w &&& 4 != 0) = decide (w = text "swab") ∧
    (bitOf' w &&& 8 != 0) = decide (w = text "sync") ∧ (bitOf' w &&& 64 != 0) = decide (w = text "block") ∧ (bitOf' w &&& 128 != 0) = decide (w = text "unblock") ∧
    (bitOf' w &&& 2048 != 0) = !(words'.lookup w).isSome ∧ (bitOf' w).toNat < 4096 ∧
    (bitOf' w &&& 256 != 0) = decide (w = text "ascii") ∧ (bitOf' w &&& 512 != 0) = decide (w = text "ebcdic") ∧ (bitOf' w &&& 1024 != 0) = decide (w = text "ibm") := by
  unfold bitOf'
  by_cases a : w = text "lcase"; · subst a; decide
  by_cases b : w = text "ucase"; · subst b; decide
  by_cases c : w = text "swab"; · subst c; decide
  by_cases d : w = text "sync"; · subst d; decide
  by_cases e : w = text "noerror"; · subst e; decide
  by_cases f : w = text "notrunc"; · subst f; decide
  by_cases g : w = text "block"; · subst g; decide
  by_cases u : w = text "unblock"; · subst u; decide
  by_cases v : w = text "ascii"; · subst v; decide
  by_cases y : w = text "ebcdic"; · subst y; decide
  by_cases z : w = text "ibm"; · subst z; decide
  have none_ : words'.lookup w = none := by
    simp [words', List.lookup, beq_eq_false_iff_ne.2 v, beq_eq_false_iff_ne.2 y, beq_eq_false_iff_ne.2 z, beq_eq_false_iff_ne.2 a, beq_eq_false_iff_ne.2 b, beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 d, beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 f, beq_eq_false_iff_ne.2 g, beq_eq_false_iff_ne.2 u]
  simp only [none_, Option.getD_none, a, b, c, d, g, u, v, y, z, decide_false]
  decide
theorem and_bit (n k : Nat) : n &&& 2 ^ k = if n.testBit k then 2 ^ k else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases q : k = i
  · subst q; cases h : n.testBit k <;> simp
  · cases n.testBit k <;> simp [q]
theorem two_bits (f : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) (m a b : UInt64) (hm : m.toNat = 2 ^ i ||| 2 ^ j) (ha : a.toNat = 2 ^ i) (hb : b.toNat = 2 ^ j) (ne : i ≠ j) :
    (f &&& m == m) = (f &&& a != 0 && f &&& b != 0) := by
  have z : ∀ r : UInt64, (r != 0) = decide (r.toNat ≠ 0) := fun r => by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  rw [Bool.eq_iff_iff]
  simp only [z, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, hm, ha, hb, Bool.and_eq_true, decide_eq_true_eq]
  have bit : ∀ k, (f.toNat &&& 2 ^ k ≠ 0) ↔ f.toNat.testBit k = true := by
    intro k; rw [and_bit]; have := Nat.two_pow_pos k; cases f.toNat.testBit k <;> simp <;> omega
  rw [bit, bit]
  constructor
  · intro h
    have t : ∀ k, (2 ^ i ||| 2 ^ j).testBit k = true → f.toNat.testBit k = true := fun k q => by
      have := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_and, q, Bool.and_true] at this; exact this
    exact ⟨t i (by simp), t j (by simp)⟩
  · rintro ⟨x, y⟩
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases p : i = k
    · subst p; simp [x]
    by_cases q : j = k
    · subst q; simp [y]
    simp [p, q]
/-- the bits that `implied` sets -/
theorem implied_bit (f m : UInt64) : (implied f &&& m != 0) = (f &&& m != 0 || (f &&& 256 != 0 && (128 : UInt64) &&& m != 0) || (f &&& 1536 != 0 && (64 : UInt64) &&& m != 0)) := by
  rw [implied, or_bit, or_bit]
  cases (f &&& 256 != 0) <;> cases (f &&& 1536 != 0) <;> simp
theorem words_bits (W : List (List UInt8)) : let f := implied (W.foldl (fun f w => f ||| bitOf' w) 0)
    (f &&& 1 != 0) = (convOf W).lcase ∧ (f &&& 2 != 0) = (convOf W).ucase ∧ (f &&& 4 != 0) = (convOf W).swab ∧ (f &&& 8 != 0) = (convOf W).sync ∧
    (f &&& 64 != 0) = (convOf W).block ∧ (f &&& 128 != 0) = (convOf W).unblock ∧ (f &&& 192 != 0) = ((convOf W).block || (convOf W).unblock) ∧
    decide (2047 < f) = !W.all (fun v => (words'.lookup v).isSome) ∧ (f &&& 3 == 3) = ((convOf W).lcase && (convOf W).ucase) ∧ (f &&& 192 == 192) = ((convOf W).block && (convOf W).unblock) ∧
    (f &&& 1536 == 1536) = ((convOf W).ebcdic && (convOf W).ibm) ∧ (f &&& 256 != 0) = (convOf W).ascii ∧ (f &&& 512 != 0) = (convOf W).ebcdic ∧ (f &&& 1024 != 0) = (convOf W).ibm := by
  intro f
  obtain ⟨g, hg⟩ : ∃ g, g = W.foldl (fun f w => f ||| bitOf' w) 0 := ⟨_, rfl⟩
  have fg : f = implied g := by rw [hg]
  have one : ∀ (m : UInt64) (n : List UInt8), (∀ w, (bitOf' w &&& m != 0) = decide (w = n)) → (g &&& m != 0) = W.contains n := by
    intro m n h
    rw [hg, fold_bit, UInt64.zero_and, any_one W n _ h]; rfl
  have g1 := one 1 _ fun w => (bit_of w).1
  have g2 := one 2 _ fun w => (bit_of w).2.1
  have g4 := one 4 _ fun w => (bit_of w).2.2.1
  have g8 := one 8 _ fun w => (bit_of w).2.2.2.1
  have g64 := one 64 _ fun w => (bit_of w).2.2.2.2.1
  have g128 := one 128 _ fun w => (bit_of w).2.2.2.2.2.1
  have g256 := one 256 _ fun w => (bit_of w).2.2.2.2.2.2.2.2.1
  have g512 := one 512 _ fun w => (bit_of w).2.2.2.2.2.2.2.2.2.1
  have g1024 := one 1024 _ fun w => (bit_of w).2.2.2.2.2.2.2.2.2.2
  have g1536 : (g &&& 1536 != 0) = (W.contains (text "ebcdic") || W.contains (text "ibm")) := by
    rw [show (1536 : UInt64) = 512 ||| 1024 from rfl, ← g512, ← g1024, UInt64.and_comm, or_bit, UInt64.and_comm, UInt64.and_comm 1024]
  have bit : ∀ m : UInt64, (f &&& m != 0) = (g &&& m != 0 || (W.contains (text "ascii") && (128 : UInt64) &&& m != 0) || ((W.contains (text "ebcdic") || W.contains (text "ibm")) && (64 : UInt64) &&& m != 0)) := fun m => by
    rw [fg, implied_bit, g256, g1536]
  have keep : ∀ (m : UInt64), ((128 : UInt64) &&& m != 0) = false → ((64 : UInt64) &&& m != 0) = false → (f &&& m != 0) = (g &&& m != 0) := fun m a b => by
    rw [bit, a, b]; simp
  have f1 : (f &&& 1 != 0) = (convOf W).lcase := by rw [keep 1 (by decide) (by decide), g1]; rfl
  have f2 : (f &&& 2 != 0) = (convOf W).ucase := by rw [keep 2 (by decide) (by decide), g2]; rfl
  have f4 : (f &&& 4 != 0) = (convOf W).swab := by rw [keep 4 (by decide) (by decide), g4]; rfl
  have f8 : (f &&& 8 != 0) = (convOf W).sync := by rw [keep 8 (by decide) (by decide), g8]; rfl
  have fa : (f &&& 256 != 0) = (convOf W).ascii := by rw [keep 256 (by decide) (by decide), g256]; rfl
  have fe : (f &&& 512 != 0) = (convOf W).ebcdic := by rw [keep 512 (by decide) (by decide), g512]; rfl
  have fi : (f &&& 1024 != 0) = (convOf W).ibm := by rw [keep 1024 (by decide) (by decide), g1024]; rfl
  have f64 : (f &&& 64 != 0) = (convOf W).block := by
    rw [bit, g64, show ((128 : UInt64) &&& 64 != 0) = false by decide, show ((64 : UInt64) &&& 64 != 0) = true by decide]; simp [convOf]
  have f128 : (f &&& 128 != 0) = (convOf W).unblock := by
    rw [bit, g128, show ((128 : UInt64) &&& 128 != 0) = true by decide, show ((64 : UInt64) &&& 128 != 0) = false by decide]; simp [convOf]
  have small : g.toNat < 2 ^ 12 := by
    have : ∀ (l : List (List UInt8)) (g : UInt64), g.toNat < 2 ^ 12 → (l.foldl (fun f w => f ||| bitOf' w) g).toNat < 2 ^ 12 := by
      intro l; induction l with
      | nil => intro g h; exact h
      | cons w l ih => intro g h; exact ih _ (by rw [UInt64.toNat_or]; exact Nat.or_lt_two_pow h (bit_of w).2.2.2.2.2.2.2.1)
    rw [hg]; exact this W 0 (by decide)
  have smallf : f.toNat < 2 ^ 12 := by
    rw [fg, implied, UInt64.toNat_or, UInt64.toNat_or]
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow small ?_) ?_ <;> split <;> decide
  have f2048 : decide (2047 < f) = !W.all (fun v => (words'.lookup v).isSome) := by
    have a : (g &&& 2048 != 0) = W.any (fun w => bitOf' w &&& 2048 != 0) := by rw [hg, fold_bit, UInt64.zero_and]; rfl
    have b : W.any (fun w => bitOf' w &&& 2048 != 0) = !W.all (fun v => (words'.lookup v).isSome) := by
      rw [List.not_all_eq_any_not]; congr 1; funext w; exact (bit_of w).2.2.2.2.2.2.1
    rw [← b, ← a, ← keep 2048 (by decide) (by decide), Bool.eq_iff_iff, decide_eq_true_eq, lt64, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
      show (2047 : UInt64).toNat = 2047 from rfl, show (2048 : UInt64).toNat = 2 ^ 11 from rfl, show (0 : UInt64).toNat = 0 from rfl, and_bit]
    have t : f.toNat.testBit 11 = decide (2047 < f.toNat) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]; omega
    rw [t]; by_cases q : 2047 < f.toNat <;> simp [q]
  have f192 : (f &&& 192 != 0) = ((convOf W).block || (convOf W).unblock) := by
    rw [show (192 : UInt64) = 64 ||| 128 from rfl, ← f64, ← f128, UInt64.and_comm, or_bit, UInt64.and_comm, UInt64.and_comm 128]
  have f3 : (f &&& 3 == 3) = ((convOf W).lcase && (convOf W).ucase) := by
    rw [← f1, ← f2]; exact two_bits f 0 1 (by decide) (by decide) 3 1 2 (by decide) rfl rfl (by decide)
  have f192b : (f &&& 192 == 192) = ((convOf W).block && (convOf W).unblock) := by
    rw [← f64, ← f128]; exact two_bits f 6 7 (by decide) (by decide) 192 64 128 (by decide) rfl rfl (by decide)
  have f1536 : (f &&& 1536 == 1536) = ((convOf W).ebcdic && (convOf W).ibm) := by
    rw [← fe, ← fi]; exact two_bits f 9 10 (by decide) (by decide) 1536 512 1024 (by decide) rfl rfl (by decide)
  exact ⟨f1, f2, f4, f8, f64, f128, f192, f2048, f3, f192b, f1536, fa, fe, fi⟩
theorem swap_len : ∀ l : List UInt8, (swapPairs l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by simp [swapPairs, swap_len l]
theorem chunks_len (n : Nat) (hn : 1 ≤ n) (l : List UInt8) : (chunks n l).length ≤ l.length ∧ ∀ (c : Conv) (k : Nat), (((chunks n l).take k).flatMap (oneBlock c n)).length ≤ l.length + n := by
  have key : ∀ (N : Nat) (l : List UInt8), l.length ≤ N → (chunks n l).length ≤ l.length ∧ ∀ (c : Conv) (k : Nat), (((chunks n l).take k).flatMap (oneBlock c n)).length ≤ l.length + n := by
    intro N; induction N with
    | zero =>
      intro l h
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [chunks_nil]
    | succ N ih =>
      intro l h
      by_cases e : l = []
      · subst e; simp [chunks_nil]
      have lp := List.length_pos_iff.2 e
      rw [chunks_more n l e hn]
      obtain ⟨a, b⟩ := ih (l.drop n) (by simp; omega)
      refine ⟨by simp only [List.length_cons, List.length_drop] at a ⊢; omega, fun c k => ?_⟩
      cases k with
      | zero => simp
      | succ k =>
        rw [List.take_succ_cons, List.flatMap_cons, List.length_append]
        have one : (oneBlock c n (l.take n)).length ≤ if c.sync then n else min n l.length := by
          unfold oneBlock
          cases c.sync <;> cases c.swab <;> simp [swap_len] <;> omega
        have := b c k
        by_cases long : n ≤ l.length
        · have : (oneBlock c n (l.take n)).length ≤ n := by cases hs : c.sync <;> rw [hs] at one <;> simp at one <;> omega
          rw [List.length_drop] at *; omega
        · have d : l.drop n = [] := List.drop_eq_nil_of_le (by omega)
          rw [d, chunks_nil]; simp only [List.take_nil, List.flatMap_nil, List.length_nil, Nat.add_zero]
          cases hs : c.sync <;> rw [hs] at one <;> simp at one <;> omega
  exact key l.length l (Nat.le_refl _)
/-! ## Lengths -/
theorem lines_count (y : List UInt8) : ∀ cur, (linesOf cur y).length ≤ y.length + 1 := by
  induction y with
  | nil => intro cur; simp only [linesOf]; split <;> simp
  | cons c y ih =>
    intro cur
    simp only [linesOf]
    split
    · have := ih []; simp; omega
    · have := ih (cur ++ [c]); simp; omega
theorem chunk_size (n : Nat) (hn : 1 ≤ n) (l : List UInt8) : ∀ u ∈ chunks n l, u.length ≤ n := by
  have key : ∀ (N : Nat) (l : List UInt8), l.length ≤ N → ∀ u ∈ chunks n l, u.length ≤ n := by
    intro N; induction N with
    | zero =>
      intro l h u m
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [chunks_nil] at m
    | succ N ih =>
      intro l h u m
      by_cases e : l = []
      · subst e; simp [chunks_nil] at m
      have := List.length_pos_iff.2 e
      rw [chunks_more n l e hn] at m
      rcases List.mem_cons.1 m with rfl | m
      · simp; omega
      · exact ih (l.drop n) (by simp; omega) u m
  exact key l.length l (Nat.le_refl _)
/-! ## The report -/
theorem cut_eq (x y : List UInt8) (hy : y.length < 2 ^ 39) (w : UInt64) : ∀ (l : List UInt8) (n : Nat) (i k t : UInt64), y.drop i.toNat = l → i.toNat ≤ y.length → l.length < n → k.toNat ≤ i.toNat → t.toNat ≤ i.toNat →
    (cut n x y i w k t).toNat = t.toNat + longLines w.toNat k.toNat l := by
  have ly : (len y).toNat = y.length := len_nat y (by omega)
  intro l; induction l with
  | nil =>
    intro n i k t hd hi hn _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : y.length ≤ i.toNat := List.drop_eq_nil_iff.1 hd
    rw [cut, if_neg (by rw [lt64, ly]; omega)]; rfl
  | cons c l ih =>
    intro n i k t hd hi hn hk ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have lt : i.toNat < y.length := by
      have := congrArg List.length hd; simp at this; omega
    have hc : rd y i = c.toUInt64 := by
      rw [List.drop_eq_getElem_cons lt] at hd
      have : y[i.toNat] = c := (List.cons.inj hd).1
      rw [← this]; simp [rd, List.getD_eq_getElem?_getD, lt]
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have d1 : y.drop (i + 1).toNat = l := by rw [i1, ← List.drop_drop, hd]; rfl
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have ten : (c.toUInt64 == 10) = decide (c = 10) := by rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u8c]
    simp only [List.length_cons] at hn
    rw [cut, if_pos (by rw [lt64, ly]; omega), hc]
    simp only [ten, decide_eq_true_eq, longLines]
    by_cases q : c = 10
    · rw [if_pos q, if_pos q, ih n (i + 1) 0 t d1 (by omega) (by omega) (by simp) (by omega)]; rfl
    · rw [if_neg q, if_neg q]
      have e : (k == w) = decide (k.toNat = w.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]
      rw [e]
      by_cases r : k.toNat = w.toNat
      · rw [if_pos (by simpa using r), if_pos r, ih n (i + 1) (k + 1) (t + 1) d1 (by omega) (by omega) (by omega) (by omega), k1, t1]; omega
      · rw [if_neg (by simpa using r), if_neg r, ih n (i + 1) (k + 1) t d1 (by omega) (by omega) (by omega) (by omega), k1]; omega
theorem say_app (n : Nat) (x : List UInt8) : ∀ (s : UInt64) (o : List UInt8), say n x s o = o ++ say n x s [] := by
  induction n with
  | zero => intro s o; simp [say]
  | succ n ih =>
    intro s o
    simp only [say]
    by_cases q : (s == 0) = true
    · simp [q]
    · rw [if_neg q, if_neg q, ih _ (put o _), ih _ (put [] _)]; simp [put]
theorem say_cut (x o : List UInt8) : say 8 x 0x64726f6365722064 (say 8 x 0x657461636e757274 (put o 32)) = o ++ text " truncated record" := by
  rw [say_app, say_app]; simp only [put, List.append_assoc]; rfl
theorem count_eq (x : List UInt8) (j b s : UInt64) (o w : List UInt8) (hs : ∀ o, say 8 x s (say 8 x 0x207364726f636572 (put o 32)) = o ++ w) :
    records x (j / b) (if j % b == 0 then 0 else 1) s o = o ++ countText b.toNat j.toNat ++ w := by
  have e : (j % b == 0) = decide (j.toNat % b.toNat = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  have v : (if j % b == 0 then 0 else 1 : UInt64).toNat = (if j.toNat % b.toNat = 0 then 0 else 1) := by
    rw [e]; by_cases q : j.toNat % b.toNat = 0 <;> simp [q]
  simp only [records, hs]
  simp only [dec20, put, v, countText, UInt64.toNat_div, List.append_assoc]
  rfl
theorem report_eq (x : List UInt8) (j b h w t : UInt64) (o : List UInt8) :
    report x j b h w t o = o ++ [0] ++ reportText j.toNat b.toNat h.toNat w.toNat t.toNat ++ [0] := by
  have t0 : (t == 0) = decide (t.toNat = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
  have t1 : (t == 1) = decide (t.toNat = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
  have i := fun (j b : UInt64) (o : List UInt8) => count_eq x j b 0x0a6e69 o (text " records in\n") (fun o => by rw [say_app, say_app]; simp only [put, List.append_assoc]; rfl)
  have u := fun (j b : UInt64) (o : List UInt8) => count_eq x j b 0x0a74756f o (text " records out\n") (fun o => by rw [say_app, say_app]; simp only [put, List.append_assoc]; rfl)
  simp only [report, i, u, t0, t1, reportText, decide_eq_true_eq]
  by_cases a : t.toNat = 0
  · simp only [if_pos a, put, List.append_nil, List.append_assoc]; rfl
  · simp only [if_neg a, say_cut, dec20]
    by_cases b1 : t.toNat = 1
    · simp only [if_pos b1, put, List.append_nil, List.append_assoc]; rfl
    · simp only [if_neg b1, put, List.append_assoc]; rfl
/-! ## The program -/
theorem dd_correct : ∀ args fs inp, Fine args fs inp → fs.length = 0 →
    m (block args fs inp) = (spec args fs inp).2.1 ++ [0] ++ (spec args fs inp).2.2 ++ [(spec args fs inp).1] := by
  intro args fs inp h hf
  obtain rfl := List.eq_nil_of_length_eq_zero hf
  obtain ⟨h1, hi, h3⟩ := block_at h
  rw [List.flatMap_nil, List.nil_append] at hi
  have h0 := h.zero
  have cnt := h.count
  generalize block args [] inp = x at *
  have len_words : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
  -- the first `--`
  have skipd : (if 0 < rd x 0 && isArg 8 x 1 0x2d2d == 1 then 4 else 1 : UInt64) = (if args.head? = some (text "--") then 4 else 1) ∧
      Seg x (if args.head? = some (text "--") then 4 else 1) (argsEnd x) (words (operands args)) ∧ (∀ a ∈ operands args, 0 ∉ a) := by
    unfold operands
    cases args with
    | nil =>
      have : ¬ 0 < rd x 0 := by rw [lt64, h3]; simp
      exact ⟨by simp [this], h1, by simp⟩
    | cons a as =>
      have ha : 0 ∉ a := h0 a (by simp)
      obtain ⟨at1, rest⟩ := atArg h1 ha
      have s := arg_step h1 ha
      have k := at1.word 0x2d2d (text "--") (by decide)
      have pos : 0 < rd x 0 := by rw [lt64, h3]; simp
      simp only [pos, decide_true, Bool.true_and, k, decide_eq_true_eq, List.head?_cons, Option.some.injEq, List.tail_cons]
      by_cases p : a = text "--"
      · simp only [if_pos p]
        have e4 : argEnd (len' x) x 1 + 1 = 4 := by
          have len2 : a.length = 2 := by rw [p]; rfl
          have := s.1.le
          exact UInt64.toNat_inj.1 (by
            have h1 : (argEnd (len' x) x 1).toNat = 3 := by rw [show (1 : UInt64).toNat = 1 from rfl] at this; omega
            rw [UInt64.toNat_add, h1]; rfl)
        exact ⟨trivial, e4 ▸ rest, fun b hb => h0 b (by simp [hb])⟩
      · simp only [if_neg p]
        exact ⟨trivial, h1, h0⟩
  obtain ⟨e2, e3, e4⟩ := skipd
  have sp : operands args = (if args.head? = some (text "--") then args.tail else args) := rfl
  rw [m, spec]
  simp only [e2]
  have a00 : 0 < (if args.head? = some (text "--") then 4 else 1 : UInt64).toNat := by split <;> decide
  generalize (if args.head? = some (text "--") then 4 else 1 : UInt64) = a0 at e3 a00 ⊢
  generalize operands args = as at e3 e4 ⊢
  have wl : as.length ≤ len' x := Nat.le_trans (len_words as) e3.fuel
  have val := fun (s z : UInt64) (w : List UInt8) (hs : 0 ∉ unpack 8 s ∧ unpack 8 s = w) (hz : z.toNat = w.length) =>
    valueAt_eq s z w hs hz as (len' x) a0 0 none e3 e4 a00 wl rfl
  have st := strange_eq as (len' x) a0 e3 e4 wl
  have vbs := val 0x3d7362 3 (text "bs=") (by decide) (by decide)
  have vib := val 0x3d736269 4 (text "ibs=") (by decide) (by decide)
  have vob := val 0x3d73626f 4 (text "obs=") (by decide) (by decide)
  have vcb := val 0x3d736263 4 (text "cbs=") (by decide) (by decide)
  have vsk := val 0x3d70696b73 5 (text "skip=") (by decide) (by decide)
  have vse := val 0x3d6b656573 5 (text "seek=") (by decide) (by decide)
  have vco := val 0x3d746e756f63 6 (text "count=") (by decide) (by decide)
  have vcv := val 0x3d766e6f63 5 (text "conv=") (by decide) (by decide)
  have nib := numberAt_eq 512 (by decide) vib
  have nob := numberAt_eq 512 (by decide) vob
  have ncb := numberAt_eq 0 (by decide) vcb
  have nsk := numberAt_eq 0 (by decide) vsk
  have nse := numberAt_eq 0 (by decide) vse
  have nco := numberAt_eq 1099511627776 (by decide) vco
  simp only [show (512 : UInt64).toNat = 512 from rfl, show (0 : UInt64).toNat = 0 from rfl, show (1099511627776 : UInt64).toNat = 1099511627776 from rfl] at nib nob ncb nsk nse nco
  change Is _ (numberIn (text "ibs=") 512 as) at nib
  change Is _ (numberIn (text "obs=") 512 as) at nob
  change Is _ (numberIn (text "cbs=") 0 as) at ncb
  change Is _ (numberIn (text "skip=") 0 as) at nsk
  change Is _ (numberIn (text "seek=") 0 as) at nse
  change Is _ (numberIn (text "count=") 1099511627776 as) at nco
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d736269 4 0) 512 = ib at nib ⊢
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d73626f 4 0) 512 = ob at nob ⊢
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d736263 4 0) 0 = cb at ncb ⊢
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d70696b73 5 0) 0 = sk at nsk ⊢
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d6b656573 5 0) 0 = se at nse ⊢
  generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d746e756f63 6 0) 1099511627776 = co at nco ⊢
  -- bs= over ibs= and obs=
  have both : ∀ (d : UInt64) (n : Nat), n ≤ cap → d.toNat = n → Is (numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d7362 3 0) d) (numberIn (text "bs=") n as) := by
    intro d n hn hd
    have := numberAt_eq d (by omega) vbs
    rw [hd] at this; exact this
  have isb : ∀ (r : UInt64) (o : Option Nat), Is r o → (o = none → 16777216 < r.toNat) ∧ ∀ n, o = some n → r.toNat = min n cap := by
    intro r o h
    cases o with
    | none => have h : r = 9223372036854775808 := h; subst h; exact ⟨fun _ => (by decide), fun _ q => (by cases q)⟩
    | some n => exact ⟨fun q => (by cases q), fun m q => (by cases q; exact h)⟩
  have cc : cap = 1099511627776 := rfl
  have lim : limit = 16777216 := rfl
  have gt24 : ∀ r : UInt64, ((16777216 : UInt64) < r) = (16777216 < r.toNat) := fun r => by rw [lt64]; rfl
  have gt40 : ∀ r : UInt64, ((1099511627776 : UInt64) < r) = (cap < r.toNat) := fun r => by rw [lt64]; rfl
  have zz : ∀ r : UInt64, (r = 0) = (r.toNat = 0) := fun r => by rw [← UInt64.toNat_inj]; rfl
  have wrong : put (put [] 0) 1 = (1, ([] : List UInt8), ([] : List UInt8)).2.1 ++ [0] ++ (1, ([] : List UInt8), ([] : List UInt8)).2.2 ++ [(1, ([] : List UInt8), ([] : List UInt8)).1] := rfl
  have t1 : ∀ c : Bool, ((if c then 0 else 1 : UInt64) == 1) = !c := by decide
  simp only [st, t1]
  -- every number is there
  cases eib : numberIn (text "ibs=") 512 as with
  | none =>
    have := (isb _ _ nib).1 eib
    rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, gt24]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr this)))))))]; exact wrong
  | some ibn => cases eob : numberIn (text "obs=") 512 as with
    | none =>
      have := (isb _ _ nob).1 eob
      rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, gt24]; exact .inl (.inl (.inl (.inl (.inr this)))))]; exact wrong
    | some obn =>
      have ibv := (isb _ _ nib).2 ibn eib
      have obv := (isb _ _ nob).2 obn eob
      by_cases ibr : 1 ≤ ibn ∧ ibn ≤ 16777216
      case neg =>
        have : ib.toNat = 0 ∨ 16777216 < ib.toNat := by omega
        rw [if_pos (by
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, gt24, zz]
          rcases this with t | t
          · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr t)))))))
          · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr t)))))))]
        cases numberIn (text "cbs=") 0 as <;> cases numberIn (text "skip=") 0 as <;> cases numberIn (text "seek=") 0 as <;> cases numberIn (text "count=") 1099511627776 as <;> try exact wrong
        dsimp only
        generalize numberIn (text "bs=") ibn as = u
        generalize numberIn (text "bs=") obn as = uu
        cases u <;> cases uu <;> try exact wrong
        dsimp only; rw [if_neg (fun q => ibr (⟨q.2.1, q.2.2.1⟩ : 1 ≤ ibn ∧ ibn ≤ 16777216))]; exact wrong
      by_cases obr : 1 ≤ obn ∧ obn ≤ 16777216
      case neg =>
        have : ob.toNat = 0 ∨ 16777216 < ob.toNat := by omega
        rw [if_pos (by
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, gt24, zz]
          rcases this with t | t
          · exact .inl (.inl (.inl (.inl (.inl (.inr t)))))
          · exact .inl (.inl (.inl (.inl (.inr t)))))]
        cases numberIn (text "cbs=") 0 as <;> cases numberIn (text "skip=") 0 as <;> cases numberIn (text "seek=") 0 as <;> cases numberIn (text "count=") 1099511627776 as <;> try exact wrong
        dsimp only
        generalize numberIn (text "bs=") ibn as = u
        generalize numberIn (text "bs=") obn as = uu
        cases u <;> cases uu <;> try exact wrong
        dsimp only; rw [if_neg (fun q => obr (⟨q.2.2.2.1, q.2.2.2.2.1⟩ : 1 ≤ obn ∧ obn ≤ 16777216))]; exact wrong
      have ibe : ib.toNat = ibn := by omega
      have obe : ob.toNat = obn := by omega
      have bI := both ib ibn (by omega) ibe
      have wI := both ob obn (by omega) obe
      generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d7362 3 0) ib = b at bI ⊢
      generalize numberAt x (valueAt (len' x) x a0 (argsEnd x) 0x3d7362 3 0) ob = w at wI ⊢
      have fail : ∀ (C1 C2 C3 : Bool) (X : List UInt8), C2 = true ∨ C3 = true → (if C1 = true then put (put [] 0) 1 else if C2 = true then put (put [] 0) 1 else if C3 = true then put (put [] 0) 1 else X) = put (put [] 0) 1 := by
        intro C1 C2 C3 X h; cases C1 <;> cases C2 <;> cases C3 <;> simp at h ⊢
      have second : ∀ (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] [Decidable e], a ∨ b ∨ c ∨ d ∨ e → (decide a || decide b || decide c || decide d || decide e) = true := by
        intro a b c d e _ _ _ _ _ h; simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]; exact h
      cases ecb : numberIn (text "cbs=") 0 as with
      | none =>
        have := (isb _ _ ncb).1 ecb
        rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inl (by rw [gt24]; exact this))))]; exact wrong
      | some cbn => cases esk : numberIn (text "skip=") 0 as with
        | none =>
          have : sk = 9223372036854775808 := by rw [esk] at nsk; exact nsk
          rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inr (.inl (by subst this; decide)))))]; exact wrong
        | some skn => cases ese : numberIn (text "seek=") 0 as with
          | none =>
            have : se = 9223372036854775808 := by rw [ese] at nse; exact nse
            rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inr (.inr (.inl (by subst this; decide))))))]; exact wrong
          | some sen => cases eco : numberIn (text "count=") 1099511627776 as with
            | none =>
              have : co = 9223372036854775808 := by rw [eco] at nco; exact nco
              rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inr (.inr (.inr (.inl (by subst this; decide)))))))]; exact wrong
            | some con =>
              rw [ecb] at ncb; rw [esk] at nsk; rw [ese] at nse; rw [eco] at nco
              have cbv : cb.toNat = min cbn cap := ncb
              have skv : sk.toNat = min skn cap := nsk
              have sev : se.toNat = min sen cap := nse
              have cov : co.toNat = min con cap := nco
              cases ebs : numberIn (text "bs=") ibn as with
              | none =>
                rw [ebs] at bI
                have : b = 9223372036854775808 := bI
                rw [if_pos (by subst this; simp [show ((16777216 : UInt64) < 9223372036854775808) from by decide])]
                dsimp only; rw [ebs]
                generalize numberIn (text "bs=") obn as = uu; cases uu <;> exact wrong
              | some ibs => cases ews : numberIn (text "bs=") obn as with
                | none =>
                  rw [ews] at wI
                  have : w = 9223372036854775808 := wI
                  rw [if_pos (by subst this; simp [show ((16777216 : UInt64) < 9223372036854775808) from by decide])]
                  dsimp only; rw [ebs, ews]; exact wrong
                | some obs =>
                  rw [ebs] at bI; rw [ews] at wI
                  have bv : b.toNat = min ibs cap := bI
                  have wv : w.toNat = min obs cap := wI
                  dsimp only; rw [ebs, ews]; dsimp only
                  generalize hW : wordsOf (valueIn (text "conv=") as none) = W
                  by_cases ir : 1 ≤ ibs ∧ ibs ≤ 16777216
                  case neg =>
                    have : b.toNat = 0 ∨ 16777216 < b.toNat := by omega
                    rw [if_pos (by
                      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, gt24, zz]
                      rcases this with t | t
                      · exact .inl (.inl (.inl (.inr t)))
                      · exact .inl (.inl (.inr t)))]
                    rw [if_neg (fun q => ir ⟨q.2.2.2.2.2.1, lim ▸ q.2.2.2.2.2.2.1⟩)]; exact wrong
                  by_cases orr : 1 ≤ obs ∧ obs ≤ 16777216
                  case neg =>
                    have : w.toNat = 0 ∨ 16777216 < w.toNat := by omega
                    rw [if_pos (by
                      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, gt24, zz]
                      rcases this with t | t
                      · exact .inl (.inr t)
                      · exact .inr t)]
                    rw [if_neg (fun q => orr ⟨q.2.2.2.2.2.2.2.1, lim ▸ q.2.2.2.2.2.2.2.2.1⟩)]; exact wrong
                  have be : b.toNat = ibs := by omega
                  have we : w.toNat = obs := by omega
                  have seekv : (times se w).toNat = min (sen * obs) cap := by
                    rw [times_eq se w (by omega) (by omega), sev, we, ← min_mul sen obs, Nat.min_eq_left (show obs ≤ cap by omega)]
                  by_cases cbr : cbn ≤ 16777216
                  case neg =>
                    have : 16777216 < cb.toNat := by omega
                    rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inl (by rw [gt24]; exact this))))]
                    rw [if_neg (fun q => cbr (lim ▸ q.2.2.2.2.2.2.2.2.2.1))]; exact wrong
                  by_cases sr : sen * obs ≤ 16777216
                  case neg =>
                    have : 16777216 < (times se w).toNat := by omega
                    rw [fail _ _ _ _ (.inl (second _ _ _ _ _ (.inr (.inr (.inr (.inr (by rw [gt24]; exact this)))))))]
                    rw [if_neg (fun q => sr (lim ▸ q.2.2.2.2.2.2.2.2.2.2.1))]; exact wrong
                  have cbe : cb.toNat = cbn := by omega
                  -- the words of conv=
                  have hf : (if valueAt (len' x) x a0 (argsEnd x) 0x3d766e6f63 5 0 == 0 then 0 else flags (len' x) x (valueAt (len' x) x a0 (argsEnd x) 0x3d766e6f63 5 0) (valueAt (len' x) x a0 (argsEnd x) 0x3d766e6f63 5 0) 0 : UInt64) = W.foldl (fun f w => f ||| bitOf' w) 0 := by
                    rw [← hW]
                    generalize valueAt (len' x) x a0 (argsEnd x) 0x3d766e6f63 5 0 = v at vcv ⊢
                    cases hv : valueIn (text "conv=") as none with
                    | none => rw [hv] at vcv; have : v = 0 := vcv; subst this; rfl
                    | some a =>
                      rw [hv] at vcv; obtain ⟨v0, a00', j, s1, s2⟩ := vcv
                      have hx := s1.1
                      have le := s1.le
                      rw [if_neg (by simpa using v0)]
                      exact flags_eq a (len' x) x v j v 0 [] a00' (Seg.none hx (by have := s1.2.2.1; have := s1.2.2.2; omega)) s1 s2 (by
                        have := s1.2.2.1; have := s1.2.2.2; have r0 : 0 < v.toNat := Nat.pos_of_ne_zero fun z => v0 (UInt64.toNat_inj.1 z)
                        unfold len'; omega)
                  simp only [hf]
                  have bits := words_bits W
                  generalize implied (W.foldl (fun f w => f ||| bitOf' w) 0) = f at bits ⊢
                  obtain ⟨f1, f2, f4, f8, f64, f128, f192, f256, f3, f192b, f1536, fa, fe, fi⟩ := bits
                  have cond3 : (decide (2047 < f) || f &&& 3 == 3 || f &&& 192 == 192 || f &&& 1536 == 1536 || f &&& 192 != 0 && cb == 0) = true ↔
                      ¬ (W.all (fun v => (words'.lookup v).isSome) = true ∧ ¬ ((convOf W).lcase ∧ (convOf W).ucase) ∧ ¬ ((convOf W).block ∧ (convOf W).unblock) ∧ ¬ ((convOf W).ebcdic ∧ (convOf W).ibm) ∧ (((convOf W).block ∨ (convOf W).unblock) → cbn ≠ 0)) := by
                    have z : (cb == 0) = decide (cbn = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, zz, cbe]
                    rw [f256, f3, f192b, f1536, f192, z]
                    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                    generalize (convOf W).lcase = l
                    generalize (convOf W).ucase = u
                    generalize (convOf W).block = bl
                    generalize (convOf W).unblock = ub
                    generalize (convOf W).ebcdic = eb
                    generalize (convOf W).ibm = ib'
                    generalize W.all (fun v => (words'.lookup v).isSome) = al
                    cases al <;> cases l <;> cases u <;> cases bl <;> cases ub <;> cases eb <;> cases ib' <;> simp
                  have c1 : (!as.all known || ib == 0 || decide (16777216 < ib) || ob == 0 || decide (16777216 < ob) || b == 0 || decide (16777216 < b) || w == 0 || decide (16777216 < w)) = !as.all known := by
                    have n : ∀ r : UInt64, 1 ≤ r.toNat → r.toNat ≤ 16777216 → (r == 0) = false ∧ decide (16777216 < r) = false := by
                      intro r a b
                      refine ⟨by rw [beq_eq_false_iff_ne, ne_eq, zz]; omega, by rw [decide_eq_false_iff_not, gt24]; omega⟩
                    have a1 := n ib (by omega) (by omega)
                    have a2 := n ob (by omega) (by omega)
                    have a3 := n b (by omega) (by omega)
                    have a4 := n w (by omega) (by omega)
                    simp only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, Bool.or_false]
                  have c2 : (decide (16777216 < cb) || decide (1099511627776 < sk) || decide (1099511627776 < se) || decide (1099511627776 < co) || decide (16777216 < times se w)) = false := by
                    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt24, gt40]
                    omega
                  simp only [c1, c2, cond3, Bool.false_eq_true, if_false]
                  by_cases kn : as.all known = true
                  case neg =>
                    rw [if_pos (by simpa using kn), if_neg (fun q => kn q.1)]; exact wrong
                  rw [if_neg (by simpa using kn)]
                  by_cases good : W.all (fun v => (words'.lookup v).isSome) = true ∧ ¬ ((convOf W).lcase ∧ (convOf W).ucase) ∧ ¬ ((convOf W).block ∧ (convOf W).unblock) ∧ ¬ ((convOf W).ebcdic ∧ (convOf W).ibm) ∧ (((convOf W).block ∨ (convOf W).unblock) → cbn ≠ 0)
                  case neg =>
                    rw [if_pos good, if_neg (fun q => good q.2.2.2.2.2.2.2.2.2.2.2)]; exact wrong
                  rw [if_neg (fun q => q good)]
                  have sc : as.all known = true ∧ 1 ≤ ibn ∧ ibn ≤ limit ∧ 1 ≤ obn ∧ obn ≤ limit ∧ 1 ≤ ibs ∧ ibs ≤ limit ∧ 1 ≤ obs ∧ obs ≤ limit ∧ cbn ≤ limit ∧ sen * obs ≤ limit ∧
                      W.all (fun v => (words'.lookup v).isSome) = true ∧ ¬ ((convOf W).lcase = true ∧ (convOf W).ucase = true) ∧ ¬ ((convOf W).block = true ∧ (convOf W).unblock = true) ∧ ¬ ((convOf W).ebcdic = true ∧ (convOf W).ibm = true) ∧ (((convOf W).block = true ∨ (convOf W).unblock = true) → cbn ≠ 0) :=
                    ⟨kn, ibr.1, ibr.2, obr.1, obr.2, ir.1, ir.2, orr.1, orr.2, cbr, sr, good.1, good.2.1, good.2.2.1, good.2.2.2.1, good.2.2.2.2⟩
                  simp only [if_pos sc]
                  -- what is skipped
                  have hx := hi.1
                  have il : (len x - argsEnd x).toNat = inp.length := hi.size
                  have isz : inp.length < 4294967296 := by have := hi.2.2.1; have := hi.2.2.2; omega
                  have skipped : Seg x (if len x - argsEnd x < sk then len x else skipBytes (argsEnd x) (len x) (sk * b)) (len x) (inp.drop (skn * ibs)) := by
                    have big : skn ≤ skn * ibs := Nat.le_mul_of_pos_right _ ir.1
                    by_cases q : len x - argsEnd x < sk
                    · rw [if_pos q]; rw [lt64, il] at q
                      rw [List.drop_eq_nil_of_le (by omega)]
                      exact Seg.none hx (by have := hi.le; have := hi.2.2.2; have := hi.2.2.1; omega)
                    · rw [if_neg q]; rw [lt64, il] at q
                      have e : sk.toNat = skn := by omega
                      have m : (sk * b).toNat = skn * ibs := by
                        have : skn * ibs ≤ 4294967296 * 16777216 := Nat.mul_le_mul (by omega) ir.2
                        rw [UInt64.toNat_mul, e, be]; omega
                      have := (skipBytes_eq (sk * b) hi).2
                      rw [m] at this; exact this
                  generalize (if len x - argsEnd x < sk then len x else skipBytes (argsEnd x) (len x) (sk * b)) = i0 at skipped ⊢
                  generalize hd : inp.drop (skn * ibs) = data at skipped ⊢
                  have dl : data.length ≤ inp.length := by rw [← hd, List.length_drop]; omega
                  have o0 : fill 16777216 x (times se w) 0 [] = List.replicate (sen * obs) 0 := by
                    have e : (times se w).toNat = sen * obs := by omega
                    rw [fill_zeros _ _ _ _ (by omega), e]; rfl
                  have ze : (times se w).toNat = sen * obs := by omega
                  -- how much was read
                  have jv : (if (len x - i0) / b < co then len x - i0 else co * b).toNat = (data.take (con * ibs)).length := by
                    have n0 : (len x - i0).toNat = data.length := skipped.size
                    have q : (data.length / ibs < co.toNat) ↔ data.length < co.toNat * ibs := Nat.div_lt_iff_lt_mul ir.1
                    have cc' : (data.take (con * ibs)).length = min (co.toNat * ibs) data.length := by
                      rw [List.length_take, cov]
                      by_cases g : con ≤ cap
                      · rw [Nat.min_eq_left g]
                      · have : data.length ≤ cap * ibs := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ ir.1)
                        have : cap * ibs ≤ con * ibs := Nat.mul_le_mul_right _ (by omega)
                        rw [Nat.min_eq_right (show cap ≤ con by omega)]; omega
                    rw [cc']
                    simp only [lt64, UInt64.toNat_div, n0, be]
                    by_cases g : data.length / ibs < co.toNat
                    · rw [if_pos g, n0]; have := q.1 g; omega
                    · rw [if_neg g]
                      have : ¬ data.length < co.toNat * ibs := fun h => g (q.2 h)
                      rw [UInt64.toNat_mul, be, Nat.mod_eq_of_lt (by omega)]; omega
                  generalize (if (len x - i0) / b < co then len x - i0 else co * b) = jj at jv ⊢
                  -- how much was written
                  have written : ∀ c : List UInt8, c.length < 2 ^ 62 → (len (List.replicate (sen * obs) 0 ++ c) - times se w).toNat = c.length := by
                    intro c hc
                    have l : (len (List.replicate (sen * obs) (0 : UInt8) ++ c)).toNat = sen * obs + c.length := by
                      rw [len_nat _ (by rw [List.length_append, List.length_replicate]; omega), List.length_append, List.length_replicate]
                    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
                  rw [o0]
                  have take_all : (chunks ibs data).take co.toNat = (chunks ibs data).take con := by
                    have := (chunks_len ibs ir.1 data).1
                    by_cases q : con ≤ cap
                    · rw [show co.toNat = con by omega]
                    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
                  have eq1 : ∀ o, blocks (len' x) x i0 (len x) b co f o = o ++ ((chunks ibs data).take con).flatMap (oneBlock (convOf W) ibs) := by
                    intro o
                    have := blocks_eq (convOf W) f f1 f2 f4 f8 fa f192 b (by omega) (len' x) x i0 (len x) co data o skipped skipped.fuel
                    rw [be, take_all] at this; exact this
                  have ys : (((chunks ibs data).take con).flatMap (oneBlock (convOf W) ibs)).length < 2 ^ 33 := by
                    have := (chunks_len ibs ir.1 data).2 (convOf W) con; omega
                  have yl : (((chunks ibs data).take con).flatMap (oneBlock (convOf W) ibs)).length < 2 ^ 39 := by omega
                  simp only [eq1, List.nil_append]
                  generalize ((chunks ibs data).take con).flatMap (oneBlock (convOf W) ibs) = y at yl ys ⊢
                  have f64z : (f &&& 64 != 0) = (convOf W).block := f64
                  have none192 : (f &&& 192 == 0) = !((convOf W).block || (convOf W).unblock) := by
                    rw [← f192, bne, Bool.not_not]
                  have finish : ∀ (c : List UInt8) (t : UInt64), c.length < 2 ^ 62 → report x jj b (len (List.replicate (sen * obs) 0 ++ c) - times se w) w t (List.replicate (sen * obs) 0 ++ c) =
                      (List.replicate (sen * obs) 0 ++ c) ++ [0] ++ reportText (data.take (con * ibs)).length ibs c.length obs t.toNat ++ [0] := by
                    intro c t hc; rw [report_eq, jv, be, we, written c hc]
                  have long : ∀ (L : List (List UInt8)) (k : Nat), (∀ l ∈ L, l.length ≤ k) → (L.flatten).length ≤ L.length * k := by
                    intro L k; induction L with
                    | nil => simp
                    | cons a L ih =>
                      intro h
                      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
                      have := h a (by simp); have := ih (fun l q => h l (by simp [q])); omega
                  simp only [none192, f64z, Bool.not_eq_true', Bool.or_eq_false_iff]
                  cases bl : (convOf W).block with
                  | true =>
                    simp only [reduceCtorEq, false_and, if_false, if_true]
                    have e1 := block_eq x y yl cb (by omega) f (convOf W).out (out_eq (convOf W) f fi fe) y 1099511627776 0 0 [] (List.replicate (sen * obs) 0) (by simp) (by simp) (by omega) rfl (by simp)
                    simp only [List.take_nil, List.map_nil, List.append_nil] at e1
                    have e2 := cut_eq x y yl cb y 1099511627776 0 0 0 (by simp) (by simp) (by omega) (by simp) (by simp)
                    simp only [UInt64.toNat_zero, Nat.zero_add] at e2
                    have bl' : (blocked cb.toNat y).length < 2 ^ 62 := by
                      unfold blocked
                      rw [List.flatMap_def]
                      refine Nat.lt_of_le_of_lt (long _ cb.toNat (fun l q => ?_)) ?_
                      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 q; simp; omega
                      · rw [List.length_map]
                        have := Nat.mul_le_mul (show (linesOf [] y).length ≤ 2 ^ 34 from Nat.le_trans (lines_count y []) (by simp; omega)) (show cb.toNat ≤ 2 ^ 24 by omega)
                        omega
                    have e1' : toBlocks 1099511627776 x y 0 cb 0 f (List.replicate (sen * obs) 0) = List.replicate (sen * obs) 0 ++ (blocked cb.toNat y).map (convOf W).out := e1
                    rw [e1', finish _ _ (by rw [List.length_map]; exact bl'), e2, cbe, List.length_map]
                  | false =>
                    cases ub : (convOf W).unblock with
                    | false =>
                      simp only [reduceCtorEq, and_self, if_true, Bool.false_eq_true, if_false]
                      rw [finish y 0 (by omega)]
                      rfl
                    | true =>
                      simp only [reduceCtorEq, and_false, Bool.false_eq_true, if_false, if_true]
                      have c1' : 1 ≤ cbn := Nat.pos_of_ne_zero (good.2.2.2.2 (.inr ub))
                      have c1'' : 1 ≤ cb.toNat := by omega
                      have e1 := unblock_eq x y yl cb (by omega) y 1099511627776 0 0 0 [] (List.replicate (sen * obs) 0) (by simp) (by simp) (by omega) rfl (by simp; omega) rfl
                      simp only [trim, List.reverse_nil, List.dropWhile_nil, List.append_nil, List.nil_append] at e1
                      have ul : (unblocked cb.toNat y).length < 2 ^ 62 := by
                        unfold unblocked
                        rw [List.flatMap_def]
                        refine Nat.lt_of_le_of_lt (long _ (cb.toNat + 1) (fun l q => ?_)) ?_
                        · obtain ⟨u, m, rfl⟩ := List.mem_map.1 q
                          have u1 := chunk_size cb.toNat c1'' y u m
                          have u2 : (trim u).length ≤ u.length := by
                            unfold trim; rw [List.length_reverse]
                            exact Nat.le_trans (List.dropWhile_sublist _).length_le (by simp)
                          simp; omega
                        · rw [List.length_map]
                          have := Nat.mul_le_mul (show (chunks cb.toNat y).length ≤ 2 ^ 34 from Nat.le_trans (chunks_len cb.toNat c1'' y).1 (by omega)) (show cb.toNat + 1 ≤ 2 ^ 25 by omega)
                          omega
                      have e1' : toLines 1099511627776 x y 0 cb 0 0 (List.replicate (sen * obs) 0) = List.replicate (sen * obs) 0 ++ unblocked cb.toNat y := e1
                      rw [e1', finish _ _ ul, cbe]
                      rfl
