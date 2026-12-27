/- TRIAL: a kernel-friendly form of nano's front-end check of a text (`ExprSpec.emitXs src = .ok table`).
`emitXs` is used as it is; its stages are checked one by one, each against its result written out (`reads_of`).  Two stages are too slow for the
kernel as written, and are replaced by functions proved equal to them for EVERY text:
* the layout scan `LaySpec.layOk` looks bytes up by index in a list (quadratic).  Here the text is one big number `N` (byte `i` is
  `(N >>> (8 i)) % 256`, which the kernel computes natively) and the scan is a step function that runs in chunks (`lay_ok`).
* the lexer runs in chunks (`lex_ok`).
The step function `stp` is `LaySpec.go`'s body without its recursion (same rules, same order).  Nothing here is trusted: all are theorems. -/
import Nano.Expr.ExprSpec
namespace TextFast
open LaySpec

/-! ## the text as a number -/
def num : List UInt8 → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * num r

def byt (N i : Nat) : Nat := (N >>> (8 * i)) % 256

theorem byt_num : ∀ (x : List UInt8) (i : Nat), byt (num x) i = byte x i
  | [], i => by simp [byt, num, byte]
  | b :: r, 0 => by
    have := b.toNat_lt
    simp only [byt, num, byte, Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]; omega
  | b :: r, i + 1 => by
    have h := byt_num r i
    have hb := b.toNat_lt
    have e : (b.toNat + 256 * num r) >>> (8 * (i + 1)) = num r >>> (8 * i) := by
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow]; omega
    simp only [byt, num, byte, List.getD_cons_succ] at h ⊢
    rw [e, h]

def isWn (b : Nat) : Bool := (Nat.ble 65 b && Nat.ble b 90) || (Nat.ble 97 b && Nat.ble b 122) || Nat.beq b 95 || Nat.beq b 39 || (Nat.ble 48 b && Nat.ble b 57)

theorem isWn_eq (b : UInt8) : isWn b.toNat = LexSpec.isW b := by
  have h : ∀ n : Nat, n < 256 → isWn n = LexSpec.isW (UInt8.ofNat n) := by decide +kernel
  have := h b.toNat b.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-! ## the scan: `LaySpec`'s functions on the number (`N`: the text, `L`: its length) -/
open LexSpec (DEF PRIV END NS SEC)

/-- `(x.drop i).take n` -/
def sl (N L : Nat) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => if i < L then UInt8.ofNat (byt N i) :: sl N L (i + 1) n else []

def wordEndN (N L : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < L then (if isWn (byt N i) then wordEndN N L f (i + 1) else i) else i

def findBN (N L : Nat) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | f + 1, i, b => if i < L then (if byt N i == b then i else findBN N L f (i + 1) b) else i

def blkN (N L : Nat) : Nat → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, i, _, c, nl => (i, c, nl)
  | f + 1, i, d, c, nl =>
    if i < L then
      if byt N i == 45 then
        if byt N (i + 1) == 47 then (if d == 0 then (i + 2, c + 2, nl) else blkN N L f (i + 2) (d - 1) (c + 2) nl)
        else blkN N L f (i + 1) d (c + 1) nl
      else if byt N i == 47 then
        if byt N (i + 1) == 45 then blkN N L f (i + 2) (d + 1) (c + 2) nl else blkN N L f (i + 1) d (c + 1) nl
      else if byt N i == 10 then blkN N L f (i + 1) d 0 true
      else blkN N L f (i + 1) d (c + cw (byt N i)) nl
    else (i, c, nl)

def preN (N L : Nat) : Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, i, c, nl => (i, c, nl)
  | f + 1, i, c, nl =>
    if i < L then
      if byt N i == 32 then preN N L f (i + 1) (c + 1) nl
      else if byt N i == 13 then preN N L f (i + 1) (c + 1) nl
      else if byt N i == 10 then preN N L f (i + 1) 0 true
      else if byt N i == 45 then (if byt N (i + 1) == 45 then preN N L f (findBN N L L (i + 2) 10) c nl else (i, c, nl))
      else if byt N i == 47 then
        if byt N (i + 1) == 45 then
          if byt N (i + 2) == 45 then (i, c, nl)
          else if byt N (i + 2) == 33 then (i, c, nl)
          else
            let r := blkN N L L (i + 2) 0 (c + 2) nl
            preN N L f r.1 r.2.1 r.2.2
        else (i, c, nl)
      else (i, c, nl)
    else (i, c, nl)

def wordNlN (N L : Nat) (i j : Nat) : Nat :=
  let w := sl N L i (j - i)
  if w = DEF ∨ w = PRIV then 0
  else if w = END ∨ w = NS ∨ w = SEC then 0
  else if w = [109, 97, 116, 99, 104] then 1
  else if w = [108, 101, 116] then 1
  else if w = [104, 97, 118, 101] then 1
  else if w = [105, 102] then 1
  else if w = [116, 104, 101, 110] ∨ w = [101, 108, 115, 101] ∨ w = [119, 105, 116, 104] then 0
  else 2

def nlWN (N L : Nat) (i j : Nat) (s : St) : Option (List Pos) :=
  if wordNlN N L i j == 0 then none else nlR s (wordNlN N L i j == 1)

def nlSN (N L : Nat) (i j : Nat) (s : St) : St :=
  match nlWN N L i j s with
  | some r => { s with ps := r, pk := 0 }
  | none => s

def wordN (N L : Nat) (i j : Nat) (s : St) : St :=
  let w := sl N L i (j - i)
  let c := s.col + (j - i)
  if w = DEF ∨ w = PRIV then hdrTok s c
  else if s.bol ∧ (w = END ∨ w = NS ∨ w = SEC) then scopeTok s c
  else if w = [109, 97, 116, 99, 104] then { tok s false false c with ps := (s.depth, 0, 0) :: s.ps }
  else if w = [108, 101, 116] then { tok s false false c with ps := (s.depth, 2, s.col) :: s.ps }
  else if w = [104, 97, 118, 101] then { tok s false false c with ps := (s.depth, 2, s.col) :: s.ps }
  else if w = [105, 102] ∨ w = [116, 104, 101, 110] ∨ w = [101, 108, 115, 101] ∨ w = [119, 105, 116, 104] then
    tok s false false c
  else tok s true true c

/-- one token (or blank) at `i`: `LaySpec.go`'s body, with the next position and state in place of the recursive call -/
def stp (N L : Nat) (i : Nat) (s : St) : Nat × St :=
  let c := byt N i
  if c == 10 then ((i + 1), { s with col := 0, bol := true, adj := false })
  else if c == 32 then ((i + 1), { s with col := s.col + 1, adj := false })
  else if c == 13 then ((i + 1), { s with col := s.col + 1, adj := false })
  else if c == 45 then
    if byt N (i + 1) == 45 then ((findBN N L L (i + 2) 10), { s with adj := false })
    else ((i + 1), (opTok s 0 (s.col + 1)))
  else if c == 47 then
    if byt N (i + 1) == 45 then
      if byt N (i + 2) == 45 then
        -- a doc comment: a declaration modifier; Lean's whitespace skip, then its body
        let p := preN N L L (i + 3) (s.col + 3) false
        let r := blkN N L L p.1 0 p.2.1 p.2.2
        (r.1, (hdrTok s r.2.1))
      else if byt N (i + 2) == 33 then
        -- a module doc: trivia
        let p := preN N L L (i + 3) (s.col + 3) false
        let r := blkN N L L p.1 0 p.2.1 p.2.2
        (r.1, { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false })
      else
        let r := blkN N L L (i + 2) 0 (s.col + 2) false
        (r.1, { s with col := r.2.1, bol := r.2.2 || s.bol, adj := false })
    else ((i + 1), (opTok s 0 (s.col + 1)))
  else if c == 124 then
    if byt N (i + 1) == 124 then
      (if byt N (i + 2) == 124 then ((i + 3), (opTok s 0 (s.col + 3))) else ((i + 2), (opTok s 0 (s.col + 2))))
    else if byt N (i + 1) == 62 then ((i + 2), (opTok s 0 (s.col + 2)))
    else ((i + 1), (bar s))
  else if c == 60 then
    if byt N (i + 1) == 60 then
      (if byt N (i + 2) == 60 then ((i + 3), (opTok s 0 (s.col + 3))) else ((i + 1), (opTok s 0 (s.col + 1))))
    else if byt N (i + 1) == 124 then ((i + 2), (opTok s 0 (s.col + 2)))
    else ((i + 1), (opTok s 0 (s.col + 1)))
  else if c == 64 then
    if byt N (i + 1) == 91 then
      -- an attribute `@[ … ]` (to its `]`, `LexSpec.attrEnd`): a declaration modifier
      let j := findBN N L L (i + 2) 93
      ((j + 1), (hdrTok s (s.col + (j + 1 - i))))
    else ((i + 1), (opTok s 0 (s.col + 1)))
  else if c == 40 then
    (((i + 1), { tok (nl s false) true false (s.col + 1) with depth := s.depth + 1 }))
  else if c == 41 then
    ((i + 1), { tok s false true (s.col + 1) with depth := s.depth - 1, ps := popTo s.depth s.ps })
  else if c == 91 then (((i + 1), (tok (nl s false) true false (s.col + 1))))
  else if c == 93 then ((i + 1), (tok s false true (s.col + 1)))
  else if c == 59 then
    ((i + 1), { tok s false false (s.col + 1) with
      ps := (popLet s.depth s.ps).getD s.ps, ok := (tok s false false (s.col + 1)).ok && (popLet s.depth s.ps).isSome })
  else if c == 61 then
    (if byt N (i + 1) == 62 then ((i + 2), (opTok s 2 (s.col + 2))) else ((i + 1), (opTok s 0 (s.col + 1))))
  else if isWn (byt N i) then
    let j := wordEndN N L L i
    ((j, (wordN N L i j (nlSN N L i j s))))
  else ((i + 1), (opTok s 0 (s.col + cw c)))

/-- `k` steps -/
def run (N L : Nat) : Nat → Nat × St → Nat × St
  | 0, p => p
  | k + 1, p => run N L k (if p.1 < L then stp N L p.1 p.2 else p)

def fin (L : Nat) (p : Nat × St) : Bool := if p.1 < L then false else p.2.ok

def s0 : Nat × St := (0, ⟨0, true, 0, false, false, 0, 0, [], true⟩)

/-! ## the two scans agree, for every text -/
section
variable (x : List UInt8)

theorem sl_eq : ∀ (n i : Nat), sl (num x) x.length i n = (x.drop i).take n
  | 0, i => by simp [sl]
  | n + 1, i => by
    unfold sl; split
    · rename_i h
      rw [sl_eq n (i + 1), byt_num, List.drop_eq_getElem_cons h, List.take_succ_cons]
      simp [byte, List.getElem?_eq_getElem h]
    · rename_i h; rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem isW_eq' (i : Nat) : isWn (byte x i) = LexSpec.isW (x.getD i 0) := isWn_eq _
theorem isW_eq (i : Nat) : isWn (byt (num x) i) = LexSpec.isW (x.getD i 0) := by rw [byt_num]; exact isWn_eq _

theorem wordEnd_eq : ∀ (f i : Nat), wordEndN (num x) x.length f i = wordEnd f x i
  | 0, i => rfl
  | f + 1, i => by simp only [wordEndN, wordEnd, isW_eq, wordEnd_eq f]

theorem findB_eq : ∀ (f i b : Nat), findBN (num x) x.length f i b = findB f x i b
  | 0, i, _ => rfl
  | f + 1, i, b => by simp only [findBN, findB, byt_num, findB_eq f]

theorem blk_eq : ∀ (f i d c : Nat) (nl : Bool), blkN (num x) x.length f i d c nl = blk f x i d c nl
  | 0, _, _, _, _ => rfl
  | f + 1, i, d, c, nl => by simp only [blkN, blk, byt_num, blk_eq f]

theorem pre_eq : ∀ (f i c : Nat) (nl : Bool), preN (num x) x.length f i c nl = pre f x i c nl
  | 0, _, _, _ => rfl
  | f + 1, i, c, nl => by simp only [preN, pre, byt_num, pre_eq f, findB_eq, blk_eq]

theorem wordNl_eq (i j : Nat) : wordNlN (num x) x.length i j = wordNl x i j := by simp only [wordNlN, wordNl, sl_eq]
theorem nlS_eq (i j : Nat) (s : St) : nlSN (num x) x.length i j s = nlS x i j s := by simp only [nlSN, nlWN, nlS, nlW, wordNl_eq]; rfl
theorem word_eq (i j : Nat) (s : St) : wordN (num x) x.length i j s = word x i j s := by simp only [wordN, word, sl_eq]

theorem con_fst (b : Bool) (i : Nat) (r : Bool × List Nat) : (con b i r).1 = r.1 := by unfold con; split <;> rfl

theorem go_run : ∀ (f i : Nat) (s : St), (go f x i s).1 = fin x.length (run (num x) x.length f (i, s))
  | 0, i, s => by simp only [go, run, fin]; by_cases h : i < x.length <;> simp [h]
  | f + 1, i, s => by
    obtain ⟨g, hg⟩ : ∃ g : Nat × St → Bool, ∀ p, fin x.length (run (num x) x.length f p) = g p := ⟨_, fun _ => rfl⟩
    have ih : ∀ j t, (go f x j t).1 = g (j, t) := fun j t => (go_run f j t).trans (hg _)
    simp only [run]; rw [hg]
    by_cases h : i < x.length
    · simp only [go, ite_eq_left h, stp, byt_num, isW_eq', findB_eq, blk_eq, pre_eq, wordEnd_eq, nlS_eq, word_eq, apply_ite Prod.fst, apply_ite g, con_fst, ih]
    · simp only [ite_eq_right h]; rw [← ih]
      cases f <;> simp [go, h]
end

theorem run_add (N L : Nat) : ∀ (a b : Nat) (p : Nat × St), run N L (a + b) p = run N L b (run N L a p)
  | 0, b, p => by rw [Nat.zero_add]; rfl
  | a + 1, b, p => by rw [Nat.succ_add]; simp only [run]; exact run_add N L a b _

theorem run_step {N L a b c : Nat} {p q r : Nat × St} (h : run N L a p = q) (h' : run N L b q = r) (hc : a + b = c) : run N L c p = r := by
  subst hc; rw [run_add, h, h']

/-- **the layout check from its last state** -/
theorem lay_ok {x : List UInt8} {N L : Nat} {p : Nat × St} (hN : num x = N) (hL : x.length = L) (h : run N L L s0 = p)
    (hp : fin L p = true) : layOk x = true := by
  subst hN hL; unfold layOk; rw [go_run]; exact h ▸ hp

/-! ## the lexer in chunks -/
open ParSpec (lexAcc lexAll)

/-- `k` lexer steps: the words and the rest of the text -/
def lexK : Nat → List UInt8 → Option (List UInt64 × List UInt8)
  | 0, l => some ([], l)
  | _ + 1, [] => some ([], [])
  | k + 1, c :: l => (LexSpec.step (c :: l)).bind fun p => (lexK k p.2).map fun q => (p.1 ++ q.1, q.2)

/-- the text `l` lexes to `w` within `f` steps -/
def Lx (f : Nat) (l : List UInt8) (w : List UInt64) : Prop := ∀ acc, lexAcc f l acc = some (acc.reverse ++ w)

theorem lx_nil (f : Nat) : Lx f [] [] := fun acc => by simp [lexAcc]

theorem lx_chunk : ∀ {k f : Nat} {l r : List UInt8} {e w : List UInt64}, lexK k l = some (e, r) → Lx f r w → Lx (k + f) l (e ++ w)
  | 0, f, l, r, e, w, h, H => by
    simp only [lexK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rw [Nat.zero_add]; exact H
  | k + 1, f, [], r, e, w, h, H => by
    simp only [lexK, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have : w = [] := by have := H []; simpa [lexAcc, eq_comm] using this
    subst this; exact lx_nil _
  | k + 1, f, c :: l, r, e, w, h, H => by
    simp only [lexK, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨e1, r1⟩, hs, ⟨e2, r2⟩, hk, h1, h2⟩ := h
    simp only at hk h1 h2; subst h1 h2
    have ih := lx_chunk hk H
    intro acc
    rw [show k + 1 + f = (k + f) + 1 by omega]
    simp only [lexAcc, hs, Option.bind_some]
    rw [ih]; simp

theorem lexAcc_mono : ∀ {f : Nat} {l : List UInt8} {acc out : List UInt64} (d : Nat), lexAcc f l acc = some out → lexAcc (f + d) l acc = some out
  | f, [], acc, out, d, h => by simp only [lexAcc] at h ⊢; exact h
  | 0, c :: l, acc, out, d, h => by simp [lexAcc] at h
  | f + 1, c :: l, acc, out, d, h => by
    rw [show f + 1 + d = (f + d) + 1 by omega]
    simp only [lexAcc, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p, hs, hp⟩ := h; exact ⟨p, hs, lexAcc_mono d hp⟩

/-- a chunk as the tool states it: `w` is `e ++ w'` written out -/
theorem lx_step {k f g : Nat} {l r : List UInt8} {e w' w : List UInt64} (H : Lx f r w') (h : lexK k l = some (e, r)) (hw : e ++ w' = w)
    (hg : k + f = g) : Lx g l w := by subst hw hg; exact lx_chunk h H

/-- **the lexer from its chunks** -/
theorem lex_ok {f : Nat} {x : List UInt8} {w : List UInt64} (H : Lx f x w) (hf : Nat.ble f (x.length + 1) = true) : lexAll (x.length + 1) x = some w := by
  have h := lexAcc_mono (x.length + 1 - f) (H [])
  rw [show f + (x.length + 1 - f) = x.length + 1 by have := Nat.le_of_ble_eq_true hf; omega] at h
  exact h

/-! ## `emitXs` from its stages -/
open ExprSpec ParSpec
theorem reads_of {src : List UInt8} {w ts : List UInt64} {k : List Tok} {ds : List DefI} {as : List DefA} {o : List (String × X × X)}
    (hx : lexAll (src.length + 1) src = some w) (hb : LexSpec.bal w = true) (hd : DsSpec.ds w = some ts) (ht : tokens ts = some k)
    (hp : pDefs (8 * k.length + 8) (k.length + 1) [] k = some (ds, as))
    (hm : (match ds.getLast? with | some d => isMain d | none => false) = true) (hn : NumSpec.numOkP as = true)
    (he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets k, sideNils k) = some o)
    (hs : (Nat.beq (o.map (·.1)).eraseDups.length (o.map (·.1)).length && !(o.map (·.1)).any reserved) = true) (hf : namesB o = true)
    (hg : ((ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls)) = true)
    (ha : (o.all fun e => ddAllB e.2.2) = true) (hl : LaySpec.layOk src = true) : emitXs src = .ok o := by
  have hx' : lexN src = some w := by unfold lexN; rw [hx, Option.bind_some, hb]; rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  have h1 := Nat.eq_of_beq_eq_true hs.1
  unfold emitXs
  simp only [hx', hd, ht, hp, hn, he, hf, hg, ha, hl, h1, hs.2, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, Bool.not_true, ite_false, ite_true]
  refine (ite_eq_left ?_).trans rfl; exact hm
end TextFast
