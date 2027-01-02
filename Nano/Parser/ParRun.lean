/- Nano/Parser/ParRun: LAYER 2 of the parser proof (Testing/notes/archive/NANO_V2_PARINV_DESIGN.md): Par1's task machine with ABSTRACT data.
`Frame` has one constructor per task code of Par1's dispatcher `C.v96` (code in the comment), carrying exactly the task's `a`/`b` data
(names instead of token positions, `Sh` instead of shape codes, `Callee` instead of `j` / `ly%cap + prim`).  `stepF f st` = the handler of `f`:
`some (k, st')` where `k` = the tasks it pushes, TOP FIRST (the machine pushes `k.reverse`), `none` = the machine fails (status 0).
Abstract state `St` ↔ machine cells: toks ↔ cursor h3, nx h11, binds (table d9, machine order: row i = index i) h4, defs / cur (table d7) h12,
vals (operand stack d3, TOP FIRST) h8, arena (d5, creation order) h9, ty h25, stash h29, arm h30, sslot h32, out = the emitted words, acc = status 2.
No capacities (the machine only fails more often), except the WIDTH CAP (= Par1's): a pair shape (mkPair, tyPair) of width ≥ 2^20
and a slot allocation (letSemi, letPairSemi, assign, stateTy) reaching 2^20 fail; `.defEnd` re-checks nslots, result width < 2^20
(= ParSpec.pDef).  `ParRunSmall`: every reachable state has nx, npw and all shapes < 2^20, so Par1's 64-bit cells never wrap.  Reads of the machine that are only meaningful under an invariant (operand stack deep
enough, `ty` set, …) are `none` here; `WF` (ParRunWF) states the invariant that makes them `some`. -/
import Nano.Parser.ParSpec
import Nano.Parser.ShOrd
namespace ParRun
open ParSpec

/-- an arena node as Par1 stores it (d5 + 8 u): +0 tag, +1 a, +2 b, +3 shape code (`none` = code 0: a plain number, whose type is open; also the CONTINUE state tuple),
+4 pending bit, +5/+6/+7 first child / child count / next sibling = `kids` -/
inductive RN
  | mk (tag a b : Nat) (sh : Option Sh) (pend : Bool) (kids : List RN)

namespace RN
def tag : RN → Nat | mk t .. => t
def a : RN → Nat | mk _ a .. => a
def b : RN → Nat | mk _ _ b .. => b
def sh : RN → Option Sh | mk _ _ _ s .. => s
def pend : RN → Bool | mk _ _ _ _ p _ => p
def kids : RN → List RN | mk _ _ _ _ _ k => k
/-- the INPUT LOCAL as the machine sees it (`v205`/`v209`: tag 2, payload CELL b mod 2^64 = 0) -/
def isInp (n : RN) : Bool := n.tag == 2 && n.b % 2 ^ 64 == 0
end RN

@[simp] theorem RN.sh_mk (t a b : Nat) (s : Option Sh) (p : Bool) (k : List RN) : (RN.mk t a b s p k).sh = s := rfl

/-- binding row (d9 + 4 i): name, slot, shape code (`none` = 0: a loop's counter in the step clause, a Nat; also a binder whose type is not parsed yet), input flag -/
structure Bd where
  name : List Nat
  slot : Nat
  sh : Option Sh
  inp : Bool

/-- def row (d7 + 8 j): +0 name, +1 npw, +2 non-input parameter count, +3 result code, +4 loop flag, +5.. parameter codes (+6 = their count) -/
structure DefR where
  name : List Nat
  npw : Nat
  nni : Nat
  res : Option Sh
  /-- 0: no counter; otherwise the counter's place among the parameters in the source, plus 1 -/
  kd : Nat
  /-- the parameter codes; a loop's counter is always the first -/
  params : List Sh
  /-- the def's first List is a list that the program built, not the input (`v303`: its `def` is the token 21) -/
  ni : Bool

def DefR.fresh (x : List Nat) (u : Bool) : DefR := { name := x, npw := 0, nni := 0, res := none, kd := 0, params := [], ni := u }

/-- the `a` of call tasks: a def row `j` (< ly%cap) or a prim `p` (encoded `ly%cap + p`) -/
inductive Callee | df (j : Nat) | pr (p : Nat)
  deriving DecidableEq

inductive Frame
  | expr (minp md : Nat)                     -- 1  (a = minp, b = mode: 0 not tail, 1 tail, 2 operand (no if/let))
  | binLoop (minp : Nat)                     -- 2
  | prim (md : Nat)                          -- 3  primary (b = mode)
  | rparen                                   -- 4  expect `)`
  | mkBin (op : Nat)                         -- 5
  | ifCmp (tl : Bool)                        -- 6
  | ifThen (cmp : Nat) (tl : Bool)           -- 7
  | ifElse                                   -- 8
  | mkIte (cmp : Nat)                        -- 9
  | letSemi (x : List Nat) (tl : Bool)       -- 11
  | letEnd (slot depth : Nat)                -- 12
  | parenClose                               -- 40
  | letStart (tl : Bool)                     -- 41
  | mkPair                                   -- 42
  | argAtom                                  -- 43
  | args (c : Callee) (k : Nat)              -- 44
  | mkCallN (c : Callee) (depth : Nat)       -- 45
  | selfArgs (nt : Bool)                     -- 46 (a = 1: G5 non-tail self-call)
  | argCheck (c : Callee) (k : Nat)          -- 47
  | mkCall (c : Callee) (n : Nat)            -- 48
  | letPairX (tl : Bool)                     -- 50
  | letPairY (x : List Nat) (tl : Bool)      -- 51
  | stash (x : List Nat)                     -- 52
  | letPairSemi (y : List Nat) (tl : Bool)   -- 53
  | mkCont (f k : Nat)                       -- 54
  | argName                                  -- 55
  | cntArg                                   -- 56 the counter in a self-call
  | defs                                     -- 60
  | tyAtom                                   -- 61
  | tyCross                                  -- 62
  | tyPair (l : Sh)                          -- 63
  | binders                                  -- 66
  | group (start : Nat)                      -- 67
  | assign (i sz : Nat)                      -- 68 (b = number of names in the binder group)
  | plainBody                                -- 70
  | afterColon                               -- 73
  | stateTy                                  -- 74
  | armsStart                                -- 75
  | armBind (step : Bool) (i : Nat)          -- 76
  | zeroDone                                 -- 77
  | armCnt (step : Bool) (i : Nat)           -- 78 the counter's pattern; `i` = the next state
  | mkLoop                                   -- 79
  | defEnd                                   -- 80
  | flat (n : RN)                            -- 81
  | flatL (ns : List RN)                     -- 82 (a = first node, b = ns.length)
  | defClose                                 -- 83
  | tupRest                                  -- 90

/-- the frames that may stand above `assign` (a binder group's type) -/
def Frame.isTy : Frame → Bool
  | .tyAtom | .tyCross | .tyPair _ | .rparen => true
  | _ => false

/-- the flatten frames (`flat`, `flatL`) -/
def Frame.isFlat : Frame → Bool
  | .flat _ => true
  | .flatL _ => true
  | _ => false

/-- the task code of a frame (the `c` cell) -/
def Frame.code : Frame → Nat
  | .expr .. => 1 | .binLoop _ => 2 | .prim _ => 3 | .rparen => 4 | .mkBin _ => 5 | .ifCmp _ => 6 | .ifThen .. => 7 | .ifElse => 8
  | .mkIte _ => 9 | .letSemi .. => 11 | .letEnd .. => 12 | .parenClose => 40 | .letStart _ => 41 | .mkPair => 42 | .argAtom => 43
  | .args .. => 44 | .mkCallN .. => 45 | .selfArgs _ => 46 | .argCheck .. => 47 | .mkCall .. => 48 | .letPairX _ => 50
  | .letPairY .. => 51 | .stash _ => 52 | .letPairSemi .. => 53 | .mkCont .. => 54 | .argName => 55 | .cntArg => 56 | .defs => 60 | .tyAtom => 61
  | .tyCross => 62 | .tyPair _ => 63 | .binders => 66 | .group _ => 67 | .assign .. => 68 | .plainBody => 70 | .afterColon => 73
  | .stateTy => 74 | .armsStart => 75 | .armBind .. => 76 | .zeroDone => 77 | .armCnt .. => 78 | .mkLoop => 79 | .defEnd => 80 | .flat _ => 81
  | .flatL _ => 82 | .defClose => 83 | .tupRest => 90

structure St where
  toks : List Tok
  nx : Nat
  binds : List Bd
  defs : List DefR
  cur : DefR
  vals : List RN
  arena : List RN
  ty : Option Sh
  stash : Option (List Nat)
  arm : Bool
  sslot : Nat
  out : List UInt64
  acc : Bool
  /-- the whole token list (constant; `toks` is a suffix of it) -/
  all : List Tok

def init (toks : List Tok) : St :=
  { toks, nx := 0, binds := [], defs := [], cur := DefR.fresh [] false, vals := [], arena := [], ty := none, stash := none, arm := false,
    sslot := 0, out := [2], acc := false, all := toks }

/-! ## helpers (machine subroutines) -/
/-- `v9`: width of a shape code (code 0 counts 1) -/
def cw : Option Sh → Nat | some s => s.width | none => 1

/-- `v7`: the innermost (last) binding with this name -/
def findB (bs : List Bd) (x : List Nat) : Option Bd := bs.reverse.find? fun b => b.name == x

theorem findB_mem {bs : List Bd} {x bd} (h : findB bs x = some bd) : bd ∈ bs := by
  unfold findB at h; exact List.mem_reverse.mp (List.mem_of_find?_eq_some h)

/-- `v8`: the index of the last def row with this name among `ds` -/
def findD (ds : List DefR) (x : List Nat) : Option Nat :=
  (ds.reverse.findIdx? fun d => d.name == x).map fun i => ds.length - 1 - i

theorem findD_lt {l : List DefR} {x j} (h : findD l x = some j) : j < l.length := by
  unfold findD at h
  cases h' : (l.reverse.findIdx? fun d => d.name == x) with
  | none => simp [h'] at h
  | some i => simp [h'] at h; have := List.findIdx?_eq_some_iff_findIdx_eq.mp h'; simp at this; omega

/-- B's def lookup on a list extended by one row -/
theorem findD_snoc (l : List DefR) (d : DefR) (x : List Nat) :
    findD (l ++ [d]) x = if d.name = x then some l.length else findD l x := by
  unfold findD
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [List.findIdx?_cons]
  by_cases hd : d.name = x
  · simp [hd]
  · simp only [hd, beq_iff_eq, ite_false, Option.map_map]
    simp only [List.length_append, List.length_singleton]
    cases hf : List.findIdx? (fun d => d.name == x) l.reverse with
    | none => simp
    | some i =>
      have := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      simp at this ⊢; omega

/-- the row table as `v104` sees it: finished rows and the current one (index `defs.length`) -/
def rows (st : St) : List DefR := st.defs ++ [st.cur]

/-- `v91` / `v92` / `v90`: prim arity, result code, parameter code -/
def primAr (p : Nat) : Nat := if p = 5 then 0 else if p = 8 then 3 else if p = 2 ∨ p = 4 ∨ p = 7 ∨ p = 9 ∨ p = 15 then 2 else 1
def primRes (p : Nat) : Sh := if p = 1 then .nt else if p = 4 then .ls else if p = 5 ∨ p = 8 ∨ p = 9 then .bf else .uw
def primPar (p j : Nat) : Sh := if j = 0 then (if p < 5 then .ls else if p < 10 then .bf else if p = 15 then .ls else .any) else if p = 15 then .any else .uw

def arity (st : St) : Callee → Nat
  | .df j => ((rows st)[j]?.map fun d => d.params.length).getD 0
  | .pr p => primAr p
def parCode (st : St) : Callee → Nat → Option Sh
  | .df j, i => (rows st)[j]?.bind fun d => d.params[i]?
  | .pr p, i => some (primPar p i)

/-- `v5`: a node from the top `n` operands (first child = deepest), appended to the arena and pushed -/
def mkNode (st : St) (tag a b : Nat) (sh : Option Sh) (pend : Bool) (n : Nat) : Option St :=
  if n ≤ st.vals.length then
    let nd := RN.mk tag a b sh pend (st.vals.take n).reverse
    some { st with vals := nd :: st.vals.drop n, arena := st.arena ++ [nd] }
  else none

/-- `v301`: `rd` (2), `len` (3), `len'` (1) of a list that the program built, from the top `n` operands -/
def bltNode (st : St) (p n : Nat) : Option St :=
  if p = 2 then
    (mkNode st 9 7 0 (some .uw) false n).bind fun st =>
    (mkNode st 1 255 0 none false 0).bind fun st =>
    (mkNode st 6 1 0 (some .uw) false 1).bind fun st => mkNode st 3 4 0 (some .uw) false 2
  else
    (mkNode st 9 6 0 (some .uw) false n).bind fun st =>
    (mkNode st 6 1 0 (some .uw) false 1).bind fun st => if p = 1 then mkNode st 6 1 0 (some .nt) false 1 else some st

/-- what every node made here keeps, `bltNode` keeps -/
theorem bltNode_ind {P : St → Prop} {st st' : St} {p n : Nat} (h : bltNode st p n = some st')
    (hm : ∀ (s : St) (t a b : Nat) (sh : Option Sh) (k : Nat) (s' : St), (t = 1 ∧ k = 0) ∨ (t = 3 ∧ k = 2) ∨ t = 6 ∨ (t = 9 ∧ 4 ≤ a) →
      mkNode s t a b sh false k = some s' → P s → P s') (hi : P st) : P st' := by
  unfold bltNode at h
  split at h
  · obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, a2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s3, a3, h⟩ := Option.bind_eq_some_iff.mp h
    exact hm _ _ _ _ _ _ _ (by simp) h (hm _ _ _ _ _ _ _ (by simp) a3 (hm _ _ _ _ _ _ _ (by simp) a2 (hm _ _ _ _ _ _ _ (by simp) a1 hi)))
  · obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, a2, h⟩ := Option.bind_eq_some_iff.mp h
    have q := hm _ _ _ _ _ _ _ (by simp) a2 (hm _ _ _ _ _ _ _ (by simp) a1 hi)
    split at h
    · exact hm _ _ _ _ _ _ _ (by simp) h q
    · cases h; exact q

/-- the nodes of `bltNode`, in the order they are made; the last one is the result -/
def bltAr (p : Nat) (kids : List RN) : List RN :=
  if p = 2 then
    let a := RN.mk 9 7 0 (some .uw) false kids; let c := RN.mk 1 255 0 none false []; let q := RN.mk 6 1 0 (some .uw) false [c]
    [a, c, q, RN.mk 3 4 0 (some .uw) false [a, q]]
  else
    let a := RN.mk 9 6 0 (some .uw) false kids; let q := RN.mk 6 1 0 (some .uw) false [a]
    if p = 1 then [a, q, RN.mk 6 1 0 (some .nt) false [q]] else [a, q]
def bltRN (p : Nat) (kids : List RN) : RN :=
  if p = 2 then .mk 3 4 0 (some .uw) false [.mk 9 7 0 (some .uw) false kids, .mk 6 1 0 (some .uw) false [.mk 1 255 0 none false []]]
  else if p = 1 then .mk 6 1 0 (some .nt) false [.mk 6 1 0 (some .uw) false [.mk 9 6 0 (some .uw) false kids]]
  else .mk 6 1 0 (some .uw) false [.mk 9 6 0 (some .uw) false kids]
/-- `rd`, `len`, `len'` with a first argument that is not the input -/
def isBlt (p : Nat) (kids : List RN) : Prop := (p = 1 ∨ p = 2 ∨ p = 3) ∧ (kids.head?.any fun v => !v.isInp) = true
instance (p kids) : Decidable (isBlt p kids) := by unfold isBlt; infer_instance
theorem bltNode_inv {st st' : St} {p n : Nat} (h : bltNode st p n = some st') :
    n ≤ st.vals.length ∧ st' = { st with vals := bltRN p (st.vals.take n).reverse :: st.vals.drop n, arena := st.arena ++ bltAr p (st.vals.take n).reverse } := by
  unfold bltNode at h
  by_cases hn : n ≤ st.vals.length
  case neg => split at h <;> simp [mkNode, hn] at h
  refine ⟨hn, ?_⟩
  split at h
  · rename_i e; simp [mkNode, hn] at h; rw [← h]; simp [bltRN, bltAr, e]
  · rename_i e
    split at h
    · rename_i e1; simp [mkNode, hn] at h; rw [← h]; simp [bltRN, bltAr, e1]
    · rename_i e1; simp [mkNode, hn] at h; rw [← h]; simp [bltRN, bltAr, e, e1]

/-- the shape of a UInt64 operand -/
def isUS (s : Option Sh) : Bool := s = none || s = some .uw || s = some .big || s = some .huge
/-- the shape code of a plain number -/
def numS (v : Nat) : Option Sh := if v < 256 then none else if v < 4294967296 then some .big else some .huge
/-- the shape of a tuple's field, of a `let`'s variable: a plain number is a UInt64, a Nat -/
def uwS : Option Sh → Sh | none => .uw | some .big => .uw | some .huge => .uw | some s => s
def ntS : Option Sh → Sh | none => .nt | some .big => .nt | some .huge => .nt | some s => s

/-- a leaf node -/
def leaf (st : St) (tag a b : Nat) (sh : Option Sh) : St :=
  let nd := RN.mk tag a b sh false []
  { st with vals := nd :: st.vals, arena := st.arena ++ [nd] }

/-- `v221`: `&&& k` around the last node -/
def andNode (st : St) (k : Nat) (w : Sh) : Option St := mkNode (leaf st 1 k 0 none) 3 4 0 (some w) false 2
/-- the largest shift amount and the largest value of a byte (`.b8`) or a `UInt32` -/
def shM (w : Sh) : Nat := if w = .b8 then 7 else 31
def cutM (w : Sh) : Nat := if w = .b8 then 255 else 4294967295
/-- `v222`: an operator on two bytes or two `UInt32` -/
def byteNode (st : St) (op : Nat) (w : Sh) : Option St :=
  (if op = 6 ∨ op = 7 then andNode st (shM w) w else some st).bind fun st => (mkNode st 3 op 0 (some w) false 2).bind fun st =>
  if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then andNode st (cutM w) w else some st
/-- `v400`: an operator on two Nats -/
def natNode (st : St) (op : Nat) : Option St :=
  if op = 1 ∨ op = 2 ∨ op = 3 then mkNode st 9 (op + 10) 0 (some .nt) false 2
  else if op < 9 then none else (mkNode st 3 op 0 (some .uw) false 2).bind fun st => mkNode st 6 1 0 (some .nt) false 1
/-- `v224`: what a conversion (10 `%b`, 11 `%c`, 12 `%d`, 13 `%3`, 14 `%6`) gives for an operand of this shape: 0 refused, 1 the operand, 2 its lowest 8 bits, 3 its lowest 32 bits -/
def markK (p : Nat) : Option Sh → Nat
  | some .uw => if p = 10 then 1 else if p = 11 then 2 else if p = 13 then 3 else 0
  | some .b8 => if p = 10 then 0 else if p = 11 then 0 else 1
  | some .w32 => if p = 11 then 2 else if p = 14 then 1 else 0
  | _ => 0
def markOut (p : Nat) : Sh := if p = 13 then .w32 else if p < 12 then .b8 else .uw
def markM (k : Nat) : Nat := if k = 2 then 255 else 4294967295
/-- `v223`: a conversion of the last node (`n` operands: one) -/
def markNode (st : St) (p n : Nat) : Option St :=
  match st.vals with
  | v :: _ =>
    if n = 1 ∧ markK p v.sh ≠ 0 then
      (if markK p v.sh = 1 then (mkNode st 6 1 0 (some .uw) false 1).bind fun st => mkNode st 6 1 0 (some .uw) false 1 else andNode st (markM (markK p v.sh)) .uw).bind fun st =>
        mkNode st 6 1 0 (some (markOut p)) false 1
    else none
  | [] => none

/-- what every node made here keeps, `andNode`, `byteNode` and `markNode` keep -/
theorem andNode_ind {P : St → Prop} {st st' : St} {k : Nat} {w : Sh} (h : andNode st k w = some st')
    (hm : ∀ (s : St) (t a b : Nat) (sh : Option Sh) (k : Nat) (s' : St), (t = 1 ∧ k = 0) ∨ (t = 3 ∧ k = 2) ∨ t = 6 ∨ (t = 9 ∧ 4 ≤ a) →
      mkNode s t a b sh false k = some s' → P s → P s') (hi : P st) : P st' :=
  hm _ _ _ _ _ _ _ (by simp) h (hm st 1 k 0 none 0 _ (by simp) (by simp [mkNode, leaf]) hi)
theorem byteNode_ind {P : St → Prop} {st st' : St} {op : Nat} {w : Sh} (h : byteNode st op w = some st')
    (hm : ∀ (s : St) (t a b : Nat) (sh : Option Sh) (k : Nat) (s' : St), (t = 1 ∧ k = 0) ∨ (t = 3 ∧ k = 2) ∨ t = 6 ∨ (t = 9 ∧ 4 ≤ a) →
      mkNode s t a b sh false k = some s' → P s → P s') (hi : P st) : P st' := by
  unfold byteNode at h
  obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2, a2, h⟩ := Option.bind_eq_some_iff.mp h
  have h1 : P s1 := by split at a1; exact andNode_ind a1 hm hi; cases a1; exact hi
  have h2 := hm _ _ _ _ _ _ _ (by simp) a2 h1
  split at h; exact andNode_ind h hm h2; cases h; exact h2
theorem natNode_ind {P : St → Prop} {st st' : St} {op : Nat} (h : natNode st op = some st')
    (hm : ∀ (s : St) (t a b : Nat) (sh : Option Sh) (k : Nat) (s' : St), (t = 1 ∧ k = 0) ∨ (t = 3 ∧ k = 2) ∨ t = 6 ∨ (t = 9 ∧ 4 ≤ a) →
      mkNode s t a b sh false k = some s' → P s → P s') (hi : P st) : P st' := by
  unfold natNode at h
  split at h
  · exact hm _ _ _ _ _ _ _ (by simp) h hi
  split at h
  · cases h
  · obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
    exact hm _ _ _ _ _ _ _ (by simp) h (hm _ _ _ _ _ _ _ (by simp) a1 hi)
theorem markNode_ind {P : St → Prop} {st st' : St} {p n : Nat} (h : markNode st p n = some st')
    (hm : ∀ (s : St) (t a b : Nat) (sh : Option Sh) (k : Nat) (s' : St), (t = 1 ∧ k = 0) ∨ (t = 3 ∧ k = 2) ∨ t = 6 ∨ (t = 9 ∧ 4 ≤ a) →
      mkNode s t a b sh false k = some s' → P s → P s') (hi : P st) : P st' := by
  unfold markNode at h
  split at h
  case h_2 => cases h
  split at h
  · obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
    refine hm _ _ _ _ _ _ _ (by simp) h ?_
    split at a1
    · obtain ⟨s2, a2, a1⟩ := Option.bind_eq_some_iff.mp a1
      exact hm _ _ _ _ _ _ _ (by simp) a1 (hm _ _ _ _ _ _ _ (by simp) a2 hi)
    · exact andNode_ind a1 hm hi
  · cases h

/-- the nodes: `&&& k` around `x`, an operator on two bytes or two `UInt32`, a conversion; and all new ones, in the order they are made -/
def lfRN (k : Nat) : RN := .mk 1 k 0 none false []
def andRN (k : Nat) (w : Sh) (x : RN) : RN := .mk 3 4 0 (some w) false [x, lfRN k]
def byteRN (op : Nat) (w : Sh) (x y : RN) : RN :=
  let r := RN.mk 3 op 0 (some w) false [x, if op = 6 ∨ op = 7 then andRN (shM w) w y else y]
  if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then andRN (cutM w) w r else r
def byteAr (op : Nat) (w : Sh) (x y : RN) : List RN :=
  let r := RN.mk 3 op 0 (some w) false [x, if op = 6 ∨ op = 7 then andRN (shM w) w y else y]
  (if op = 6 ∨ op = 7 then [lfRN (shM w), andRN (shM w) w y] else []) ++ r :: (if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then [lfRN (cutM w), andRN (cutM w) w r] else [])
def natRN (op : Nat) (x y : RN) : RN :=
  if op = 1 ∨ op = 2 ∨ op = 3 then .mk 9 (op + 10) 0 (some .nt) false [x, y] else .mk 6 1 0 (some .nt) false [.mk 3 op 0 (some .uw) false [x, y]]
def natAr (op : Nat) (x y : RN) : List RN :=
  if op = 1 ∨ op = 2 ∨ op = 3 then [natRN op x y] else [.mk 3 op 0 (some .uw) false [x, y], natRN op x y]
def oneRN (s : Sh) (x : RN) : RN := .mk 6 1 0 (some s) false [x]
def markRN (p : Nat) (x : RN) : RN := oneRN (markOut p) (if markK p x.sh = 1 then oneRN .uw (oneRN .uw x) else andRN (markM (markK p x.sh)) .uw x)
def markAr (p : Nat) (x : RN) : List RN := (if markK p x.sh = 1 then [oneRN .uw x, oneRN .uw (oneRN .uw x)] else [lfRN (markM (markK p x.sh)), andRN (markM (markK p x.sh)) .uw x]) ++ [markRN p x]
theorem andNode_inv {st st' : St} {k : Nat} {w : Sh} {x : RN} {r : List RN} (hv : st.vals = x :: r) (h : andNode st k w = some st') :
    st' = { st with vals := andRN k w x :: r, arena := st.arena ++ [lfRN k, andRN k w x] } := by
  simp [andNode, mkNode, leaf, hv] at h; rw [← h]; simp [andRN, lfRN]
theorem byteNode_inv {st st' : St} {op : Nat} {w : Sh} {x y : RN} {r : List RN} (hv : st.vals = y :: x :: r) (h : byteNode st op w = some st') :
    st' = { st with vals := byteRN op w x y :: r, arena := st.arena ++ byteAr op w x y } := by
  unfold byteNode at h
  obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2, a2, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 : s1 = { st with vals := (if op = 6 ∨ op = 7 then andRN (shM w) w y else y) :: x :: r, arena := st.arena ++ (if op = 6 ∨ op = 7 then [lfRN (shM w), andRN (shM w) w y] else []) } := by
    split at a1
    · rw [andNode_inv hv a1]; simp [*]
    · cases a1; simp [*]; rw [← hv]
  subst e1
  simp [mkNode] at a2; subst a2
  split at h
  · rename_i c; rw [andNode_inv rfl h]; simp [byteRN, byteAr, c]
  · rename_i c; cases h; simp [byteRN, byteAr, c]
theorem natNode_inv {st st' : St} {op : Nat} {x y : RN} {r : List RN} (hv : st.vals = y :: x :: r) (h : natNode st op = some st') :
    ((op = 1 ∨ op = 2 ∨ op = 3) ∨ 9 ≤ op) ∧ st' = { st with vals := natRN op x y :: r, arena := st.arena ++ natAr op x y } := by
  unfold natNode at h
  split at h
  · rename_i c; refine ⟨.inl c, ?_⟩
    simp [mkNode, hv] at h; rw [← h]; simp [natRN, natAr, c]
  split at h
  · cases h
  · rename_i c c'; refine ⟨.inr (by omega), ?_⟩
    simp [mkNode, hv] at h; rw [← h]; simp [natRN, natAr, c]
theorem markNode_inv {st st' : St} {p n : Nat} (h : markNode st p n = some st') :
    n = 1 ∧ ∃ v r, st.vals = v :: r ∧ markK p v.sh ≠ 0 ∧ st' = { st with vals := markRN p v :: r, arena := st.arena ++ markAr p v } := by
  unfold markNode at h
  split at h
  case h_2 => cases h
  rename_i v r e
  split at h
  case isFalse => cases h
  rename_i hv
  refine ⟨hv.1, v, r, e, hv.2, ?_⟩
  split at h
  · rename_i c
    simp [mkNode, e] at h; rw [← h]; simp [markRN, markAr, oneRN, c]
  · rename_i c
    obtain ⟨s1, a1, h⟩ := Option.bind_eq_some_iff.mp h
    rw [andNode_inv e a1] at h; simp [mkNode] at h; rw [← h]; simp [markRN, markAr, oneRN, c]

/-- a loop's counter (no code) is read as a Nat: the same width -/
theorem cw_nt (o : Option Sh) : cw (some (o.getD .nt)) = cw o := by cases o <;> rfl

/-- the LOC node of a binding (`v104`/`v120`): a loop's counter (code 0) is a Nat -/
def locOf (st : St) (bd : Bd) : Option St :=
  let nd := RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false []
  some { st with vals := nd :: st.vals, arena := st.arena ++ [nd] }

/-- the mode cell of a non-operand expression task -/
def bm (tl : Bool) : Nat := if tl then 1 else 0

/-- `v203`: a List (code 3) appears in the list -/
def hasLs (l : List (Option Sh)) : Bool := l.any (· == some .ls)

/-- `v210`: argument i is the input local iff parameter i is the FIRST List parameter -/
def inpMatch : List Sh → Bool → List RN → Bool
  | _, _, [] => true
  | w :: ws, g, k :: ks => ((w == .ls && !g) == k.isInp) && inpMatch ws (g || w == .ls) ks
  | [], _, _ :: _ => false

/-- `v209` on one node; `ds` = the finished rows (the last one is the def the arena belongs to) -/
def nodeOK (ds : List DefR) (n : RN) : Bool :=
  let m := (n.kids.filter RN.isInp).length
  let p0 := match n.kids with | k :: _ => k.isInp | [] => false
  let r := if m = 0 then (if n.tag = 9 then !(n.a < 4) else true)
    else if n.tag = 8 then true
    else if n.tag = 6 then n.sh.isNone
    else if n.tag = 9 then (if n.a < 4 then m = 1 && p0 else false)
    else false
  let r2 := if n.tag = 8 then
      (match ds[n.a]? with | some d => d.params.length = n.kids.length && inpMatch d.params d.ni n.kids | none => false)
    else if n.tag = 6 then
      (if n.sh.isNone then (match ds.getLast? with
        | some d => d.params.length = n.kids.length + 1 && inpMatch d.params.tail d.ni n.kids | none => false) else true)
    else if n.tag = 11 then
      -- fix M: a single-state CONTINUE (child not a state tuple) is matched against the state parameter like a tuple
      (if (match n.kids with | k :: _ => k.tag = 6 && k.sh.isNone | [] => false) then true
       else (match ds.getLast? with
        | some d => d.params.length = n.kids.length + 1 && inpMatch d.params.tail d.ni n.kids | none => false))
    else true
  r && r2

/-- the callee's kind -/
def place (st : St) : Callee → Nat
  | .df j => ((rows st)[j]?.map DefR.kd).getD 0
  | .pr _ => 0

/-- `v302`: `len' o` of a variable -/
def RN.isBl : List RN → Bool
  | [.mk 6 _ _ _ _ [.mk 9 6 _ _ _ [.mk 2 _ _ _ _ _]]] => true
  | _ => false
/-- `v215`: a number, a variable or `len' x` -/
def RN.isCnt (v : RN) : Bool := v.tag = 1 || v.tag = 2 || (v.tag = 9 && v.a = 1) || (v.tag = 6 && isBl v.kids)

/-- what follows a clause's last pattern -/
def armK : Bool → List Frame
  | true => [.expr 0 1, .mkLoop, .defEnd]
  | false => [.expr 0 0, .zeroDone]

/-- `v213`: the token `t` after a pattern; `b` = the next state -/
def nextA (stp : Bool) (b : Nat) (t : Tok) (st : St) : Option (List Frame × St) :=
  if b < st.cur.params.length then (if t = .k 15 then some ([.armBind stp b], st) else none)
  else if t = .k 19 then some (armK stp, st) else none

/-- `v214`: a clause begins -/
def startA (stp : Bool) (st : St) : Option (List Frame × St) :=
  match st.toks with
  | .k 18 :: r => some ([if st.cur.kd = 1 then .armCnt stp 1 else .armBind stp 1], { st with toks := r, binds := [], sslot := 1 })
  | _ => none

/-- `v136`: after a type of a loop's header -/
def stateF (st : St) : Option (List Frame × St) :=
  match st.ty with
  | some w =>
    let n1 := w == .ls && !(st.cur.ni || hasLs (st.cur.params.map some))
    match st.toks with
    | .k 17 :: r =>
      if 2 ^ 20 ≤ (if n1 then st.cur.npw else st.cur.npw + w.width) then none else
      let c := { st.cur with npw := if n1 then st.cur.npw else st.cur.npw + w.width, params := st.cur.params ++ [w],
                             nni := if n1 then st.cur.nni else st.cur.nni + 1 }
      some ([.tyAtom, .stateTy], { st with toks := r, cur := c })
    | _ => some ([.armsStart], st)
  | none => none

/-! ## the handlers -/
/-- `v208`: after any `)`, a binary operator (`y8`) or a tuple comma follows (G5: the self-call just parsed is not a tail call) -/
def opNext : List Tok → Bool
  | .k 7 :: r => opNext r
  | .k t :: _ => t = 26 ∨ t = 27 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 28 ∨ t = 29 ∨ t = 22 ∨ t = 24 ∨ t = 25 ∨ t = 15
  | _ => false

def stepF : Frame → St → Option (List Frame × St)
  | .expr m md, st => some ([.prim md, .binLoop m], st)
  | .prim md, st =>
    if md = 2 ∧ (st.toks.head? = some (.k 32) ∨ st.toks.head? = some (.k 2)) then none else
    let tl := md == 1
    match st.toks with
    | .k 32 :: r => some ([.expr 0 2, .ifCmp tl], { st with toks := r })
    | .k 2 :: r => some ([.letStart tl], { st with toks := r })
    | .num v :: r => some ([], leaf { st with toks := r } 1 v 0 (numS v))
    | .k 6 :: r => some ([.expr 0 (bm tl), .parenClose], { st with toks := r })
    | .id x :: r =>
      let st := { st with toks := r }
      match findB st.binds x with
      | some bd => (locOf st bd).map fun st => ([], st)
      | none =>
        match findD (rows st) x with
        | none => none
        | some j =>
          if j = st.defs.length then (if st.arm then some ([.selfArgs !tl], st) else none)
          else some ([.args (.df j) (arity st (.df j)), .mkCallN (.df j) st.vals.length], st)
    | .k 30 :: .k 31 :: r => some ([], leaf { st with toks := r } 9 5 0 (some .ls))
    | .k t :: r =>
      if t ≠ 30 ∧ 38 < t ∧ t < 48 then some ([.args (.pr (t - 38)) (primAr (t - 38)), .mkCallN (.pr (t - 38)) st.vals.length], { st with toks := r })
      else if 128 < t ∧ t < 135 then some ([.args (.pr (t - 119)) (primAr (t - 119)), .mkCallN (.pr (t - 119)) st.vals.length], { st with toks := r })
      else none
    | _ => none
  | .binLoop m, st =>
    match st.toks with
    | .k t :: r =>
      match opInfo t with
      | none => some ([], st)
      | some (op, p) =>
        if p < m then some ([], st) else
        match st.vals with
        | top :: _ =>
          if top.pend then none else
          some ([.expr (p + 1) 2, .mkBin op, .binLoop m], { st with toks := r })
        | [] => none
    | _ => some ([], st)
  | .mkBin op, st =>
    match st.vals with
    | y :: x :: _ => if isUS x.sh ∧ isUS y.sh then (mkNode st 3 op 0 (some .uw) false 2).map fun st => ([], st)
      else if joinS x.sh y.sh = some (some .b8) then (byteNode st op .b8).map fun st => ([], st)
      else if joinS x.sh y.sh = some (some .w32) then (byteNode st op .w32).map fun st => ([], st)
      else if joinS x.sh y.sh = some (some .nt) then (natNode st op).map fun st => ([], st) else none
    | _ => none
  | .parenClose, st =>
    match st.toks with
    | .k 7 :: r => some ([], { st with toks := r })
    | .k 15 :: r => some ([.expr 0 0, .tupRest, .mkPair], { st with toks := r })
    | _ => none
  | .tupRest, st =>
    match st.toks with
    | .k 7 :: r => some ([], { st with toks := r })
    | .k 15 :: r => some ([.expr 0 0, .tupRest, .mkPair], { st with toks := r })
    | _ => none
  | .mkPair, st =>
    match st.vals with
    | y :: x :: _ =>
      let l := uwS x.sh
      let r := uwS y.sh
      if x.pend || y.pend then none else
      if 2 ^ 20 ≤ l.width + r.width then none else
      (mkNode { st with ty := some (.p l r) } 6 2 0 (some (.p l r)) false 2).map fun st => ([], st)
    | _ => none
  | .rparen, st =>
    match st.toks with
    | .k 7 :: r => some ([], { st with toks := r })
    | _ => none
  | .ifCmp tl, st =>
    match st.toks with
    | .k 23 :: r => some ([.expr 0 2, .ifThen 1 tl], { st with toks := r })
    | .k 20 :: r => some ([.expr 0 2, .ifThen 2 tl], { st with toks := r })
    | .k 60 :: r => some ([.expr 0 2, .ifThen 4 tl], { st with toks := r })
    | _ => none
  | .ifThen c tl, st =>
    match st.toks with
    | .k 33 :: r => some ([.expr 0 (bm tl), .ifElse, .expr 0 (bm tl), .mkIte c], { st with toks := r })
    | _ => none
  | .ifElse, st =>
    match st.toks with
    | .k 34 :: r => some ([], { st with toks := r })
    | _ => none
  | .mkIte c, st =>
    match st.vals with
    | e :: t :: b :: a :: _ =>
      match joinS a.sh b.sh, joinS t.sh e.sh with
      | some c1, some w =>
        if c1 = none ∨ c1 = some .uw ∨ c1 = some .nt ∨ c1 = some .b8 ∨ c1 = some .big ∨ c1 = some .w32 ∨ c1 = some .huge then
          (mkNode st 4 c 0 w (t.pend || e.pend) 4).map fun st => ([], st)
        else none
      | _, _ => none
    | _ => none
  | .letStart tl, st =>
    match st.toks with
    | .id x :: .k 9 :: r => some ([.expr 0 0, .letSemi x tl], { st with toks := r })
    | .k 6 :: r => some ([.letPairX tl], { st with toks := r })
    | _ => none
  | .letSemi x tl, st =>
    match st.toks, st.vals with
    | .k 13 :: r, v :: _ =>
      if 2 ^ 20 ≤ st.nx + cw v.sh then none else
      some ([.expr 0 (bm tl), .letEnd st.nx st.binds.length],
        { st with toks := r, nx := st.nx + cw v.sh, binds := st.binds ++ [⟨x, st.nx, some (ntS v.sh), false⟩] })
    | _, _ => none
  | .letEnd s d, st =>
    match st.vals with
    | body :: v :: _ => (mkNode { st with binds := st.binds.take d } 5 s (cw v.sh) body.sh body.pend 2).map fun st => ([], st)
    | _ => none
  | .letPairX tl, st =>
    match st.toks with
    | .id x :: .k 15 :: r => some ([.letPairY x tl], { st with toks := r })
    | _ => none
  | .letPairY x tl, st =>
    match st.toks with
    | .id y :: .k 7 :: .k 9 :: r => some ([.expr 0 0, .stash x, .letPairSemi y tl], { st with toks := r })
    | _ => none
  | .stash x, st => some ([], { st with stash := some x })
  | .letPairSemi y tl, st =>
    match st.toks, st.vals, st.stash with
    | .k 13 :: r, v :: _, some x =>
      match v.sh with
      | some (.p l rr) =>
        if 2 ^ 20 ≤ st.nx + cw v.sh then none else
        some ([.expr 0 (bm tl), .letEnd st.nx st.binds.length],
          { st with toks := r, nx := st.nx + cw v.sh,
                    binds := st.binds ++ [⟨x, st.nx, some l, false⟩, ⟨y, st.nx + l.width, some rr, false⟩] })
      | _ => none
    | _, _, _ => none
  | .args c k, st => match k with
    | 0 => some ([], st)
    | k + 1 => some ([.argAtom, .args c k], st)
  | .argAtom, st =>
    match st.toks with
    | .k 6 :: r => some ([.expr 0 0, .parenClose], { st with toks := r })
    | .num _ :: _ => some ([.prim 0], st)
    | .id x :: r =>
      match findB st.binds x with
      | some bd => (locOf { st with toks := r } bd).map fun st => ([], st)
      | none => some ([.argName], st)
    | _ => some ([.argName], st)
  | .argName, st =>
    match st.toks with
    | .id x :: r =>
      match findD st.defs x with
      | some j =>
        match st.defs[j]? with
        | some d => if d.params.length = 0 then (mkNode { st with toks := r } 8 j 0 d.res false 0).map fun st => ([], st) else none
        | none => none
      | none => none
    | .k 30 :: .k 31 :: r => some ([], leaf { st with toks := r } 9 5 0 (some .ls))
    | .k 43 :: r => some ([], leaf { st with toks := r } 9 5 0 (some .bf))
    | _ => none
  | .mkCallN c d, st =>
    let n := st.vals.length - d
    let k := place st c
    if k < 2 then some ([.argCheck c n, .mkCall c n], st) else
    match (st.vals.take n).reverse[k - 1]? with
    | some v => if v.isCnt then some ([.argCheck c n, .mkCall c n], { st with vals := (ParSpec.fr (k - 1) (st.vals.take n).reverse).reverse ++ st.vals.drop n }) else none
    | none => none
  | .argCheck c k, st => match k with
    | 0 => some ([], st)
    | k + 1 =>
      match st.vals[k]?, parCode st c (arity st c - (k + 1)) with
      | some v, some w =>
        if fitS v.sh w = true then some ([.argCheck c k], st) else none
      | _, _ => none
  | .mkCall c n, st => match c with
    | .df j => match (rows st)[j]? with
      | some d => (mkNode st 8 j n d.res false n).map fun st => ([], st)
      | none => none
    | .pr p =>
      if (p = 1 ∨ p = 2 ∨ p = 3) ∧ ((st.vals.take n).reverse.head?.any fun v => !v.isInp) then (bltNode st p n).map fun st => ([], st)
      else if p = 15 then (if st.vals.head?.any fun v => v.sh == some .b8 then none else (mkNode st 9 4 0 (some .ls) false n).map fun st => ([], st))
      else if 9 < p then (markNode st p n).map fun st => ([], st)
      else (mkNode st 9 p 0 (some (primRes p)) false n).map fun st => ([], st)
  | .selfArgs nt, st =>
    let f := st.defs.length
    let j := st.cur.params.length - 1
    let k := st.cur.kd - 1
    some ([.args (.df f) k, .cntArg, .args (.df f) (j - k), .argCheck (.df f) j, if nt then .mkCall (.df f) (j + 1) else .mkCont f j],
      if nt then leaf st 2 0 1 (some .nt) else st)
  | .cntArg, st =>
    match st.toks with
    | .id x :: r =>
      match findB st.binds x with
      | some bd =>
        if bd.sh = none then
          some ([], { st with toks := r })
        else none
      | none => none
    | _ => none
  | .mkCont f k, st =>
    match (rows st)[f]? with
    | some d =>
      if opNext st.toks then
        -- G5 (`v125`/`v208`): an operator or a comma follows: `CALL f (LOCAL 0 1, states)`, the fuel leaf first
        if k = 0 ∨ ¬ k ≤ st.vals.length then none else
        let as := (st.vals.take k).reverse
        if (as.filter RN.isInp).length = k then none else
        let loc := RN.mk 2 0 1 (some .nt) false []
        let nd := RN.mk 8 f (k + 1) d.res false (loc :: as)
        some ([], { st with vals := nd :: st.vals.drop k, arena := st.arena ++ [loc, nd] })
      else
      let st1 := if k = 1 then some st else mkNode st 6 k 0 none false k
      (st1.bind fun st => mkNode st 11 0 0 d.res true 1).map fun st => ([], st)
    | none => none
  -- types
  | .tyAtom, st =>
    match st.toks with
    | .k 6 :: r => some ([.tyAtom, .rparen, .tyCross], { st with toks := r })
    | .k 3 :: r => some ([.tyCross], { st with toks := r, ty := some .uw })
    | .k 36 :: r => some ([.tyCross], { st with toks := r, ty := some .bf })
    | .k 35 :: r => some ([.tyCross], { st with toks := r, ty := some .nt })
    | .k 38 :: r => some ([.tyCross], { st with toks := r, ty := some .b8 })
    | .k 135 :: r => some ([.tyCross], { st with toks := r, ty := some .w32 })
    | .k 37 :: .k 38 :: r => some ([.tyCross], { st with toks := r, ty := some .ls })
    | _ => none
  | .tyCross, st =>
    match st.toks with
    | .k 16 :: r => match st.ty with
      | some l => some ([.tyAtom, .tyPair l], { st with toks := r })
      | none => none
    | _ => some ([], st)
  | .tyPair l, st =>
    match st.ty with
    | some r => if 2 ^ 20 ≤ l.width + r.width then none else
        some ([], { st with ty := some (.p l r) })
    | none => none
  -- defs
  | .defs, st =>
    if !(st.arena.all (nodeOK st.defs)) then none else
    match st.toks with
    | [] => some ([], { st with acc := true })
    | .k d :: .id x :: r =>
      if d ≠ 1 ∧ d ≠ 21 then none else
      match findD st.defs x with
      | some _ => none
      | none =>
        let st := { st with toks := r, cur := DefR.fresh x (d == 21), binds := [], vals := [], arena := [], nx := 0, arm := false }
        match r with
        | .k 8 :: r2 => some ([.tyAtom, .afterColon], { st with toks := r2 })
        | _ => some ([.binders], st)
    | _ => none
  | .binders, st =>
    match st.toks with
    | .k 6 :: r => some ([.group st.binds.length], { st with toks := r })
    | .k 8 :: r => some ([.tyAtom, .plainBody], { st with toks := r })
    | _ => none
  | .group a, st =>
    match st.toks with
    | .id x :: r => some ([.group a], { st with toks := r, binds := st.binds ++ [⟨x, 0, none, false⟩] })
    | .k 8 :: r => if a < st.binds.length then some ([.tyAtom, .rparen, .assign a (st.binds.length - a), .binders], { st with toks := r }) else none
    | _ => none
  | .assign a sz, st =>
    if a = st.binds.length then some ([], st) else
    match st.ty, st.binds[a]? with
    | some w, some bd =>
      -- fix J: a multi-name `List UInt8` group before the input is rejected
      if w = .ls ∧ sz ≠ 1 ∧ !(st.cur.ni || (st.binds.take a).any Bd.inp) then none else
      let n1 := w == .ls && sz == 1 && !(st.cur.ni || (st.binds.take a).any Bd.inp)
      if 2 ^ 20 ≤ (if n1 then st.nx else st.nx + w.width) then none else
      some ([.assign (a + 1) sz],
        { st with binds := st.binds.set a ⟨bd.name, st.nx, some w, n1⟩,
                  nx := if n1 then st.nx else st.nx + w.width,
                  cur := { st.cur with params := st.cur.params ++ [w], nni := if n1 then st.cur.nni else st.cur.nni + 1 } })
    | _, _ => none
  | .plainBody, st =>
    let st := { st with cur := { st.cur with npw := st.nx, res := st.ty, kd := 0 } }
    match st.toks with
    | .k 9 :: r => some ([.expr 0 0, .defEnd], { st with toks := r })
    | _ => none
  | .afterColon, st =>
    match st.toks with
    | .k 9 :: r =>
      let st := { st with cur := { st.cur with npw := st.nx, res := st.ty, kd := 0 } }
      some ([.expr 0 0, .defEnd], { st with toks := r })
    | .k 17 :: _ => stateF { st with cur := { st.cur with npw := 0 } }
    | _ => none
  | .stateTy, st => stateF st
  | .armsStart, st =>
    let j := cntAt (st.toks.drop 1)
    if 1 < st.cur.params.length ∧ st.cur.params[j]? = some .nt then
      startA false { st with cur := { st.cur with res := st.ty, kd := j + 1, params := ParSpec.fr j st.cur.params }, nx := st.cur.npw }
    else none
  | .armBind stp b, st =>
    match st.cur.params[b]?, st.toks with
    | some w, .id x :: t :: r =>
      let n1 := w == .ls && !(st.cur.ni || hasLs ((st.cur.params.take b).map some))
      match findB st.binds x with
      | some _ => none
      | none =>
        let st := { st with toks := r, binds := st.binds ++ [⟨x, st.sslot, some w, n1⟩],
                            sslot := if n1 then st.sslot else st.sslot + w.width }
        if b + 1 = st.cur.kd then (if t = .k 15 then some ([.armCnt stp (b + 1)], st) else none)
        else nextA stp (b + 1) t st
    | _, _ => none
  | .armCnt false b, st =>
    match st.toks with
    | .num 0 :: t :: r => nextA false b t { st with toks := r }
    | _ => none
  | .armCnt true b, st =>
    match st.toks with
    | .id nb :: .k 10 :: .num 1 :: t :: r =>
      match findB st.binds nb with
      | some _ => none
      | none => nextA true b t { st with toks := r, binds := st.binds ++ [⟨nb, 0, none, false⟩] }
    | _ => none
  | .zeroDone, st =>
    match st.vals with
    | z :: _ =>
      if joinS z.sh st.cur.res = some st.cur.res then startA true { st with arm := true } else none
    | [] => none
  | .mkLoop, st =>
    match st.vals with
    | s :: _ => if joinS s.sh st.cur.res = some st.cur.res then (mkNode st 10 0 0 st.cur.res false 2).map fun st => ([], st) else none
    | [] => none
  | .defEnd, st =>
    match st.vals with
    | [z] =>
      if joinS z.sh st.cur.res = some st.cur.res ∧ !z.isInp ∧ st.nx < 2 ^ 20 ∧ cw st.cur.res < 2 ^ 20 then
        some ([.flat z, .defClose], { st with out := st.out ++
          [20, st.defs.length.toUInt64, st.cur.npw.toUInt64, st.nx.toUInt64, (if st.cur.kd = 0 then (kindOf st.cur.name).toUInt64 else 1), (cw st.cur.res).toUInt64] })
      else none
    | _ => none
  | .flat n, st =>
    let ks := n.kids
    let ni := (ks.filter RN.isInp).length
    if n.tag = 6 ∧ ks.length - ni = 1 ∧ ks.length ≠ 1 then some ([.flatL ks], st) else
    let w1 : List UInt64 := [n.tag.toUInt64]
    let w2 : List UInt64 := if n.tag = 6 then [(ks.length - ni).toUInt64] else if n.tag < 10 then [n.a.toUInt64] else []
    let w3 : List UInt64 := if n.tag = 2 ∨ n.tag = 5 then [n.b.toUInt64] else if n.tag = 8 then [(n.b - ni).toUInt64] else []
    some ([.flatL (if n.tag = 9 ∧ n.a < 4 then ks.tail else ks)], { st with out := st.out ++ (w1 ++ w2 ++ w3) })
  | .flatL ns, st =>
    match ns with
    | [] => some ([], st)
    | n :: r => if n.isInp then some ([.flatL r], st) else some ([.flat n, .flatL r], st)
  | .defClose, st => some ([.defs], { st with out := st.out ++ [21], defs := st.defs ++ [st.cur] })

/-- a prim's node: one value for its operands, a few nodes more, nothing else -/
theorem mkCall_pr {p n : Nat} {st st' : St} {k : List Frame} (h : stepF (.mkCall (.pr p) n) st = some (k, st')) :
    k = [] ∧ n ≤ st.vals.length ∧ ∃ v ar, st' = { st with vals := v :: st.vals.drop n, arena := st.arena ++ ar } ∧ ∃ w, v.sh = some w ∧ w.width = 1 := by
  simp only [stepF] at h
  split at h
  · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    obtain ⟨hn, rfl⟩ := bltNode_inv h2; refine ⟨rfl, hn, _, _, rfl, ?_⟩; unfold bltRN; split; exact ⟨_, rfl, rfl⟩; split <;> exact ⟨_, rfl, rfl⟩
  split at h
  · split at h
    · cases h
    obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    unfold mkNode at h2; split at h2
    · rename_i hn; cases h2; exact ⟨rfl, hn, _, _, rfl, _, rfl, rfl⟩
    · cases h2
  split at h
  · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    obtain ⟨rfl, v, r, e, -, rfl⟩ := markNode_inv h2; exact ⟨rfl, by simp [e], markRN p v, markAr p v, by simp [e], _, rfl, by unfold markOut; split <;> (try split) <;> rfl⟩
  · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    unfold mkNode at h2; split at h2
    · rename_i hn; cases h2; exact ⟨rfl, hn, _, _, rfl, _, rfl, by unfold primRes; split <;> (try split) <;> (try split) <;> rfl⟩
    · cases h2

/-- an operator's node: on two UInt64, on two bytes or two `UInt32`, or on two Nats -/
theorem mkBin_inv {op : Nat} {st st' : St} {k : List Frame} (h : stepF (.mkBin op) st = some (k, st')) :
    k = [] ∧ ∃ y x r, st.vals = y :: x :: r ∧
      (((isUS x.sh = true ∧ isUS y.sh = true) ∧ st' = { st with vals := .mk 3 op 0 (some .uw) false [x, y] :: r, arena := st.arena ++ [.mk 3 op 0 (some .uw) false [x, y]] }) ∨
       (¬(isUS x.sh = true ∧ isUS y.sh = true) ∧ ∃ w, (w = .b8 ∨ w = .w32) ∧ joinS x.sh y.sh = some (some w) ∧ st' = { st with vals := byteRN op w x y :: r, arena := st.arena ++ byteAr op w x y }) ∨
       (joinS x.sh y.sh = some (some .nt) ∧ ((op = 1 ∨ op = 2 ∨ op = 3) ∨ 9 ≤ op) ∧ st' = { st with vals := natRN op x y :: r, arena := st.arena ++ natAr op x y })) := by
  simp only [stepF] at h
  split at h
  case h_2 => cases h
  rename_i y x r e
  split at h
  · rename_i c
    obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    refine ⟨rfl, y, x, r, e, .inl ⟨c, ?_⟩⟩
    simp [mkNode, e] at h2; rw [← h2]
  split at h
  · rename_i c c'
    obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    exact ⟨rfl, y, x, r, e, .inr (.inl ⟨c, .b8, .inl rfl, c', byteNode_inv e h2⟩)⟩
  split at h
  · rename_i c _ c'
    obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    exact ⟨rfl, y, x, r, e, .inr (.inl ⟨c, .w32, .inr rfl, c', byteNode_inv e h2⟩)⟩
  split at h
  · rename_i c'
    obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
    obtain ⟨h4, h5⟩ := natNode_inv e h2
    exact ⟨rfl, y, x, r, e, .inr (.inr ⟨c', h4, h5⟩)⟩
  · cases h

/-! ## runs -/
def stepS : List Frame × St → Option (List Frame × St)
  | (f :: fs, st) => (stepF f st).map fun (k, st') => (k ++ fs, st')
  | ([], _) => none

/-- reflexive-transitive closure of `stepS` -/
inductive Star : List Frame × St → List Frame × St → Prop
  | refl (c) : Star c c
  | step {c d e} : stepS c = some d → Star d e → Star c e

/-- fuel-iterated run to the empty task stack (for evaluation) -/
def run : Nat → List Frame → St → Option St
  | 0, _, _ => none
  | _ + 1, [], st => some st
  | n + 1, f :: fs, st => (stepF f st).bind fun (k, st') => run n (k ++ fs) st'

/-- `v99`'s post-checks: at least one def, the last is `m` with exactly the input parameter and a `List UInt8` result -/
def mainOK (st : St) : Bool :=
  match st.defs.getLast? with
  | some d => d.name == [109] && d.nni == 0 && d.params.length == 1 && d.params.head? == some .ls && d.res == some .ls
  | none => false

/-- the abstract parser: tokens ↦ emitted words -/
def Accepts (toks : List Tok) (o : List UInt64) : Prop :=
  ∃ st, Star ([.defs], init toks) ([], st) ∧ st.acc ∧ mainOK st ∧ st.out = o

def runParse (fuel : Nat) (ts : List UInt64) : Option (List UInt64) :=
  (tokens ts).bind fun toks => (run fuel [.defs] (init toks)).bind fun st => if st.acc && mainOK st then some st.out else none

/-- realize `stepF`'s equation lemmas HERE, once (sibling modules that each trigger them cannot be imported together) -/
example := @stepF.eq_1

end ParRun
