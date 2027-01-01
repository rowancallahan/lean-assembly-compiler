/- Nano/Ownership/OwnSpec: the OWNERSHIP discipline `progOk` of a resolved program (`List ParSpec.DefA`), the
specification of the ownership stage `C.o…` (Nano/Ownership/Own.lean) between the parser (Par1) and the code generator
(Gen).  Why: Gen's BPUSH / BSET / PUT update a buffer IN PLACE, so a program whose meaning (`NanoMain.Sem`, pure)
reads a buffer after it was passed to a mutating use is miscompiled (Testing/notes/archive/NANO_V2_MAIN.md "FINDING").
`progOk` rules such programs out.  Proved and used: `NanoMain.LinearK` (Nano/Main/Sem.lean; `NanoMain.stage_ok`).

The resolved AST has no types, so `progOk` takes KINDS (an existential witness, one list per def):
slot kinds `K` (0 word, 1 owned buffer, 2 read-only buffer = a borrowed parameter); a def's parameter kinds are the first
`npw` entries of its `K`; result kinds (0/1) are computed.  Kinds are STATIC per slot: every write of a slot agrees with
its kind (a `let` value's kinds = the slot kinds; CALL arguments / CONTINUE payloads fit the parameter / state kinds), so
"kind 0 ⇒ the slot holds a word" is an invariant of `NanoMain.ev` (no scoping assumption needed).
The walk follows `NanoMain.ev`'s evaluation order and threads DEAD flags `F` (one per slot):
* a LOCAL word of an OWNED slot in a TRANSFER position (`let` value, pair field, def / branch / `let`-body result,
  CALL argument for an owned parameter, CONTINUE payload for an owned state, buffer argument of PUT / BSET / BPUSH)
  CONSUMES the slot: it must be live and becomes dead;
* BORROWS: the buffer argument of BSIZE / BGET, a CALL argument for a read-only parameter (the slot stays live);
* a READ-ONLY slot may only be borrowed, passed on to a read-only CONTINUE state, or given another name by a `let` (that
  slot is read-only too; the block has no owner in this def, so nothing writes to it under either name), also as a field
  of a pair that is the value of a `let` (each field goes to its own slot);
* inside an argument list (operands of BIN / IF conditions, pair fields, CALL / PRIM arguments, CONTINUE payload) the
  direct LOCAL arguments (also the fields of a pair written as an argument) are PINNED: live when reached, consumed (resp. re-checked live, for borrows) only after all the
  other arguments ran: `f h (bget h 0)` is fine, `bset b 0 (bsize (bpush b 1))` is not.  `f b b` is rejected if a
  parameter of `f` is owned (consumptions are applied before the borrow re-checks), accepted if both are read-only;
* `if` branches start from the same flags, the union of deaths continues; a `let` slot must not be dead when written;
* a fuel loop must be the whole def body; both arms start with all flags clear (each iteration rebinds the states);
* word destinations (BIN / IF operands, indices, values) accept only words.
Entries: an expression's value is a list of entries, one per word: a plain kind 0/1, or, for a LOCAL word of slot `s` of
kind `k`, the tagged entry `k + 4 * (s + 1)` (the parent decides whether it is a transfer, a borrow or a pin); only a
LOCAL node itself returns tagged entries (`let` bodies, branches, loop arms are transferred). -/
import Nano.Parser.ParSpec
namespace OwnSpec
open ParSpec

/-- context of one def: parameter / result kinds of the earlier defs, this def's slot kinds, its parameter width -/
structure Cx where
  ps : List (List Nat)
  rs : List (List Nat)
  K : List Nat
  npw : Nat
  /-- G5: in a loop's step arm, the result kinds of a self-call (`call ps.length …`) = the zero arm's; parameter kinds
  = this def's first `npw` slot kinds -/
  selfR : Option (List Nat) := none
  /-- which of the earlier defs are identities: the body is exactly the parameters -/
  ids : List Bool := []

/-- destination kinds: 0 word, 1 owned transfer, 2 borrow, 3 read-only only; anything else (4) = no such argument -/
def dest (ds : Option (List Nat)) (o : Nat) : Nat :=
  match ds with | none => 1 | some l => l.getD o 4

/-- prim argument destinations (Gen's numbering: ISIZE 1, RD 2, LEN 3, PUT 4, BNEW 5, BSIZE 6, BGET 7, BSET 8, BPUSH 9,
FREE 10: written only by a later stage, never by the parser; `+ - *` on Nats 11 12 13) -/
def dsP : Nat → List Nat
  | 2 => [0] | 4 => [1, 0] | 6 => [2] | 7 => [2, 0] | 8 => [1, 0, 0] | 9 => [1, 0] | 10 => [1] | 11 => [0, 0] | 12 => [0, 0] | 13 => [0, 0] | _ => []

/-- prim result kind -/
def rk (p : Nat) : Nat := if p = 4 ∨ p = 5 ∨ p = 8 ∨ p = 9 then 1 else 0

/-- CONTINUE destinations: the state kinds (slots 1 .. npw-1), a read-only state takes read-only slots only -/
def stD (K : List Nat) (npw : Nat) : List Nat :=
  ((K.drop 1).take (npw - 1)).map fun k => if k = 2 then 3 else k

/-- the tagged entries of `LOCAL s w` -/
def locE (K : List Nat) (s w : Nat) : List Nat :=
  (List.range w).map fun j => K.getD (s + j) 0 + 4 * (s + j + 1)

/-- the destinations of a pair's fields in slots of kinds `K`: a read-only slot takes read-only words only -/
def ro3 (K : List Nat) : List Nat := K.map fun k => if k = 2 then 3 else k

/-- a call of an identity def with one argument (such as the helper `@b` that an earlier stage writes around a field) -/
def idc (ids : List Bool) : Nd → Bool
  | .call i as => as.length == 1 && ids.getD i false
  | _ => false

def isId (d : DefA) : Bool := match d.body with | .loc 0 w => w == d.npw | _ => false

def dead (F : List Bool) (s : Nat) : Bool := F.getD s true

/-- one entry reaching destination `d` (checked when its argument is complete) -/
def ok1 (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) && !dead F (e / 4 - 1)
  else if e % 4 = 2 then d == 2 || d == 3
  else false

/-- a word never reaches a place that takes an owned list: the parameter of a call or prim, the next state of a loop, the slot of a `let`.  So the kind 1 of a parameter
is a claim that the callers keep: it holds a list, and a `free` of it is one of a block (Drop.lean) -/
def wOk (ds : Option (List Nat)) (e o : Nat) : Bool := ds.isNone || dest ds o != 1 || e % 4 != 0

def okAll (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 F e (dest ds o) && wOk ds e o && okAll ds F (o + 1) r

def consume1 (F : List Bool) (s : Nat) : Option (List Bool) :=
  if dead F s then none else some (F.set s true)

/-- an entry is an owned pin -/
def own (e : Nat) : Bool := 4 ≤ e && e % 4 == 1

/-- end of an argument list, pass 1: owned pins at transfer destinations are consumed -/
def finC (ds : Option (List Nat)) : List Bool → Nat → List Nat → Option (List Bool)
  | F, _, [] => some F
  | F, o, e :: r =>
    if own e && dest ds o == 1 then (consume1 F (e / 4 - 1)).bind fun F1 => finC ds F1 (o + 1) r
    else finC ds F (o + 1) r

/-- pass 2: owned pins at borrow destinations are still live -/
def finB (ds : Option (List Nat)) (F : List Bool) : Nat → List Nat → Bool
  | _, [] => true
  | o, e :: r => (!(own e && dest ds o == 2) || !dead F (e / 4 - 1)) && finB ds F (o + 1) r

/-- plain kinds of entries -/
def strip (es : List Nat) : List Nat := es.map fun e => if e < 4 then e else min (e % 4) 1

def fin (ds : Option (List Nat)) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if (match ds with | none => true | some l => es.length == l.length) then
    (finC ds F 0 es).bind fun F2 => if finB ds F2 0 es then some (F2, strip es) else none
  else none

/-- the end of a prim's arguments.  `free` (10) takes a LIST: nothing but this rule says so, for the parser, which gives every other prim its types, never writes a
`free`; and a word that is freed is an address for the machine.  The other needs of a `free` are those of every transfer: the slot is owned by this def and live, it is
dead behind it on every path, and it has no other name (a `let` of an owned slot consumes it, a read-only one is no transfer) -/
def finP (p : Nat) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if p = 10 ∧ strip es = [0] then none else fin (some (dsP p)) F es

theorem finP_fin {p : Nat} {F : List Bool} {es : List Nat} {r : List Bool × List Nat} (h : finP p F es = some r) :
    fin (some (dsP p)) F es = some r := by
  unfold finP at h; split at h
  · cases h
  · exact h

/-- a TRANSFER of a whole value: owned LOCAL words are consumed; a read-only LOCAL word is kept as the entry 2 if `r` = 2 -/
def trK (r : Nat) : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: es =>
    if e < 4 then (if e ≤ 1 ∨ e = r then (trK r F es).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (trK r F es).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (trK r F1 es).map fun x => (x.1, 1 :: x.2)
    else if e % 4 = r then (trK r F es).map fun x => (x.1, 2 :: x.2)
    else none
/-- the transfer of a branch / body result: no read-only words -/
abbrev tr := trK 0
/-- the transfer of a `let` value: the `let` may be another name for a read-only slot (its slot is then read-only too) -/
abbrev trR := trK 2

/-- branch join: a CONTINUE (no entries) takes the other side -/
def join (a b : List Nat) : Option (List Nat) :=
  if a = [] then some b else if b = [] then some a
  else if a.length = b.length then some (List.zipWith max a b) else none

def orF (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

def notDeadR (F : List Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | w + 1 => !dead F (s + w) && notDeadR F s w

/-- the two word operands of BIN / an IF condition, as the argument list `[a, b]` (`lstA` unfolded) -/
def two (a0 b0 : List Bool × List Nat) : Option (List Bool × List Nat) :=
  if okAll (some [0, 0]) a0.1 0 a0.2 && okAll (some [0, 0]) b0.1 a0.2.length b0.2 then fin (some [0, 0]) b0.1 (a0.2 ++ b0.2)
  else none

mutual
/-- the walk of one node: flags in, flags and entries out (`none` = rejected) -/
def chk (c : Cx) : Nd → List Bool → Option (List Bool × List Nat)
  | .const _, F => some (F, [0])
  | .loc s w, F => if s + w ≤ c.K.length then some (F, locE c.K s w) else none
  | .bin _ a b, F => (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 =>
    (two a0 b0).map fun y => (y.1, [0])
  | .ite _ a b t e, F =>
    (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two a0 b0).bind fun y =>
    (chk c t y.1).bind fun t0 => (tr t0.1 t0.2).bind fun t1 =>
    (chk c e y.1).bind fun e0 => (tr e0.1 e0.2).bind fun e1 =>
    (join t1.2 e1.2).map fun k => (orF t1.1 e1.1, k)
  | .letE s w v b, F =>
    (match v with
      | .pair cs => lstA c cs (some (ro3 ((c.K.drop s).take w))) F []
      | v => chk c v F).bind fun v0 => (trR v0.1 v0.2).bind fun v1 =>
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ v1.2 = (c.K.drop s).take w ∧ notDeadR v1.1 s w = true then
      (chk c b v1.1).bind fun b0 => tr b0.1 b0.2
    else none
  | .pair cs, F => (lstA c cs none F []).bind fun x => fin none x.1 x.2
  | .call i as, F =>
    match c.ps[i]?, c.rs[i]? with
    | some P, some R => (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
    | _, _ =>
      match i == c.ps.length, c.selfR with
      | true, some R =>
        let P := c.K.take c.npw
        (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
      | _, _ => none
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (finP p x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    match e with
    | .pair cs => (lstA c cs (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
    | .call i as =>
      if as.length == 1 && c.ids.getD i false then
        (lstA c as (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
      else (chk c (.call i as) F).bind fun x =>
        if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
    | e' => (chk c e' F).bind fun x =>
      if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
/-- an argument list: children left to right, each checked against its destinations when complete; the fields of a pair
written as an argument are arguments themselves, and the call of an identity def stands for its argument -/
def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    match n with
    | .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
    | .call i as =>
      if as.length == 1 && c.ids.getD i false then (lstA c as ds F es).bind fun x => lstA c r ds x.1 x.2
      else (chk c (.call i as) F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
    | n => (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
end

/-- the value of a `let` whose slots take words of the destinations `ds`: a pair is checked field by field -/
def chkV (c : Cx) (ds : List Nat) : Nd → List Bool → Option (List Bool × List Nat)
  | .pair cs, F => lstA c cs (some ds) F []
  | v, F => chk c v F

theorem chkV_np {c : Cx} {ds : List Nat} {v : Nd} (h : ∀ cs, v ≠ .pair cs) (F : List Bool) : chkV c ds v F = chk c v F := by
  cases v <;> first | rfl | exact absurd rfl (h _)

theorem chk_let (c : Cx) (s w : Nat) (v b : Nd) (F : List Bool) : chk c (.letE s w v b) F =
    (chkV c (ro3 ((c.K.drop s).take w)) v F).bind fun v0 => (trR v0.1 v0.2).bind fun v1 =>
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ v1.2 = (c.K.drop s).take w ∧ notDeadR v1.1 s w = true then
      (chk c b v1.1).bind fun b0 => tr b0.1 b0.2
    else none := by cases v <;> rw [chk] <;> first | rfl | (intro cs h; cases h)

theorem lstA_pair (c : Cx) (cs r : List Nd) (ds : Option (List Nat)) (F : List Bool) (es : List Nat) :
    lstA c (.pair cs :: r) ds F es = (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2 := by rw [lstA]
theorem lstA_id (c : Cx) {i : Nat} {as : List Nd} (hi : idc c.ids (.call i as) = true) (r : List Nd) (ds : Option (List Nat))
    (F : List Bool) (es : List Nat) :
    lstA c (.call i as :: r) ds F es = (lstA c as ds F es).bind fun x => lstA c r ds x.1 x.2 := by
  rw [lstA]; simp only [idc] at hi; rw [ite_eq_left hi]
theorem lstA_cons (c : Cx) {n : Nd} (hn : ∀ cs, n ≠ .pair cs) (hi : idc c.ids n = false) (r : List Nd) (ds : Option (List Nat)) (F : List Bool)
    (es : List Nat) : lstA c (n :: r) ds F es =
      (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none := by
  cases n with
  | pair cs => exact absurd rfl (hn cs)
  | call i as => rw [lstA]; simp only [idc] at hi; rw [ite_eq_right (by rw [hi]; decide)]
  | _ => rw [lstA] <;> simp
/-- a list is its first item, then the rest -/
theorem lstA_split (c : Cx) (n : Nd) (r : List Nd) (ds : Option (List Nat)) (F : List Bool) (es : List Nat) :
    lstA c (n :: r) ds F es = (lstA c [n] ds F es).bind fun x => lstA c r ds x.1 x.2 := by
  by_cases hp : ∃ cs, n = .pair cs
  · obtain ⟨cs, rfl⟩ := hp
    rw [lstA_pair, lstA_pair]; cases lstA c cs ds F es <;> simp [lstA]
  · have hp : ∀ cs, n ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
    cases hi : idc c.ids n with
    | true =>
      cases n with
      | call i as => rw [lstA_id c hi, lstA_id c hi]; cases lstA c as ds F es <;> simp [lstA]
      | _ => simp [idc] at hi
    | false =>
      rw [lstA_cons c hp hi, lstA_cons c hp hi]
      cases chk c n F with
      | none => rfl
      | some x => simp only [Option.bind_some]; split <;> simp [lstA]
/-- one item: its list, for a pair or the call of an identity def; else the item itself -/
theorem lstA_item {c : Cx} {n : Nd} {ds : Option (List Nat)} {F : List Bool} {es : List Nat} {x : List Bool × List Nat}
    (h : lstA c [n] ds F es = some x) : (∃ cs, (n = .pair cs ∨ ∃ i, n = .call i cs) ∧ lstA c cs ds F es = some x) ∨
      ∃ y, chk c n F = some y ∧ x = (y.1, es ++ y.2) := by
  by_cases hp : ∃ cs, n = .pair cs
  · obtain ⟨cs, rfl⟩ := hp
    rw [lstA_pair] at h; obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    simp only [lstA, Option.some.injEq] at h2; subst h2; exact .inl ⟨cs, .inl rfl, h1⟩
  have hp : ∀ cs, n ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
  cases hi : idc c.ids n with
  | true =>
    cases n with
    | call i as =>
      rw [lstA_id c hi] at h; obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      simp only [lstA, Option.some.injEq] at h2; subst h2; exact .inl ⟨as, .inr ⟨i, rfl⟩, h1⟩
    | _ => simp [idc] at hi
  | false =>
    rw [lstA_cons c hp hi] at h; obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · simp only [lstA, Option.some.injEq] at h2; exact .inr ⟨y, h1, h2.symm⟩
    · cases h2
/-- a next state of a loop is a list of one item -/
theorem chk_cont (c : Cx) (e : Nd) (F : List Bool) : chk c (.cont e) F =
    (lstA c [e] (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) := by
  by_cases hp : ∃ cs, e = .pair cs
  · obtain ⟨cs, rfl⟩ := hp
    rw [chk, lstA_pair]; cases lstA c cs (some (stD c.K c.npw)) F [] <;> simp [lstA]
  · have hp : ∀ cs, e ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
    cases hi : idc c.ids e with
    | true =>
      cases e with
      | call i as =>
        rw [lstA_id c hi, chk]; simp only [idc] at hi; rw [ite_eq_left hi]
        cases lstA c as (some (stD c.K c.npw)) F [] <;> simp [lstA]
      | _ => simp [idc] at hi
    | false =>
      have : chk c (.cont e) F = (chk c e F).bind fun x => if okAll (some (stD c.K c.npw)) x.1 0 x.2 then
          (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none := by
        cases e with
        | pair cs => exact absurd rfl (hp cs)
        | call i as => conv => lhs; rw [chk]; simp only [show (as.length == 1 && c.ids.getD i false) = false from hi, Bool.false_eq_true, ite_false]
        | _ => rfl
      rw [this, lstA_cons c hp hi]
      cases chk c e F with
      | none => rfl
      | some x => simp only [Option.bind_some, List.length_nil, List.nil_append]; split <;> simp [lstA]

/-! ## an argument list with its pairs written out (used by the proofs) -/

/-- the arguments of a list: a pair stands for its fields, the call of an identity def for its argument -/
def flat (ids : List Bool) : List Nd → List Nd
  | [] => []
  | .pair cs :: r => flat ids cs ++ flat ids r
  | .call i as :: r => if as.length == 1 && ids.getD i false then flat ids as ++ flat ids r else .call i as :: flat ids r
  | n :: r => n :: flat ids r

/-- `lstA` without the cases of a pair and of an identity: the two operands of BIN and of an IF condition -/
def lstF (oc : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    (chk oc n F).bind fun x => if okAll ds x.1 es.length x.2 then lstF oc r ds x.1 (es ++ x.2) else none

theorem flat_id {ids : List Bool} {i : Nat} {as : List Nd} (hi : idc ids (.call i as) = true) (r : List Nd) :
    flat ids (.call i as :: r) = flat ids as ++ flat ids r := by rw [flat]; simp only [idc] at hi; rw [ite_eq_left hi]

theorem flat_cons {ids : List Bool} {n : Nd} (hn : ∀ cs, n ≠ .pair cs) (hi : idc ids n = false) (r : List Nd) :
    flat ids (n :: r) = n :: flat ids r := by
  cases n with
  | pair cs => exact absurd rfl (hn cs)
  | call i as => rw [flat]; simp only [idc] at hi; rw [ite_eq_right (by rw [hi]; decide)]
  | _ => rw [flat] <;> simp

theorem flat_split (ids : List Bool) (n : Nd) (r : List Nd) : flat ids (n :: r) = flat ids [n] ++ flat ids r := by
  by_cases hp : ∃ cs, n = .pair cs
  · obtain ⟨cs, rfl⟩ := hp; simp [flat]
  · have hp : ∀ cs, n ≠ .pair cs := fun cs h => hp ⟨cs, h⟩
    cases hi : idc ids n with
    | true => cases n with
      | call i as => rw [flat_id hi, flat_id hi]; simp [flat]
      | _ => simp [idc] at hi
    | false => rw [flat_cons hp hi, flat_cons hp hi]; simp [flat]

theorem mem_flat {ids : List Bool} {P : Nd → Prop} {c : Nd} {cs : List Nd}
    (h1 : ∀ d, c = .pair d → ∀ n ∈ flat ids d, P n) (h1' : ∀ i d, c = .call i d → ∀ n ∈ flat ids d, P n) (h2 : P c)
    (h3 : ∀ n ∈ flat ids cs, P n) : ∀ n ∈ flat ids (c :: cs), P n := by
  intro n hn
  by_cases hp : ∃ d, c = Nd.pair d
  · obtain ⟨d, rfl⟩ := hp
    rw [flat] at hn
    exact (List.mem_append.1 hn).elim (h1 d rfl n) (h3 n)
  · cases hi : idc ids c with
    | true =>
      cases c with
      | call i d => rw [flat_id hi] at hn; exact (List.mem_append.1 hn).elim (h1' i d rfl n) (h3 n)
      | _ => simp [idc] at hi
    | false =>
      rw [flat_cons (fun d h => hp ⟨d, h⟩) hi] at hn
      rcases List.mem_cons.1 hn with rfl | hn; exact h2; exact h3 n hn

/-- one def with slot kinds `K`: its result kinds -/
def defOk (ids : List Bool) (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { ps, rs, K, npw := d.npw, ids }
    let F0 := List.replicate d.nslots false
    let r := match d.body with
      | .loop z s =>
        (chk c z F0).bind fun z0 => (tr z0.1 z0.2).bind fun z1 =>
        (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr s0.1 s0.2).bind fun s1 =>
          -- G5: the def's result kinds are the zero arm's (what a self-call was given)
          if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
      | b => (chk c b F0).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2
    r.bind fun k => if k.length = d.nres then some k else none
  else none

/-- the program, defs in order, with per-def slot kinds `Ks` -/
def progI : List Bool → List (List Nat) → List (List Nat) → List (List Nat) → List DefA → Bool
  | _, _, _, [], [] => true
  | ids, ps, rs, K :: Ks, d :: ds =>
    match defOk ids ps rs K d with
    | some R => progI (ids ++ [isId d]) (ps ++ [K.take d.npw]) (rs ++ [R]) Ks ds
    | none => false
  | _, _, _, _, _ => false

/-- the same, with no identity among the defs before -/
def progOk (ps rs Ks : List (List Nat)) (ds : List DefA) : Bool := progI (ps.map fun _ => false) ps rs Ks ds

/-- some slot kinds make every def pass the walk.  No user: theorems use `NanoMain.LinearK` (this plus kinds ≤ 2) -/
def Linear (p : List DefA) : Prop := ∃ Ks, progOk [] [] Ks p = true

end OwnSpec
