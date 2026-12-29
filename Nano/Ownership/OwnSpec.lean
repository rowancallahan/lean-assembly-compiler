/- Nano/Ownership/OwnSpec: the OWNERSHIP discipline `progOk` of a resolved program (`List ParSpec.DefA`), the
specification of the ownership stage `C.o…` (Nano/Ownership/Own.lean) between the parser (Par1) and the code generator
(Gen).  Why: Gen's BPUSH / BSET / PUT update a buffer IN PLACE, so a program whose meaning (`NanoMain.Sem`, pure)
reads a buffer after it was passed to a mutating use is miscompiled (Testing/notes/archive/NANO_V2_MAIN.md "FINDING").
`progOk` rules such programs out.  Proved and used: `NanoMain.LinearK` (Nano/Main/Sem.lean; `OwnP.own_stage`).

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

/-- destination kinds: 0 word, 1 owned transfer, 2 borrow, 3 read-only only; anything else (4) = no such argument -/
def dest (ds : Option (List Nat)) (o : Nat) : Nat :=
  match ds with | none => 1 | some l => l.getD o 4

/-- prim argument destinations (Gen's numbering: ISIZE 1, RD 2, LEN 3, PUT 4, BNEW 5, BSIZE 6, BGET 7, BSET 8, BPUSH 9) -/
def dsP : Nat → List Nat
  | 2 => [0] | 4 => [1, 0] | 6 => [2] | 7 => [2, 0] | 8 => [1, 0, 0] | 9 => [1, 0] | _ => []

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

def dead (F : List Bool) (s : Nat) : Bool := F.getD s true

/-- one entry reaching destination `d` (checked when its argument is complete) -/
def ok1 (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) && !dead F (e / 4 - 1)
  else if e % 4 = 2 then d == 2 || d == 3
  else false

def okAll (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 F e (dest ds o) && okAll ds F (o + 1) r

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
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (fin (some (dsP p)) x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    match e with
    | .pair cs => (lstA c cs (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
    | e' => (chk c e' F).bind fun x =>
      if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
/-- an argument list: children left to right, each checked against its destinations when complete; the fields of a pair
written as an argument are arguments themselves -/
def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    match n with
    | .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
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
theorem lstA_cons (c : Cx) {n : Nd} (hn : ∀ cs, n ≠ .pair cs) (r : List Nd) (ds : Option (List Nat)) (F : List Bool)
    (es : List Nat) : lstA c (n :: r) ds F es =
      (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none := by
  rw [lstA]; exact fun cs h => hn cs h

/-! ## an argument list with its pairs written out (used by the proofs) -/

/-- the arguments of a list: a pair stands for its fields -/
def flat : List Nd → List Nd
  | [] => []
  | .pair cs :: r => flat cs ++ flat r
  | n :: r => n :: flat r

/-- `lstA` without the pair case -/
def lstF (oc : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    (chk oc n F).bind fun x => if okAll ds x.1 es.length x.2 then lstF oc r ds x.1 (es ++ x.2) else none

theorem flat_cons {n : Nd} (hn : ∀ cs, n ≠ .pair cs) (r : List Nd) : flat (n :: r) = n :: flat r := by
  rw [flat]; exact fun cs h => hn cs h

theorem mem_flat {P : Nd → Prop} {c : Nd} {cs : List Nd}
    (h1 : ∀ d, c = .pair d → ∀ n ∈ flat d, P n) (h2 : P c) (h3 : ∀ n ∈ flat cs, P n) : ∀ n ∈ flat (c :: cs), P n := by
  intro n hn
  by_cases hp : ∃ d, c = Nd.pair d
  · obtain ⟨d, rfl⟩ := hp
    rw [flat] at hn
    exact (List.mem_append.1 hn).elim (h1 d rfl n) (h3 n)
  · rw [flat_cons fun d h => hp ⟨d, h⟩] at hn
    rcases List.mem_cons.1 hn with rfl | hn; exact h2; exact h3 n hn

theorem lstF_append (oc : Cx) (ds : Option (List Nat)) : ∀ (a b : List Nd) (F : List Bool) (es : List Nat),
    lstF oc (a ++ b) ds F es = (lstF oc a ds F es).bind fun x => lstF oc b ds x.1 x.2
  | [], b, F, es => rfl
  | n :: a, b, F, es => by
    simp only [List.cons_append, lstF, Option.bind_assoc]
    congr 1; funext x; split
    · exact lstF_append oc ds a b _ _
    · rfl

theorem lstA_flat (oc : Cx) (ds : Option (List Nat)) : ∀ (cs : List Nd) (F : List Bool) (es : List Nat),
    lstA oc cs ds F es = lstF oc (flat cs) ds F es
  | [], F, es => by rw [lstA, flat, lstF]
  | n :: r, F, es => by
    cases n with
    | pair cs =>
      rw [lstA_pair, flat, lstF_append, lstA_flat oc ds cs]
      congr 1; funext x; exact lstA_flat oc ds r _ _
    | _ =>
      rw [lstA_cons _ (by simp), flat_cons (by simp), lstF]
      congr 1; funext x; split
      · exact lstA_flat oc ds r _ _
      · rfl

/-- one def with slot kinds `K`: its result kinds -/
def defOk (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { ps, rs, K, npw := d.npw }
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
def progOk : List (List Nat) → List (List Nat) → List (List Nat) → List DefA → Bool
  | _, _, [], [] => true
  | ps, rs, K :: Ks, d :: ds =>
    match defOk ps rs K d with
    | some R => progOk (ps ++ [K.take d.npw]) (rs ++ [R]) Ks ds
    | none => false
  | _, _, _, _ => false

/-- some slot kinds make every def pass the walk.  No user: theorems use `NanoMain.LinearK` (this plus kinds ≤ 2) -/
def Linear (p : List DefA) : Prop := ∃ Ks, progOk [] [] Ks p = true

end OwnSpec
