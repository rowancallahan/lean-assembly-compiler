/- Machine bridge (Opus box E): the machine-level semantics of a resolved AST node (`ParSpec.Nd`), the J templates Gen
emits for it, and the side conditions (widths, scoping) the templates need.
* `SC` = the per-def context: npw p, nslots nl, κ, heap base hb, input (c29 = length, inp = bytes), callee semantics
  `fs`, callee npw / nres, callee start word `T`.
* `sv` / `st` : value / tail semantics (`SemW` / `SemT` of EVX*.lean: environment, stack pointer, heap image ↦
  result words and the new heap image; `none` = out of memory / capacity / ill-formed).  It mirrors Gen's code exactly
  (BNEW's room check and that of the prologue in `defS`; a push's own condition holds: Nano/Run/Open.lean).
* `tm` / `tmT` : the J instruction list of a node at word h (exit target X, loop head Hd in tail mode); `lnV` / `lnT`
  their lengths (independent of h, X, Hd).
* `wd` (width), `rd` (slots read before written), `wr` (slots written by lets).  `OkV` / `OkT`: NdRun.lean. -/
import Nano.Run.EVXP
import Nano.Run.Grp
import Nano.Run.Grow
import Nano.Parser.ParSpec
namespace Templates
open CallProbe ParSpec PushW

structure SC where
  p : Nat
  nl : Nat
  κ : Nat
  hb : Nat
  c29 : UInt64
  inp : Nat → UInt64
  fs : Nat → List UInt64 → Nat → Hp → Option (List UInt64 × Hp)
  npwOf : Nat → Nat
  nresOf : Nat → Nat
  T : Nat → Nat
  /-- callable defs: ids below `nd` -/
  nd : Nat
  /-- this def's nres (the width of its root LOOP) -/
  q : Nat

/-! ## widths, reads, writes -/
mutual
def wd (K : SC) : Nd → Nat
  | .const _ => 1
  | .loc _ w => w
  | .bin _ _ _ => 1
  | .ite _ _ _ t _ => wd K t
  | .letE _ _ _ b => wd K b
  | .pair cs => wdL K cs
  | .call id _ => K.nresOf id
  | .prim _ _ => 1
  | .loop _ _ => K.q
  | .cont _ => 0
def wdT (K : SC) : Nd → Nat
  | .ite _ _ _ t _ => wdT K t
  | .letE _ _ _ b => wdT K b
  | .cont _ => 0
  | e => wd K e
def wdL (K : SC) : List Nd → Nat
  | [] => 0
  | c :: cs => wd K c + wdL K cs
end

mutual
def rd : Nd → Nat → Prop
  | .const _ => fun _ => False
  | .loc s w => fun k => s ≤ k ∧ k < s + w
  | .bin _ a b => fun k => rd a k ∨ rd b k
  | .ite _ a b t e => fun k => (rd a k ∨ rd b k) ∨ rd t k ∨ rd e k
  | .letE s w v b => fun k => rd v k ∨ (rd b k ∧ ¬ (s ≤ k ∧ k < s + w))
  | .pair cs => rdL cs
  | .call _ as => rdL as
  | .prim _ as => rdL as
  | .loop z s => fun k => rd z k ∨ rd s k ∨ k = 0
  | .cont e => rd e
def rdL : List Nd → Nat → Prop
  | [] => fun _ => False
  | c :: cs => fun k => rd c k ∨ rdL cs k
end

mutual
def wr (p : Nat) : Nd → Nat → Prop
  | .const _ => fun _ => False
  | .loc _ _ => fun _ => False
  | .bin _ a b => fun k => wr p a k ∨ wr p b k
  | .ite _ a b t e => fun k => (wr p a k ∨ wr p b k) ∨ wr p t k ∨ wr p e k
  | .letE s w v b => fun k => wr p v k ∨ (s ≤ k ∧ k < s + w) ∨ wr p b k
  | .pair cs => wrL p cs
  | .call _ as => wrL p as
  | .prim _ as => wrL p as
  | .loop z s => fun k => (wr p z k ∨ wr p s k) ∨ k < p
  | .cont e => wr p e
def wrL (p : Nat) : List Nd → Nat → Prop
  | [] => fun _ => False
  | c :: cs => fun k => wr p c k ∨ wrL p cs k
end

/-! ## the most words open at once -/
mutual
/-- the most words that a node has on the stack above those that lie there when it starts, its result included -/
def Dp (K : SC) : Nd → Nat
  | .const _ => 1
  | .loc _ w => w
  | .bin _ a b => max (max (Dp K a) (1 + Dp K b)) 1
  | .ite _ a b t e => max (max (max (Dp K a) (1 + Dp K b)) (Dp K t)) (Dp K e)
  | .letE _ _ v b => max (Dp K v) (Dp K b)
  | .pair cs => DpL K cs
  | .call _ as => DpL K as
  | .prim _ as => max (DpL K as) 1
  | .loop z s => max (Dp K z) (Dp K s)
  | .cont e => Dp K e
def DpL (K : SC) : List Nd → Nat
  | [] => 0
  | c :: cs => max (Dp K c) (wd K c + DpL K cs)
end

/-! ## semantics -/

/-- `+ - *` on Nats (prims 11, 12, 13); `none`: the result has no word -/
def natW (pn : Nat) (a b : UInt64) : Option UInt64 :=
  if pn = 12 then some (if a < b then 0 else a - b)
  else if pn = 11 then (if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none)
  else (if a.toNat * b.toNat < 2 ^ 64 then some (a * b) else none)
/-- their code at word q (Gen's g87): both operands popped to one place; a result without a word: a0 := 75 and 0 − 75, then word 2 -/
def natT (pn q : Nat) : List J :=
  popT 8 ++ ((if pn = 12 then [.bgeu 5 6 2, .addi 5 6 0, .alu 2 5 5 6]
    else if pn = 11 then [.alu 1 5 5 6, .bgeu 5 6 4, .addi 10 0 75, .alu 2 10 0 10, .jal 0 (((2 : Nat) : Int) - ((q + 7 : Nat) : Int))]
    else [.alu 3 7 5 6, .alu 9 14 7 5, .bgeu 14 6 4, .addi 10 0 75, .alu 2 10 0 10, .jal 0 (((2 : Nat) : Int) - ((q + 8 : Nat) : Int)), .addi 5 7 0]) ++ [.sd 5 31 0])
def natL (pn : Nat) : Nat := if pn = 12 then 7 else if pn = 11 then 9 else 11
theorem natT_len (pn q : Nat) : (natT pn q).length = natL pn := by
  unfold natT natL; split
  · rfl
  · split <;> rfl

/-- the prim closings' semantics (by Gen's prim number) -/
def primF1 (K : SC) (pn : Nat) : UInt64 → Nat → Hp → Option (UInt64 × Hp) :=
  if pn = 2 then rdF1 K.c29 K.inp else bsizeF K.hb
def primF2 (K : SC) (pn : Nat) : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp) :=
  if pn = 7 then bgetF K.hb else if 10 < pn then (fun a b _ H => (natW pn a b).map (·, H)) else bpushF K.hb

/-- A2': the signed IF `ite 2 (bin 1 (loc s 1) (const 2^63)) (bin 1 (loc s' 1) (const 2^63))` (Gen.g57): its two slots.
Gen loads the two locals and branches with `blt` (cmp 3), so its semantics, templates and lengths are those of
`ite 3 (loc s 1) (loc s' 1)`. -/
def sigS (c : Nat) (a b : Nd) : Option (Nat × Nat) :=
  match c, a, b with
  | 2, .bin 1 (.loc s 1) (.const u), .bin 1 (.loc s' 1) (.const u') =>
    if u = 9223372036854775808 ∧ u' = 9223372036854775808 then some (s, s') else none
  | _, _, _ => none

theorem sigS_eq {c : Nat} {a b : Nd} {s s' : Nat} (h : sigS c a b = some (s, s')) :
    c = 2 ∧ a = .bin 1 (.loc s 1) (.const 9223372036854775808) ∧ b = .bin 1 (.loc s' 1) (.const 9223372036854775808) := by
  unfold sigS at h
  split at h
  · split at h
    · rename_i hu; obtain ⟨rfl, rfl⟩ := hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · simp at h
  · simp at h

/-- a leaf right operand's load to t1 (`leafR`) -/
def leafJ (p : Nat) : Nd → Option (List J)
  | .const v => some (liT 6 v)
  | .loc s 1 => some [.ld 6 8 (offOf p s)]
  | _ => none
/-- the right operand `b` (its pushing code `l`) and both operands brought to t0, t1 (Gen's item 13); `z` = 16: both
popped (IF), `z` = 8: the left one's cell stays, for BIN's result -/
def rightT (p : Nat) (b : Nd) (z : Nat) (l : List J) : List J := match leafJ p b with
  | some lf => lf ++ (if z = 16 then [.addi 31 31 8] else [])
  | none => l ++ popT z
def rightL (b : Nd) (z n : Nat) : Nat := match leafJ 0 b with
  | some lf => lf.length + (if z = 16 then 1 else 0)
  | none => n + 3
theorem rightT_len (p : Nat) (b : Nd) (z : Nat) (l : List J) : (rightT p b z l).length = rightL b z l.length := by
  have key : ∀ q, (leafJ q b).map List.length = (leafJ 0 b).map List.length := by
    intro q; unfold leafJ; split <;> rfl
  have k := key p
  unfold rightT rightL
  cases h1 : leafJ p b <;> cases h2 : leafJ 0 b <;> rw [h1, h2] at k <;> simp at k
  · simp [popT]
  · by_cases hz : z = 16 <;> simp [k, hz]
@[simp] theorem rightL_loc (s n : Nat) : rightL (.loc s 1) 16 n = 2 := rfl

/-- the operands' template length of an IF: the signed IF's two one-word loads, else the operands' own -/
def sigLen (c : Nat) (a b : Nd) (la lb : Nat) : Nat := match sigS c a b with | some _ => 3 + 2 | none => la + lb
theorem sigLen_some {c : Nat} {a b : Nd} {la lb : Nat} {s s' : Nat} (h : sigS c a b = some (s, s')) :
    sigLen c a b la lb = 5 := by simp [sigLen, h]
theorem sigLen_none {c : Nat} {a b : Nd} {la lb : Nat} (h : sigS c a b = none) : sigLen c a b la lb = la + lb := by
  simp [sigLen, h]

/-- a PRIM's semantics on its operands' `SA` (Gen's g32) -/
def primS (K : SC) (pn : Nat) (SA : SemW) : SemW :=
  if pn = 1 ∨ pn = 3 then leafS (fun _ => K.c29)
  else if pn = 5 then one (fun _ => takeS K.hb iniSize)
  else if pn = 2 ∨ pn = 6 then fin1S SA (primF1 K pn)
  else if pn = 8 then fin3S SA (bsetF K.hb)
  else fin2S SA (primF2 K pn)

/-- **a right operand that needs no push** (Gen's g71): a constant or a one-word local; its value -/
def leafR : Nd → Option (Env → UInt64)
  | .const v => some (fun _ => v)
  | .loc s 1 => some (fun env => env s)
  | _ => none
/-- the right operand of a BIN or a compare: a leaf goes to a register, so there is no room check -/
def rightS (b : Nd) (S : SemW) : SemW := match leafR b with
  | some V => fun env _ H => some ([V env], H)
  | none => S
theorem rightS_some {b : Nd} {S : SemW} {V : Env → UInt64} (h : leafR b = some V) :
    rightS b S = fun env _ H => some ([V env], H) := by simp [rightS, h]
theorem rightS_none {b : Nd} {S : SemW} (h : leafR b = none) : rightS b S = S := by simp [rightS, h]

/-- **the statement `let s := free j`** (one word, prim 10 on slot `j`): Gen's pattern g59; its slot `j` -/
def frV : Nat → Nd → Option Nat
  | 1, .prim 10 [.loc j 1] => some j
  | _, _ => none
theorem frV_some {w j : Nat} {v : Nd} (h : frV w v = some j) : w = 1 ∧ v = .prim 10 [.loc j 1] := by
  unfold frV at h; split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
  · cases h

/-- the block whose number is in slot `j` goes to the list of free blocks; the statement's value is 0 -/
def freeS (hb j : Nat) : SemW := fun env _ H => (bufInfo hb H (env j)).bind fun _ => (giveS hb (env j) H).map fun H' => ([0], H')
/-- what a LET's right side means, takes and emits: that of `free` in the first case, else the given one -/
def letV (hb : Nat) : Option Nat → SemW → SemW | some j, _ => freeS hb j | none, S => S
def letL : Option Nat → Nat → Nat | some _, _ => 3 | none, n => n
def letC (p s h : Nat) : Option Nat → List J → List J
  | some j, _ => [.ld 5 8 (slotOff p j), .jal 1 ((11 : Int) - ((h + 1 : Nat) : Int)), .sd 0 8 (slotOff p s)]
  | none, l => l
theorem letC_len (p s h : Nat) (o : Option Nat) (l : List J) : (letC p s h o l).length = letL o l.length := by cases o <;> rfl

mutual
def sv (K : SC) : Nd → SemW
  | .const v => leafS (fun _ => v)
  | .loc s w => localS s w
  | .bin op a b => fin2S (pairS 1 (sv K a) (rightS b (sv K b))) (aluF2 op)
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifS 3 (pairS 1 (localS s 1) (rightS (.loc s' 1) (localS s' 1))) (sv K t) (sv K e)
    | none => ifS c (pairS 1 (sv K a) (rightS b (sv K b))) (sv K t) (sv K e)
  | .letE s w v b => letS s w (letV K.hb (frV w v) (sv K v)) (sv K b)
  | .pair cs => svL K cs
  | .call id as => callS (K.npwOf id) (svL K as) (K.fs id)
  | .prim pn as => primS K pn (svL K as)
  | .loop z s => loopS K.p (st K z) (st K s)
  | .cont _ => fun _ _ _ => none
def st (K : SC) : Nd → SemT
  | .ite c a b t e => match sigS c a b with
    | some (s, s') => ifTS 3 (pairS 1 (localS s 1) (rightS (.loc s' 1) (localS s' 1))) (st K t) (st K e)
    | none => ifTS c (pairS 1 (sv K a) (rightS b (sv K b))) (st K t) (st K e)
  | .letE s w v b => letTS s w (letV K.hb (frV w v) (sv K v)) (st K b)
  | .cont e => contS (sv K e)
  | e => exitS (sv K e)
def svL (K : SC) : List Nd → SemW
  | [] => nilS
  | c :: cs => pairS (wd K c) (sv K c) (svL K cs)
end

/-! ## templates -/

def primLen (K : SC) (pn : Nat) : Nat :=
  if pn = 1 ∨ pn = 3 then 3 else if pn = 5 then 1 else if pn = 2 then 6 else if pn = 6 then 2
  else if pn = 7 then 10 else if pn = 8 then 9 else if 10 < pn then natL pn else 12

def primT (K : SC) (pn q : Nat) : List J :=
  if pn = 1 ∨ pn = 3 then lenT else if pn = 5 then [.jal 1 (((25 : Nat) : Int) - (q : Int))] else if pn = 2 then rdT else if pn = 6 then bsizeT
  else if pn = 7 then bgetT else if pn = 8 then bsetT else if 10 < pn then natT pn q else bpushT 53 q

/-- the words that a leaf operand pushes, else [] (Gen's g74) -/
def leafN : Nd → List PW
  | .const v => [.c v]
  | .loc s w => slotsW s w
  | _ => []
/-- the leaves at the front of an operand list that fit in b words: how many, and their words (Gen's g75) -/
def ldN : Nat → List Nd → Nat
  | _, [] => 0
  | b, c :: cs => if leafN c ≠ [] ∧ (leafN c).length ≤ b then ldN (b - (leafN c).length) cs + 1 else 0
def ldW : Nat → List Nd → List PW
  | _, [] => []
  | b, c :: cs => if leafN c ≠ [] ∧ (leafN c).length ≤ b then leafN c ++ ldW (b - (leafN c).length) cs else []

mutual
def lnV (K : SC) : Nd → Nat
  | .const v => (liT 5 v).length + 2
  | .loc _ w => 3 * w
  | .bin op a b => lnV K a + rightL b 8 (lnV K b) + binOL op
  | .ite c a b t e => sigLen c a b (lnV K a) (rightL b 16 (lnV K b)) + 3 + lnV K t + lnV K e
  | .letE _ w v b => letL (frV w v) (lnV K v + popL w) + lnV K b
  | .pair cs => grpL (ldW cap cs) + lnR K cs (ldN cap cs)
  | .call _ as => grpL (ldW cap as) + lnR K as (ldN cap as) + 1
  | .prim pn as => grpL (ldW cap as) + lnR K as (ldN cap as) + primLen K pn
  | .loop z s => 3 + lnT K z + 2 + lnT K s
  | .cont _ => 0
def lnT (K : SC) : Nd → Nat
  | .ite c a b t e => sigLen c a b (lnV K a) (rightL b 16 (lnV K b)) + 3 + lnT K t + lnT K e
  | .letE _ w v b => letL (frV w v) (lnV K v + popL w) + lnT K b
  | .cont e => lnV K e + popL (K.p - 1) + 1
  | e => lnV K e + 1
/-- the operands behind the first m, one after the other -/
def lnR (K : SC) : List Nd → Nat → Nat
  | [], _ => 0
  | _ :: cs, m + 1 => lnR K cs m
  | c :: cs, 0 => lnV K c + lnR K cs 0
end
/-- an operand list: the group, then the other operands -/
def lnL (K : SC) (cs : List Nd) : Nat := grpL (ldW cap cs) + lnR K cs (ldN cap cs)

mutual
def tm (K : SC) : Nd → Nat → List J
  | .const v, _ => constT v
  | .loc s w, _ => localT K.p s w
  | .bin op a b, h => tm K a h ++ rightT K.p b 8 (tm K b (h + lnV K a)) ++ binO op
  | .ite c a b t e, h => match sigS c a b with
    | some (s, s') => localT K.p s 1 ++ rightT K.p (.loc s' 1) 16 (localT K.p s' 1) ++ brHd 3 (lnV K t) ++
      tm K t (h + 5 + 2) ++ [.jal 0 ((lnV K e : Int) + 1)] ++ tm K e (h + 5 + 3 + lnV K t)
    | none => tm K a h ++ rightT K.p b 16 (tm K b (h + lnV K a)) ++ brHd c (lnV K t) ++
      tm K t (h + lnV K a + rightL b 16 (lnV K b) + 2) ++ [.jal 0 ((lnV K e : Int) + 1)] ++
      tm K e (h + lnV K a + rightL b 16 (lnV K b) + 3 + lnV K t)
  | .letE s w v b, h => letC K.p s h (frV w v) (tm K v h ++ popN K.p s w) ++ tm K b (h + letL (frV w v) (lnV K v + popL w))
  | .pair cs, h => grpT K.p (ldW cap cs) ++ tmR K cs (ldN cap cs) (h + grpL (ldW cap cs))
  | .call id as, h => grpT K.p (ldW cap as) ++ tmR K as (ldN cap as) (h + grpL (ldW cap as)) ++
      [.jal 1 ((K.T id : Int) - ((h + lnL K as : Nat) : Int))]
  | .prim pn as, h => grpT K.p (ldW cap as) ++ tmR K as (ldN cap as) (h + grpL (ldW cap as)) ++ primT K pn (h + lnL K as)
  | .loop z s, h => loopHead K.p ((h + 3 + lnT K z : Nat) - ((h + 2 : Nat) : Int)) ++
      tmT K z (h + 3) (h + (3 + lnT K z + 2 + lnT K s)) h ++ loopDec K.p ++
      tmT K s (h + 3 + lnT K z + 2) (h + (3 + lnT K z + 2 + lnT K s)) h
  | .cont _, _ => []
def tmT (K : SC) : Nd → Nat → Nat → Nat → List J
  | .ite c a b t e, h, X, Hd => match sigS c a b with
    | some (s, s') => localT K.p s 1 ++ rightT K.p (.loc s' 1) 16 (localT K.p s' 1) ++ brHd 3 (lnT K t) ++
      tmT K t (h + 5 + 2) X Hd ++ [.jal 0 ((lnT K e : Int) + 1)] ++ tmT K e (h + 5 + 3 + lnT K t) X Hd
    | none => tm K a h ++ rightT K.p b 16 (tm K b (h + lnV K a)) ++ brHd c (lnT K t) ++
      tmT K t (h + lnV K a + rightL b 16 (lnV K b) + 2) X Hd ++ [.jal 0 ((lnT K e : Int) + 1)] ++
      tmT K e (h + lnV K a + rightL b 16 (lnV K b) + 3 + lnT K t) X Hd
  | .letE s w v b, h, X, Hd => letC K.p s h (frV w v) (tm K v h ++ popN K.p s w) ++ tmT K b (h + letL (frV w v) (lnV K v + popL w)) X Hd
  | .cont e, h, _, Hd => tm K e h ++ popN K.p 1 (K.p - 1) ++
      [.jal 0 ((Hd : Int) - ((h + lnV K e + popL (K.p - 1) : Nat) : Int))]
  | e, h, X, _ => tm K e h ++ [.jal 0 ((X : Int) - ((h + lnV K e : Nat) : Int))]
def tmR (K : SC) : List Nd → Nat → Nat → List J
  | [], _, _ => []
  | _ :: cs, m + 1, h => tmR K cs m h
  | c :: cs, 0, h => tm K c h ++ tmR K cs 0 (h + lnV K c)
end
def tmL (K : SC) (cs : List Nd) (h : Nat) : List J := grpT K.p (ldW cap cs) ++ tmR K cs (ldN cap cs) (h + grpL (ldW cap cs))
theorem lnL_nil (K : SC) : lnL K [] = 0 := by simp [lnL, ldW, ldN, lnR]
theorem lnL_def (K : SC) (cs : List Nd) : grpL (ldW cap cs) + lnR K cs (ldN cap cs) = lnL K cs := rfl
theorem tmL_def (K : SC) (cs : List Nd) (h : Nat) :
    grpT K.p (ldW cap cs) ++ tmR K cs (ldN cap cs) (h + grpL (ldW cap cs)) = tmL K cs h := rfl

/-! ## the IF head as data -/

/-- **the head of an IF** (STRUCTURE_SURVEY_1 S2): the comparison-table row of Gen's branch and the two operand nodes Gen
compiles. The signed IF (`sigS`, A2') has the head `⟨3, loc s 1, loc s' 1⟩`, every other IF `⟨c, a, b⟩`; a comparison
with its own table row needs no pattern and is the second form. -/
structure IfHd where
  cmp : Nat
  a : Nd
  b : Nd

def ifHdOf (c : Nat) (a b : Nd) : IfHd :=
  match sigS c a b with
  | some (s, s') => ⟨3, .loc s 1, .loc s' 1⟩
  | none => ⟨c, a, b⟩

theorem ifHdOf_some {c : Nat} {a b : Nd} {s s' : Nat} (h : sigS c a b = some (s, s')) :
    ifHdOf c a b = ⟨3, .loc s 1, .loc s' 1⟩ := by simp [ifHdOf, h]
theorem ifHdOf_none {c : Nat} {a b : Nd} (h : sigS c a b = none) : ifHdOf c a b = ⟨c, a, b⟩ := by simp [ifHdOf, h]

/-- a head is a plain IF: no pattern is left in it -/
theorem ifHdOf_plain (c : Nat) (a b : Nd) : sigS (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b = none := by
  cases h : sigS c a b with
  | none => rw [ifHdOf_none h]; exact h
  | some q => obtain ⟨s, s'⟩ := q; rw [ifHdOf_some h]; rfl

/-- **semantics, template and length of an IF read only its head** (one lemma per function; the node lemmas of a
stage use these instead of splitting on `sigS`) -/
theorem sv_ite (K : SC) (c : Nat) (a b t e : Nd) : sv K (.ite c a b t e) =
    ifS (ifHdOf c a b).cmp (pairS 1 (sv K (ifHdOf c a b).a) (rightS (ifHdOf c a b).b (sv K (ifHdOf c a b).b))) (sv K t) (sv K e) := by
  cases h : sigS c a b with
  | none => simp [sv, h, ifHdOf_none h]
  | some q => obtain ⟨s, s'⟩ := q; simp [sv, h, ifHdOf_some h]
theorem st_ite (K : SC) (c : Nat) (a b t e : Nd) : st K (.ite c a b t e) =
    ifTS (ifHdOf c a b).cmp (pairS 1 (sv K (ifHdOf c a b).a) (rightS (ifHdOf c a b).b (sv K (ifHdOf c a b).b))) (st K t) (st K e) := by
  cases h : sigS c a b with
  | none => simp [st, h, ifHdOf_none h]
  | some q => obtain ⟨s, s'⟩ := q; simp [st, sv, h, ifHdOf_some h]
theorem lnV_ite (K : SC) (c : Nat) (a b t e : Nd) : lnV K (.ite c a b t e) =
    lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 3 + lnV K t + lnV K e := by
  cases h : sigS c a b with
  | none => simp [lnV, sigLen, h, ifHdOf_none h]
  | some q => obtain ⟨s, s'⟩ := q; simp [lnV, sigLen, h, ifHdOf_some h]
theorem lnT_ite (K : SC) (c : Nat) (a b t e : Nd) : lnT K (.ite c a b t e) =
    lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 3 + lnT K t + lnT K e := by
  cases h : sigS c a b with
  | none => simp [lnT, sigLen, h, ifHdOf_none h]
  | some q => obtain ⟨s, s'⟩ := q; simp [lnT, lnV, sigLen, h, ifHdOf_some h]
theorem tm_ite (K : SC) (c : Nat) (a b t e : Nd) (h : Nat) : tm K (.ite c a b t e) h =
    tm K (ifHdOf c a b).a h ++ rightT K.p (ifHdOf c a b).b 16 (tm K (ifHdOf c a b).b (h + lnV K (ifHdOf c a b).a)) ++ brHd (ifHdOf c a b).cmp (lnV K t) ++
      tm K t (h + lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 2) ++ [.jal 0 ((lnV K e : Int) + 1)] ++
      tm K e (h + lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 3 + lnV K t) := by
  cases hs : sigS c a b with
  | none => simp [tm, hs, ifHdOf_none hs]
  | some q => obtain ⟨s, s'⟩ := q; simp [tm, lnV, hs, ifHdOf_some hs]
theorem tmT_ite (K : SC) (c : Nat) (a b t e : Nd) (h X Hd : Nat) : tmT K (.ite c a b t e) h X Hd =
    tm K (ifHdOf c a b).a h ++ rightT K.p (ifHdOf c a b).b 16 (tm K (ifHdOf c a b).b (h + lnV K (ifHdOf c a b).a)) ++ brHd (ifHdOf c a b).cmp (lnT K t) ++
      tmT K t (h + lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 2) X Hd ++ [.jal 0 ((lnT K e : Int) + 1)] ++
      tmT K e (h + lnV K (ifHdOf c a b).a + rightL (ifHdOf c a b).b 16 (lnV K (ifHdOf c a b).b) + 3 + lnT K t) X Hd := by
  cases hs : sigS c a b with
  | none => simp [tmT, hs, ifHdOf_none hs]
  | some q => obtain ⟨s, s'⟩ := q; simp [tmT, tm, lnV, hs, ifHdOf_some hs]

/-- so an IF is, for all of them, the plain IF of its head -/
theorem ite_hd (K : SC) (c : Nat) (a b t e : Nd) :
    sv K (.ite c a b t e) = sv K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) ∧
    st K (.ite c a b t e) = st K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) ∧
    lnV K (.ite c a b t e) = lnV K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) ∧
    lnT K (.ite c a b t e) = lnT K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) ∧
    (∀ (h : Nat), tm K (.ite c a b t e) h = tm K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) h) ∧
    (∀ (h X Hd : Nat), tmT K (.ite c a b t e) h X Hd =
      tmT K (.ite (ifHdOf c a b).cmp (ifHdOf c a b).a (ifHdOf c a b).b t e) h X Hd) := by
  have p := ifHdOf_plain c a b
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun h X Hd => ?_⟩
  · rw [sv_ite]; simp only [sv, p]
  · rw [st_ite]; simp only [st, p]
  · rw [lnV_ite]; simp only [lnV, sigLen, p]
  · rw [lnT_ite]; simp only [lnT, sigLen, p]
  · rw [tm_ite]; simp only [tm, p]
  · rw [tmT_ite]; simp only [tmT, p]

/-! ## template lengths -/

theorem primT_len (K : SC) (pn q : Nat) : (primT K pn q).length = primLen K pn := by
  unfold primT primLen
  by_cases h1 : pn = 1 ∨ pn = 3
  · simp [h1, lenT, push]
  · simp only [h1, ite_false]
    by_cases h5 : pn = 5
    · simp [h5]
    · simp only [h5, ite_false]
      by_cases h2 : pn = 2
      · simp [h2, rdT]
      · simp only [h2, ite_false]
        by_cases h6 : pn = 6
        · simp [h6, bsizeT]
        · simp only [h6, ite_false]
          by_cases h7 : pn = 7
          · simp [h7, bgetT]
          · simp only [h7, ite_false]
            by_cases h8 : pn = 8
            · simp [h8, bsetT]
            · by_cases h10 : 10 < pn <;> simp [h8, h10, bpushT, natT_len]

mutual
theorem tm_len (K : SC) : ∀ (e : Nd) (h : Nat), (tm K e h).length = lnV K e
  | .const v, h => by simp [tm, lnV, constT, push]; try omega
  | .loc s w, h => by simp [tm, lnV, localT_len]; try omega
  | .bin op a b, h => by simp [tm, lnV, binO_len, rightT_len, tm_len K a, tm_len K b]; try omega
  | .ite c a b t e, h => by
    simp only [tm, lnV]
    split
    next s s' hs => simp [sigLen_some hs, brHd, rightT_len, localT_len, tm_len K t, tm_len K e]; try omega
    next hs => simp [sigLen_none hs, brHd, rightT_len, tm_len K a, tm_len K b, tm_len K t, tm_len K e]; try omega
  | .letE s w v b, h => by simp [tm, lnV, letC_len, popN_len, tm_len K v, tm_len K b]
  | .pair cs, h => by simp [tm, lnV, grpT_len, tmR_len K cs]
  | .call id as, h => by simp [tm, lnV, grpT_len, tmR_len K as]; try omega
  | .prim pn as, h => by simp [tm, lnV, grpT_len, tmR_len K as, primT_len]; try omega
  | .loop z s, h => by simp [tm, lnV, loopHead, loopDec, tmT_len K z, tmT_len K s]; try omega
  | .cont _, h => by simp [tm, lnV]; try omega
theorem tmT_len (K : SC) : ∀ (e : Nd) (h X Hd : Nat), (tmT K e h X Hd).length = lnT K e
  | .ite c a b t e, h, X, Hd => by
    simp only [tmT, lnT]
    split
    next s s' hs => simp [sigLen_some hs, brHd, rightT_len, localT_len, tmT_len K t, tmT_len K e]; try omega
    next hs => simp [sigLen_none hs, brHd, rightT_len, tm_len K a, tm_len K b, tmT_len K t, tmT_len K e]; try omega
  | .letE s w v b, h, X, Hd => by simp [tmT, lnT, letC_len, popN_len, tm_len K v, tmT_len K b]
  | .cont e, h, X, Hd => by simp [tmT, lnT, popN_len, tm_len K e]; try omega
  | .const v, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.const v)]
  | .loc s w, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.loc s w)]
  | .bin op a b, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.bin op a b)]
  | .pair cs, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.pair cs)]
  | .call id as, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.call id as)]
  | .prim pn as, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.prim pn as)]
  | .loop z s, h, X, Hd => by simp only [tmT, lnT]; simp [tm_len K (.loop z s)]
theorem tmR_len (K : SC) : ∀ (cs : List Nd) (m h : Nat), (tmR K cs m h).length = lnR K cs m
  | [], m, h => by simp [tmR, lnR]
  | _ :: cs, m + 1, h => by simp [tmR, lnR, tmR_len K cs]
  | c :: cs, 0, h => by simp [tmR, lnR, tm_len K c, tmR_len K cs]
end
theorem tmL_len (K : SC) (cs : List Nd) (h : Nat) : (tmL K cs h).length = lnL K cs := by
  simp [tmL, lnL, grpT_len, tmR_len]

end Templates
