/- Nano/Main/SemCore: the meaning `Sem` of a resolved program (word level, buffer capacity κ, `κC`).  It imports the
parser's AST (Nano.Parser.ParSpec) and the tables Nano/Base/OpTab and CmpTab.  `Sem` READS the tables (`binop`, `ev`),
so they are part of the meaning of the source language.  No compiler stage (Gen, Par1, Own, Lex2) is imported. -/
import Nano.Parser.ParSpec
import Nano.Base.OpTab
import Nano.Base.CmpTab

namespace NanoMain
open ParSpec

/-! ## the meaning of a resolved program -/

/-- a slot value: a word, or a buffer (`Buf`, and `List UInt8` other than the input, as words; `put` pushes the word,
the final output keeps the low byte, like Lean's `put` = push `b.toUInt8`) -/
inductive W | w (x : UInt64) | b (l : List UInt64)
  deriving DecidableEq, Repr

/-- why evaluation stopped: a buffer reached its capacity κ (the machine reports −105), a Nat reached 2^64 (`big`, −75), or the AST is ill-formed
(never for a parsed program; see `Testing/notes/archive/NANO_V2_MAIN.md`) -/
inductive Stop | cap | stuck | big
  deriving DecidableEq, Repr

/-- a node's result: a value (`inl`, flat words) or a CONTINUE payload (`inr`) -/
abbrev Out := Except Stop (List W ⊕ List W)

structure Ctx where
  inp : List UInt8
  κ : Nat
  /-- meanings of the defs before the current one -/
  defs : List (List W → Except Stop (List W))

def setSlots (env : List W) (k : Nat) (vs : List W) : Except Stop (List W) :=
  if k + vs.length ≤ env.length then .ok (env.take k ++ vs ++ env.drop (k + vs.length)) else .error .stuck

/-- a binary operator: Lean's value from the operator table (Nano/Base/OpTab, column `lean`: + - * &&& ||| <<< >>> ^^^ / %
for codes 1..10); an unknown code is stuck -/
def binop (op : Nat) (a b : UInt64) : Except Stop UInt64 :=
  if OpTab.OpOk op then .ok ((OpTab.row op).lean a b) else .error .stuck

def push (κ : Nat) (l : List UInt64) (v : UInt64) : Except Stop (List W) :=
  if l.length < κ then .ok [.b (l ++ [v])] else .error .cap

/-- prims (Gen's numbering); arguments flat, the input argument already dropped -/
def prim (cx : Ctx) (p : Nat) (as : List W) : Except Stop (List W) :=
  match p, as with
  | 1, [] => .ok [.w cx.inp.length.toUInt64]
  | 2, [.w i] => .ok [.w (cx.inp.getD i.toNat 0).toUInt64]
  | 3, [] => .ok [.w cx.inp.length.toUInt64]
  | 4, [.b o, .w v] => push cx.κ o v
  | 5, [] => .ok [.b []]
  | 6, [.b l] => .ok [.w l.length.toUInt64]
  | 7, [.b l, .w i] => .ok [.w (l.getD i.toNat 0)]
  | 8, [.b l, .w i, .w v] => .ok [.b (l.set i.toNat v)]
  | 9, [.b l, .w v] => push cx.κ l v
  -- `+ - *` on Nats: Lean's exact result, or the stop exactly when that is 2^64 or more
  | 11, [.w a, .w b] => if a.toNat + b.toNat < 2 ^ 64 then .ok [.w (a + b)] else .error .big
  | 12, [.w a, .w b] => .ok [.w (if a < b then 0 else a - b)]
  | 13, [.w a, .w b] => if a.toNat * b.toNat < 2 ^ 64 then .ok [.w (a * b)] else .error .big
  | _, _ => .error .stuck

def val (r : Out) : Except Stop (List W) :=
  match r with | .ok (.inl v) => .ok v | .ok (.inr _) => .error .stuck | .error e => .error e

/-- the fuel loop: zero arm at fuel 0, else the step arm with slot 0 = fuel − 1; a CONTINUE writes slots 1.. -/
def loopRun (fz fs : List W → Out) : Nat → List W → Except Stop (List W)
  | 0, env => val (fz env)
  | n + 1, env => do
    let env1 ← setSlots env 0 [.w (UInt64.ofNat n)]
    match ← fs env1 with
    | .inl v => pure v
    | .inr st => loopRun fz fs n (← setSlots env1 1 st)

mutual
def ev (cx : Ctx) : Nd → List W → Out
  | .const v, _ => .ok (.inl [.w v])
  | .loc s w, env => if s + w ≤ env.length then .ok (.inl ((env.drop s).take w)) else .error .stuck
  | .bin op a b, env => do
    match ← val (ev cx a env), ← val (ev cx b env) with
    | [.w x], [.w y] => return .inl [.w (← binop op x y)]
    | _, _ => .error .stuck
  | .ite c a b t e, env => do
    match ← val (ev cx a env), ← val (ev cx b env) with
    | [.w x], [.w y] =>
      if CmpTab.CmpOk c then (if CmpTab.sem c x y then ev cx t env else ev cx e env) else .error .stuck
    | _, _ => .error .stuck
  | .letE s w v b, env => do
    let x ← val (ev cx v env)
    if x.length = w then ev cx b (← setSlots env s x) else .error .stuck
  | .pair cs, env => return .inl (← evL cx cs env)
  | .call i as, env => do
    let xs ← evL cx as env
    match cx.defs[i]? with
    | some f => return .inl (← f xs)
    | none => .error .stuck
  | .prim p as, env => do return .inl (← prim cx p (← evL cx as env))
  | .loop z s, env =>
    match env with
    | .w n :: _ => return .inl (← loopRun (fun e => ev cx z e) (fun e => ev cx s e) n.toNat env)
    | _ => .error .stuck
  | .cont e, env => do return .inr (← val (ev cx e env))
def evL (cx : Ctx) : List Nd → List W → Except Stop (List W)
  | [], _ => .ok []
  | n :: r, env => do return (← val (ev cx n env)) ++ (← evL cx r env)
end

/-- one def's meaning, given the meanings of the earlier defs -/
def defMean (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) :
    List W → Except Stop (List W) := fun ps =>
  if ps.length = d.npw ∧ d.npw ≤ d.nslots then do
    let v ← val (ev ⟨inp, κ, ms⟩ d.body (ps ++ List.replicate (d.nslots - d.npw) (.w 0)))
    if v.length = d.nres then pure v else .error .stuck
  else .error .stuck

/-! ## G5: self-calls -/
mutual
/-- every `call i` in the node has `i < n` -/
def callsLt (n : Nat) : Nd → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => callsLt n a && callsLt n b
  | .ite _ a b t e => callsLt n a && callsLt n b && callsLt n t && callsLt n e
  | .letE _ _ v b => callsLt n v && callsLt n b
  | .pair cs => callsLtL n cs
  | .call i as => decide (i < n) && callsLtL n as
  | .prim _ as => callsLtL n as
  | .loop z s => callsLt n z && callsLt n s
  | .cont e => callsLt n e
def callsLtL (n : Nat) : List Nd → Bool
  | [] => true
  | c :: cs => callsLt n c && callsLtL n cs
end

mutual
/-- inside a loop's step arm of def `k`: calls go below `k`, or to `k` itself with the fuel slot as the first argument
(`call k (loc 0 1 :: _)`); no `let` writes slot 0 -/
def selfOkS (k : Nat) : Nd → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => selfOkS k a && selfOkS k b
  | .ite _ a b t e => selfOkS k a && selfOkS k b && selfOkS k t && selfOkS k e
  | .letE s _ v b => decide (0 < s) && selfOkS k v && selfOkS k b
  | .pair cs => selfOkSL k cs
  | .call i as =>
    if i = k then (match as with | .loc 0 1 :: rest => selfOkSL k rest | _ => false)
    else decide (i < k) && selfOkSL k as
  | .prim _ as => selfOkSL k as
  | .loop _ _ => false
  | .cont e => selfOkS k e
def selfOkSL (k : Nat) : List Nd → Bool
  | [] => true
  | c :: cs => selfOkS k c && selfOkSL k cs
end

/-- def `d` as the `k`-th def: a fuel loop whose self-calls are only in the step arm with the fuel slot as fuel (see
`selfOkS`), or a body that calls only earlier defs -/
def SelfOK (k : Nat) (d : DefA) : Bool :=
  match d.body with
  | .loop z s => callsLt k z && selfOkS k s
  | b => callsLt k b

/-- G5: `d`'s meaning with its own self-calls (`call ms.length …`, only in a loop's step arm, fuel = slot 0) answered at
depth `j`; depth 0 answers them `cap` (never reached: `defMeanR_stable`; `cap` keeps every self entry well-kinded for
the progress proof `MainTy.sem_ok`) -/
def defMeanR (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) :
    Nat → List W → Except Stop (List W)
  | 0 => defMean inp κ (ms ++ [fun (_ : List W) => (Except.error Stop.cap : Except Stop (List W))]) d
  | j + 1 => defMean inp κ (ms ++ [defMeanR inp κ ms d j]) d

/-- the depth a call needs: fuel + 1 (the fuel is the first argument word; 0 for anything else) -/
def depthOf : List W → Nat
  | .w n :: _ => n.toNat + 1
  | _ => 0

/-- the depth a call of `d` needs: a fuel loop's (only a loop's step arm self-calls), 0 for any other body -/
def depthD (d : DefA) (ps : List W) : Nat :=
  match d.body with
  | .loop _ _ => depthOf ps
  | _ => 0

/-- G5: one def's meaning, self-calls included (`defMeanR` at the call's own depth) -/
def defMeanX (inp : List UInt8) (κ : Nat) (ms : List (List W → Except Stop (List W))) (d : DefA) :
    List W → Except Stop (List W) := fun ps => defMeanR inp κ ms d (depthD d ps) ps

def means (inp : List UInt8) (κ : Nat) : List (List W → Except Stop (List W)) → List DefA → List (List W → Except Stop (List W))
  | ms, [] => ms
  | ms, d :: r => means inp κ (ms ++ [defMeanX inp κ ms d]) r

/-- **the meaning of a program** on input `inp`: main (the last def, no parameters) returns the output buffer;
its words' low bytes are the output -/
def Sem (κ : Nat) (p : List DefA) (inp : List UInt8) : Except Stop (List UInt8) :=
  match (means inp κ [] p).getLast? with
  | some f => match f [] with
    | .ok [.b l] => .ok (l.map UInt64.toUInt8)
    | .ok _ => .error .stuck
    | .error e => .error e
  | none => .error .stuck

/-- Gen's buffer capacity (`C.g_999`) -/
def κC : Nat := 268435456

/-- an IF on evaluated operands: the comparison table's test picks the arm (the one Sem fact about `ite` the stages use) -/
theorem ev_ite_w {cx : Ctx} {c : Nat} {a b t e : Nd} {env : List W} {x y : UInt64} (hc : CmpTab.CmpOk c)
    (ha : ev cx a env = .ok (.inl [.w x])) (hb : ev cx b env = .ok (.inl [.w y])) :
    ev cx (.ite c a b t e) env = (if CmpTab.sem c x y then ev cx t env else ev cx e env) := by
  simp only [ev, ha, hb, val, bind, Except.bind, ite_eq_left hc]

end NanoMain
