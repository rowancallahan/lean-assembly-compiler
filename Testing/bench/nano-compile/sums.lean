/- sums.lean: an input of speed.py with types whose constructors have fields, and `Option`: an expression in prefix form is read and computed. -/
inductive Tok where
  | num (n : UInt64)
  | op (code : UInt64) (args : UInt64)
  | stop

inductive Shape where
  | circle (r : UInt64)
  | rect (w h : UInt64)
  | dot

structure Item where
  tok : Tok
  next : UInt64

def token (inp : List UInt8) (i : UInt64) : Tok :=
  let b := rd inp i
  if b == 0 then .stop
  else if b < 100 then .num b
  else if b < 110 then .op (b - 100) 2
  else .op (b - 110) 1

def item (inp : List UInt8) (i : UInt64) : Item := ⟨token inp i, i + 1⟩

def value (t : Tok) : Option UInt64 :=
  match t with
  | .num n => some n
  | .op _ _ => none
  | .stop => none

def apply (code : UInt64) (a b : Option UInt64) : Option UInt64 :=
  match a with
  | none => none
  | some x =>
    match b with
    | none => none
    | some y =>
      match code with
      | 0 => some (x + y)
      | 1 => some (x * y)
      | 2 => if y == 0 then none else some (x / y)
      | _ => none

def area (s : Shape) : UInt64 :=
  match s with
  | .circle r => r * r * 3
  | .rect w h => w * h
  | .dot => 0

def shape (o : Option UInt64) (k : UInt64) : Shape :=
  match o with
  | none => .dot
  | some x => if k < 3 then .circle x else .rect x k

def find : Nat → List UInt8 → UInt64 → UInt64 → Option UInt64
  | 0, _, _, _ => none
  | n + 1, inp, i, c => if rd inp i == c then some i else find n inp (i + 1) c

def fold : Nat → List UInt8 → UInt64 → Option UInt64 → Option UInt64
  | 0, _, _, acc => acc
  | n + 1, inp, i, acc =>
    let it := item inp i
    match it.tok with
    | .stop => acc
    | .num x => fold n inp it.next (some x)
    | .op c a => fold n inp (it.next + 1) (apply c acc (if a == 2 then value (token inp it.next) else some 1))

def orElse (o : Option UInt64) (d : UInt64) : UInt64 :=
  match o with
  | some x => x
  | none => d

def m (inp : List UInt8) : List UInt8 :=
  let r := fold 100000 inp 0 none
  let k := find 100000 inp 0 9
  put (put (put [] (orElse r 254)) (orElse k 255)) (area (shape r (rd inp 1)))
