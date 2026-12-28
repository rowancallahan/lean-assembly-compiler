/- types.lean: an input of speed.py with short forms, structures, enums and Bool: a small stack machine that reads its program from the input. -/
structure P where
  x : UInt64
  y : UInt64

structure State where
  pos : UInt64
  acc : UInt64
  best : P
  steps : UInt64

inductive Op where
  | push | add | sub | swap | jump | stop
  deriving DecidableEq

inductive Dir where
  | up
  | down

def decode (b : UInt64) : Op :=
  match b with
  | 1 => .push
  | 2 => .add
  | 3 => .sub
  | 4 => .swap
  | 5 => .jump
  | _ => .stop

def arity (o : Op) : UInt64 :=
  match o with
  | .push | .jump => 1
  | _ => 0

def isEnd (o : Op) (left : UInt64) : Bool := o == .stop || left == 0

def turn (d : Dir) : Dir :=
  match d with
  | .up => .down
  | .down => .up

def mirror (p : P) : P := ⟨p.y, p.x⟩

def larger (p q : P) : P :=
  let a := p.x + p.y
  let b := q.x + q.y
  if a < b then q else p

def step (s : State) (o : Op) (arg : UInt64) : State :=
  match o with
  | .push => { s with acc := arg, best := { s.best with x := arg }, steps := s.steps + 1 }
  | .add => { s with acc := s.acc + s.best.x, steps := s.steps + 1 }
  | .sub => { s with acc := s.acc - s.best.y, steps := s.steps + 1 }
  | .swap => { s with best := mirror s.best, steps := s.steps + 1 }
  | .jump => { s with pos := arg, steps := s.steps + 1 }
  | .stop => s

/-- one instruction after the other, at most `n` -/
def go (n : Nat) (inp : List UInt8) (size : UInt64) (s : State) : State :=
  match n with
  | 0 => s
  | k + 1 =>
    let o := decode (rd inp s.pos)
    if isEnd o (size - s.pos) then s
    else
      let arg := rd inp (s.pos + 1)
      let t := step { s with pos := s.pos + 1 + arity o } o arg
      go k inp size { t with best := larger t.best ⟨t.acc, t.steps⟩ }

def walk : Nat → Dir → P → P
  | 0, _, p => p
  | n + 1, d, p =>
    match d with
    | .up => walk n (turn d) { p with x := p.x + 1 }
    | .down => walk n (turn d) { p with y := p.y + 2 }

def m (inp : List UInt8) : List UInt8 :=
  let s := go 100000 inp (len inp) ⟨0, 0, ⟨1, 2⟩, 0⟩
  let q := walk 10 .up s.best
  let ok := s.steps < 100000 && s.pos != 0
  if ok then put (put (put [] s.acc) q.x) q.y else put (put [] q.x) 255
