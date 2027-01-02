# What programs can use now that they could not before

"Before" is nano without constructors with fields (3fadf1b3a, 2026-12-28): it refuses examples 1 to 4. nano takes each of them now and gives Lean's answer.

## 1. `Option`: an answer that may be missing

```lean
def safeDiv (a b : UInt64) : Option UInt64 := if b == 0 then none else some (a / b)
def m (x : List UInt8) : List UInt8 :=
  match safeDiv (rd x 0) (rd x 1) with
  | none => put [] 255
  | some q => put [] q
```

## 2. `Option` as the result of a loop

```lean
def find (n : Nat) (x : List UInt8) (c i : UInt64) : Option UInt64 :=
  match n with
  | 0 => none
  | k + 1 => if rd x i == c then some i else find k x c (i + 1)
def m (x : List UInt8) : List UInt8 :=
  match find (len' x) x 5 0 with
  | none => put [] 255
  | some i => put [] i
```

## 3. Types whose constructors have fields

```lean
inductive Shape where
  | circle (r : UInt64)
  | rect (w h : UInt64)
def area (s : Shape) : UInt64 :=
  match s with
  | .circle r => 3 * r * r
  | .rect w h => w * h
def m (x : List UInt8) : List UInt8 :=
  put [] (area (if rd x 0 == 0 then .circle (rd x 1) else .rect (rd x 0) (rd x 1)))
```

## 4. Both together: an `Option` of a structure

```lean
structure Entry where
  key : UInt64
  val : UInt64
def entry (x : List UInt8) (i : UInt64) : Option Entry :=
  if i + 1 < len x then some ⟨rd x i, rd x (i + 1)⟩ else none
def m (x : List UInt8) : List UInt8 :=
  match entry x 0 with
  | none => put [] 255
  | some e => put (put [] e.key) e.val
```

## 5. Error numbers: for the caller, not for the program

A run reports a status beside its output. The numbers are Linux's, negated. **A program cannot choose its status**: it must write its own errors into its output (the 255 above).

| status | meaning | before |
|---|---|---|
| 0 | the output is the right answer, also if it is empty | 1 for an empty output |
| -12 (`ENOMEM`) | too little work memory; no output | -1 |
| -34 (`ERANGE`) | the output is longer than its block; no output | -3 |
| -105 (`ENOBUFS`) | a full list; only code of the unproven ARM prototype (`GenArm`), whose lists do not grow | -2 |

The program below ends with 0 if it has enough work memory, and with -12 if not:

```lean
def grow : Nat → UInt64 → Buf → Buf
  | 0, a, o => o
  | n + 1, a, o => grow n a (bpush o a)
def m (x : List UInt8) : List UInt8 := put [] (bsize (grow 1000000 1 bnew))
```

If the compiler itself refuses a program, the runner prints `nano: program refused` and exits with 4.

## Still refused

* `getD`, `isSome`, `== none`, `if let`, `do`: write a `match`.
* A type that contains itself (`inductive Tree | node (l r : Tree)`): how such values are kept in memory is not decided.
* A constructor that leaves out a list which another constructor has, and `none : Option O` if `O` has a list (README, "Structures with buffers").
* A type with more than 62 constructors, with fields or without.
* A type with too many fields: those of all its constructors count together. In a small function that does a `match` on it, 12 fit (one field each: 13); next to other variables fewer. Constructors without a field do not count: 62 of them, two with a field, work.
* An operation of `UInt64` written by its name, to the left of an operand that contains a shift, in the same formula or comparison (accepted before 2027-01-01):

  | refused | write |
  |---|---|
  | `UInt64.add a b + (b <<< 2)` | `(b <<< 2) + UInt64.add a b` or `a + b + (b <<< 2)` |
  | `UInt64.xor a b + (b >>> 2)` | `(b >>> 2) + UInt64.xor a b` |
  | `UInt64.shiftLeft a 1 + UInt64.shiftLeft b 2` | `let s := UInt64.shiftLeft a 1 ; s + UInt64.shiftLeft b 2` |

  nano reads `UInt64.add A B` as `( A + B &&& 18446744073709551615 )`, and refuses a numeral to the left of a shift, as in `a + 1 + (b <<< 2)` (NUM_RULE.md). A `let` always helps. A form without this loss is an open point (FE_UNARY.md).
