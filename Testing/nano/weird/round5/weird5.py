#!/usr/bin/env python3
"""weird5.py: WEIRD round five. A FIXED, hand-crafted adversarial test list for what is new at commit
197694670 (Option as a possibly-missing value, Option as the result of a loop, inductive/structure types
whose constructors have fields, and Option of a structure). Covers: field order, shadowing, a
many-fields-constructor beside a no-fields one, nested matches on two Options, Option-of-Option shapes
that must be refused, a list/Buf field in only one constructor of a multi-constructor type, values
threaded across a loop step, many simultaneously-live locals at a match, both branches of a match giving
the same value, a ~255-constructor enum, Lean's own vocabulary as ordinary names, and notation variants
(<|, |>, .some/.none, anonymous constructor, structure update). Two more items (status numbers, lone
carriage returns) are handled by run_status.py, which this script's run() also drives at the end.

Convention, like optionnative/attack.py: each entry is (tag, pattern, text). tag: '+' nano must accept,
matching Lean's own answer; '-' nano must refuse; '?' either (record what happens). UNPROVEN test glue."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../round5fuzz")
import harness

# ---- shared pieces, in the style of optionnative/attack.py's u()/S() ----
C = "inductive C where\n  | red | green\n"
P = "structure P where\n  x : UInt64\n  y : UInt64\n"
SH = "inductive S where\n  | circle (r : UInt64)\n  | rect (w h : UInt64)\n  | dot\n"


def u(e, pre=""):
    """g has a, b : UInt64 and o, p : Option UInt64 in scope; m feeds it from the input bytes."""
    return (
        pre
        + "def g (a b : UInt64) (o p : Option UInt64) : UInt64 := "
        + e
        + "\ndef m (x : List UInt8) : List UInt8 := put (put [] (g (rd x 0) (rd x 1) "
        "(if rd x 0 < 2 then none else some (rd x 1)) none)) (g (rd x 1) (rd x 0) none "
        "(if rd x 1 < 2 then none else some 7))\n"
    )


T = []


def add(tag, pattern, text):
    T.append((tag, pattern, text))


# =====================================================================
# 1. fields in another order
# =====================================================================
add("?", "field order: named fields out of declaration order (Lean allows it; does nano?)", u(
    "let q : Option P := some { y := b, x := a }; match q with | none => 1 | some r => r.x * 10 + r.y", P))
add("+", "field order: positional anon-ctor pattern (single-arm match) rebinds with SWAPPED names", u(
    "let r : P := ⟨a, b⟩; match r with | ⟨y, x⟩ => y * 10 + x", P))
add("?", "field order: struct update on the field NOT written first in the type", u(
    "let r : P := ⟨a, b⟩; let q : P := { r with y := 1 }; q.x * 10 + q.y", P))
add("+", "field order: 3-field struct update of only the middle field", u(
    "let r : N := ⟨a, 9, b⟩; let q : N := { r with mid := 3 }; q.lo * 100 + q.mid * 10 + q.hi",
    "structure N where\n  lo : UInt64\n  mid : UInt64\n  hi : UInt64\n"))

# =====================================================================
# 2. shadowing (beyond attack.py's none/some-as-name cases)
# =====================================================================
add("+", "shadow: field named same as an outer local, both live together", u(
    "let a2 : A := ⟨a + 1, b⟩; a2.a + a", "structure A where\n  a : UInt64\n  b : UInt64\n"))
add("+", "shadow: constructor name reused as its own only field's name", u(
    "match (E.c a) with | .c c => c + 1", "inductive E where\n  | c (c : UInt64)\n"))
add("-", "shadow: field named `some`, field named `none` on one structure", u(
    "let r : Q := ⟨a, b⟩; r.some * 10 + r.none", "structure Q where\n  some : UInt64\n  none : UInt64\n"))
add("+", "shadow: match binder reuses the scrutinee's own name", u(
    "match o with | none => 0 | some o => o + 1"))
add("+", "shadow: loop accumulator's Nat-fuel param named same as a field of its struct accumulator", (
    "structure AccS where\n  acc : UInt64\n  tag : UInt64\n"
    "def step (acc : Nat) (x : List UInt8) (i : UInt64) (r : AccS) : AccS :=\n"
    "  match acc with\n  | 0 => r\n  | k + 1 => step k x (i + 1) ⟨r.acc + rd x i, r.tag⟩\n"
    "def m (x : List UInt8) : List UInt8 := put [] (step (len' x) x 0 ⟨0, 9⟩).acc\n"))
add("-", "isolated finding: `Acc` (a real Lean 4 root-namespace name) is refused as a user type name", (
    "structure Acc where\n  v : UInt64\n  w : UInt64\n"
    "def m (x : List UInt8) : List UInt8 := let r : Acc := ⟨rd x 0, rd x 1⟩; put [] r.v\n"))

# =====================================================================
# 3. a constructor with many fields beside one with none, in the same inductive
# =====================================================================
add("+", "many-fields ctor (9, the documented cap) beside a zero-field ctor", u(
    "let v : Big := if a < b then Big.full a b a b a b a b a else Big.empty; "
    "match v with | .empty => 0 | .full p q r s t u2 v w z => p+q+r+s+t+u2+v+w+z",
    "inductive Big where\n  | full (p q r s t u v w z : UInt64)\n  | empty\n"))
add("-", "many-fields ctor: ONE past the documented 9-field cap", u(
    "let v : Big10 := if a < b then Big10.full a b a b a b a b a b else Big10.empty; "
    "match v with | .empty => 0 | .full p q r s t u2 v w z z2 => p+q+r+s+t+u2+v+w+z+z2",
    "inductive Big10 where\n  | full (p q r s t u v w z z2 : UInt64)\n  | empty\n"))

# =====================================================================
# 4. nested matches on two separate Options (go deeper than attack.py's one level)
# =====================================================================
add("+", "nested match: o then p then a FRESH Option built from both, matched again", u(
    "match o with | none => 0 | some x => "
    "match p with | none => x | some y => "
    "let d : Option UInt64 := if x < y then some (y - x) else none; "
    "match d with | none => x + y | some d => d"))
add("+", "nested match: p's arm choice depends on the value x extracted from o", u(
    "match o with | none => (match p with | none => 1 | some y => y) "
    "| some x => match p with | none => x | some y => if x < y then x * 10 + y else y * 10 + x"))

# =====================================================================
# 5. `some none`-like shapes: Option of Option (and look-alikes) must be refused
# =====================================================================
add("-", "Option of Option: `none` at type Option (Option UInt64)", u(
    "let q : Option (Option UInt64) := none; 1"))
add("-", "Option of Option: `some none` at that type", u(
    "let q : Option (Option UInt64) := some none; 1"))
add("-", "Option of Option: as a structure field's declared type", u(
    "1", "structure Q where\n  oo : Option (Option UInt64)\n"))
add("-", "looks like nested Option but is a real type mismatch Lean itself refuses", u(
    "let q : Option UInt64 := some (some a); 1"))
add("?", "NOT nested Option: two structs each with a single Option layer, Option-wrapped again", u(
    "let r2 : R2 := ⟨some a⟩; let q : Option R := some ⟨some r2⟩; "
    "match q with | none => 0 | some r => match r.r2 with | none => 1 | some s => "
    "match s.v with | none => 2 | some v => v",
    "structure R2 where\n  v : Option UInt64\nstructure R where\n  r2 : Option R2\n"))

# =====================================================================
# 6. a list/Buf field present in only ONE constructor of a multi-constructor inductive
#    (NEW_FOR_PROGRAMS.md's own "Still refused" list says this stays refused)
# =====================================================================
add("-", "Buf field in only one constructor of a 2-constructor inductive", u(
    "match (WithBuf.empty : WithBuf) with | .empty => 0 | .withB b n => n",
    "inductive WithBuf where\n  | withB (b : Buf) (n : UInt64)\n  | empty\n"))
add("-", "List UInt8 field in only one constructor of a 2-constructor inductive", u(
    "match (WithL.empty : WithL) with | .empty => 0 | .withL l => (len' l).toUInt64",
    "inductive WithL where\n  | withL (l : List UInt8)\n  | empty\n"))
add("-", "`none : Option O` where O is a (single-ctor) structure with a Buf field", u(
    "let q : Option WithBuf2 := none; 1", "structure WithBuf2 where\n  b : Buf\n  n : UInt64\n"))
add("+", "control: Option of a structure WITHOUT a list/Buf field accepts fine", u(
    "let q : Option Entry := if a < b then none else some ⟨a, b⟩; "
    "match q with | none => 255 | some e => e.key * 10 + e.val",
    "structure Entry where\n  key : UInt64\n  val : UInt64\n"))

# =====================================================================
# 9. both branches of a match/if give the SAME value, via DIFFERENT computations
# =====================================================================
add("+", "same value via different arithmetic in each arm (trap for wrong dead-branch elim)", u(
    "match o with | none => 3 + 4 | some x => 2 * 2 + 3"))
add("+", "same structure value from each arm, built via cancelling arithmetic", u(
    "let q : P := match o with | none => ⟨a - a + 5, b - b + 9⟩ | some x => ⟨x - x + 5, 9⟩; "
    "q.x * 10 + q.y", P))
add("+", "same Option value (`some 42`) from each arm via different expressions", u(
    "let q : Option UInt64 := match o with | none => some 42 | some x => some (6 * 7); "
    "match q with | none => 0 | some v => v"))

# =====================================================================
# 11. names equal to Lean's own vocabulary
# =====================================================================
add("?", "parameter literally named `none`, used as an ordinary UInt64", u(
    "1", "def f (none : UInt64) : UInt64 := none + 1\n"))
add("?", "a def named `some` shadowing the constructor, then bare `some 5` used", u(
    "f 5 + (some a)", "def some (x : UInt64) : UInt64 := x + 100\n"))
add("-", "a type literally named `some` (lowercase)", u(
    "1", "structure some where\n  x : UInt64\n"))

# =====================================================================
# 12. notation variants
# =====================================================================
add("+", "`<|` inside `some`, value also used after a loop-ish if", u(
    "let q : Option UInt64 := some <| (if a < b then a else b) + 1; "
    "match q with | none => 1 | some v => v"))
add("+", "real `.none` / `.some` dot-notation for Option itself (not a custom type)", u(
    "let q : Option UInt64 := if a < b then .none else .some a; match q with | none => 1 | some v => v"))
add("?", "chained structure update: `{ { r with x := .. } with y := .. }`", u(
    "let r : P := ⟨a, b⟩; let q := { { r with x := 1 } with y := 2 }; q.x * 10 + q.y", P))
add("-", "anonymous-constructor pattern NESTED inside a `some` pattern (pattern inside a pattern)", u(
    "match (some ⟨a, b⟩ : Option P) with | none => 0 | some ⟨px, py⟩ => px + py", P))
add("?", "zero-field structure built and matched with `⟨⟩`", u(
    "let z : Z := ⟨⟩; match z with | ⟨⟩ => 1", "structure Z where\n"))

# =====================================================================
# 8. all machine slots/locals in use at the point of a match (12 live locals)
# =====================================================================
add("+", "12 simultaneously-live locals, all still needed after a match on an Option", u(
    "let v1 := a + 1; let v2 := v1 * 2; let v3 := v2 + b; let v4 := v3 * 3; let v5 := v4 + a; "
    "let v6 := v5 * 5; let v7 := v6 + b; let v8 := v7 * 7; let v9 := v8 + a; let v10 := v9 * 11; "
    "let v11 := v10 + b; let v12 := v11 * 13; "
    "let w : UInt64 := match o with | none => 1 | some x => x; "
    "v1*2+v2*3+v3*5+v4*7+v5*11+v6*13+v7*17+v8*19+v9*23+v10*29+v11*31+v12*37+w"))

# =====================================================================
# 10. ~255 constructors, one with a field
# =====================================================================
def gen_big_enum(n_plain, field_ctor=True):
    ctors = "".join(f"  | k{i}\n" for i in range(n_plain))
    if field_ctor:
        ctors += "  | kF (v : UInt64)\n"
    arms = "".join(f"  | .k{i} => {1 if i == 0 else 0}\n" for i in range(n_plain))
    if field_ctor:
        arms += "  | .kF v => v + 2\n"
    build = f"(if a < {min(n_plain, 250)} then Big255.k0 else " + ("Big255.kF a" if field_ctor else "Big255.k1") + ")"
    return (
        f"inductive Big255 where\n{ctors}"
        f"def val (o : Big255) : UInt64 :=\n  match o with\n{arms}"
        f"def m (x : List UInt8) : List UInt8 := let a := rd x 0; let b := rd x 1; put [] (val {build})\n"
    )


add("?", "real Lean itself refuses ~255 ctors once ONE has a field (runtime tag limit, not nano's doing)",
    gen_big_enum(254, True))
add("-", "256 constructors, one past the documented 1..255 cap (regression, plain enum)", gen_big_enum(256, False))
add("+", "undocumented boundary found by bisection: 62 total ctors, one with a field, nano's own cap", gen_big_enum(61, True))
add("-", "same boundary, ONE past it: 63 total ctors, one with a field -> nano refuses (not a Lean limit: Lean accepts 63 fine, only balks near 244-245)", gen_big_enum(62, True))

# =====================================================================
# 7. values (Option / a struct-with-fields) threaded across a LOOP STEP
#    (multi-byte inputs needed: these use len' x / rd x i over the whole input)
# =====================================================================
add("+", "loop: struct-with-fields accumulator (running min & max) threaded across iterations", (
    "structure MM where\n  mn : UInt64\n  mx : UInt64\n"
    "def scan : Nat -> List UInt8 -> UInt64 -> MM -> MM\n"
    "  | 0, _, _, acc => acc\n"
    "  | n + 1, x, i, acc =>\n"
    "    let v := rd x i\n"
    "    let acc2 : MM := if v < acc.mn then { acc with mn := v } else acc\n"
    "    let acc3 : MM := if acc2.mx < v then { acc2 with mx := v } else acc2\n"
    "    scan n x (i + 1) acc3\n"
    "def m (x : List UInt8) : List UInt8 :=\n"
    "  let r := scan (len' x) x 0 ⟨255, 0⟩\n"
    "  put (put [] r.mn) r.mx\n"))
add("+", "loop: Option-of-struct accumulator that must SURVIVE unchanged across failing steps", (
    "structure Acc2 where\n  sum : UInt64\n  cnt : UInt64\n"
    "def step : Nat -> List UInt8 -> UInt64 -> Option Acc2 -> Option Acc2\n"
    "  | 0, _, _, acc => acc\n"
    "  | n + 1, x, i, acc =>\n"
    "    let v := rd x i\n"
    "    match acc with\n"
    "    | none => step n x (i + 1) (if v < 5 then none else some ⟨v, 1⟩)\n"
    "    | some r => step n x (i + 1) (if v < 5 then some r else some ⟨r.sum + v, r.cnt + 1⟩)\n"
    "def m (x : List UInt8) : List UInt8 :=\n"
    "  match step (len' x) x 0 none with\n"
    "  | none => put [] 255\n"
    "  | some r => put (put [] r.sum) r.cnt\n"))
add("+", "loop: Option UInt64 accumulator that finds the position of the first lone CR (13 not followed by 10)", (
    "def scan : Nat -> List UInt8 -> UInt64 -> Option UInt64 -> Option UInt64\n"
    "  | 0, _, _, acc => acc\n"
    "  | n + 1, x, i, acc =>\n"
    "    match acc with\n"
    "    | some p => scan n x (i + 1) (some p)\n"
    "    | none =>\n"
    "      if rd x i == 13 && rd x (i + 1) != 10 then scan n x (i + 1) (some i)\n"
    "      else scan n x (i + 1) none\n"
    "def m (x : List UInt8) : List UInt8 :=\n"
    "  match scan (len' x) x 0 none with\n"
    "  | none => put [] 255\n"
    "  | some p => put [] p\n"))

# =====================================================================
INPUTS = [
    (0, 0), (1, 200), (3, 1), (8, 5), (200, 200), (254, 1), (9, 9),
    (5, 2, 9, 1, 7, 3, 250, 4, 6, 8),                      # 10 bytes: loop/many-ctor probe
    (13, 65, 10, 13, 66, 13, 13, 10, 67),                  # lone CRs at 0,3,5; a real CRLF at 6-7
    (13,), (10,), (13, 10),
]


def main():
    CH = os.path.abspath(sys.argv[1])
    OUT = os.path.abspath(sys.argv[2])
    R = harness.run(CH, OUT, [t[2] for t in T], INPUTS)
    bad = acc = loss = 0
    for (tag, pattern, text), (lv, v) in zip(T, R):
        ok = v.startswith("ok")
        acc += ok
        e = ("wrong accept" if ok and lv is None else
             "wrong value" if ok and lv is not None and v[5:] != lv else
             "must accept" if tag == "+" and not ok else
             "must refuse" if tag == "-" and ok else "")
        loss += (not ok and lv is not None)
        bad += bool(e)
        flag = ("BAD " + e) if e else ("valid, refused" if not ok and lv is not None else "ok")
        print(f"[{flag}] {pattern} | lean={lv!r} nano={v!r}")
    print(f"\nweird5: {len(T)} programs, Lean accepts {sum(l is not None for l, _, in R)}, "
          f"nano accepts {acc}, valid ones refused {loss}, BAD {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
