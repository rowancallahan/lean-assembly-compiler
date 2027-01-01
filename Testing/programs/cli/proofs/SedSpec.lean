-- uses: Read Text AllOpts Print First Groups Files
/-! ## What a script means
The bytes: 9 tab, 10 newline, 32 blank, 33 `!`, 36 `$`, 38 `&`, 44 `,`, 47 `/`, 59 `;`, 61 `=`, 92 a backslash, 35 `#`, 97 `a`, 123 `{`, 125 `}`, 71 `G`, 72 `H`, 100 `d`, 103 `g`, 104 `h`, 120 `x`, 112 `p`, 113 `q`, 115 `s`. The options: 69 `E`, 101 `e`, 110 `n`, 114 `r`, 115 `s` -/
inductive Addr where
  | num (n : Nat)
  | last
  | fits (p : Pat)
  /-- the empty expression: the last one used -/
  | same
/-- is the address `$`? -/
def Addr.isSame : Addr → Bool
  | .same => true
  | _ => false
def Addr.isLast : Addr → Bool
  | .last => true
  | _ => false
/-- a piece of the new text of `s`: a byte, `&`, the whole match, or `\1` to `\9`, the text of a group -/
inductive New where
  | byte (c : UInt8)
  | whole
  | group (k : Nat)
/-- `s/pat/new/`; `nth`: the first match that is replaced (0 is the same as 1); `all`: the flag g, `show'`: the flag p -/
structure Subst where
  pat : Pat
  new : List New
  nth : Nat
  all : Bool
  show' : Bool
  /-- the expression is empty -/
  same : Bool := false
inductive Act where
  | d
  | p
  | q
  | eq
  | h
  | hMore
  | g
  | gMore
  | x
  | first
  | list
  | next
  | nextMore
  | firstDel
  /-- `:label` -/
  | colon (name : List UInt8)
  /-- `b` (`test`: `t`); the empty name is the end of the script -/
  | br (test : Bool) (name : List UInt8)
  /-- `y`: each byte of a pair's first is changed to its second -/
  | y (pairs : List (UInt8 × UInt8))
  | app (t : List UInt8)
  | ins (t : List UInt8)
  | chg (t : List UInt8)
  | s (r : Subst)
  /-- `{`: the `n` commands that follow stand between it and its `}` -/
  | block (n : Nat)
structure Cmd where
  a : Option Addr
  b : Option Addr
  neg : Bool
  act : Act
/-! ### Reading a script. Each function takes the text from here on and gives what it has read and the text behind it; `none`: this is wrong -/
def skipBlank : List UInt8 → List UInt8
  | c :: l => if c = 32 ∨ c = 9 then skipBlank l else c :: l
  | [] => []
/-- what can stand around a pattern, as `/` does -/
def fenceC (c : UInt8) : Bool := c != 0 && c != 10 && c != 92
/-- before these a backslash changes the meaning in a pattern: ( ) { } | * + ? < > . [ ] ^ $ and the two quotes -/
def magicC (c : UInt8) : Bool := [40, 41, 42, 43, 123, 124, 125, 63, 60, 62, 46, 91, 93, 94, 36, 39, 96].contains c
/-- a place in a pattern: outside of `[ ]`, at its start, in it, in a `[: :]`, `[. .]` or `[= =]` with this sign -/
inductive Spot where
  | out
  | start
  | set
  | name (d : UInt8)
def keep (p : List UInt8) : Option (List UInt8 × List UInt8) → Option (List UInt8 × List UInt8) := Option.map fun r => (p ++ r.1, r.2)
/-- The text up to the next `z` that is not behind a backslash and not in `[ ]`, and the text behind that `z`. No newline. Refused, because the tools don't agree on it: a backslash before `z` if that changes the meaning -/
def upTo (z : UInt8) : Spot → List UInt8 → Option (List UInt8 × List UInt8)
  | _, [] => none
  | .out, [c] => if c = z then some ([], []) else none
  | _, [_] => none
  | .out, c :: d :: l =>
    if c = 10 then none else
    if c = z then some ([], d :: l) else
    if c = 92 then (if d = z ∧ (magicC z ∨ wordC z) then none else keep [c, d] (upTo z .out l)) else
    if c = 91 then (if d = 94 then keep [c, d] (upTo z .start l) else keep [c] (upTo z .start (d :: l))) else keep [c] (upTo z .out (d :: l))
  | .name e, c :: d :: l =>
    if c = 10 then none else if c = e ∧ d = 93 then keep [c, d] (upTo z .set l) else keep [c] (upTo z (.name e) (d :: l))
  | s, c :: d :: l =>
    if c = 10 then none else
    if c = 93 ∧ (s matches .set) then keep [c] (upTo z .out (d :: l)) else
    if c = 91 ∧ (d = 46 ∨ d = 58 ∨ d = 61) then keep [c, d] (upTo z (.name d) l) else keep [c] (upTo z .set (d :: l))
/-- a pattern and the `z` behind it. It is not empty -/
def patAt (k : Kind) (z : UInt8) (l : List UInt8) (fold : Bool := false) : Option (Pat × List UInt8) := match upTo z .out l with
  | none => none
  | some (t, r) => if t = [] then none else (patternOf k fold t true).map (·, r)
/-- an address, or nothing. There is no line 0 -/
def addrAt (k : Kind) : List UInt8 → Option (Option Addr × List UInt8)
  | [] => some (none, [])
  | c :: l =>
    if c = 36 then some (some .last, l) else
    if digitC c then (if (leading 0 (c :: l)).1 = 0 then none else some (some (.num (leading 0 (c :: l)).1), (leading 0 (c :: l)).2)) else
    if c = 47 then (if l.head? = some 47 then some (some .same, l.tail) else (patAt k 47 l).map (fun r => (some (.fits r.1), r.2))) else
    if c = 92 then (match l with
      | [] => none
      | z :: l => if fenceC z then (if l.head? = some z then some (some .same, l.tail) else (patAt k z l).map (fun r => (some (.fits r.1), r.2))) else none)
    else some (none, c :: l)
/-- the second address behind a comma, if there is a first one -/
def secondAt (k : Kind) (first : Bool) : List UInt8 → Option (Option Addr × List UInt8)
  | [] => some (none, [])
  | c :: l => if first ∧ c = 44 then (match addrAt k (skipBlank l) with
      | some (some b, l) => some (some b, l)
      | _ => none) else some (none, c :: l)
/-- `\c` in the new text -/
def plainC (c : UInt8) : Option UInt8 := match letterC c with
  | some b => some b
  | none => if c = 0 ∨ wordC c then none else some c
/-- 1 to 9 -/
def groupC (c : UInt8) : Bool := 49 ≤ c && c ≤ 57
/-- the new text and the `z` behind it -/
def newAt (z : UInt8) : List UInt8 → Option (List New × List UInt8)
  | [] => none
  | c :: l =>
    if c = 10 then none else if c = z then some ([], l) else
    if c = 92 then (match l with
      | [] => none
      | d :: l => if d = z ∧ wordC z then none else if groupC d then (newAt z l).map fun r => (.group (d.toNat - 48) :: r.1, r.2) else match plainC d with
        | none => none
        | some b => (newAt z l).map fun r => (.byte b :: r.1, r.2)) else
    (newAt z l).map fun r => ((if c = 38 then .whole else .byte c) :: r.1, r.2)
/-- the flags of `s` (`i`: case does not count), each of the four at most once; `n` is larger than the length of the text -/
def flagsAt : Nat → Nat → Bool → Bool → Bool → List UInt8 → Option ((Nat × Bool × Bool × Bool) × List UInt8)
  | 0, _, _, _, _, _ => none
  | _, k, g, p, i, [] => some ((k, g, p, i), [])
  | n + 1, k, g, p, i, c :: l =>
    if c = 103 then (if g then none else flagsAt n k true p i l) else
    if c = 112 then (if p then none else flagsAt n k g true i l) else
    if c = 105 then (if i then none else flagsAt n k g p true l) else
    if digitC c then (if k ≠ 0 ∨ (leading 0 (c :: l)).1 = 0 then none else flagsAt n (leading 0 (c :: l)).1 g p i (leading 0 (c :: l)).2) else some ((k, g, p, i), c :: l)
/-- the pattern has all groups that the new text speaks of -/
def New.known (p : Pat) : New → Bool
  | .group k => p.markOf k ≠ 0
  | _ => true
/-- behind the letter `s` -/
def substAt (k : Kind) : List UInt8 → Option (Subst × List UInt8)
  | [] => none
  | z :: l => if !fenceC z then none else if l.head? = some z then (match newAt z l.tail with
      | none => none
      | some (new, r) => match flagsAt (r.length + 1) 0 false false false r with
        | none => none
        | some (f, r) => if f.2.2.2 then none else some (⟨.empty, new, f.1, f.2.1, f.2.2.1, true⟩, r)) else match upTo z .out l with
    | none => none
    | some (_, r) => match newAt z r with
      | none => none
      | some (new, r) => match flagsAt (r.length + 1) 0 false false false r with
        | none => none
        | some (f, r) => match patAt k z l f.2.2.2 with
          | none => none
          | some (p, _) => if !new.all (New.known p) then none else some (⟨p, new, f.1, f.2.1, f.2.2.1, false⟩, r)
/-- behind a command: blanks, then a `;`, a newline, a `#`, a `}` or the end -/
def endAt (l : List UInt8) : Option (List UInt8) := match skipBlank l with
  | [] => some []
  | c :: l => if c = 10 ∨ c = 59 ∨ c = 35 ∨ c = 125 then some (c :: l) else none
/-- the commands without arguments; `q` takes no range -/
def actOf (c : UInt8) (range : Bool) : Option Act :=
  if c = 100 then some .d else if c = 112 then some .p else if c = 61 then some .eq else if c = 104 then some .h else if c = 72 then some .hMore else
  if c = 103 then some .g else if c = 71 then some .gMore else if c = 120 then some .x else if c = 80 then some .first else if c = 108 then some .list else if c = 110 then some .next else if c = 78 then some .nextMore else if c = 68 then some .firstDel else if c = 113 ∧ !range then some .q else none
/-- a byte of a label: the portable filename characters (POSIX leaves others unspecified; so also `;`, which ends the label here as in GNU) -/
def labelC (c : UInt8) : Bool := 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57 ∨ c = 46 ∨ c = 95 ∨ c = 45
/-- the text of `i` and `c`, and what is behind it: it ends at a newline that has no backslash before it; a backslash is dropped and the character behind it taken as it is -/
def textAt : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => some ([], [])
  | [c] => if c = 10 then some ([], [c]) else if c = 92 then none else some ([c], [])
  | c :: d :: l =>
    if c = 10 then some ([], c :: d :: l) else if c = 92 then (textAt l).map (fun r => (d :: r.1, r.2)) else (textAt (d :: l)).map (fun r => (c :: r.1, r.2))
/-- one of the two strings of `y`: up to the next `z`. `\z`, `\n` and `\\` stand for the delimiter, a newline and a backslash; a backslash before another character is refused -/
def ystr (z : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | [c] => if c = z then some ([], []) else none
  | c :: d :: l => if c = z then some ([], d :: l) else if c = 10 then none else
    if c = 92 then (if d = z ∨ d = 110 ∨ d = 92 then (ystr z l).map (fun r => ((if d = z then z else if d = 110 then 10 else 92) :: r.1, r.2)) else none)
    else (ystr z (d :: l)).map (fun r => (c :: r.1, r.2))
/-- behind the letter `y`: both strings must have as many characters -/
def yAt : List UInt8 → Option (List (UInt8 × UInt8) × List UInt8)
  | [] => none
  | z :: l => if !fenceC z then none else match ystr z l with
    | none => none
    | some (a, l) => match ystr z l with
      | none => none
      | some (b, r) => if a.length = b.length then some (a.zip b, r) else none
/-- a byte after `y`; where the first string has it twice (POSIX: undefined), the first one counts, as in GNU -/
def translate : List (UInt8 × UInt8) → UInt8 → UInt8
  | [], c => c
  | p :: m, c => if p.1 = c then p.2 else translate m c
def actAt (k : Kind) (range : Bool) : List UInt8 → Option (Act × List UInt8)
  | [] => none
  | c :: l => if c = 115 then (substAt k l).map (fun r => (.s r.1, r.2)) else if c = 121 then (yAt l).map (fun r => (.y r.1, r.2)) else
    if c = 58 then (if (skipBlank l).takeWhile labelC = [] then none else some (.colon ((skipBlank l).takeWhile labelC), (skipBlank l).dropWhile labelC)) else
    if c = 98 ∨ c = 116 then some (.br (c == 116) ((skipBlank l).takeWhile labelC), (skipBlank l).dropWhile labelC) else if c = 123 then some (.block 0, l) else
    if c = 105 ∨ c = 99 ∨ c = 97 then (match l with
      | a :: b :: l => if a = 92 ∧ b = 10 then (textAt l).map (fun r => (if c = 105 then .ins r.1 else if c = 99 then .chg r.1 else .app r.1, r.2)) else none
      | _ => none) else (actOf c range).map (·, l)
/-- behind the addresses: a `!`, or not -/
def negAt (l : List UInt8) : Bool × List UInt8 := match skipBlank l with
  | [] => (false, [])
  | c :: l => if c = 33 then (true, skipBlank l) else (false, c :: l)
/-- the command is complete: behind a `{` anything may follow, behind others a `;`, a newline, a `#`, a `}` or the end -/
def closeAt (a b : Option Addr) (neg : Bool) : Act → List UInt8 → Option (Cmd × List UInt8)
  | .block m, r => some (⟨a, b, neg, .block m⟩, r)
  | .colon n, r => if a.isNone && !neg then (endAt r).map (⟨a, b, neg, .colon n⟩, ·) else none
  | act, r => (endAt r).map (⟨a, b, neg, act⟩, ·)
def cmdAt (k : Kind) (l : List UInt8) : Option (Cmd × List UInt8) := match addrAt k l with
  | none => none
  | some (a, l) => match secondAt k a.isSome (skipBlank l) with
    | none => none
    | some (b, l) => match actAt k b.isSome (negAt l).2 with
      | none => none
      | some (act, r) => closeAt a b (negAt l).1 act r
/-- all commands of a script, or, with `d` > 0, those up to the `}` that closes the block, and the text behind it; `n` is larger than the length of the text. The commands of a block stand behind its `{` -/
def scriptAt (k : Kind) : Nat → Nat → List UInt8 → Option (List Cmd × List UInt8)
  | 0, _, _ => none
  | _, d, [] => if d = 0 then some ([], []) else none
  | n + 1, d, c :: l =>
    if c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 59 then scriptAt k n d l else
    if c = 35 then scriptAt k n d (l.dropWhile (· ≠ 10)) else
    if c = 125 then (if d = 0 then none else (endAt l).map ([], ·)) else match cmdAt k (c :: l) with
    | none => none
    | some (cmd, l) => match cmd.act with
      | .block _ => match scriptAt k n (d + 1) l with
        | none => none
        | some (inner, l) => (scriptAt k n d l).map fun r => (⟨cmd.a, cmd.b, cmd.neg, .block inner.length⟩ :: inner ++ r.1, r.2)
      | _ => (scriptAt k n d l).map fun r => (cmd :: r.1, r.2)
def readScripts (k : Kind) : List (List UInt8) → Option (List Cmd)
  | [] => some []
  | t :: ts => match scriptAt k (t.length + 1) 0 t with
    | none => none
    | some cs => (readScripts k ts).map (cs.1 ++ ·)
/-- the room that the patterns of a script take, see `room` -/
def Addr.room : Addr → Nat
  | .fits p => _root_.room p - 4
  | _ => 0
def Act.room : Act → Nat
  | .s r => if r.same then 0 else _root_.room r.pat - 4
  | _ => 0
def Cmd.room (c : Cmd) : Nat := (c.a.map Addr.room).getD 0 + (c.b.map Addr.room).getD 0 + c.act.room
/-! ### `s` -/
/-- the text from place i to j -/
def piece (w : List UInt8) (r : Where) : List UInt8 := (w.drop r.1).take (r.2 - r.1)
/-- `p` matched the text i .. j - 1 of the line `w`; for the groups see `Pat.group` -/
def New.text (p : Pat) (w : List UInt8) (i j : Nat) : New → List UInt8
  | .byte c => [c]
  | .whole => piece w (i, j)
  | .group k => piece w (p.group w k i j)
def Subst.newText (s : Subst) (w : List UInt8) (i j : Nat) : List UInt8 := s.new.flatMap (New.text s.pat w i j)
/-- The line `w` from place `a` on with its new texts, and if there was a match to replace. `k`: how many matches come before the one that is replaced, plus one. `u`: a match ended at `a`; an empty one there does not count. The number `n` is at least 2 · (length of `w` - `a`) + 2 -/
def Subst.on (s : Subst) (w : List UInt8) : Nat → Nat → Bool → Nat → List UInt8 × Bool
  | 0, _, _, _ => ([], false)
  | n + 1, a, u, k => match firstMatch s.pat w a with
    | none => (w.drop a, false)
    | some (p, q) =>
      if u ∧ p = a ∧ q = a then (if a < w.length then (((w.drop a).take 1) ++ (s.on w n (a + 1) false k).1, (s.on w n (a + 1) false k).2) else ([], false)) else
      if 1 < k then ((w.drop a).take (q - a) ++ (s.on w n q true (k - 1)).1, (s.on w n q true (k - 1)).2) else
      ((w.drop a).take (p - a) ++ s.newText w p q ++ (if s.all then (s.on w n q true k).1 else w.drop q), true)
def Subst.apply (s : Subst) (w : List UInt8) : List UInt8 × Bool := s.on w (2 * w.length + 2) 0 false s.nth
/-! ### Which lines a command is for -/
/-- line `w`, the number `n`; `last`: it is the last one -/
def Addr.means (w : List UInt8) (n : Nat) (last : Bool) (lp : Option Pat) : Addr → Bool
  | .num k => n = k
  | .last => last
  | .fits p => decide (Contains p w)
  | .same => match lp with
    | some p => decide (Contains p w)
    | none => false
/-- how a range `a,b` stands before a line -/
inductive Range where
  | before
  | inside
  | over
deriving DecidableEq
/-- a range that begins with a line number does not begin again -/
def Addr.after : Addr → Range
  | .num _ => .over
  | _ => .before
/-- can the end `b` of a range still come, or is it this line? -/
def Addr.reaches (n : Nat) : Addr → Bool
  | .num m => n ≤ m
  | _ => true
/-- does the range begin at this line? With a number also later, if an earlier command has kept that line from it -/
def Addr.starts (a : Addr) (w : List UInt8) (n : Nat) (last : Bool) (lp : Option Pat) (b : Addr) : Bool := match a with
  | .num k => n == k || k < n && b.reaches n
  | a => a.means w n last lp
/-- is `n` the last line of the range, or behind it, when `b` is a number? Then the range is this one line -/
def Addr.passed (n : Nat) : Addr → Bool
  | .num m => m ≤ n
  | _ => false
/-- does the command apply (`!` aside), and how does its range stand then? A pattern as the end is looked for from the next line on -/
def Cmd.chosen (c : Cmd) (w : List UInt8) (n : Nat) (last : Bool) (r : Range) (lp : Option Pat) : Bool × Range := match c.a, c.b with
  | none, _ => (true, r)
  | some a, none => (a.means w n last lp, r)
  | some a, some b => match r with
    | .over => (false, r)
    | .inside => (match b with
      | .num m => (n ≤ m, if n < m then .inside else a.after)
      | b => (true, if b.means w n last lp then a.after else .inside))
    | .before => if a.starts w n last lp b then (true, if b.passed n then a.after else .inside) else (false, r)
/-- the address that is tried for a line, when the range stands as `r`: within a range only its end, before it only its start -/
def Cmd.looked (c : Cmd) (r : Range) : Option Addr := match c.a, c.b with
  | none, _ => none
  | some a, none => some a
  | some a, some b => match r with
    | .over => none
    | .inside => some b
    | .before => some a
/-! ### Running -/
/-- the output; `owed`: the last line of the input came out without its newline because it has none; that newline is written if something follows. `hold`: the hold space, which stays from line to line -/
structure Out where
  o : List UInt8
  owed : Bool
  hold : List UInt8
  /-- the texts of `a`, each with its newline; they are written when the line is done with -/
  waiting : List UInt8
  /-- `s` has replaced something since a line was last read (`t` asks) -/
  subbed : Bool := false
  /-- the last expression used, which the empty one stands for -/
  lastRe : Option Pat := none
def Out.close (o : Out) : List UInt8 := o.o ++ if o.owed then [10] else []
def Out.add (o : Out) (l : List UInt8) (nl : Bool) : Out := ⟨o.close ++ l ++ (if nl then [10] else []), !nl, o.hold, o.waiting, o.subbed, o.lastRe⟩
def Out.flush (o : Out) : Out := if o.waiting = [] then o else ⟨o.close ++ o.waiting, false, o.hold, [], o.subbed, o.lastRe⟩
/-- an expression has been used: as an address, or by `s` -/
def Out.look (o : Out) : Option Addr → Out
  | some (.fits p) => { o with lastRe := some p }
  | _ => o
/-- how the commands ended: at the last one, by `d`, by `q`, or because the line got too long -/
inductive End where
  | on
  | d
  | q
  | long
  /-- the empty expression, and none used before, or one without the group that the new text asks for -/
  | noRe
  /-- `b` or `t`: on to the label -/
  | jump (name : List UInt8)
  /-- `n` (`more`: `N`): the next line is wanted; `rest` commands of the script are left -/
  | next (more : Bool) (rest : Nat)
  /-- `D`: the script starts again, without a new line -/
  | again
/-- no line may get as long as this -/
def tooLong : Nat := 2 ^ 38
/-- a byte as `l` writes it: the escapes of XBD File Format Notation, and `\n`; other bytes that do not print as three octal digits -/
def visible (c : UInt8) : List UInt8 :=
  if c = 92 then [92, 92] else if c = 7 then [92, 97] else if c = 8 then [92, 98] else if c = 12 then [92, 102] else if c = 10 then [92, 110] else if c = 13 then [92, 114] else if c = 9 then [92, 116] else if c = 11 then [92, 118] else
  if 32 ≤ c ∧ c ≤ 126 then [c] else [92, 48 + c / 64, 48 + c / 8 % 8, 48 + c % 8]
/-- the line of `l`, from column `col` on: a long one is folded with a backslash and a newline (at 69 characters, as GNU does; POSIX leaves the width open), and it ends with `$` -/
def listing : Nat → List UInt8 → List UInt8
  | _, [] => [36]
  | col, c :: l => if 69 < col + (visible c).length then [92, 10] ++ visible c ++ listing (visible c).length l else visible c ++ listing (col + (visible c).length) l
/-- is this the label `m`? -/
def Act.labels (m : List UInt8) : Act → Bool
  | .colon n => n == m
  | _ => false
/-- where `b m` goes on: at the label, or behind the last command -/
def labelAt (cs : List (Cmd × Range)) (m : List UInt8) : Nat := if m = [] then cs.length else cs.findIdx (fun c => c.1.act.labels m)
/-- no label stands twice, and each one that is used is there -/
def labelsOk (cs : List Cmd) : Bool :=
  (cs.filterMap fun c => match c.act with | .colon n => some n | _ => none).Nodup ∧
  cs.all fun c => match c.act with | .br _ m => m = [] ∨ cs.any (fun d => d.act.labels m) | _ => true
/-- a line has been read -/
def Out.fresh (o : Out) : Out := { o with subbed := false }
/-- all commands for the line `w`, but the first `skip` of them; `nl`: it has a newline. The result: the ranges, the line, the output, how it ended -/
def runLine (n : Nat) (last nl : Bool) : Nat → List (Cmd × Range) → List UInt8 → Out → List (Cmd × Range) × List UInt8 × Out × End
  | _, [], w, o => ([], w, o, .on)
  | skip + 1, cr :: cs, w, o => let e := runLine n last nl skip cs w o; (cr :: e.1, e.2)
  | 0, (c, r) :: cs, w, o =>
    let o := o.look (c.looked r)
    if (c.looked r).any Addr.isSame && o.lastRe.isNone then ((c, r) :: cs, w, o, .noRe) else
    let (yes, r) := c.chosen w n last r o.lastRe
    let go := fun w o => let e := runLine n last nl 0 cs w o; ((c, r) :: e.1, e.2)
    if yes = c.neg then (match c.act with
      | .block m => let e := runLine n last nl m cs w o; ((c, r) :: e.1, e.2)
      | _ => go w o) else match c.act with
    | .block _ => go w o
    | .d => ((c, r) :: cs, w, o, .d)
    | .q => ((c, r) :: cs, w, o, .q)
    | .p => go w (o.add w nl)
    | .eq => go w (o.add (digits n) true)
    | .h => go w { o with hold := w }
    | .hMore => if tooLong ≤ (o.hold ++ 10 :: w).length then ((c, r) :: cs, w, o, .long) else go w { o with hold := o.hold ++ 10 :: w }
    | .g => go o.hold o
    | .gMore => if tooLong ≤ (w ++ 10 :: o.hold).length then ((c, r) :: cs, w, o, .long) else go (w ++ 10 :: o.hold) o
    | .x => go o.hold { o with hold := w }
    | .next => ((c, r) :: cs, w, o, .next false cs.length)
    | .nextMore => ((c, r) :: cs, w, o, .next true cs.length)
    | .y m => go (w.map (translate m)) o
    | .firstDel => if 10 ∈ w then ((c, r) :: cs, (w.dropWhile (· ≠ 10)).drop 1, o, .again) else ((c, r) :: cs, w, o, .d)
    | .colon _ => go w o
    | .br test m => if test && !o.subbed then go w o else ((c, r) :: cs, w, (if test then o.fresh else o), .jump m)
    | .list => go w (o.add (listing 0 w) true)
    | .first => go w (o.add (w.takeWhile (· ≠ 10)) (decide (10 ∈ w) || nl))
    | .app t => if tooLong ≤ (o.waiting ++ t ++ [10]).length then ((c, r) :: cs, w, o, .long) else go w { o with waiting := o.waiting ++ t ++ [10] }
    | .ins t => go w (o.add t true)
    | .chg t => ((c, r) :: cs, w, if c.b.isSome ∧ c.neg = false ∧ r = .inside ∧ (c.b.any Addr.isLast && last) = false then o else o.add t true, .d)
    | .s s => match (if s.same then o.lastRe else some s.pat) with
      | none => ((c, r) :: cs, w, o, .noRe)
      | some p =>
        if s.same && !s.new.all (New.known p) then ((c, r) :: cs, w, o, .noRe) else
        let s := { s with pat := p }
        if tooLong ≤ (s.apply w).1.length then ((c, r) :: cs, w, o, .long) else
        go (s.apply w).1 (let o := { o with subbed := o.subbed || (s.apply w).2, lastRe := some s.pat }; if (s.apply w).2 && s.show' then o.add (s.apply w).1 nl else o)
/-- The line under work is `w`, its number `n`, and the lines `ws` follow it; the first `skip` commands are done. `ended`: the last line of the input has a newline; `d`: how often `D` may still start again.
POSIX: `n` writes the line unless `-n`, and `N` adds the next one behind a newline. Without a next line both leave: `n` writes the line as at the end, `N` does not (GNU does). Status 4: a line got too long, or `D` went on too long -/
def run (quiet ended : Bool) (d skip : Nat) (cs : List (Cmd × Range)) (n : Nat) (w : List UInt8) (ws : List (List UInt8)) (o : Out) : UInt8 × List UInt8 :=
  let nl := !ws.isEmpty || ended
  let shown := fun (w : List UInt8) (o : Out) => if quiet then o else o.add w nl
  match runLine n ws.isEmpty nl skip cs w o with
  | (cs, w, o, .on) => (match ws with
    | [] => (0, (shown w o).flush.o)
    | x :: r => run quiet ended d 0 cs (n + 1) x r (shown w o).flush.fresh)
  | (cs, _, o, .d) => (match ws with
    | [] => (0, o.flush.o)
    | x :: r => run quiet ended d 0 cs (n + 1) x r o.flush.fresh)
  | (_, w, o, .q) => (0, (shown w o).flush.close)
  | (_, _, o, .long) => (4, o.o)
  | (_, _, o, .noRe) => (1, o.o)
  | (cs, w, o, .next more rest) => (match ws with
    | [] => (0, (if more then o else shown w o).flush.o)
    | x :: r => if more then
        (if tooLong ≤ (w ++ 10 :: x).length then (4, o.flush.o) else run quiet ended d (cs.length - rest) cs (n + 1) (w ++ 10 :: x) r o.flush.fresh)
      else run quiet ended d (cs.length - rest) cs (n + 1) x r (shown w o).flush.fresh)
  | (cs, w, o, .jump m) => (match d with
    | 0 => (4, o.o)
    | d + 1 => run quiet ended d (labelAt cs m) cs n w ws o)
  | (cs, w, o, .again) => (match d with
    | 0 => (4, o.o)
    | d + 1 => run quiet ended d 0 cs n w ws o)
termination_by ws.length + d
def sedOptions (args : List (List UInt8)) := options [69, 110, 114, 115] [101] [] args
/-- the scripts: those behind -e, or the first operand -/
def scriptsOf (l : List (UInt8 × List UInt8)) (ops : List (List UInt8)) : Option (List (List UInt8)) :=
  if has 101 l then some ((l.filter (·.1 = 101)).map (·.2)) else ops.head?.map ([·])
/-- the first script starts with the line `#n` -/
def quietLine : List (List UInt8) → Bool
  | (35 :: 110 :: r) :: _ => r.head? = none ∨ r.head? = some 10
  | _ => false
/-- All files are one text, line after line. Status 1: a wrong option or script, or patterns that take too much room -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match sedOptions args with
  | none => (1, [])
  | some (l, ops) => match (scriptsOf l ops).bind (readScripts (if has 69 l || has 114 l then .extended else .basic)) with
    | none => (1, [])
    | some cs => if !labelsOk cs ∨ 65536 < (cs.map Cmd.room).sum + 4 then (1, []) else
      match files.flatMap lines with
      | [] => (0, [])
      | w :: ws => run (has 110 l || quietLine ((scriptsOf l ops).getD [])) (files.flatten.getLast? = some 10) (2 ^ 32) 0 (cs.map (·, .before)) 1 w ws ⟨[], false, [], [], false, none⟩
