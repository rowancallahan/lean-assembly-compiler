-- uses: Read Text AllOpts Print First Groups Files
/-! ## What a script means
The bytes: 9 tab, 10 newline, 32 blank, 33 `!`, 35 `#`, 36 `$`, 38 `&`, 44 `,`, 47 `/`, 59 `;`, 61 `=`, 92 a backslash, 97 `a`, 99 `c`, 100 `d`, 103 `g`, 105 `i`, 112 `p`, 113 `q`, 115 `s`, 121 `y`, 123 `{`, 125 `}`. The options: 69 `E`, 101 `e`, 110 `n`, 114 `r`, 115 `s` -/
inductive Addr where
  | num (n : Nat)
  | last
  | fits (p : Pat)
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
/-- `{`, `}` and `:label` are commands too; `b` and `t` without a label (it is empty then) go to the end. The texts of `a`, `i` and `c` end with a newline; `y`: which byte becomes which -/
inductive Act where
  | d
  | p
  | q
  | eq
  | n
  | N
  | h
  | H
  | g
  | G
  | x
  | s (r : Subst)
  | y (m : List (UInt8 × UInt8))
  | a (t : List UInt8)
  | i (t : List UInt8)
  | c (t : List UInt8)
  | begin'
  | end'
  | P
  | D
  | label (l : List UInt8)
  | b (l : List UInt8)
  | t (l : List UInt8)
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
def fenceC (c : UInt8) : Bool := !wordC c && 32 < c && c != 92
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
    if c = 92 then (if d = z ∧ magicC z then none else keep [c, d] (upTo z .out l)) else
    if c = 91 then (if d = 94 then keep [c, d] (upTo z .start l) else keep [c] (upTo z .start (d :: l))) else keep [c] (upTo z .out (d :: l))
  | .name e, c :: d :: l =>
    if c = 10 then none else if c = e ∧ d = 93 then keep [c, d] (upTo z .set l) else keep [c] (upTo z (.name e) (d :: l))
  | s, c :: d :: l =>
    if c = 10 then none else
    if c = 93 ∧ (s matches .set) then keep [c] (upTo z .out (d :: l)) else
    if c = 91 ∧ (d = 46 ∨ d = 58 ∨ d = 61) then keep [c, d] (upTo z (.name d) l) else keep [c] (upTo z .set (d :: l))
/-- a pattern and the `z` behind it. It is not empty -/
def patAt (k : Kind) (z : UInt8) (l : List UInt8) : Option (Pat × List UInt8) := match upTo z .out l with
  | none => none
  | some (t, r) => if t = [] then none else (patternOf k false t true).map (·, r)
/-- an address, or nothing. There is no line 0 -/
def addrAt (k : Kind) : List UInt8 → Option (Option Addr × List UInt8)
  | [] => some (none, [])
  | c :: l =>
    if c = 36 then some (some .last, l) else
    if digitC c then (if (leading 0 (c :: l)).1 = 0 then none else some (some (.num (leading 0 (c :: l)).1), (leading 0 (c :: l)).2)) else
    if c = 47 then (patAt k 47 l).map (fun r => (some (.fits r.1), r.2)) else
    if c = 92 then (match l with
      | [] => none
      | z :: l => if fenceC z then (patAt k z l).map (fun r => (some (.fits r.1), r.2)) else none)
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
      | d :: l => if groupC d then (newAt z l).map fun r => (.group (d.toNat - 48) :: r.1, r.2) else match plainC d with
        | none => none
        | some b => (newAt z l).map fun r => (.byte b :: r.1, r.2)) else
    (newAt z l).map fun r => ((if c = 38 then .whole else .byte c) :: r.1, r.2)
/-- the flags of `s`, each of the three at most once; `n` is larger than the length of the text -/
def flagsAt : Nat → Nat → Bool → Bool → List UInt8 → Option ((Nat × Bool × Bool) × List UInt8)
  | 0, _, _, _, _ => none
  | _, k, g, p, [] => some ((k, g, p), [])
  | n + 1, k, g, p, c :: l =>
    if c = 103 then (if g then none else flagsAt n k true p l) else
    if c = 112 then (if p then none else flagsAt n k g true l) else
    if digitC c then (if k ≠ 0 ∨ (leading 0 (c :: l)).1 = 0 then none else flagsAt n (leading 0 (c :: l)).1 g p (leading 0 (c :: l)).2) else some ((k, g, p), c :: l)
/-- the pattern has all groups that the new text speaks of -/
def New.known (p : Pat) : New → Bool
  | .group k => p.markOf k ≠ 0
  | _ => true
/-- behind the letter `s` -/
def substAt (k : Kind) : List UInt8 → Option (Subst × List UInt8)
  | [] => none
  | z :: l => if !fenceC z then none else match patAt k z l with
    | none => none
    | some (p, l) => match newAt z l with
      | none => none
      | some (new, l) => if !new.all (New.known p) then none else (flagsAt (l.length + 1) 0 false false l).map fun r => (⟨p, new, r.1.1, r.1.2.1, r.1.2.2⟩, r.2)
/-- a text of `y` up to `z` -/
def bytesAt (z : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: l =>
    if c = 10 then none else if c = z then some ([], l) else
    if c = 92 then (match l with
      | [] => none
      | d :: l => match plainC d with
        | none => none
        | some b => keep [b] (bytesAt z l)) else keep [c] (bytesAt z l)
/-- behind the letter `y`; both texts are equally long -/
def mapAt : List UInt8 → Option (List (UInt8 × UInt8) × List UInt8)
  | [] => none
  | z :: l => if !fenceC z then none else match bytesAt z l with
    | none => none
    | some (from', l) => match bytesAt z l with
      | none => none
      | some (to, l) => if from'.length = to.length then some (from'.zip to, l) else none
/-- `\c` in a text of `a`, `i`, `c`. GNU reads a number behind `\d \o \x` and a control sign behind `\c`: these are refused -/
def textC (c : UInt8) : Option UInt8 := match letterC c with
  | some b => some b
  | none => if c = 0 ∨ c = 99 ∨ c = 100 ∨ c = 111 ∨ c = 120 then none else some c
/-- a text up to the end of the line; a newline behind a backslash belongs to it -/
def lineAt : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => some ([10], [])
  | c :: l =>
    if c = 10 then some ([10], c :: l) else
    if c = 92 then (match l with
      | [] => none
      | d :: l => match textC d with
        | none => none
        | some b => keep [b] (lineAt l)) else keep [c] (lineAt l)
/-- behind the letters `a`, `i`, `c`: the text begins at the first sign that is no blank, or behind a backslash, or on the next line behind a backslash -/
def textAt (l : List UInt8) : Option (List UInt8 × List UInt8) := match skipBlank l with
  | [] => none
  | c :: l =>
    if c = 10 then none else
    if c = 92 then (match l with
      | [] => none
      | d :: l => lineAt (if d = 10 then l else d :: l)) else lineAt (c :: l)
/-- behind a command: blanks, then a `;`, a newline, a `}`, a `#` or the end -/
def endAt (l : List UInt8) : Option (List UInt8) := match skipBlank l with
  | [] => some []
  | c :: l => if c = 10 ∨ c = 59 ∨ c = 125 ∨ c = 35 then some (c :: l) else none
/-- the commands without arguments; `q` takes no range -/
def actOf (c : UInt8) (range : Bool) : Option Act :=
  if c = 100 then some .d else if c = 112 then some .p else if c = 61 then some .eq else if c = 113 ∧ !range then some .q else
  if c = 110 then some .n else if c = 78 then some .N else if c = 104 then some .h else if c = 72 then some .H else if c = 103 then some .g else if c = 71 then some .G else if c = 120 then some .x else if c = 80 then some .P else if c = 68 then some .D else none
/-- a label: letters, digits and `_` -/
def labelAt (l : List UInt8) : List UInt8 × List UInt8 := ((skipBlank l).takeWhile wordC, (skipBlank l).dropWhile wordC)
/-- a command from its letter on, and what follows; `addr`: there is an address or a `!`, which `}` and `:` do not take -/
def actAt (k : Kind) (addr range : Bool) : List UInt8 → Option (Act × List UInt8)
  | [] => none
  | c :: l =>
    if c = 123 then some (.begin', l) else
    if c = 97 then (textAt l).map fun r => (.a r.1, r.2) else
    if c = 105 then (textAt l).map fun r => (.i r.1, r.2) else
    if c = 99 then (textAt l).map fun r => (.c r.1, r.2) else
    if c = 125 then (if addr then none else (endAt l).map (.end', ·)) else
    if c = 58 then (if addr ∨ (labelAt l).1 = [] then none else (endAt (labelAt l).2).map (.label (labelAt l).1, ·)) else
    if c = 98 then (endAt (labelAt l).2).map (.b (labelAt l).1, ·) else
    if c = 116 then (endAt (labelAt l).2).map (.t (labelAt l).1, ·) else
    if c = 115 then (substAt k l).bind fun r => (endAt r.2).map (.s r.1, ·) else
    if c = 121 then (mapAt l).bind fun r => (endAt r.2).map (.y r.1, ·) else (actOf c range).bind fun a => (endAt l).map (a, ·)
/-- behind the addresses: a `!`, or not -/
def negAt (l : List UInt8) : Bool × List UInt8 := match skipBlank l with
  | [] => (false, [])
  | c :: l => if c = 33 then (true, skipBlank l) else (false, c :: l)
def cmdAt (k : Kind) (l : List UInt8) : Option (Cmd × List UInt8) := match addrAt k l with
  | none => none
  | some (a, l) => match secondAt k a.isSome (skipBlank l) with
    | none => none
    | some (b, l) => match actAt k (a.isSome || (negAt l).1) b.isSome (negAt l).2 with
      | none => none
      | some (act, r) => some (⟨a, b, (negAt l).1, act⟩, r)
/-- the number of `{` that are open behind a command, `d` before it; `none`: this `}` has none -/
def Act.depth (d : Nat) : Act → Option Nat
  | .begin' => some (d + 1)
  | .end' => if d = 0 then none else some (d - 1)
  | _ => some d
/-- all commands of a script; `n` is larger than the length of the text, `d`: so many `{` are open -/
def scriptAt (k : Kind) : Nat → Nat → List UInt8 → Option (List Cmd)
  | 0, _, _ => none
  | _, d, [] => if d = 0 then some [] else none
  | n + 1, d, c :: l =>
    if c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 59 then scriptAt k n d l else
    if c = 35 then scriptAt k n d (l.dropWhile (· ≠ 10)) else match cmdAt k (c :: l) with
    | none => none
    | some (cmd, l) => match cmd.act.depth d with
      | none => none
      | some d => (scriptAt k n d l).map (cmd :: ·)
/-- the places of a label among the commands -/
def places (cs : List Cmd) (l : List UInt8) : List Nat := (cs.zipIdx.filter fun q => match q.1.act with | .label m => m = l | _ => false).map (·.2)
/-- no label stands there twice, and those that `b` and `t` name are there -/
def goodLabels (cs : List Cmd) : Bool := cs.all fun c => match c.act with
  | .label l => (places cs l).length = 1
  | .b l | .t l => l = [] ∨ places cs l ≠ []
  | _ => true
/-- a script that begins with `#n` has the option -n -/
def silent (l : List UInt8) : Bool := l.take 2 = [35, 110]
/-- the room that the patterns of a script take, see `room` -/
def Addr.room : Addr → Nat
  | .fits p => _root_.room p - 4
  | _ => 0
def Act.room : Act → Nat
  | .s r => _root_.room r.pat - 4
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
def Addr.means (w : List UInt8) (n : Nat) (last : Bool) : Addr → Bool
  | .num k => n = k
  | .last => last
  | .fits p => decide (Contains p w)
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
def Addr.starts (a : Addr) (w : List UInt8) (n : Nat) (last : Bool) (b : Addr) : Bool := match a with
  | .num k => n == k || k < n && b.reaches n
  | a => a.means w n last
/-- a range begins at the line `n`: is that its end too, or behind it? Then the range is this one line. A pattern as the end is looked for from the next line on -/
def Addr.passed (n : Nat) (last : Bool) : Addr → Bool
  | .num m => m ≤ n
  | .last => last
  | _ => false
/-- does the command apply (`!` aside), and how does its range stand then? -/
def Cmd.chosen (c : Cmd) (w : List UInt8) (n : Nat) (last : Bool) (r : Range) : Bool × Range := match c.a, c.b with
  | none, _ => (true, r)
  | some a, none => (a.means w n last, r)
  | some a, some b => match r with
    | .over => (false, r)
    | .inside => (match b with
      | .num m => (n ≤ m, if n < m then .inside else a.after)
      | b => (true, if b.means w n last then a.after else .inside))
    | .before => if a.starts w n last b then (true, if b.passed n last then a.after else .inside) else (false, r)
/-! ### Running -/
/-- the output; `owed`: a line came out without its newline because the input ends without one; that newline is written if something follows -/
structure Out where
  o : List UInt8
  owed : Bool
def Out.close (o : Out) : List UInt8 := o.o ++ if o.owed then [10] else []
def Out.add (o : Out) (l : List UInt8) (nl : Bool) : Out := ⟨o.close ++ l ++ (if nl then [10] else []), !nl⟩
/-- a text of `a`, `i`, `c`; no text: nothing happens -/
def Out.text (o : Out) (t : List UInt8) : Out := if t = [] then o else ⟨o.close ++ t, false⟩
/-- how the commands ended: at the last one (or `n`, `N` found no next line), by `d` or `c`, by `q`, because a line got too long, or because there were too many steps -/
inductive End where
  | on
  | d
  | q
  | long
  | steps
/-- no line may get as long as this -/
def tooLong : Nat := 2 ^ 38
/-- `rest`: the lines that have not been read; `n`: the number of the line. `w`: the line under work, `nl`: it has a newline; only the last line of the input may have none, and that goes with the text wherever it is copied. `hold`, `hnl`: the same for the line that `h` keeps. `late`: the texts of `a`, which come out before the next line is read. `done'`: an `s` has replaced something since the line was read or a `t` jumped -/
structure State where
  rest : List (List UInt8)
  n : Nat
  w : List UInt8
  nl : Bool
  hold : List UInt8
  hnl : Bool
  late : List UInt8
  done' : Bool
  out : Out
def State.last (s : State) : Bool := s.rest.isEmpty
/-- the line under work goes out, if the option -n is not there -/
def State.shown (s : State) (quiet : Bool) : State := if quiet then s else { s with out := s.out.add s.w s.nl }
def State.flush (s : State) : State := { s with out := s.out.text s.late, late := [] }
/-- the next line `w` behind the text `t`; `rest`: the lines after it; `ended`: the last line of all has a newline -/
def State.next (s : State) (ended : Bool) (t w : List UInt8) (rest : List (List UInt8)) : State := { s with rest := rest, n := s.n + 1, w := t ++ w, nl := !rest.isEmpty || ended, done' := false }
/-- `y`: if a byte stands there twice, the last one counts -/
def swapped (m : List (UInt8 × UInt8)) (c : UInt8) : UInt8 := (m.reverse.lookup c).getD c
/-- where the block that is open at `k` ends: the place behind its `}`; `d` blocks are open in it. `cs`: the commands from `k` on -/
def pastBlock : List (Cmd × Range) → Nat → Nat → Nat
  | [], _, k => k
  | (c, _) :: cs, d, k => match c.act with
    | .begin' => pastBlock cs (d + 1) (k + 1)
    | .end' => if d = 0 then k + 1 else pastBlock cs (d - 1) (k + 1)
    | _ => pastBlock cs d (k + 1)
/-- where `b` and `t` go -/
def goal (cs : List (Cmd × Range)) (l : List UInt8) : Nat := if l = [] then cs.length else ((places (cs.map (·.1)) l).head?).getD cs.length
/-- All commands for one line, from the `k`-th on; at most so many steps. The result: the commands with their ranges, the state, how it ended -/
def runLine (quiet ended : Bool) : Nat → List (Cmd × Range) → Nat → State → List (Cmd × Range) × State × End
  | 0, cs, _, s => (cs, s, .steps)
  | f + 1, cs, k, s => match cs[k]? with
    | none => (cs, s, .on)
    | some (c, r) =>
      let (yes, r) := c.chosen s.w s.n s.last r
      let cs := cs.set k (c, r)
      let go := runLine quiet ended f cs
      let next := go (k + 1)
      let stop := fun s e => (cs, s, e)
      let line := fun w s' => if tooLong ≤ w then stop s .long else next s'  -- a line as long as w has been made
      if yes = c.neg then go (if c.act matches .begin' then pastBlock (cs.drop (k + 1)) 0 (k + 1) else k + 1) s else match c.act with
      | .begin' | .end' | .label _ => next s
      | .d => stop s .d
      | .q => stop s .q
      | .p => next { s with out := s.out.add s.w s.nl }
      | .P => next { s with out := s.out.add (s.w.takeWhile (· ≠ 10)) (s.w.contains 10 || s.nl) }
      | .D => if s.w.contains 10 then go 0 { s with w := (s.w.dropWhile (· ≠ 10)).tail } else stop s .d
      | .b l => go (goal cs l) s
      | .t l => if s.done' then go (goal cs l) { s with done' := false } else next s
      | .eq => next { s with out := s.out.add (digits s.n) true }
      | .s t =>
        let (w, new) := t.apply s.w
        line w.length { s with w := w, done' := s.done' || new, out := if new && t.show' then s.out.add w s.nl else s.out }
      | .y m => next { s with w := s.w.map (swapped m) }
      | .a t => next { s with late := s.late ++ t }
      | .i t => next { s with out := s.out.text t }
      | .c t => stop (if c.b.isSome ∧ r = .inside then s else { s with out := s.out.text t }) .d  -- for a range at its end
      | .h => next { s with hold := s.w, hnl := s.nl }
      | .H => line (s.hold.length + 1 + s.w.length) { s with hold := s.hold ++ [10] ++ s.w, hnl := s.nl }
      | .g => next { s with w := s.hold, nl := s.hnl }
      | .G => line (s.w.length + 1 + s.hold.length) { s with w := s.w ++ [10] ++ s.hold, nl := s.hnl }
      | .x => next { s with w := s.hold, nl := s.hnl, hold := s.w, hnl := s.nl }
      | .n => (match s.rest with
        | [] => stop s .on
        | w :: rest => next ((s.shown quiet).flush.next ended [] w rest))
      | .N => (match s.rest with
        | [] => stop s .on
        | w :: rest => line (s.w.length + 1 + w.length) (s.flush.next ended (s.w ++ [10]) w rest))
/-- what comes out: the text and the status; `reason`: the text says why there is no output, and goes to stderr -/
structure Answer where
  status : UInt8
  reason : Bool
  out : List UInt8
def txt (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)
def wrong (status : UInt8) (why : String) : Answer := ⟨status, true, txt "sed: " ++ txt why ++ [10]⟩
/-- so many steps are allowed for one line -/
def maxSteps : Nat := 2 ^ 40
/-- All lines; `f` is larger than the number of lines that have not been read -/
def run (quiet ended : Bool) : Nat → List (Cmd × Range) → State → Answer
  | 0, _, s => ⟨0, false, s.out.o⟩
  | f + 1, cs, s => match s.rest with
    | [] => ⟨0, false, s.out.o⟩
    | w :: rest => match runLine quiet ended maxSteps cs 0 (s.next ended [] w rest) with
      | (cs, s, .on) => run quiet ended f cs (s.shown quiet).flush
      | (cs, s, .d) => run quiet ended f cs s.flush
      | (_, s, .q) => ⟨0, false, (s.shown quiet).flush.out.close⟩
      | (_, _, .long) => wrong 4 "a line got too long"
      | (_, _, .steps) => wrong 5 "too many steps for one line; does the script loop for ever?"
def sedOptions (args : List (List UInt8)) := options [69, 110, 114, 115] [101] [] args
/-- the script: the texts behind -e, a newline between two of them, or the first operand -/
def scriptOf (l : List (UInt8 × List UInt8)) (ops : List (List UInt8)) : Option (List UInt8) :=
  if has 101 l then some ([10].intercalate ((l.filter (·.1 = 101)).map (·.2))) else ops.head?
/-- a script may be so long -/
def maxScript : Nat := 1000000
/-- All files are one text, line after line -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : Answer :=
  match sedOptions args with
  | none => wrong 1 "an option is wrong"
  | some (l, ops) => match scriptOf l ops with
    | none => wrong 1 "there is no script"
    | some t => if maxScript ≤ t.length then wrong 1 "the script is too long" else
      match scriptAt (if has 69 l || has 114 l then .extended else .basic) (t.length + 1) 0 t with
      | none => wrong 1 "the script is wrong, or its patterns are too large, or it uses something that this sed does not have"
      | some cs =>
        if 65536 < (cs.map Cmd.room).sum + 4 then wrong 1 "the script is wrong, or its patterns are too large, or it uses something that this sed does not have" else
        if !goodLabels cs then wrong 1 "a label is missing, or it is there twice" else
        let ls := files.flatMap lines
        run (has 110 l || silent t) (files.flatten.getLast? = some 10) (ls.length + 1) (cs.map (·, .before)) ⟨ls, 0, [], true, [], true, [], false, ⟨[], false⟩⟩
