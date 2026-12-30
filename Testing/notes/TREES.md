# Trees: types that contain themselves

A plan for the owner; nothing is built, nothing decided. **M** measured, **C** computed, **E** estimate, **?** not checked.
Example: `inductive Expr | num (n : UInt64) | add (a b : Expr)`.

**Recommended first version:** every tree has one owner; reading is lent and free of charge; a second use that keeps the tree gets a copy. It never refuses a program for sharing, frees everything, and needs no counters. Counting comes second, at exactly the places where the copies stand.

## 1. Twenty programs
`Testing/nano/trees/Trees.lean`, all checked by Lean, none needs well-founded recursion (C).

| need | programs |
|---|---|
| only read a tree | evaluate, size and depth, print, evaluate with variables, equality, Huffman decoder, interpreter with `while`, compile to a stack machine, JSON-like printer |
| take a tree and build the next one | search tree, sort by tree, count bytes, two parsers, simplifier, red-black tree, priority queue |
| **use a tree twice in results** | derivative (`a*b` becomes `a'*b + a*b'`); old and new version of a search tree |

So 18 of 20 need no copy if written with care (read, not measured). Three of them are not: the second parser hands a tree on that it needs again, the decoder and the interpreter rebuild a node they only read. **People do that all the time; a refusal would be the most frequent one.**

What the language lacks for them. In nano today with ordinary types (M, 10 small programs on 5ebcbfc28): `match` with fields, such a type in another type and as a result work. Refused: `match a, b with`, defs by equations on such a type, `| .add a b | .sub a b =>`, a number in a pattern, patterns two deep, `c@(..)`, a list as a field beside another constructor.
Almost all of the 20 use equations, so these belong to the first version. The others can be written as nested `match`es at first.

## 2. Lean's rules that nano must follow
| rule | first version |
|---|---|
| **Positive:** the type may not stand to the left of an arrow in its own field | holds by itself: a field is a number, an enum, a structure or list of today, or the type itself; no functions |
| **Structural recursion:** one parameter, the same in all calls; every call to itself has there a name bound by a `match` on that parameter, at any depth | exactly this, for one parameter. The others may change |
| recursion that goes down in two trees in turn: Lean then uses well-founded recursion (M: `merge` of a heap without fuel) | refused; with fuel it works |
| Lean takes `let u := l; f u` and `f (id l)`, but not `f (if c then l else r)` (M) | all three refused |
| **Nested** (`List Expr`) and **mutual** types | **out.** A list of children can be a tree itself: `arr (kids next : J)`, program 20 |

## 3. Memory
**A node is one block.** Blocks have 16 bytes in front (length, room) and room for 4, 8, 16, .. numbers. The constructor's number takes the place of the length, so 4 fields fit into the smallest block, 48 bytes; Lean needs 40 (C). A constructor without fields (`leaf`) needs no block: the number itself stands where the address would.
A million nodes: 48 MB.

| | right answer | frees | cost | proof (E) |
|---|---|---|---|---|
| **keep all until the end** | yes | nothing: a parser in a loop fills the memory. | none | smallest |
| **one owner, copy when kept twice** | yes | everything, at once | a copy takes as long as the tree is large. Derivative of 1,000 factors: 1,000,000 nodes instead of 4,000 (C). New version of a search tree of a million, the old one kept: a million instead of about 20. A program that doubles a tree 40 times stops with -1; in Lean it runs | middle |
| **count per node** | yes | everything | every new name writes to the node, also in programs that never share | largest: each step that touches a node also keeps "the count is the number of names" |

All three can only stop for lack of memory; none can give a wrong value once proved. Counting never leaks here: a node only points to older ones, so there are no circles.

**Your principle fits in this order.** Reading is always shared: a def that only reads gets the tree and its parts lent. With the proof of one owner a `match` gives the node back and hands its parts on; a new node then often takes the same block, so an insert works in place. Without that proof: first a copy, later a count. By hand with a proof: the table `ByHand`, which knows only lists so far.
`why` should say where a copy was put in, because it changes the speed, not the answer. The upper half of the word for the room is free and stays reserved for the count.

**Giving a tree back** walks through it. Written as recursion it needs stack for the depth, at the worst moment. Better: the dropped nodes form a list of work, linked through their own blocks; no extra memory (E: 30 instructions in every program with trees).

## 4. Deep recursion
The stack and the heap share the work memory and grow towards each other; if they meet, the program stops with -1, and `memoryNeeded` already counts both. So a deep tree cannot give a wrong value, and no new limit is needed.
A call that keeps one number costs 64 bytes (M, lists): 1 GB carries about 16 million levels (C), a text of 1 MiB that is nested as deep as possible needs 64 MB or more.

## 5. What the theorem says, and the bytes at the end
A program is still `List UInt8 → List UInt8`. A tree lives only inside, so the headline does not change, and blocks, sizes, copies and counts are free to choose. What must be true: the output is that of the Lean program.
**The certificate for Lean's kernel:** (a) all user trees become one built-in type (a number, two parts), as structures become pairs today, and the theorem speaks about that version; or (b) the program's own `inductive` goes in: says more, and is the largest new piece (MEMORY_DESIGN.md). I would take (a) first; whether the bridge can do it: **?**

**Bytes, a proposal** (`Testing/nano/trees/Bytes.lean`; change it as you like):

    def u64 (n : UInt64) : Bytes := [n.toUInt8, (n >>> 8).toUInt8, .., (n >>> 56).toUInt8]      -- the lowest byte first
    def Pt.enc (p : Pt) : Bytes := u64 p.x ++ u64 p.y                     -- a structure: its fields in order, no gaps
    def Colour.enc : Colour → Bytes | .red => [0] | .green => [1]         -- an enum: one byte, in the order of the declaration
    def Expr.enc : Expr → Bytes                                           -- a tree: that byte, then the fields, a part in its place
      | .num n => 0 :: u64 n
      | .add a b => 1 :: a.enc ++ b.enc
    -- a list: its length as u64, then the elements

**Proved** for `Expr`: two different trees never give the same bytes, and the end of a tree can be seen from the bytes (`enc_inj`; Lean's standard axioms only). With this, a later `m : List UInt8 → Expr` could have the headline "the output is `(m input).enc`".
Open for you: 8 bytes for every number, or fewer for small ones; the lowest byte first, or the highest; a name or version of the type in front.

## 6. Steps
E, by comparison: lists step 1 was 2,393 lines of proof and 28 KB; freeing lists changed about 17,000 lines.

| | step | proof lines | compiler |
|--:|---|--:|--:|
| 1 | equations and `match a, b with` on the types of today; useful without trees | 1,500 | 15 KB |
| 2 | the type and the recursion rule in parser and meaning, for the kernel decision 5 (a); nothing is freed yet, nothing released | 5,000 | 15 KB |
| 3 | nodes as blocks, on all targets | 3,000 | 5 KB |
| 4 | one owner, lending of parts, copies, giving back without stack | 8,000 | 15 KB |
| 5 | counting instead of copies, if real programs need it | 8,000 or more | 10 KB |
| 6 | `List Expr`, patterns two deep | 3,000 | 10 KB |

**The compiler's size:** 851,852 bytes now, warning at 900,000; steps 1 to 4 pass it.
**The biggest risk** is step 2: the meaning gets a new kind of value, and every stage that lists the kinds has to be proved again. Next is the lending of parts in step 4: a list has none.
**Smaller start:** steps 1 to 3 with "keep all until the end": right answers, enough for one tree per run, not for a loop.

## For the owner to decide
1. Copy first and count later, or count at once? 2. May a program be slower than in Lean because of copies, if `why` says where? 3. The kernel's view: one built-in type, or the program's own? 4. The bytes of section 5.
