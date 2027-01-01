# What nano promises to accept (for the owner's rewrite of the spec)
The owner, 2027-01-01: safety first, "would rather it wrongly refuse a few"; but "for certain non pathological classes of programs [say] that we will accept correct ones always and make some carveouts"; proving it for everything is too hard.

**Today.** Proved: what nano accepts, its rules accept (`emitXs_of_accept`, ACCEPT.md), and then the answer is right. Not proved: that it accepts anything; a compiler that refuses every text meets `nano_theorem`. Tests show that it accepts.

**The goal, instead of "accepts everything":** a class of simple programs, `Simple src`, a check that can be computed and read on one page, and

    Simple src  →  src.length ≤ (limit)  →  compileC src ≠ none

Proposal for the class: numbers, `if`, `let`, calls of earlier functions, loops that count down, lists that are read, and lists that are built with one owner.
Carve-outs, each listed with its reason: a list that is changed while something else still uses it; names of nano's own helpers (`bgetN`, `bsetN`); sizes above nano's fixed limits; anything new until it is added here.

**Why not now:** the proof goes through the parser in the direction that is not there yet (its rules accept → the program does), and large numbers, arrays and loops will change it. After these three. **First step, in work:** ONE program of about 25 lines that nano must accept, as a theorem or, if the parser's run cannot be proved, as a test.

**Then, too:** each refusal of a program that Lean accepts should name its carve-out. A refusal without one is a mistake of nano's.

## Preferred way: at the level of expressions (owner, 2027-01-01)
"we can do it at the IR level with expressions"; "parser is part of the spec so its fine". So `Simple` is a check on the expression program `o`, not on the text:

1. `Simple o` → the steps after the parser (ownership, code generator) give code. No parser in it: the most useful part, and the nearest.
2. From text to expressions the reading rules (`emitXs`, ParSpec) ARE the spec: they are read and tested, not proved. But nano runs a parser of its own, in machine code.
   Proved of it: what it reads, it reads as the rules say. Not proved: that it reads every text that the rules read. It may refuse too much, never read wrongly.
   Tests cover that; if more is wanted later: a printer from expressions to text in one layout, and a proof that nano's parser reads that layout back.
