# Memory in three tiers

For the owner. Design only, except tier 1, which is being built. **M** = measured, **E** = my estimate. The Lean statements of tier 3 are in `Testing/nano/memory/Tier3.lean` and Lean accepts them.

| tier | who shows that sharing is safe | when | what a program pays |
|---|---|---|---|
| 1. read-only sharing | nano, before the program runs | now | nothing |
| 2. counting users | nobody: the program counts while it runs | later | a few instructions where a list is shared; a copy where a shared list is changed |
| 3. by hand | the programmer, with a proof that Lean checks | later | nothing |

**In short**
* Tier 2 fits into nano without touching `Spec/` or the headline, and without new code in programs that tier 1 accepts. It needs freeing first.
* Tier 3 is two different things. "This index is in bounds" is a fact about a value and works as in Lean. "Nobody else uses this list" is not a fact about a value. There the proof must be about the routine, and nano already has the right statement for it: the one it proves for each of its own functions.

## Tier 1 in one paragraph

A list has one owner. Others may read it while the owner leaves it alone. A name for such a borrowed list is read-only, and so is every further name for it. nano checks this and refuses the rest.
What it accepts runs with the same code as today. The list of what is missing for ordinary programs comes in a separate note.

## Tier 2: counting users

### What a block looks like

Today: `[length][capacity][numbers ..]`, 8 bytes each. The capacity is the same for every block (2,097,152), so its upper 32 bits are always 0.

* **Recommended: the counter lives in those upper bits**, as "users minus one". A new block then already says "one user", byte for byte what is written today. No block grows, and `bnew` keeps its code.
* The other way is a word of its own, 8 bytes per block. That changes the address of every number in every list, so it changes the code of every program and most memory proofs.

### What the compiled program does

| step | instructions (E) | today |
|---|--:|--:|
| a name is copied and the old one is still used later: counter up | 5 | refused |
| a name is copied for the last time: hand it over | 0 | 0 |
| a user is gone: counter down; the last one frees the block | 7 | nothing is freed |
| before a change in place: "am I the only user?" | 3 | 0 |
| the answer is no: copy the list, count the old one down, change the copy | about 5 per number | refused |

For comparison, `bget` takes 10 instructions and `bpush` 11, without those that fetch the arguments.

**The question "am I the only user?" is asked in one place only: where a counted list is given to somebody who owns what he gets** (a write, a function that changes its argument, a loop state that is written).
After that the list has one owner, and everything behind that point is today's code with today's proof.

**It must know the last use.** If every use of a name counted up, a list would always have two users at a write, the variable and the write itself, and every write would copy. nano's ownership check already follows which names are used up. Lean does the same.

### When no counter is needed

A list gets a counter only if tier 1 cannot follow it. In `OwnSpec` this is a fourth kind of variable, beside number, owned and read-only: *counted*. A program without one has the same code as today.

### Freeing comes first

nano hardly frees anything today, and each block takes 16 MB. A copy at each shared write would fill 1 GB after 64 copies.
All blocks have the same size, so a free block can simply go on a list of free blocks, and `bnew` takes the first one. No search, no gaps. Lists that start small and grow are a separate step.

**A trap:** `bsize e` and `bget e i` reset the top of the memory after `e` (`SCALAR_FREE.md`). A block freed inside `e` would then be on the list of free blocks and above the top, so it would be handed out twice. Programs with counted lists must not reset the top.

### `Spec/Alloc.lean` and `memoryNeeded`

Nothing changes there. nano reports one event, "this much memory", and the amount is defined as the least with which the compiled program never runs out. With freeing that number gets smaller by itself. It was the same when `SCALAR_FREE` came.

### What changes in the proofs

| | changes? |
|---|---|
| `Spec/`, the headline, `emitXs`, the meaning `Sem`, the con-leche side | no: a list is a value there, it has no users |
| `OwnSpec`, `Own.lean` and its proof | a fourth kind, and the last use |
| the bridge from meaning to memory (`MainBridge*`) | today: "a list that I own is nobody else's". New, for counted lists only: "the counter is the number of names that hold it" |
| the opposite direction, "enough memory" (`MainConv*`, `MainShift*`) | new cases: copy, free, take a free block |
| code templates and the machine proofs for them (`Run/`) | four new pieces of code: up, down, "only user?", copy |
| RISC-V, ARM, x86-64 translators | nothing, if the new pieces use the instructions that nano emits today |

Today's proofs stay: every changed statement says "as before" for programs without a counted variable.

### Prototype (M)

`Testing/nano/memory/count.lean` runs random programs with real counters, last use and freeing. Most of them are refused by nano's rules.

| | |
|---|--:|
| programs | 320,000 |
| a value other than Lean's, use of a freed block, or a block left over at the end | 0 |
| programs that tier 1 accepts (8,923): copies made | 0 |
| programs that never copy, of all | 36 % |
| in one program, on average: changes / copies / up / down | 11.4 / 1.1 / 6.0 / 7.3 |

Two planted mistakes were found (a wrong last use, a wrong "only user?"). The programs share lists on purpose, so ordinary programs copy less. This tests the method, not nano's machine code.

### Size and speed (E)

* Compiler: 10 to 15 KB more. The limit leaves 17.8 KB today, and other work uses some of it.
* Proofs: 4,000 to 7,000 lines. This is a guess from `SCALAR_FREE`, which needed a new case in each of the same layers.
* Speed: no change for programs that tier 1 accepts. A loop with a counted list as its state pays 3 to 12 instructions more per step, on about 37.

### Order of work

1. Free blocks: the list of free blocks, and a block is freed when its owner is done with it. Useful alone.
2. Copy where two owners are needed, without counters: always right, sometimes slow.
3. Counters, which save most of these copies.

Each step can be stopped after. After step 2 no program is refused because it shares a list.

## Tier 3: by hand

### 3a. A proof about a value

**The hypothesis is an ordinary Lean statement about the arguments.** Lean checks it where the function is called, nano drops it, and the theorem has it as a premise.

    def bgetD (b : Buf) (i : UInt64) (h : i.toNat < b.length) : UInt64 := b[i.toNat]
    theorem bgetD_eq : bgetD b i h = bget b i                                     -- the same value as the guarded read
    theorem bgetD_at (hB : BufAt hb κ H a l) (h : i.toNat < l.length) :
        bgetDF hb a i H = some (bgetD l i h, H)                                   -- the load alone, without the test, gives it

| proof of | saves |
|---|---|
| in bounds: `i.toNat < b.length` | 3 of the 10 instructions of `bget` |
| two lists have the same length: `a.length = b.length` | the second test. Worked example `dot`: one test per step instead of three |
| it fits: `b.length < κ` | the test for "full" in `bpush` (`bpushD_at`) |

All of this is proved in `Tier3.lean`, `dot` with its proof that it equals the program with guarded reads.

**In the final theorem.** nano's meaning gets a third reason to stop, "out of bounds", beside "list full". The theorem gets a premise next to `NoCap`:

    InBounds src input        -- on this input, no direct read in the program is out of bounds

That Lean accepted the program is not enough by itself, because nano's theorem starts from the text and does not know what Lean checked. The proof tool of `trialexport` can prove `InBounds` for a program from the `h`s in it.
Until somebody does, the theorem says nothing about that program on inputs where a read might be out of bounds. **This would change the wording of the headline**, so it is your decision (question 3).

**Cheaper, and without a proof from the user:** nano itself can see that `bget b i` directly under `if i < bsize b` is in bounds. No premise, no new syntax. I would do this first.

### 3b. A proof about a routine

**Why "nobody else uses this list" cannot be a hypothesis.** In Lean a list is a value. Two equal lists are the same thing, and where they lie in memory cannot be asked. A proposition `Unique b` would have to be true or false for the value `[1, 2]`, no matter who holds it. So it says nothing.

**What can be stated:** the routine as a whole. It gives the result of a plain Lean definition, it changes only the blocks that it was given, and its code does this.

    structure ByHand Pk P R f run KL C k IG E0 : Prop where
      value : ∀ hb κ, DefR hb κ Pk P R f (run hb)      -- the value of f; only blocks it was given have changed; what it returns is new or was given to it
      code  : ∀ hb, DefXS KL C k .. (run hb)            -- the machine code does what `run` says, inside its own stack

`P` says for each argument: a number, a list given to the routine, or a list lent to it. **Both fields exist already.** They are what nano's proof shows for each function that nano compiles, and what it uses at a call. A routine written by hand would take the place of a compiled function there.

* **Who guarantees that nobody else uses the list? nano, at the call**, by tier 1 or by the counter of tier 2. The routine's proof may rely on it: `DefR` says that a list given to the routine is not the same block as another argument.
* **Two lent lists may be the same block.** Then the proof has to deal with it. This is the "overlapping memory never causes a problem" that you asked for, and it is part of the statement.
  `swap01` below does not show this case. It needs a second worked example, for instance `append a b`, a new list from two lent ones, proved also for `append a a`.
* What the statement does not forbid is *reading* some other block of nano's memory. The result cannot depend on it, so no value is wrong.

**Worked example (`Tier3.lean`):** `swap01` exchanges the first two numbers of a list. Plain definition: `| x :: y :: r => y :: x :: r | b => b`. By hand: one test, two loads, two stores. The field `value` is proved (`swap_value`, 60 lines).
The field `code` is stated but not proved; it needs the steps of the eight or so instructions.

**Compared with kim-em/asm_extern** (Lean FRO, Apache-2.0, read at af9b63b6). It has the same shape: `Implements prog entry f` says that the code computes the Lean definition `f`. Since the last note it can also update a byte array in place (`ImplementsInPlace`).
There the routine's first instruction reads Lean's counter; if there is another user, it jumps to the ordinary compiled code. Its proof assumes that the array lies apart from everything else, and the manual says why Lean's runtime makes that true.
nano would do the same with two differences: the caller asks instead of the routine, and that assumption would be a theorem.

### Who checks the proof?

nano reads text and has no proof checker. So:

* **Default: refused.** A program that names a by-hand routine or a direct read does not compile.
* With a switch, nano compiles it and says "proof not checked here", and names the routines.
* The proof is checked by Lean when the theorem is used. For routines this needs **no change of the headline**: it already has the premise `H : CompileCorrect machine compile`. For a compiler with a table `B` of routines one would prove

      theorem compileWith_correct (hB : every routine in B has a ByHand proof) : CompileCorrect machine (compileWith B)

  Without `hB` there is no `H`, and the theorem says nothing about that program.

### Order and cost (E)

| | compiler | proof |
|---|--:|--:|
| bounds that nano sees itself (`if i < bsize b then .. bget b i`) | 1 to 2 KB | 500 lines |
| 3a, `bgetD` with `h` in the text | 3 to 5 KB: nano must read past proofs | 800 lines |
| 3b, a table of routines | 2 to 3 KB | 1,500 lines, then 100 to 300 per routine |

## Questions for you

1. **Counter in the unused half of the capacity, or a word of its own?** I recommend the unused half: no block grows and programs without counters keep their code. It limits one list to 4 billion numbers and 4 billion users.
2. **Should nano free memory in all programs, before any counting?** I recommend yes. It changes the code of today's programs, but it is what they need most, and copying is not usable without it.
3. **Direct reads: may the headline get the premise `InBounds`?** I recommend: not yet. First let nano remove the tests that it can see are unnecessary. That needs no premise.
4. **By-hand routines: refuse by default, and one switch that compiles them with a warning?** I recommend yes.
5. **In which language are routines written: nano's own small instruction set, or real assembly for each machine?** I recommend nano's instruction set: one proof serves RISC-V, ARM and x86-64. Special instructions, such as vectors, would then have to wait.

   **Real machine code for one machine can come later without changing this.** The field `value` stays as it is: it speaks about the Lean definition and the blocks, not about a machine. Only `code` gets a second form.
   It says the same about x86-64 code, against the Kraken model, or about ARM code, against the DeepMind model: started where nano calls the routine, it does what `run` says and returns with nano's registers and stack intact.
   The translator for that machine then puts these bytes where it would otherwise translate nano's own code for the routine, and its proof uses the new `code` at that one place. **Every other machine runs the plain Lean definition**, which nano compiles as always, so the program gives the same value everywhere.
   The price: one proof per routine and machine, and a model that knows the instruction (a vector instruction that Kraken does not have must first be added there, which is not ours to change). x86-64 would come first, then ARM.
