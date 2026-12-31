# Functions given to functions, and operators of your own types

For the owner, 2026-12-31. A plan and a prototype; the compiler is not changed. **M** measured, **E** estimate, **C** counted in TARGETS.md (branch `keep_round1_targets`).

**In short:** a stage in front of nano writes one copy of a def for each function that is given to it, and passes what the function has caught as ordinary parameters. Nothing new in memory, code generator or `Spec/`. It covers the examples you named. The prototype (`Testing/nano/funs`, Python) does this and operators on random programs: Lean proves by itself that the result equals the user's program, and nano's machine code gives the same values.

    def rounds (rk : UInt64 → Word) : Nat → UInt64 → Word → Word         def rounds_9 : Nat → Buf → UInt64 → Word → Word
      | 0, r, s => s                                                       | 0, c, r, s => s
      | n + 1, r, s => rounds rk n (r + 1) (s.map sbox ^^^ rk r)           | n + 1, c, r, s => rounds_9 n c (r + 1) (xorWord (Word_map_17 s) (roundKey c r))
    .. rounds (roundKey (expand key)) 2 0 s                              .. let c := expand key; rounds_9 2 c 0 s

## 1. Rules

1. **A given function** is a def's name, a def with its first arguments, a `fun`, `(· + k)`, or a name for one of these. A `fun` becomes a def of its own; the names it uses from outside become its first parameters.
2. **One copy** for each def and each choice of functions *and types*. Equal choices share it. `f` inside of the copy is an ordinary call.
3. **When something is computed.** In `roundKey (expand key)` Lean computes `expand key` once, before the call, also if the function is never used. In `fun i => roundKey (expand key) i` it does so in every round (M, both). The stage keeps this: arguments go into a `let` before the call, the body of a `fun` stays where it is. Also `roundKey (expand key) ·` with a dot is a `fun`: every round.
4. **Finite.** nano's defs call only earlier defs or themselves. So copies can only go on for ever if a def calls *itself* with a new function: `f n (fun y => g (g y))`. The rule: in its own recursive call, a def passes the function on unchanged, or the same def with other caught values (`add (k + 1)`). Else nano refuses. This also refuses some that need only two copies. A chain of defs, each using the one before twice, can still double the copies each time, so there is a limit on their number, with a message.
5. **Names.** New names must be ones that no text can contain (as `##` today), and every bound name is made new: `let k := 5` after `fun y => y + k` must not change the function.
6. **Lists.** A caught list is one more parameter, lent to the loop, as `z : Buf` in `sed` today. nano's own rules decide afterwards: a function that gives a caught list away is refused, except in its last use. The refusal must name the user's text, not the copy.

7. **`why`** should say when a `fun` hides an expensive call: rule 3 makes `fun i => roundKey (keyExpansion key) i` slow, and that is easy to overlook.

**Stays refused:** a function in a structure or a list, one that is returned, one chosen by `if` at run time. In nearly all such programs a function that you write out for each case does it.

**`map` and `foldl` of lists** are defs of nano's own, by recursion on the list itself (`| [], o => o | c :: t, o => ..`), copied like the user's. That they equal Lean's `List.map` and `List.foldl` is one theorem for all programs, **proved** in `maps.lean` for every function and every list. An earlier form had a loop count of 65,536 and was silently wrong behind it; it is now a planted mistake that the test must notice. **No compiler takes `c :: t` on a `Buf` yet**, so nano refuses these programs; for the machine code the test writes the loop with an index.

## 2. What Lean sees

* Lean's term keeps the user's `rounds` and the `fun`. nano's term has the copies. **So the headline would speak about the program after the stage**, as it does today for `fun` in a definition (FE_FUN.md), but here the two are not the same term.
* What closes the gap is one small theorem for each copy: `rounds_9 n c r s = rounds (roundKey c) n r s`, by induction over the count, all with the same few lines of tactics; then `m` without functions `= m`. The prototype writes them, and Lean accepted them for all 184 programs of the last run (M, below). The archive's `frontx_hof` did the same inside Lean, with about 20 functions of the Lean book and of Lean itself.
* Copies of defs that do not loop, and all operators, are equal by definition (`rfl`).
* **Decided** (coordinator, 2026-12-31): a theorem for each program, made by the proof tool (TRIAL_PROOFGEN.md), is enough, as for the other stages. The rules are written so that one theorem for the stage stays possible.

## 3. Operators of your own types

`instance : XorOp Word := ⟨fun x y => ..⟩`, `instance : Add Word where add x y := ..`, then `a ^^^ b`.

* The instance becomes a def. nano knows the type of the left side after its types stage, looks up class and type, and writes a call. The type of `0` and of `⟨..⟩` comes from the place where it stands.
* Table: `+ - * ^^^ &&& |||` are `Add Sub Mul XorOp AndOp OrOp`; `==` and `!=` are `BEq`; `0` is `Zero`. `deriving BEq` compares field by field; the user's own `BEq` may do something else, and then that one counts.
* Lean's term is `HXor.hXor Word Word Word (instHXorOfXorOp instXorOpWord) a b`, equal to the call by definition.
* **Which instance (M, all tried in Lean):** the last one that stands *before the operator*. So the same `x + y` can mean different things in two defs, and the same `fun` text needs two copies. A def keeps its meaning when it is called behind a later instance. An instance cannot use itself.
* `deriving BEq` and `deriving instance BEq for W` count as instances at their place. `DecidableEq` gives `==` too, but every `BEq` wins over it, wherever it stands.
* **Refused, because it would silently win over these rules:** an instance of `HAdd`, `HXor`, .. or `OfNat`; one for a type that is not the user's (`Add UInt64` would change every `+`); a priority. Also instances with parameters, and classes of the user's own.
* Lean's names for the proof tool: `instAddW`, then `instAddW_1`; inside of `namespace W` only `instAdd`. nano refuses `inst` and a capital letter as a name, so ours are called differently.

## 4. How much it helps (C)

| | lean-svg | lean-align |
|---|--:|--:|
| definitions that give a `fun` to `map`, `foldl`, .. | 178 | 166 |
| definitions with a function parameter | 75 | 108 |
| `let f := fun ..` inside | 126 | 12 |
| functions as fields (stay refused) | 32 | 37 |
| type classes, all kinds | 0 | 125 |

Alone they free nothing new. In the best order, `fun` for `map` comes fourth (svg) and seventh (align) and frees 68 and 63 whole definitions, function parameters 60 and 29, but only once the features before them are there, arrays first. I have not counted how many calls keep to rule 4.

## 5. The prototype

`funs.py` (419 lines) reads a small part of Lean; `test.py` checks. Nobody has to trust either.

* 19 programs written by hand, most of them nasty (hidden names, several instances, evaluation), and 200 random ones, which also bring in new instances between the defs: 191 went through (2,350 defs), 9 were refused by nano, mostly for a list that is used again after it was given away. No difference between Lean and nano's machine code (RISC-V). Lean proved all but one equal; there its proof ran too deep over a loop count of 65536.
* 11 programs that must be refused. 9 planted mistakes in the rules, each noticed.
* **Real text:** `aes.py` takes `cipher` of lean-aes (Keith Adler, MIT) from the branch `keep_round1_aes` as it stands, with `cipherRounds`, `mapCols`, `Word.map` and the operators: 20 defs without functions as values, proved equal by Lean; the caught key words are computed once. nano refuses the result today because of `UInt8` in structures. A formula stands for the S-box and a short def for the key expansion, because tables and lists of words are not in the prototype.
* **Found by it:** the same `fun x => x` at two types needs two copies, and so does the same `fun` in front of and behind an instance. nano refuses `c.a` if `c` is a constant.
* **Not covered:** polymorphic functions (`α`), functions with more than numbers, lists and structures in them, the messages, the text of lean-svg and lean-align.

**In the compiler (E):** after the types stage, 20 to 35 KB of code for functions (FE_FUN took 24 for less), about 8 KB for operators. Operators first: small, no question about terms, and `s.map sbox ^^^ rk r` needs both.
