# TEXTS: constant texts and character constants

```lean
def m (x : List UInt8) : List UInt8 :=
  let o := puts [] "value "
  if rd x 0 == '0'.val.toUInt64 then puts o "zero\n" else puts o "more\n"
```

`puts o s` (Nano/Main/Prelude.lean) appends the bytes of `s` to `o`. Lean reads the program as it stands; nano compiles it with the same meaning or refuses it.

## What is accepted
* **A text** `"..."` wherever a value may stand: an argument of `puts`, `let s := "a"`, both arms of an `if`, the arm of a `match`, a parameter `(s : String)`, a result, a field of a structure.
* **Characters in a text:** printable ASCII and `\\ \" \' \n \t \r \xHH` with HH below 80. A text stands on one line.
* **A character** only as `'a'.val.toUInt64` (a `UInt64`) or `'a'.toNat` (a `Nat`).

## What is refused
* **`String` functions** (`++`, `.length`, `==`, `match` on a text): no such code exists. The only things a program can do with a text are passing it on and `puts`.
* **More than 126 texts** in one program (their hidden names have one byte). The same text written twice counts twice; `let s := "a"` or a def that writes it counts once.
* **A text of more than 32,672 bytes** (the parser reads 1,023 calls inside each other, 32 bytes each), and more than about 100,000 bytes in all texts (3,276 pieces of 32 bytes, a text's last piece and one more for each text counted whole).
* **Other bytes:** `é`, a line break inside a text, `\u...`, a byte 0 (`"\0"`, `"\x00"`: the packing below fills with 0), `r"a"`, `s!"a"`.
* **A character without its conversion** (`put o 'a'`): Lean refuses it too.
* **A program's own `puts`, `String` or `Char`.**

## How it works
nano has no type for texts. A program can only name its own texts, so the type `String` is an enum of them. The first stage of the desugaring (`StrSpec.strs`, code `C.i22` in Str.lean) writes four hidden defs and the
enum in front of the program and replaces the k-th text by the k-th constructor. `puts` becomes a hidden def that matches on it; its arms append the bytes, packed eight in a number. A program without texts, `String` and
`puts` is unchanged. Everything after this stage is as before: the types stage, the parser and the back ends know nothing of texts.
* **Hidden names** start with the byte `"`. `StrSpec.step_names` proves that no name of a program contains it.
* **The program must start with a declaration** after its opening `namespace` and `section` lines. Otherwise its first words would continue the last hidden def. `DsSpec.ds` checks this for every program, before any stage (`StrSpec.start`).
* **`( "i "T.k )`:** a text becomes a call of the identity `"i`, not a bare constructor. So a text is not a pattern, and `match "a" with | "a" => ..` is refused.

## What is proved, what is tested
| | |
|---|---|
| the lexer, the layout rule and the stage do what their specification says | proved: Lex2Sound, LaySound, StrSound (`i22_sound`) |
| the output of the stage is well formed for the next stage | proved: `StrSpec.strs_tokWF` |
| the packed numbers of any text give back its bytes | proved: `StrSpec.run_eq` (StrVal.lean) |
| the specification `strs` means what Lean means | trusted; tested below |

`Testing/nano/texts/run.sh OUTDIR` (step `texts`):
* `texts.py`: programs against real Lean, verdict and values, in the front end and in the compiler B2.bin.
* `equal.py`: for each program with `puts`, Lean's kernel proves for every def and all arguments that nano's version equals the original. With one letter of a text changed, no proof goes through.
* `plant.py`: planted mistakes in the rules that texts.py must find.

## Cost
* **Compiler:** 15,832 bytes when they came (768,716).
* **A program:** about 8 bytes of RISC-V code per character of a long text and 14 on x86-64 (905 characters: 7.5 KB and 12.4 KB); a short text about 165 and 290 bytes.

## Later
* **More than 126 texts:** two bytes in the hidden names; an enum can have 255 constructors.
* **Texts inside the code bytes,** about one byte per character: OWNER_REVIEW.md, section 4, item 8.
