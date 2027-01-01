# One program, from Lean to RISC-V

An optional tool for people who have Lean; nano's compiler does not depend on it. The program (`Testing/trialexport/Example.lean`), plain Lean with a structure:

```lean
structure Rect where
  width : UInt64
  height : UInt64

def wide (r : Rect) : Rect := if r.width < r.height then { width := r.height, height := r.width } else r

def m (input : List UInt8) : List UInt8 :=
  let r := wide { width := rd input 0, height := rd input 1 }
  put (put (put [] r.width) r.height) (r.width * r.height)
```

The commands, in `Testing/trialexport/`, after `lake build` there and in `join/riscv/` (which needs the Sail RISC-V model beside the repo):

    ./nanoc.sh Example.lean OUT        # nano text, code for RISC-V, ARM and x86-64, tests, a report: 10 s
    ./join/join.sh riscv Example.lean OUT2   # the theorem below; also `arm` and `x86`, checked by Lean's kernel

What the second one prints:

```lean
/-- the code nano makes from `nano.src` (= Example.nano) computes `m`, on RISC-V -/
theorem m_on_riscv (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk nano.src) = some code)
    (started : StartCorrect riscv start call code.code input)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap nano.src input)
    (numbers : UsesNat nano.src = true → NoBig nano.src input)
    (fits : (m input).length ≤ call.outputLength) :
    ∃ finish, Finishes riscv start call (m input) finish
```

| part | in words |
|---|---|
| `m`, `nano.src` | `m` is the function above, unchanged. `nano.src` is the text of `Example.nano`, byte by byte. |
| `compiled` | nano's compile function turns that text into `code`. |
| `started` | The machine is about to run: code and input (at most 2^20 bytes) are in memory, the registers hold the addresses of input, work memory, output and return, and these blocks do not overlap. |
| `memory` | The work memory is at least as large as the run needs (`memoryNeeded` is defined in `Spec/Alloc.lean`). |
| `capacity` | The run does not need a buffer larger than nano's fixed limit of 2^21 entries. |
| `numbers` | If the program adds or multiplies `Nat`s, no number gets to 2^64. This example does neither, so this is true by itself. |
| `fits` | The output block is large enough for the result. |
| conclusion | The machine runs and stops at the return address, the output block holds exactly `m input`, its length is in the length register, and nothing outside output and work memory has changed. |

`riscv` is Sail's model of RISC-V. The theorem uses 77 axioms, and nano's own RISC-V theorem already uses each of them: Lean's 3 standard ones and 74 of the Sail model.

**ARM and x86-64:** `join.sh arm` and `join.sh x86` give the same theorem on DeepMind's AArch64 model (`m_on_arm`) and on Kraken's x86-64 model (`m_on_x86`), with Lean's 3 standard axioms only.
They have one more hypothesis: `loaded`, the loader has mapped the code as executable and the data blocks as writable. The x86-64 machine definition is still a proposal waiting for your review.

**Not proved:**

* **For any program: that the file is `code`, and that `compileC` accepts the text.** `compiled` is a hypothesis. The file comes from running nano's compiled compiler (`B2.bin`) on an
  interpreter written in C. That is tested: on 50 of 50 inputs the file gives Lean's output.
* **For small programs this gap closes (optional).** `compiled/code.sh riscv Example.lean` proves `m_on_riscv` without the hypothesis `compiled` (also `arm`, `x86`): `code` is then the literal list of the
  1,232 bytes of `Example.bin`, because Lean's kernel evaluates the compile function on the text (85 seconds, 5 GB). The file itself is not inside the theorem: what remains trusted
  there is the script's byte-by-byte comparison of the file with that list, and the loader. The limit is about 1,000 bytes of nano text on a 15 GB machine (`compiled/README.md`).
* Running time.
