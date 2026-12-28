-- uses: Seg
/-! ## The input block that the launcher builds, and what "correct" means
The number of arguments; each argument and a 0 byte; each file: its length in 4 bytes, high one first, and its bytes; then stdin.
The output is the exit status in one byte and then what is printed. -/
def size4 (n : Nat) : List UInt8 := [(n / 16777216).toUInt8, (n / 65536).toUInt8, (n / 256).toUInt8, n.toUInt8]
def words (args : List (List UInt8)) : List UInt8 := args.flatMap (· ++ [0])
def block (args files : List (List UInt8)) (inp : List UInt8) : List UInt8 :=
  args.length.toUInt8 :: (words args ++ (files.flatMap (fun f => size4 f.length ++ f) ++ inp))
/-- at most 255 arguments, no 0 byte in an argument, everything together below 4 GiB -/
structure Fine (args files : List (List UInt8)) (inp : List UInt8) : Prop where
  count : args.length < 256
  zero : ∀ a ∈ args, 0 ∉ a
  size : (block args files inp).length < 2 ^ 32
/-- `m` does what `spec` says, for every arguments, files and stdin -/
def Correct (m : List UInt8 → List UInt8) (spec : List (List UInt8) → List (List UInt8) → List UInt8 → UInt8 × List UInt8) (files : Nat) : Prop :=
  ∀ args fs inp, fs.length = files → Fine args fs inp → m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2
