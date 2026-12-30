import Nano.Codegen.Gen
/- Def map of g41's code: C.g39 with `t` (def entry word offsets) returned too, proved equal; `main` asserts that the bytes are C.g41's.  For small programs: interpreted,
the compiler's own AST takes over 100 s.  Prints `id word_offset`
per def, so a QEMU pc (base + 4·offset of `func`) can be traced to its def.  run: lean --run cg_map.lean AST.bin -/
def rdw (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun a k => a ||| ((b.get! (8*i+k)).toUInt64 <<< (8*k).toUInt64)) 0
def loop : Nat → Buf → Buf → Buf → Buf → Buf → Buf → (Buf × Buf) × Buf
  | 0, _, r, o, _, t, _ => ((C.g16 r, o), t)
  | n + 1, x, r, o, k, t, f =>
    if C.g55 x r o == 1 then (C.g56 r o t, t) else
    let (r1, (o1, (k1, (t1, f1)))) := C.g54 x r o k t f
    loop n x r1 o1 k1 t1 f1
/-- `loop` is `C.g39` with `t` kept: when nano's loop changes, this stops to compile -/
theorem loop_eq : ∀ (n : Nat) (x r o k t f : Buf), (loop n x r o k t f).1 = C.g39 n x r o k t f
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, r, o, k, t, f => by
    rw [loop, C.g39]
    split
    · rfl
    · exact loop_eq n ..
def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile (args.headD "Testing/nano/v2self/self_S_ast.bin")
  let x : List UInt64 := (List.range (b.size / 8)).map (rdw b)
  let (x2, w) := C.g53 x   -- the width pass first, as in `C.g42`
  let r := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) C.g_999
  let ((r1, o), t) := loop 16777216 x2 r (C.g34 bnew C.g_999) bnew bnew bnew
  unless w == 1 && bget r1 4 == 0 && C.g40 16777216 [] o 0 [] == C.g41 [] x && !o.isEmpty do throw (IO.userError "not the code of C.g41")
  for (a, i) in t.zipIdx do IO.println s!"{i} {a}"
