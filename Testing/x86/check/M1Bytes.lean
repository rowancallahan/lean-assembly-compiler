/- Test driver: write the bytes of the proved M1 program `X86K.m1` to $X86_OUT (for m1_native.sh). -/
import X86K.M1Prog

def writeM1 : IO Unit := do
  let p ← IO.getEnv "X86_OUT"
  IO.FS.writeBinFile (p.getD "m1.bin") ⟨X86K.m1.toArray⟩

#eval writeM1
