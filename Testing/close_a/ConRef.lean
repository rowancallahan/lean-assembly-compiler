import ConLeche.Frontend.ExportC
/-! CLOSE-A comparison harness (test glue, NOT part of any checker): parse an ndjson file with con-leche's own
`Frontend.parseBytes` and print, per declaration, the same bytes `Testing/close_a/ndr.lean` (nano) prints:
tag (1 axiom, 2 def, 3 thm, 4 opaque, 5 quot; 6 inductive block, no fields) then four LE words:
H(name), H(levelParams), H(type), H(value) (0 for axiom/quot).  H is a structural hash with wrapping UInt64
arithmetic; it ignores binder names/info (con-leche's `Expr` does not keep them).
usage (from con-leche's checkout): lake env lean --run ConRef.lean IN.ndjson OUT.bin -/
open ConLeche

def mx (h v : UInt64) : UInt64 := (h * 1099511628211 + v) &&& 4294967295
def hsB (b : ByteArray) : UInt64 := b.foldl (fun h c => mx h c.toUInt64) 5381

def hN : Name → UInt64
  | .anonymous => 1723
  | .str p s => mx (mx 1 (hN p)) (hsB s.toUTF8)
  | .num p n => mx (mx 2 (hN p)) n.toUInt64

def hL : Level → UInt64
  | .zero => 1
  | .succ u => mx 3 (hL u)
  | .max u v => mx (mx 5 (hL u)) (hL v)
  | .imax u v => mx (mx 7 (hL u)) (hL v)
  | .param n => mx 11 (hN n)

/-- memo by object address: the parse shares each stream node, so this is linear -/
unsafe def hE (e : Expr) : StateM (Std.HashMap USize UInt64) UInt64 := do
  if let some h := (← get)[ptrAddrUnsafe e]? then return h
  let h ← match e with
    | .bvar i => pure (mx 13 i.toUInt64)
    | .fvar _ _ => pure 0xdead
    | .sort u => pure (mx 17 (hL u))
    | .const n us => pure (us.foldl (fun h u => mx h (hL u)) (mx 19 (hN n)))
    | .app f a => do let hf ← hE f; let ha ← hE a; pure (mx (mx 23 hf) ha)
    | .lam t b _ => do let ht ← hE t; let hb ← hE b; pure (mx (mx 29 ht) hb)
    | .forallE t b _ => do let ht ← hE t; let hb ← hE b; pure (mx (mx 31 ht) hb)
    | .letE t v b => do let ht ← hE t; let hv ← hE v; let hb ← hE b; pure (mx (mx (mx 37 ht) hv) hb)
    | .lit (.natVal n) => pure (mx 41 (hsB (toString n).toUTF8))
    | .lit (.strVal s) => pure (mx 43 (hsB s.toUTF8))
    | .proj sn i s => do let hs ← hE s; pure (mx (mx (mx 47 (hN sn)) i.toUInt64) hs)
  modify (·.insert (ptrAddrUnsafe e) h)
  return h

def pw (o : ByteArray) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun o k => o.push (v >>> (8 * k).toUInt64).toUInt8) o

unsafe def row (o : ByteArray) (g : UInt8) (cv : ConstantVal) (val : Option Expr) :
    StateM (Std.HashMap USize UInt64) ByteArray := do
  let ht ← hE cv.type
  let hv ← match val with | some v => hE v | none => pure 0
  pure (pw (pw (pw (pw (o.push g) (hN cv.name)) (cv.levelParams.foldl (fun h n => mx h (hN n)) 3)) ht) hv)

unsafe def main (args : List String) : IO Unit := do
  let [inp, out] := args | throw (IO.userError "usage: ConRef IN OUT")
  let b ← IO.FS.readBinFile inp
  let r ← match Frontend.parseBytes b with
    | .ok r => pure r
    | .error (_, n) => throw (IO.userError s!"con-leche parse error at line {n}")
  let go : StateM (Std.HashMap USize UInt64) ByteArray := r.decls.foldlM (init := ByteArray.empty) fun o d =>
    match d with
    | .axiomDecl cv => row o 1 cv none
    | .defnDecl cv v _ => row o 2 cv (some v)
    | .thmDecl cv v => row o 3 cv (some v)
    | .opaqueDecl cv v => row o 4 cv (some v)
    | .quotDecl _ cv => row o 5 cv none
    | .indDecl _ _ => pure (o.push 6)
    | .basisDecl _ => pure (o.push 7)
  let (o, _) := go.run {}
  IO.FS.writeBinFile out o
  IO.println s!"{r.decls.size} declarations, {o.size} bytes"
