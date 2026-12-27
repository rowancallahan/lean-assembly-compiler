/- TRIAL: the worker of oracle.py. Reads lines `ID<tab>USER.lean<tab>TEXT.nano` and answers each with one line of JSON: does the program nano's front end
reads from TEXT compute Lean's `m` of USER? Every line starts from the same freshly loaded library. Untrusted, except that "proved" means: Lean's kernel
accepted the theorem. With NANO_TEXT=skip the step "nano reads TEXT as this table" is computed by compiled code, not by the kernel. -/
import ProofGen
open Lean Elab

/-- inputs for the comparison by running, when there is no proof -/
def inputs : List (List UInt8) :=
  -- a fixed pseudo-random stream; lengths 0 to 63, half of the inputs with small bytes only
  let rnd (n : Nat) : Nat := ((n * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) >>> 33
  [[], [0], [1], [3, 4], [200, 100, 7], [0, 0, 0, 0, 0, 0], [255, 255, 255, 255, 255, 255, 255], [2, 2, 2, 2, 2, 2, 2, 2]] ++
    (List.range 40).map fun k => (List.range (rnd k % (if k < 25 then 12 else 64))).map fun i => UInt8.ofNat (rnd (1000 * k + i) % (if k % 2 == 0 then 256 else 6))

def opts : Options := (((({} : Options).setBool `Elab.async false).set `maxRecDepth (100000 : Nat)).set `maxHeartbeats (400000 : Nat))

def errors (l : MessageLog) : IO (List String) := do
  (l.toList.filter (·.severity == .error)).mapM fun m => do return (← m.data.toString)

unsafe def evalM (env : Environment) (n : Name) : Except String (List UInt8 → List UInt8) := env.evalConst (List UInt8 → List UInt8) opts n

/-- nano's program of a text, for its reference meaning `Sem` -/
def prog (src : List UInt8) : Option (List ParSpec.DefA) := do
  let ws ← ExprSpec.lexN src; let ts ← DsSpec.ds ws; let k ← ParSpec.tokens ts
  return (← ParSpec.pDefs (8 * k.length + 8) (k.length + 1) [] k).2

unsafe def verdict (base : Environment) (user text : String) : IO (String × String) := do
  let src := (← IO.FS.readFile user).splitOn "\n" |>.filter (!·.startsWith "import ") |> "\n".intercalate
  let (env, ms) ← process s!"namespace NanoUser\n{src}\n\nend NanoUser\n" base opts (some user)
  let bytes := (← IO.FS.readBinFile text).toList
  let nano := ExprSpec.emitXs bytes
  if let e :: _ := ← errors ms then return (if nano matches .ok _ then "wrong_accept" else "lean_rejects", e)
  if let .error w := nano then return ("nano_rejects", w)
  let (env2, ms) ← process s!"namespace NanoUser\nnano_prove check {text.quote}\nend NanoUser\n" env opts
  let es ← errors ms
  if es.isEmpty then
    let some n := [`NanoUser.nano.correct, `NanoUser.nano.correct_if_read].find? env2.contains | return ("tool_bug", "no error and no theorem")
    return ("proved", n.toString)
  -- no proof: do the two differ on an input?
  let names := env.constants.map₂.toList.filterMap fun (n, ci) => match (privateToUserName? n).getD n with
    | .str p "m" => if (`NanoUser).isPrefixOf p && ci.isDefinition then some n else none | _ => none
  if let [n] := names then
    match evalM env n, prog bytes with
    | .ok m, some p =>
      for i in inputs do
        if let .ok o := NanoMain.Sem NanoMain.κC p i then if o != m i then return ("different", s!"input {i}: nano {o}, Lean {m i}")
    | .error e, _ => return ("tool_bug", s!"cannot run `m`: {e}")
    | _, none => return ("tool_bug", "the text has no program")
  let e := es.head!
  return (if (e.splitOn "kernel refuses").length > 1 then "tool_bug" else "refused", e)

/-- the loop runs inside this file's own elaboration, so that the library is in memory once; hence the plain file handles -/
unsafe def loop (base : Environment) : IO Unit := do
  let inp ← IO.FS.Handle.mk "/dev/stdin" .read; let out ← IO.FS.Handle.mk "/dev/stdout" .write
  out.putStrLn "ready"; out.flush
  repeat
    let l ← inp.getLine
    if l.isEmpty then break
    let [id, user, text] := l.trimAsciiEnd.toString.splitOn "\t" | throw (IO.userError s!"not ID<tab>USER<tab>TEXT: {l}")
    let t ← IO.monoMsNow
    let (v, why) ← verdict base user text
    out.putStrLn (Json.mkObj [("id", id), ("verdict", v), ("detail", why), ("ms", (← IO.monoMsNow) - t)]).compress; out.flush

open Command in
elab "oracle_loop" : command => do unsafe loop (← getEnv)
