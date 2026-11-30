import Chain
import ConLeche.Cached.Installed
open Lean Meta ConLeche ConLeche.Frontend

/-! PRELUDE-OK: (1) dependency closure over the parsed stream; (2) env literals sliced from the CACHED native run
(fast), the kernel then evaluates the PURE step itself. -/

partial def usedGo (e : ConLeche.Expr) (st : Std.HashSet ConLeche.Expr × Std.HashSet ConLeche.Name) :
    Std.HashSet ConLeche.Expr × Std.HashSet ConLeche.Name :=
  if st.1.contains e then st else
  let st := (st.1.insert e, st.2)
  match e with
  | .const n _ => (st.1, st.2.insert n)
  | .app f a => usedGo a (usedGo f st)
  | .lam t b _ | .forallE t b _ => usedGo b (usedGo t st)
  | .letE t v b => usedGo b (usedGo v (usedGo t st))
  | .proj s _ e => let st := usedGo e st; (st.1, st.2.insert s)
  | .fvar _ t => usedGo t st
  | _ => st
def used (es : List ConLeche.Expr) : List ConLeche.Name := (es.foldl (fun st e => usedGo e st) ({}, {})).2.toList

def declTypes : ConLeche.Declaration → List ConLeche.Expr
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .quotDecl _ cv => [cv.type]
  | .indDecl block _ => block.map (·.toConstantVal.type)
  | .basisDecl _ => []
def declValue : ConLeche.Declaration → List ConLeche.Expr
  | .defnDecl _ v _ | .thmDecl _ v | .opaqueDecl _ v => [v]
  | _ => []
def isThm : ConLeche.Declaration → Bool | .thmDecl .. => true | _ => false

/-- indices of the records in the closure of `roots`; `followValue i d` says whether record `i`'s value is followed -/
def closure (ds : Array ConLeche.Declaration) (roots : List ConLeche.Name)
    (followValue : ConLeche.Declaration → Bool) : Array Bool := Id.run do
  let mut owner : Std.HashMap ConLeche.Name Nat := {}
  for i in [0:ds.size] do
    for n in ds[i]!.names do owner := owner.insert n i
  let mut inC := Array.replicate ds.size false
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    let some i := owner[n]? | continue
    if inC[i]! then continue
    inC := inC.set! i true
    let d := ds[i]!
    todo := used (declTypes d ++ (if followValue d then declValue d else [])) ++ todo
  return inC

/-- slice the final env (newest first) into per-record blocks by the records' declared names -/
def slice (ds : Array ConLeche.Declaration) (env : Env) : Array (List ConLeche.ConstantInfo) := Id.run do
  let mut owner : Std.HashMap ConLeche.Name Nat := {}
  for i in [0:ds.size] do
    for n in ds[i]!.names do
      if !owner.contains n then owner := owner.insert n i
  let mut out : Array (List ConLeche.ConstantInfo) := Array.replicate ds.size []
  let mut cur := 0
  for c in env.consts.reverse do
    if let some i := owner[c.name]? then
      if i > cur then cur := i
    out := out.modify cur (c :: ·)
  return out

/-- kernel-time the picked records of `ds`; env literals from the cached native run -/
def run3 (ds : Array ConLeche.Declaration) (pick : Nat → ConLeche.Declaration → Bool) (log : String) : CoreM Unit := do
  let h ← IO.FS.Handle.mk log .write
  let t0 ← IO.monoMsNow
  let envF ← match Cached.checkDecls .verified natOpPinSets ds with
    | .ok e => pure e
    | .error (e, pos) => throwError "cached reject at {pos} {dname ds[pos]!}: {repr e}"
  let blocks := slice ds envF
  h.putStrLn s!"cached native(interp) accept: {ds.size} records, {envF.consts.length} constants, {(← IO.monoMsNow) - t0} ms"; h.flush
  let envT := mkConst ``ConLeche.Env
  let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
  let _ ← kadd `EB envT (mkConst ``ConLeche.Env.empty)
  let mut envName : Lean.Name := `EB
  let mut pend : List ConLeche.ConstantInfo := []
  let mut n0 := 0
  let mut tk := 0
  let mut nk := 0
  for i in [0:ds.size] do
    let d := ds[i]!
    if pick i d then
      let eN := Lean.Name.mkSimple s!"E{i}"
      let _ ← kadd eN envT (mkApp (mkConst ``ConLeche.Env.mk)
        (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (toExpr pend)
          (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
      envName := eN; pend := []
      let _ ← kadd (Lean.Name.mkSimple s!"D{i}") (mkConst ``ConLeche.Declaration) (toExpr d)
      let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT
        (mkApp (mkConst ``ConLeche.Env.mk) (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo)
          (toExpr blocks[i]!) (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
      let ty := mkApp3 (mkConst ``Eq [1]) cm (mkApp2 (mkConst ``step) (mkConst envName) (mkConst (Lean.Name.mkSimple s!"D{i}"))) rhs
      let r ← try
          let t ← kadd (Lean.Name.mkSimple s!"S{i}") ty (mkApp2 (mkConst ``Eq.refl [1]) cm rhs) (thm := true)
          tk := tk + t; nk := nk + 1
          pure s!"KERNEL {t} ms"
        catch e => pure s!"KERNEL FAIL {(← e.toMessageData.toString).take 60}"
      h.putStrLn s!"{i} {dname d}: env {n0} +{blocks[i]!.length}, {r}"; h.flush
    pend := blocks[i]! ++ pend
    n0 := n0 + blocks[i]!.length
  h.putStrLn s!"DONE: kernel-checked {nk} records in {tk} ms"

def nmOf (s : String) : ConLeche.Name := s.splitOn "." |>.foldl (fun n p => .str n p) .anonymous
