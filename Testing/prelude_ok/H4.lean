import H3
open Lean Meta ConLeche ConLeche.Frontend

def rssMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/statm"
  return ((s.splitOn " ")[1]!.toNat!) * 4 / 1024

/-- kernel-add a theorem with a wall-clock limit (cancel token); `none` = cancelled -/
def kaddT (nm : Lean.Name) (ty v : Lean.Expr) (limitMs : Nat) : CoreM (Option Nat × Nat) := do
  let decl := Lean.Declaration.thmDecl { name := nm, levelParams := [], type := ty, value := v }
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let peak ← IO.mkRef 0
  let env ← getEnv
  let t0 ← IO.monoMsNow
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      let r ← rssMB
      peak.modify (max r)
      if (← IO.monoMsNow) - t0 > limitMs || r > 12500 then tk.set; break
      IO.sleep 200
  let r := env.addDeclCore 0 1000000000 decl (some tk)
  match r with
  | .ok env' => done.set true; setEnv env'; return (some ((← IO.monoMsNow) - t0), ← peak.get)
  | .error e =>
    done.set true
    if (← tk.isSet) then return (none, ← peak.get)
    throwError "kernel: {e.toMessageData {}}"

/-- `run3` with a per-record limit -/
def run4 (ds : Array ConLeche.Declaration) (pick : Nat → ConLeche.Declaration → Bool) (limitMs : Nat) (log : String) : CoreM Unit := do
  let h ← IO.FS.Handle.mk log .write
  let envF ← match Cached.checkDecls .verified natOpPinSets ds with
    | .ok e => pure e
    | .error (e, pos) => throwError "cached reject at {pos} {dname ds[pos]!}: {repr e}"
  let blocks := slice ds envF
  let envT := mkConst ``ConLeche.Env
  let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
  let _ ← kadd `EB envT (mkConst ``ConLeche.Env.empty)
  let mut envName : Lean.Name := `EB
  let mut pend : List ConLeche.ConstantInfo := []
  let mut n0 := 0
  let mut tk := 0
  let mut nk := 0
  let mut nc := 0
  for i in [0:ds.size] do
    let d := ds[i]!
    if pick i d then
      let eN := Lean.Name.mkSimple s!"E{i}"
      -- env literal in chunks of 50 constants (keeps each kernel literal small)
      let mut rest := pend.reverse
      let mut j := 0
      while !rest.isEmpty do
        let chunk := (rest.take 50).reverse
        rest := rest.drop 50
        let cN := if rest.isEmpty then eN else Lean.Name.mkSimple s!"E{i}_{j}"
        let _ ← kadd cN envT (mkApp (mkConst ``ConLeche.Env.mk)
          (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (toExpr chunk)
            (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
        envName := cN; j := j + 1
      pend := []
      let _ ← kadd (Lean.Name.mkSimple s!"D{i}") (mkConst ``ConLeche.Declaration) (toExpr d)
      let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT
        (mkApp (mkConst ``ConLeche.Env.mk) (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo)
          (toExpr blocks[i]!) (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
      let ty := mkApp3 (mkConst ``Eq [1]) cm (mkApp2 (mkConst ``step) (mkConst envName) (mkConst (Lean.Name.mkSimple s!"D{i}"))) rhs
      h.putStr s!"{i} {dname d}: env {n0} +{blocks[i]!.length}, "; h.flush
      let r ← try
          match ← kaddT (Lean.Name.mkSimple s!"S{i}") ty (mkApp2 (mkConst ``Eq.refl [1]) cm rhs) limitMs with
          | (some t, pk) => tk := tk + t; nk := nk + 1; pure s!"KERNEL {t} ms, rss {pk} MB"
          | (none, pk) => nc := nc + 1; pure s!"CANCELLED (limits {limitMs} ms / 12500 MB), rss {pk} MB"
        catch e => pure s!"KERNEL FAIL {(← e.toMessageData.toString).take 60}"
      h.putStrLn r; h.flush
    pend := blocks[i]! ++ pend
    n0 := n0 + blocks[i]!.length
  h.putStrLn s!"DONE: kernel-checked {nk} records in {tk} ms, {nc} cancelled at {limitMs} ms"
