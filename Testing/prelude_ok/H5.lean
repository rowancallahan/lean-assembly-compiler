import H4
open Lean Meta ConLeche ConLeche.Frontend

/-- one record of the full tinyg stream, alone, in the kernel, with a time limit and an RSS limit -/
def solo (op : String) (limitMs rssLimitMB : Nat) : CoreM Unit := do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  let some k := ds.findIdx? (fun d => d.names.contains (nmOf op)) | throwError "no record"
  let ds := ds.extract 0 (k + 1)
  let h ← IO.FS.Handle.mk s!"/tmp/solo_{op}.out" .write
  let envF ← match Cached.checkDecls .verified natOpPinSets ds with
    | .ok e => pure e
    | .error (e, pos) => throwError "cached reject at {pos}: {repr e}"
  let blocks := slice ds envF
  let envT := mkConst ``ConLeche.Env
  let cm := mkApp2 (mkConst ``Except [0,0]) (mkConst ``ConLeche.CheckError) envT
  let _ ← kadd `EB envT (mkConst ``ConLeche.Env.empty)
  let mut envName : Lean.Name := `EB
  let mut rest := ((blocks.extract 0 k).foldl (fun acc b => b ++ acc) []).reverse
  let n0 := rest.length
  let mut j := 0
  while !rest.isEmpty do
    let chunk := (rest.take 50).reverse
    rest := rest.drop 50
    let cN := Lean.Name.mkSimple s!"E_{j}"
    let _ ← kadd cN envT (mkApp (mkConst ``ConLeche.Env.mk)
      (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo) (toExpr chunk)
        (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
    envName := cN; j := j + 1
  let _ ← kadd `D (mkConst ``ConLeche.Declaration) (toExpr ds[k]!)
  let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``ConLeche.CheckError) envT
    (mkApp (mkConst ``ConLeche.Env.mk) (mkApp3 (mkConst ``List.append [0]) (mkConst ``ConLeche.ConstantInfo)
      (toExpr blocks[k]!) (mkApp (mkConst ``ConLeche.Env.consts) (mkConst envName))))
  let ty := mkApp3 (mkConst ``Eq [1]) cm (mkApp2 (mkConst ``step) (mkConst envName) (mkConst `D)) rhs
  h.putStrLn s!"{op} = record {k}, env {n0}; kernel starts, base rss {← rssMB} MB"; h.flush
  let decl := Lean.Declaration.thmDecl { name := `S, levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl [1]) cm rhs }
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let peak ← IO.mkRef 0
  let env ← getEnv
  let t0 ← IO.monoMsNow
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      let r ← rssMB
      peak.modify (max r)
      if (← IO.monoMsNow) - t0 > limitMs || r > rssLimitMB then tk.set; break
      IO.sleep 200
  match env.addDeclCore 0 1000000000 decl (some tk) with
  | .ok _ => done.set true; h.putStrLn s!"{op}: KERNEL OK in {(← IO.monoMsNow) - t0} ms, peak rss {← peak.get} MB"
  | .error e =>
    done.set true
    if (← tk.isSet) then h.putStrLn s!"{op}: CANCELLED after {(← IO.monoMsNow) - t0} ms at rss {← peak.get} MB (limits {limitMs} ms / {rssLimitMB} MB)"
    else h.putStrLn s!"{op}: KERNEL FAIL {(← (e.toMessageData {}).toString).take 200}"
