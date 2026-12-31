/- `Bridge.Close.preludeOkB` on the export of NanoPrelude.lean, by #eval (a test, not a proof), and what the names start with.
From bridge/, after `git apply ../Testing/denotes_real/instance_name437.patch` (the public name of an instance in Lean 4.37; it also has to be a reserved name, which comes with the new names table):
P=p.ndjson lake env lean --load-dynlib=CONLECHE/.lake/build/lib/libcon_x2dleche_ConLecheNative.so ../Testing/denotes_real/PreOk437.lean. A check that is false makes it fail. -/
import Bridge.Close.PreludeOk
import ConLeche.Frontend.ExportC
open ConLeche ConLeche.Frontend Bridge Bridge.Close Bridge.Gen Bridge.Real Bridge.Real.Engine Bridge.GenNorm
open Bridge.Real.NanoDen (nm)
#eval show IO Unit from do
  let .ok r := parseChunks [← IO.FS.readBinFile (← IO.getEnv "P").get!] | throw (IO.userError "parse")
  let pre := r.decls
  let env := envOf pre
  let names := (constantsOf pre.toList).map (·.name)
  let parts := [("preOkM", preOkM pre), ("natPin", natPin pre), ("blocks", IndHeads.blocksOk pre fragBlocks), ("eqPin", eqPin pre),
    ("preDefsM", preDefsM.all (hasDefn pre)), ("thms", (NanoRDen.opEqT :: bufEqT :: GenTabs.thmsAll).all (hasThm pre)),
    ("preCasesB", preCasesB pre), ("deqThms", deqThms.all (hasThm pre)), ("basePreEqs", basePreEqs.all (hasThm pre)),
    ("Decidable", IndHeads.blocksOk pre [((nm "Decidable", decHead), [])]), ("preGenB", preGenB pre), ("preIdeqB", preIdeqB pre),
    ("nrec_zero", preThmB pre (nm "nrec_zero") nrecZeroStmt), ("nrec_succ", preThmB pre (nm "nrec_succ") nrecSuccStmt),
    ("bool_sep", preThmB pre (nm "bool_sep") boolSepStmt), ("names", names.all (fun n => !closeName n)),
    ("consts", env.consts.all (constOk env)), ("falseEq", falseEqOk env), ("natRec", preNatRecB pre),
    ("useCs", useCs.all (fun n => (env.find? n).isSome)), ("constAvoids", env.consts.all constAvoids)]
  for c in env.consts do unless constAvoids c do IO.println s!"constAvoids: {c.name}"
  let bad := parts.filter (!·.2)
  IO.println s!"{pre.size} declarations, {names.length} constants, {parts.length} checks"
  let miss := names.filter closeName
  unless miss.isEmpty do IO.println s!"names that are not the prelude's kind: {miss.map toString}"
  unless bad.isEmpty do throw (IO.userError s!"false: {bad.map (·.1)}")
  unless preludeOkB pre do throw (IO.userError "preludeOkB is false")
  IO.println "preludeOkB"
