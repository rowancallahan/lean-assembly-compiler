/- #eval check of the general theorem's prelude tables against DENOTES-4's export `tinyg.ndjson` (@d5c3863):
every head of `GenTabs.tabG` that is a definition record (name, level params, type = piV Ts B), and every stored
equation of `GenTabs.thmsAll` (name, statement). Inductive heads are `IndHeads.blocksOk`'s. NOT proofs.
Run from bridge/: `lake env lean ../Testing/denotes_real/CheckGenTabs.lean` -/
import Bridge.GenTabs
open ConLeche ConLeche.Frontend Bridge.Real Bridge.GenTabs

def cvOf : Declaration → Option ConstantVal
  | .defnDecl cv _ _ => some cv | .thmDecl cv _ => some cv | .axiomDecl cv => some cv | .opaqueDecl cv _ => some cv
  | _ => none

def mainG : IO Unit := do
  let bytes ← IO.FS.readBinFile "../Testing/denotes_real/tinyg.ndjson"
  let .ok r := parseChunks [bytes] | throw (IO.userError "parse failed")
  let .ok pre := builtinPreludeE | throw (IO.userError "prelude failed")
  let ds := preparePrelude pre r.decls
  let find (n : Name) : Option ConstantVal := (ds.toList.filterMap cvOf).find? (·.name == n)
  let mut bad := 0
  let mut ok := 0
  let mut ind := 0
  for (n, h) in NanoLDen.tabL ++ headsX do
    match find n with
    | none => ind := ind + 1
    | some cv =>
      let want : ConstantVal := ⟨n, h.ps, Engine.piV h.Ts h.B⟩
      if cv == want then ok := ok + 1
      else
        bad := bad + 1
        IO.println s!"HEAD MISMATCH {repr n}: params {repr cv.levelParams} vs {repr h.ps}, type equal {cv.type == want.type}"
  IO.println s!"heads: {ok} exact, {bad} differ, {ind} not a def/thm record (inductive or missing)"
  for (n, _) in NanoLDen.tabL ++ headsX do
    if (find n).isNone then IO.println s!"  no def record: {repr n}"
  let mut tb := 0
  for t in thmsAll do
    let hit := ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false
    if !hit then
      tb := tb + 1
      IO.println s!"THM MISSING/DIFFERS {repr t.n}: name present = {(find t.n).isSome}"
  IO.println s!"stored equations: {thmsAll.length - tb} of {thmsAll.length} exact"
  IO.println s!"blocksOk = {IndHeads.blocksOk ds NanoLDen.blocksL}"
  -- the inductive heads of GenIte.headsI (Prod with Prod.mk, Eq without its constructor)
  let hd (n : Name) : Name × Engine.Head := (n, (Bridge.GenIte.headsI.lookup n).getD ⟨[], [], .sort .zero⟩)
  let nm := AddOne.nm
  IO.println s!"Prod/Prod.mk block = {IndHeads.blocksOk ds [(hd (nm "Prod"), [hd (AddOne.nm2 "Prod" "mk")])]}"
  IO.println s!"Eq block = {IndHeads.blocksOk ds [(hd (nm "Eq"), [])]}"
#eval mainG
