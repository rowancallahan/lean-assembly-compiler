/- Bridge.Close.Gen: the checker-free generator `genClose` and its Bool checks `PreOk`, `ProgCk` / `ProgCkN`.

`genClose kf o`: per program def (in program order), its aux record pairs deps-first (the reversed aux equations),
then the def itself with its ORIGINAL value and `n.eq`. `PreOk pre` is what the end-to-end theorem needs of the
prelude `pre` besides its single acceptance. `ProgCk K kf o` reads the program only: the def-name check `defNameB`
and `ProgCk0` (distinct record names, `allSuf` with one `kindB` per record at the full program table, `shapeB`,
the program checks of `GenOkF`). `ProgCkN` is `ProgCk0` of the renamed program plus the built-in name check. -/
import Bridge.Close.Kinds
import Bridge.Close.PreM
import Bridge.Close.PreNames
import Bridge.Close.DeqHead
import Bridge.Close.LoopGroup
import Bridge.Close.Rename
import Bridge.Gen.Prog

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-! ## the generator -/

/-- an inhabitant of a shape's type (the witnesses `cases_step` asks for) -/
def inhS : Sh → Expr
  | .uw | .b8 | .big | .w32 | .huge | .any => Real.NanoLDen.u64ofC (Real.NanoLDen.litC 0)
  | .nt => Real.NanoLDen.litC 0
  | .ls => Real.NanoDen.encL []
  | .bf => .const (nm "bnew") []
  | .p a b => mkTe (trS a) (trS b) (inhS a) (inhS b)

theorem inhS_w : ∀ s : Sh, inhS (wSh s) = inhS s
  | .uw | .b8 | .big | .w32 | .huge | .any | .nt | .ls | .bf => rfl
  | .p a b => by simp only [wSh, inhS, trS_w, inhS_w a, inhS_w b]

/-- the shape whose type is `e` -/
def shOfE : Expr → Option Sh
  | .app (.app (.const p _) a) b =>
    if p == nm "Prod" then do pure (.p (← shOfE a) (← shOfE b)) else none
  | e => [Sh.uw, .nt, .ls, .bf].find? (trS · == e)

def inhE (e : Expr) : Expr := ((shOfE e).map inhS).getD (.bvar 0)

/-- an aux equation as a record kind; `none` for the prelude's `ite` instance equations -/
def thmRK (t : Thm) : Option RK :=
  match Gen.auxName? t.n with
  | none => none
  | some k => match (Gen.lastArg t.lhs).bind Gen.pmkArgs? with
    | some (A, B) => some (.cs (t.Ts.take (t.Ts.length - 2)) A B t.S t.rhs (inhE A) (inhE B) k t.n (.regular 1))
    | none => some (.aux t k (.regular 1))

/-- an `ite` equation at a shape the prelude lacks (a pair) asks for that shape's `.it` group -/
def itRK (t : Thm) : Option RK :=
  match t.n with
  | .str (.str .anonymous "ite_lt") _ => match shOfE t.S with
    | some (.p a b) => some (.it (.p a b))
    | _ => none
  | _ => none

def defRecs (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) : List RK :=
  match sigTy e.2.1 with
  | some (ps, res) => match strip ps.length e.2.2 with
    | some b => match b with
      | .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s) =>
        -- a fuel loop: z's aux records, then ONE group (def, s's aux records, n.zero, n.succ)
        if ps.reverse[fi]? = some Sh.nt then
          let zE := auxEqs sig kf (trName e.1) (loopZPos ls Mo fi) ps.reverse z
          let sE := auxEqs sig kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s
          (zE ++ sE).filterMap itRK ++ zE.reverse.filterMap thmRK ++
            [.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (sE.reverse.filterMap thmRK) (.regular 1)]
        else []
      | _ => (auxEqs sig kf (trName e.1) 0 ps.reverse b).filterMap itRK ++
        (auxEqs sig kf (trName e.1) 0 ps.reverse b).reverse.filterMap thmRK ++
        [.pd ps res b (trName e.1) ((trName e.1).str "eq") (.regular 1)]
    | none => []
  | none => []

/-- a kind's first record name (the def's) -/
def RK.key (x : RK) : Name := ((x.toG.head?).map Ent.name).getD .anonymous

/-- drop a kind whose records are already there (equal records, not just an equal key: a different record under the
same name is kept and then fails `Nodup`) -/
def dedupRK (xs : List RK) : List RK :=
  xs.foldl (fun acc x => if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]) []

def genClose (kf : Nat) (o : List (String × X × X)) : List RK := dedupRK (o.flatMap (defRecs (sigOf o) kf))

def groupsOf (kf : Nat) (o : List (String × X × X)) : List (List Ent) := (genClose kf o).map RK.toG

/-- the table: the prelude's heads, the two `Decidable` heads of the `==` instances, the program's heads -/
def deqHeads : List (Name × Head) := [(nm "Decidable", decHead), (nm "instDecidableEqBool", ideqHead)]
def closeTabL (ph : List (Name × Head)) : List (Name × Head) := Gen.fragPre ++ deqHeads ++ ph
def closeTab (ph : List (Name × Head)) : Tab := fun n => (closeTabL ph).lookup n

/-! ## the check -/

/-- `kindB` at every position, at the table without the names not yet added -/
def allSuf (tabF : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (R : List (List Ent)) : List RK → Bool
  | [] => true
  | x :: xs => (match x with
      | .lp nS cj rest res z s iz isu sAux hint => lpB (tabB tabF (xs.map RK.toG)) eqs K sig kf R nS cj rest res z s iz isu sAux hint
      | _ => kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf R x) && allSuf tabF eqs K sig kf R xs

/-- `t` is a theorem record of `R` -/
def thmIn (R : List (List Ent)) (t : Thm) : Bool :=
  R.any fun g => g.any fun | .t n s _ => n == t.n && s == t.stmt | .d .. => false

/-- the def `n : T := v` is a record of `R` -/
def defIn (R : List (List Ent)) (n : Name) (T v : Expr) : Bool :=
  R.any fun g => g.any fun | .d k T' v' _ => k == n && T' == T && v' == v | .t .. => false

/-- the prelude stores `Prod.casesOn` and `pcases_mk` at the types the ι-step reads -/
def preCasesB (pre : Array Declaration) : Bool :=
  pre.any (fun | .defnDecl cv _ _ => cv.name == nm2 "Prod" "casesOn" && cv.levelParams == pcN &&
      cv.type == pcasesTyD | _ => false) &&
  pre.any (fun | .thmDecl cv _ => cv.name == nm "pcases_mk" && cv.type == pcasesMkStmt | _ => false)

/-- the prelude stores the theorem `n` at the statement `stmt` -/
def preThmB (pre : Array Declaration) (n : Name) (stmt : Expr) : Bool :=
  pre.any fun | .thmDecl cv _ => cv.name == n && cv.type == stmt | _ => false

/-- the prelude stores the theorem `n` with no level parameters at the statement `stmt` -/
def preThm0B (pre : Array Declaration) (n : Name) (stmt : Expr) : Bool :=
  pre.any fun | .thmDecl cv _ => cv.name == n && cv.levelParams.isEmpty && cv.type == stmt | _ => false

/-- the prelude stores the def `n` with no level parameters at the type `T` -/
def preDef0B (pre : Array Declaration) (n : Name) (T : Expr) : Bool :=
  pre.any fun | .defnDecl cv _ _ => cv.name == n && cv.levelParams.isEmpty && cv.type == T | _ => false

/-- what `DeqHead.ideq_headSem` reads from the prelude -/
def preIdeqB (pre : Array Declaration) : Bool :=
  preDef0B pre (nm "instDecidableEqBool") deceqL && preThm0B pre (nm "deceq_bool") deceqStmt &&
  Gen.hasDefn pre (nm "DecidableEq", deceqHead)

/-- the prelude's generic `ite` equations (`Close.Ite.GenStored`) -/
def preGenB (pre : Array Declaration) : Bool :=
  preThmB pre (nm "ite_lt_gen") iteLtGen && preThmB pre (nm "ite_ltN_gen") iteLtNGen &&
  preThmB pre (nm "ite_beq_gen") iteBeqGen && preThmB pre (nm "ite_beqN_gen") iteBeqNGen &&
  preThmB pre (nm "cond_t_gen") condTGen && preThmB pre (nm "cond_f_gen") condFGen

/-- the prelude declares `Nat.rec` at the type the loops read -/
def preNatRecB (pre : Array Declaration) : Bool := Ind.blockHas pre [⟨nm2 "Nat" "rec", [nm "u"], nrecTyD (nm "u")⟩]

/-- the prelude's own `ite` equations (the base shapes) -/
def basePreEqs : List Thm := [Sh.uw, .nt, .ls, .bf].flatMap iteThms

/-- **the prelude check** `PreOk pre`: what the theorem needs of the prelude's declaration list, beyond that it has a model. It holds for ANY list that contains these, at these statements:
* `preOkM`: the heads of the engine's table (`NanoDen.defHeads`, `NanoLDen.defHeadsL`, `Gen.fragPreDefs`: `UInt64.add`,
  …, the `Buf` defs), except `m`; the stored equations `NanoRDen.opEqT`, `Gen.bufEqT`, `GenTabs.thmsAll`; con-leche's
  `Nat`; the inductive blocks `Gen.fragBlocks` (incl. `Prod`); `Eq`;
* `preCasesB`: `Prod.casesOn` at `pcasesTyD` and `pcases_mk` at `pcasesMkStmt` (NanoPrelude.lean);
* `deqThms`: `deq_u64_eq`, `deq_nat_eq`; `basePreEqs`: the `ite`/`cond` equations at the base shapes;
* the inductive `Decidable`; `preGenB`: the six generic `ite`/`cond` equations (`*_gen`);
* `preIdeqB`: `instDecidableEqBool : DecidableEq Bool`, `deceq_bool`, `DecidableEq`;
* `bool_sep : (false = true) → False` (NanoPrelude.lean): keeps a model from identifying `false` and `true`;
* no name the list installs is a `closeName` (`nanoProg.…`, `m`, `k.…`, `kb.…`, `ite_*.p_…`), so the program's
  records are fresh by construction;
* `envOk`: every type is closed and uses only declared constants, no name twice, `False` and `Eq` as in Lean; `Nat.rec` for the loops. -/
def PreOk (pre : Array Declaration) : Bool :=
  preOkM pre && preCasesB pre && deqThms.all (Gen.hasThm pre) && basePreEqs.all (Gen.hasThm pre) &&
  IndHeads.blocksOk pre [((nm "Decidable", decHead), [])] && preGenB pre && preIdeqB pre &&
  preThmB pre (nm "nrec_zero") nrecZeroStmt && preThmB pre (nm "nrec_succ") nrecSuccStmt &&
  preThmB pre (nm "bool_sep") boolSepStmt &&
  ((constantsOf pre.toList).map (·.name)).all (fun n => !closeName n) && envOk (envOf pre) && preNatRecB pre

/-- a fuel loop's head is the emitter's: `Nat.casesOn.{1} (λ _. res) …` -/
def loopHeadB (res : Sh) : X → Bool
  | .app (.app (.app (.app (.c "Nat.casesOn" ls) (.lam _ R)) (.bv _)) _) (.lam _ _) => ls == [1] && R == shTy res
  | .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) _) (.lam _ _) => false
  | _ => true

/-- an emitted def has the emitter's shape: `ty = ∀ shTy ps, shTy res`, `val = λ shTy ps, b` -/
def shapeB (e : String × X × X) : Bool :=
  match sigTy e.2.1 with
  | some (ps, res) => e.2.1 == Gen.genDef.piX' (ps.map shTy) (shTy res) &&
      match strip ps.length e.2.2 with
      | some b => e.2.2 == Gen.genDef.lamX' (ps.map shTy) b && loopHeadB res b
      | none => true
  | none => true

def closeRoots : List String := ["nanoProg", "m", "k", "kb"]

/-- a def name of the program's kind: its root is `nanoProg`, `m`, `k` or `kb` -/
def defNameB (n : String) : Bool :=
  match nameRoot (trName n) with
  | some r => closeRoots.contains r
  | none => false

/-- the program check without the def-name check (`ProgCkN` reads this one: renamed names pass the name check) -/
def ProgCk0 (K kf : Nat) (o : List (String × X × X)) : Bool :=
  let R := groupsOf kf o
  let tabF := closeTab (Gen.progHeadsF kf o)
  decide (recNames R).Nodup &&
  allSuf tabF Gen.fragEqs K (sigOf o) kf R (genClose kf o) &&
  o.all shapeB &&
  (Gen.fragThms kf o).all (fun t => t.ok tabF Gen.fragEqs K) && Gen.progOkB kf o && GenMain.sigFlatB o &&
  Gen.kbOkB tabF (Gen.fragThms kf o)

/-- **the program check**: on the program only, no stream -/
def ProgCk (K kf : Nat) (o : List (String × X × X)) : Bool :=
  o.all (fun e => defNameB e.1) && ProgCk0 K kf o

/-- **the program check, on the renamed program** (`renameProg`: the defs in `nanoProg`): the renamed names avoid the
names `Ev` reads, and `ProgCk0` holds of the renamed program (`ProgCk` follows by `Names.lean`'s `renamed_names`) -/
def ProgCkN (K kf : Nat) (o : List (String × X × X)) : Bool :=
  (renDom o).all (fun n => !builtins.contains n) && ProgCk0 K kf (renameProg o)

theorem lamX_inj : ∀ (ps : List Ps) {a b : X}, lamX ps a = lamX ps b → a = b
  | [], _, _, h => h
  | p :: ps, a, b, h => by
    have : X.lam (shTy (psSh p)) (lamX ps a) = X.lam (shTy (psSh p)) (lamX ps b) := h
    injection this with _ h2
    exact lamX_inj ps h2

end Bridge.Close
