/- The meaning link on one real def, C.o29 from Testing/nano/v2self/self_S.lean (lets, `==`-ites, `Prod.casesOn` on
`o17 16777216 …`). This is a FRAGMENT, appended after self_S.lean:
  (echo "import Lean"; cat ../nano/v2self/self_S.lean O29Link.lean) > out/TinyO29.lean
  LEAN_PATH=<lean libdir>:../../bridge/.lake/build/lib/lean:out lean out/TinyO29.lean -o out/TinyO29.olean
  lean4export TinyO29 -- C.o29 C.o29N C.o29.vdef C.o29N.vdef o29_link deq.u64 | con-leche
Result: Lean adds ~0.1 s; con-leche accepts 1433 declarations (--verified) in 0.6 s (with deq.u64 exported); std axioms. `gen_vdef n` stores
`n = <n's value>` by `Eq.refl` (delta at the bare constant). The link is a rewrite proof, never a defeq of an applied
`n`. o29N is the hand-written lifted (N) form, with the decOf instances (`deq.u64`) as N emits them. simp does not rewrite instance arguments, so the closing `rfl` matches deq.u64 against instDecidableEqBool (default-transparency δ, over open terms: cheap). See DENOTES_GENERAL §8.15. -/
open Lean Elab Command Meta in
elab "gen_vdef " n:ident : command => liftTermElabM do
  let ci ← getConstInfo n.getId
  let c := mkConst ci.name (ci.levelParams.map mkLevelParam)
  let ty ← mkEq c (← instantiateMVars ci.value!)
  let pf ← mkEqRefl c
  let nm := ci.name ++ Name.mkSimple "vdef"
  addDecl (Declaration.thmDecl { name := nm, levelParams := ci.levelParams, type := ty, value := pf })
def deq.u64 (a b : UInt64) : Decidable (@BEq.beq UInt64 (@instBEqOfDecidableEq UInt64 instDecidableEqUInt64) a b = true) :=
  instDecidableEqBool _ true
namespace C
-- N form of o29, by hand (lets → aux, ite branches → kb, casesOn → kc)
def zkc1 (s f v t : Buf) (c a b p w : UInt64) (q : Buf × Buf) : Buf × Buf :=
  Prod.casesOn (motive := fun _ => Buf × Buf) q (fun s1 f1 => (o18 16777216 s1 f1 v t a b, f1))
def zkbA (s f v t : Buf) (c a b p w : UInt64) : Buf × Buf := zkc1 s f v t c a b p w (o17 16777216 s f v t a b)
def zkbB (s f v t : Buf) (c a b p w : UInt64) : Buf × Buf := (bset s 1 1, f)
def zkbC (s f v t : Buf) (c a b p w : UInt64) : Buf × Buf :=
  @ite _ ((b - a == w) = true) (deq.u64 (b - a) w) (zkbA s f v t c a b p w) (zkbB s f v t c a b p w)
def zkbD (s f v t : Buf) (c a b p w : UInt64) : Buf × Buf :=
  @ite _ ((c == 0) = true) (deq.u64 c 0) (zkbA s f v t c a b p w) (zkbC s f v t c a b p w)
def zkbE (s f v t : Buf) (c a b p w : UInt64) : Buf × Buf := (s, f)
def zk5 (s f v t : Buf) (c a b p : UInt64) (w : UInt64) : Buf × Buf :=
  @ite _ ((bget s 8 == 0) = true) (deq.u64 (bget s 8) 0) (zkbD s f v t c a b p w) (zkbE s f v t c a b p w)
def zk4 (s f v t : Buf) (c a b : UInt64) (p : UInt64) : Buf × Buf :=
  zk5 s f v t c a b p (@ite _ ((c == 1) = true) (deq.u64 c 1) 2
    (@ite _ ((c == 2) = true) (deq.u64 c 2) (o11 p)
      (@ite _ ((c == 3) = true) (deq.u64 c 3) (bget t (bget t p)) (bget s 2 - 1))))
def zk3 (s f v t : Buf) (c a : UInt64) (b : UInt64) : Buf × Buf := zk4 s f v t c a b (o1 s 6)
def zk2 (s f v t : Buf) (c : UInt64) (a : UInt64) : Buf × Buf := zk3 s f v t c a (bget s 7)
def zk1 (s f v t : Buf) (c : UInt64) : Buf × Buf := zk2 s f v t c (o1 s 4)
def o29N (s f v t : Buf) : Buf × Buf := zk1 s f v t (o1 s 3)
end C
gen_vdef C.o29
gen_vdef C.o29N
theorem o29_link : C.o29 = C.o29N := by
  rw [C.o29.vdef, C.o29N.vdef]
  funext s f v t
  simp only [C.zk1, C.zk2, C.zk3, C.zk4, C.zk5, C.zkbA, C.zkbB, C.zkbC, C.zkbD, C.zkbE, C.zkc1]
  rfl
