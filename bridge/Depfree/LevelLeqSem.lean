import Depfree.LevelLeq

/-! DEPFREE M1, imax part 3: the semantic side of `y12`'s proof (no nk code here).

Frames: AND (kind 0), OR (kind 1), BYCASES (kind 2, with its parameter `p`). `K12` runs the frames on a result:
an AND frame continues on `true`, an OR frame on `false`, a BYCASES frame on `true` with the `p := succ p` half of
`byCases`; `none` absorbs. `Sem12` has a third state `imx` (= `imaxRules` pending), and `Ans12` is the final answer. -/

namespace Depfree
open ConLeche

/-- `simplify (subst [p] [v] x)` -/
abbrev ssv (p : Name) (v x : Level) : Level := Level.simplify (Level.subst [p] [v] x)

structure Fr12 where
  kind : Nat
  l : Level
  r : Level
  d : Int
  f : Nat
  p : Name

def K12 : List Fr12 → Option Bool → Option Bool
  | [], o => o
  | _ :: _, none => none
  | fr :: st, some b =>
    if fr.kind = 0 then (if b then K12 st (Level.leqCore fr.f fr.l fr.r fr.d) else K12 st (some false))
    else if fr.kind = 1 then (if b then K12 st (some true) else K12 st (Level.leqCore fr.f fr.l fr.r fr.d))
    else (if b then K12 st (Level.leqCore fr.f (ssv fr.p (.succ (.param fr.p)) fr.l)
      (ssv fr.p (.succ (.param fr.p)) fr.r) fr.d) else K12 st (some false))

theorem K12_none : ∀ st, K12 st none = none
  | [] => rfl
  | _ :: _ => rfl

inductive Sem12 where
  | eval (l r : Level) (d : Int) (f : Nat) (st : List Fr12)
  | imx (l r : Level) (d : Int) (f : Nat) (st : List Fr12)
  | ret (b : Bool) (st : List Fr12)

def Ans12 : Sem12 → Option Bool
  | .eval l r d f st => K12 st (Level.leqCore f l r d)
  | .imx l r d f st => K12 st (Level.imaxRules f l r d)
  | .ret b st => K12 st (some b)

theorem K12_and {fr : Fr12} {st : List Fr12} (h : fr.kind = 0) (o : Option Bool) :
    K12 st (o.bind fun x => if x then Level.leqCore fr.f fr.l fr.r fr.d else some false) = K12 (fr :: st) o := by
  cases o with
  | none => simp [K12_none, K12]
  | some b => cases b <;> simp [K12, h]

theorem K12_or {fr : Fr12} {st : List Fr12} (h : fr.kind = 1) (o : Option Bool) :
    K12 st (o.bind fun x => if x then some true else Level.leqCore fr.f fr.l fr.r fr.d) = K12 (fr :: st) o := by
  cases o with
  | none => simp [K12_none, K12]
  | some b => cases b <;> simp [K12, h]

theorem byCases_bind (f : Nat) (p : Name) (l r : Level) (d : Int) :
    Level.byCases f p l r d = (Level.leqCore f (ssv p .zero l) (ssv p .zero r) d).bind
      (fun b => if b then Level.leqCore f (ssv p (.succ (.param p)) l) (ssv p (.succ (.param p)) r) d
        else some false) := by
  simp only [Level.byCases, ssv]
  cases Level.leqCore f _ _ d with
  | none => rfl
  | some b => cases b <;> rfl

theorem K12_bc {l r : Level} {d : Int} {f : Nat} {p : Name} {st : List Fr12} :
    K12 st (Level.byCases f p l r d) = K12 (⟨2, l, r, d, f, p⟩ :: st) (Level.leqCore f (ssv p .zero l) (ssv p .zero r) d) := by
  rw [byCases_bind]
  cases Level.leqCore f (ssv p .zero l) (ssv p .zero r) d with
  | none => simp [K12_none, K12]
  | some b => cases b <;> simp [K12]

/-- `imaxRules`' arms -/
def pv : Level → Option Name
  | .imax _ (.param p) => some p
  | _ => none

theorem imR_l {f : Nat} {l r : Level} {d : Int} {p : Name} (h : pv l = some p) :
    Level.imaxRules f l r d = Level.byCases f p l r d := by
  match l, h with
  | .imax _ (.param _), rfl => simp [Level.imaxRules]

theorem imR_r {f : Nat} {l r : Level} {d : Int} {p : Name} (h0 : pv l = none) (h : pv r = some p) :
    Level.imaxRules f l r d = Level.byCases f p l r d := by
  match r, h with
  | .imax _ (.param _), rfl =>
    cases l with
    | imax a b => cases b <;> simp_all [Level.imaxRules, pv]
    | _ => simp [Level.imaxRules]

theorem imR_3 {f : Nat} {a x y r : Level} {d : Int} (h : pv r = none) :
    Level.imaxRules f (.imax a (.imax x y)) r d = Level.leqCore f (.max (.imax a y) (.imax x y)) r d := by
  cases r with
  | imax c e => cases e <;> simp_all [Level.imaxRules, pv]
  | _ => simp [Level.imaxRules]

theorem imR_4 {f : Nat} {a x y r : Level} {d : Int} (h : pv r = none) :
    Level.imaxRules f (.imax a (.max x y)) r d = Level.leqCore f (Level.simplify (.max (.imax a x) (.imax a y))) r d := by
  cases r with
  | imax c e => cases e <;> simp_all [Level.imaxRules, pv]
  | _ => simp [Level.imaxRules]

/-- `l` is not an `imax` with an `imax`/`max` second child (and no `param` either) -/
def Plain : Level → Prop
  | .imax _ (.imax _ _) => False
  | .imax _ (.max _ _) => False
  | .imax _ (.param _) => False
  | _ => True

theorem imR_5 {f : Nat} {l x j k : Level} {d : Int} (h : Plain l) :
    Level.imaxRules f l (.imax x (.imax j k)) d = Level.leqCore f l (.max (.imax x k) (.imax j k)) d := by
  cases l with
  | imax a b => cases b <;> simp_all [Level.imaxRules, Plain]
  | _ => simp [Level.imaxRules]

theorem imR_6 {f : Nat} {l x j k : Level} {d : Int} (h : Plain l) :
    Level.imaxRules f l (.imax x (.max j k)) d = Level.leqCore f l (Level.simplify (.max (.imax x j) (.imax x k))) d := by
  cases l with
  | imax a b => cases b <;> simp_all [Level.imaxRules, Plain]
  | _ => simp [Level.imaxRules]

end Depfree
