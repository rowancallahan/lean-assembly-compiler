/- Bridge.Close.Rename (CLOSE-B): **the program's defs in the reserved namespace `nanoProg`.**

`renameProg o` renames the program's own def names `n` to `nanoProg.n` (`m`, the entry, stays). It does so in
the defs and in every call. Freshness against the prelude is then structural: no prelude name lives under
`nanoProg`. `ev_ren` says the run is unchanged: `Ev (progOf o) env e v → Ev (progOf (renameProg o)) env (renX (renDom o) e)
v`, provided the renamed names avoid every built-in name `Ev` reads (`builtins`). Since `renX` fixes `mainX`,
the run of `m` is the same run. -/
import Nano.Expr.Correct

namespace Bridge.Close
open ExprSpec

/-- the names `Ev` reads: the constructors and functions it matches on, the prims, the binary operators -/
def builtins : List String :=
  ["OfNat.ofNat", "UInt64", "Nat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil", "Eq", "BEq.beq",
   "LT.lt", "rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush", "HAdd.hAdd", "HSub.hSub",
   "HMul.hMul", "HAnd.hAnd", "HOr.hOr", "HShiftLeft.hShiftLeft", "HShiftRight.hShiftRight", "HXor.hXor",
   "HDiv.hDiv", "HMod.hMod"]

/-- the program's renamed names: its defs except the entry `m` -/
def renDom (o : List (String × X × X)) : List String := (o.map (·.1)).filter (· != "m")

def renN (D : List String) (n : String) : String := if D.contains n then "nanoProg." ++ n else n

/-- a name that does not start with `n` (as `nanoProg.` does) is the renaming of itself only -/
theorem renN_head {D : List String} {n s : String} (h : renN D n = s) (hs : s.toList.head? ≠ some 'n') :
    n = s := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
    exact hs this.symm
  · exact h

def renX (D : List String) : X → X
  | .c n ls => .c (renN D n) ls
  | .app f a => .app (renX D f) (renX D a)
  | .lam t b => .lam (renX D t) (renX D b)
  | .pi t b => .pi (renX D t) (renX D b)
  | .lt nd t v b => .lt nd (renX D t) (renX D v) (renX D b)
  | e => e

def renameProg (o : List (String × X × X)) : List (String × X × X) :=
  o.map fun e => (renN (renDom o) e.1, renX (renDom o) e.2.1, renX (renDom o) e.2.2)

theorem renX_apps (D : List String) : ∀ (f : X) (as : List X), renX D (apps f as) = apps (renX D f) (as.map (renX D))
  | _, [] => rfl
  | f, a :: as => renX_apps D (.app f a) as

theorem renN_of_not {D : List String} {n : String} (h : D.contains n = false) : renN D n = n := by
  show (if D.contains n = true then "nanoProg." ++ n else n) = n
  rw [h]; rfl

theorem prim_mem {n : String} {vs : List V} {r : V} (h : prim n vs = some r) : n ∈ builtins := by
  unfold prim at h
  split at h <;> simp_all [builtins]

theorem binV_mem {n : String} {a b z : UInt64} (h : binV n a b = some z) : n ∈ builtins := by
  unfold binV at h
  split at h <;> simp_all [builtins]

theorem strip_renX (D : List String) : ∀ (k : Nat) (b : X), strip k (renX D b) = (strip k b).map (renX D)
  | 0, _ => rfl
  | k + 1, .lam _ b => strip_renX D k b
  | _ + 1, .bv _ | _ + 1, .c _ _ | _ + 1, .app _ _ | _ + 1, .pi _ _ | _ + 1, .lt _ _ _ _ | _ + 1, .nat _ => rfl

section
variable (o : List (String × X × X))

/-- a built-in name is not renamed -/
theorem renN_builtin (hb : ∀ n ∈ renDom o, n ∉ builtins) {n : String} (h : n ∈ builtins) :
    renN (renDom o) n = n := by
  apply renN_of_not
  cases hc : (renDom o).contains n with
  | false => rfl
  | true => exact absurd h (hb n (List.contains_iff_mem.mp hc))

theorem renN_inj {a b : String} (h : renN (renDom o) a = renN (renDom o) b)
    (ha : a ∈ o.map (·.1)) (hb' : b ∈ o.map (·.1)) : a = b := by
  have hm : ∀ {x}, x ∈ o.map (·.1) → (renDom o).contains x = false → x = "m" := fun {x} hx hc => by
    refine Classical.byContradiction fun hne => ?_
    have : x ∈ renDom o := List.mem_filter.mpr ⟨hx, by simpa using hne⟩
    rw [List.contains_iff_mem.mpr this] at hc; cases hc
  have e : ∀ x, renN (renDom o) x = if (renDom o).contains x = true then "nanoProg." ++ x else x := fun _ => rfl
  rw [e, e] at h
  cases h1 : (renDom o).contains a <;> cases h2 : (renDom o).contains b <;> rw [h1, h2] at h <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · exact h
  · -- a = "m", b renamed: "m" = "nanoProg." ++ b is impossible (length)
    have := hm ha h1; subst this
    have hl := congrArg String.length h
    rw [String.length_append] at hl
    have e1 : "m".length = 1 := rfl
    have e2 : "nanoProg.".length = 9 := rfl
    omega
  · have := hm hb' h2; subst this
    have hl := congrArg String.length h
    rw [String.length_append] at hl
    have e1 : "m".length = 1 := rfl
    have e2 : "nanoProg.".length = 9 := rfl
    omega
  · exact (String.append_right_inj "nanoProg.").mp h

end

/-- `lookup` along a key map that is injective at the looked-up key -/
theorem lookup_map_inj {α : Type} (f : String → String) (g : α → α) :
    ∀ (L : List (String × α)) (n : String), (∀ x ∈ L.map (·.1), f x = f n → x = n) →
      (L.map fun e => (f e.1, g e.2)).lookup (f n) = (L.lookup n).map g
  | [], _, _ => rfl
  | p :: L, n, hi => by
    by_cases e : n = p.1
    · subst e; simp [List.lookup]
    · have h1 : (n == p.1) = false := by simpa using e
      have h2 : (f n == f p.1) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun h => e (hi p.1 List.mem_cons_self h.symm).symm
      simp only [List.map_cons, List.lookup, h1, h2]
      exact lookup_map_inj f g L n (fun x hx => hi x (List.mem_cons_of_mem _ hx))

theorem lookup_some_mem {α : Type} : ∀ {L : List (String × α)} {n : String} {b : α}, L.lookup n = some b →
    n ∈ L.map (·.1)
  | [], _, _, h => by simp at h
  | p :: L, n, b, h => by
    by_cases e : n = p.1
    · simp [e]
    · have : (n == p.1) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_some_mem h)

theorem progOf_rename (o : List (String × X × X)) :
    progOf (renameProg o) = (progOf o).map fun e => (renN (renDom o) e.1, renX (renDom o) e.2) := by
  simp [progOf, renameProg, List.map_map]

section
variable (o : List (String × X × X)) (hb : ∀ n ∈ renDom o, n ∉ builtins)
include hb

mutual
theorem ev_ren : ∀ {env : List V} {e : X} {v : V}, Ev (progOf o) env e v →
    Ev (progOf (renameProg o)) env (renX (renDom o) e) v
  | _, _, _, .bv h => .bv h
  | _, _, _, .lt h1 h2 => .lt (ev_ren h1) (ev_ren h2)
  | env, _, _, @Ev.litU _ _ ls k i => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins]), renN_builtin o hb (by simp [builtins])]; exact .litU
  | env, _, _, @Ev.litN _ _ ls k i => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins]), renN_builtin o hb (by simp [builtins])]; exact .litN
  | _, _, _, .bin hz ha hb' => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (binV_mem hz)]; exact .bin hz (ev_ren ha) (ev_ren hb')
  | _, _, _, .iteT hc ht => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .iteT (evb_ren hc) (ev_ren ht)
  | _, _, _, .iteF hc he => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .iteF (evb_ren hc) (ev_ren he)
  | _, _, _, .mk ha hb' => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .mk (ev_ren ha) (ev_ren hb')
  | _, _, _, .cases hv hbody => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .cases (ev_ren hv) (ev_ren hbody)
  | _, _, _, .natZ hd hz => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .natZ (ev_ren hd) (ev_ren hz)
  | _, _, _, .natS hd hs => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .natS (ev_ren hd) (ev_ren hs)
  | _, _, _, .nil => by
    simp only [renX]; rw [renN_builtin o hb (by simp [builtins])]; exact .nil
  | _, _, _, .prim hl hp => by
    rw [renX_apps]; simp only [renX]
    rw [renN_builtin o hb (prim_mem hp)]; exact .prim (evl_ren hl) hp
  | _, _, _, @Ev.call _ _ n as vs body b r hl hlk hs hbody => by
    rw [renX_apps]; simp only [renX]
    have hn : n ∈ (progOf o).map (·.1) := lookup_some_mem hlk
    have hlk' : (progOf (renameProg o)).lookup (renN (renDom o) n) = some (renX (renDom o) body) := by
      rw [progOf_rename, lookup_map_inj _ _ _ n (fun x hx h => by
        have hx' : x ∈ o.map (·.1) := by simpa [progOf] using hx
        have hn' : n ∈ o.map (·.1) := by simpa [progOf] using hn
        exact renN_inj o h hx' hn'), hlk]; rfl
    have hs' : strip vs.length (renX (renDom o) body) = some (renX (renDom o) b) := by
      rw [strip_renX, hs]; rfl
    exact .call (evl_ren hl) hlk' hs' (ev_ren hbody)
theorem evb_ren : ∀ {env : List V} {e : X} {c : Bool}, EvB (progOf o) env e c →
    EvB (progOf (renameProg o)) env (renX (renDom o) e) c
  | _, _, _, .eq ha hb' => by
    rw [renX_apps]; simp only [renX, renX_apps, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins]), renN_builtin o hb (by simp [builtins])]
    exact .eq (ev_ren ha) (ev_ren hb')
  | _, _, _, .lt ha hb' => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .lt (ev_ren ha) (ev_ren hb')
  | _, _, _, .eqN ha hb' => by
    rw [renX_apps]; simp only [renX, renX_apps, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins]), renN_builtin o hb (by simp [builtins])]
    exact .eqN (ev_ren ha) (ev_ren hb')
  | _, _, _, .ltN ha hb' => by
    rw [renX_apps]; simp only [renX, List.map_cons, List.map_nil]
    rw [renN_builtin o hb (by simp [builtins])]; exact .ltN (ev_ren ha) (ev_ren hb')
theorem evl_ren : ∀ {env : List V} {as : List X} {vs : List V}, EvL (progOf o) env as vs →
    EvL (progOf (renameProg o)) env (as.map (renX (renDom o))) vs
  | _, _, _, .nil => .nil
  | _, _, _, .cons ha hr => .cons (ev_ren ha) (evl_ren hr)
end
end

theorem renX_mainX (o : List (String × X × X)) : renX (renDom o) (.app (.c "m" []) (.bv 0)) = .app (.c "m" []) (.bv 0) := by
  simp only [renX]
  rw [renN_of_not]
  cases hc : (renDom o).contains "m" with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) (by simp [renDom])

end Bridge.Close
