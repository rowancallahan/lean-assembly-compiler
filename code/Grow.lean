-- SPDX-License-Identifier: GPL-2.0-only
import NoStop
/-! # How long a list can get: a checker for whole programs, and its proof
A table says for each function: `R`, how long its result is at most, and `M`, how long a list gets while it runs, both as a number plus so many times the size of each argument. The size of a list or a `Buf` is its length, of a `Nat` its value, of a pair both together, of anything else 0. `ok` checks the table against nano's term of the program. `grow`: then no list gets over the limit where `M` is not over it. -/
namespace Grow
open ExprSpec NanoMain
/-! ## A number plus so many times each size -/
abbrev F := Nat × List Nat
def dot : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | a :: c, p => a * p 0 + dot c fun i => p (i + 1)
def val (f : F) (p : Nat → Nat) : Nat := f.1 + dot f.2 p
def zip (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], d => d
  | c, [] => c
  | a :: c, b :: d => f a b :: zip f c d
def add (f g : F) : F := (f.1 + g.1, zip (· + ·) f.2 g.2)
def top (f g : F) : F := (max f.1 g.1, zip max f.2 g.2)
def var (j : Nat) : F := (0, List.replicate j 0 ++ [1])
/-- the form with coefficients c, of the forms gs -/
def sub : List Nat → List F → F
  | a :: c, g :: gs => add (a * g.1, g.2.map (a * ·)) (sub c gs)
  | _, _ => (0, [])
def put1 (f : F) (g : F) : F := (f.1 + g.1, g.2)
def le (f g : F) : Bool := f.1 ≤ g.1 && (List.range f.2.length).all fun i => f.2.getD i 0 ≤ g.2.getD i 0
theorem dot_add : ∀ c d p, dot (zip (· + ·) c d) p = dot c p + dot d p
  | [], d, p => by simp [zip, dot]
  | a :: c, [], p => by simp [zip, dot]
  | a :: c, b :: d, p => by simp only [zip, dot, dot_add c d, Nat.add_mul]; omega
theorem val_add (f g : F) (p) : val (add f g) p = val f p + val g p := by simp only [val, add, dot_add]; omega
theorem dot_top : ∀ c d p, dot c p ≤ dot (zip max c d) p ∧ dot d p ≤ dot (zip max c d) p
  | [], d, p => by simp [zip, dot]
  | a :: c, [], p => by simp [zip, dot]
  | a :: c, b :: d, p => by
    have := dot_top c d fun i => p (i + 1); have := Nat.mul_le_mul_right (p 0) (Nat.le_max_left a b); have := Nat.mul_le_mul_right (p 0) (Nat.le_max_right a b); simp only [zip, dot]; omega
theorem val_top (f g : F) (p) : val f p ≤ val (top f g) p ∧ val g p ≤ val (top f g) p := by
  have := dot_top f.2 g.2 p; have := Nat.le_max_left f.1 g.1; have := Nat.le_max_right f.1 g.1; simp only [val, top]; omega
theorem dot_mul (a : Nat) : ∀ c p, dot (c.map (a * ·)) p = a * dot c p
  | [], p => by simp [dot]
  | b :: c, p => by simp only [List.map_cons, dot, dot_mul a c, Nat.mul_add, Nat.mul_assoc]
theorem dot_le : ∀ (c d : List Nat) (p), (∀ i, i < c.length → c.getD i 0 ≤ d.getD i 0) → dot c p ≤ dot d p
  | [], d, p, _ => by simp [dot]
  | a :: c, d, p, g => by
    have := dot_le c d.tail (fun i => p (i + 1)) (fun i hi => by have := g (i + 1) (by simpa using hi); cases d <;> simpa using this)
    have h := g 0 (by simp); cases d with
    | nil => simp at h; subst h; simpa [dot] using this
    | cons b d => have := Nat.mul_le_mul_right (p 0) (show a ≤ b by simpa using h); simp only [List.tail_cons] at *; simp only [dot]; omega
theorem val_le {f g : F} (h : le f g = true) (p) : val f p ≤ val g p := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h; have := dot_le f.2 g.2 p h.2; simp only [val]; omega
theorem dot_var : ∀ j p, dot (List.replicate j 0 ++ [1]) p = p j
  | 0, p => by simp [dot]
  | j + 1, p => by simp only [List.replicate_succ, List.cons_append, dot, dot_var j]; omega
/-- all sizes the same but the one of j, which is one less -/
def less (j : Nat) (p : Nat → Nat) : Nat → Nat := fun t => if t = j then p t - 1 else p t
theorem dot_less : ∀ (c : List Nat) (j p), 1 ≤ p j → dot c p = c.getD j 0 + dot c (less j p)
  | [], j, p, _ => by simp [dot]
  | a :: c, 0, p, h => by
    have : (fun i => less 0 p (i + 1)) = fun i => p (i + 1) := by funext i; simp [less]
    have l : less 0 p 0 = p 0 - 1 := by simp [less]
    simp only [dot, this, l, List.getD_cons_zero]; have := Nat.mul_sub a (p 0) 1; have := Nat.mul_le_mul_left a h; omega
  | a :: c, j + 1, p, h => by
    have : (fun i => less (j + 1) p (i + 1)) = less j fun i => p (i + 1) := by funext i; simp [less]
    have r := dot_less c j (fun i => p (i + 1)) h; simp only [dot, this, List.getD_cons_succ, r]; simp only [less, Nat.zero_ne_add_one, if_false]; omega
/-- a form, where the size of j is one less than it was -/
def down (j : Nat) (f : F) : F := (f.1 + f.2.getD j 0, f.2)
/-- and back -/
def up (j : Nat) (f : F) : F := (f.1 - f.2.getD j 0, f.2)
theorem val_down (f : F) (j p) (h : 1 ≤ p j) : val (down j f) (less j p) = val f p := by have := dot_less f.2 j p h; simp only [val, down]; omega
theorem val_up (f : F) (j p) (h : 1 ≤ p j) : val f (less j p) ≤ val (up j f) p := by have := dot_less f.2 j p h; simp only [val, up]; omega
/-! ## The checker -/
abbrev Table := List (String × F × F)
def zero : F := (0, [])
/-- names with a meaning of their own; the program must not define them -/
def own : List String := ["OfNat.ofNat", "List.nil", "ite", "Nat.casesOn", "Prod.mk", "Prod.casesOn", "len", "len'", "rd", "put", "bnew", "bsize", "bget", "bset", "bpush"]
def bins : List String := ["HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HAnd.hAnd", "HOr.hOr", "HShiftLeft.hShiftLeft", "HShiftRight.hShiftRight", "HXor.hXor", "HDiv.hDiv", "HMod.hMod"]
def two (f : X → Option (F × F)) (a b : X) : Option F := do let (_, m) ← f a; let (_, l) ← f b; some (top m l)
def cond (f : X → Option (F × F)) (x : X) : Option F :=
  match spine x with
  | (.c "Eq" _, [_, q, _]) => match spine q with | (.c "BEq.beq" _, [_, _, a, b]) => two f a b | _ => none
  | (.c "LT.lt" _, [_, _, a, b]) => two f a b
  | _ => none
def args (f : X → Option (F × F)) : List X → Option (List F × F)
  | [] => some ([], zero)
  | a :: as => do let (g, m) ← f a; let (gs, l) ← args f as; some (g :: gs, top m l)
/-- R and M of a term; `G`: the sizes of its variables -/
def chk (P : Prog) (T : Table) : Nat → List F → X → Option (F × F)
  | 0, _, _ => none
  | n + 1, G, x =>
    match spine x with
    | (.bv i, []) => G[i]?.map (·, zero)
    | (.lt _ _ a b, []) => do let (r, m) ← chk P T n G a; let (s, l) ← chk P T n (r :: G) b; some (s, top m l)
    | (.c f _, as) =>
      if (P.lookup f).isSome then do
        let (R, M) ← T.lookup f; let (gs, m) ← args (chk P T n G) as
        if gs.length = R.2.length ∧ gs.length = M.2.length then some (put1 (R.1, []) (sub R.2 gs), top m (put1 (M.1, []) (sub M.2 gs))) else none
      else match f, as with
        | "OfNat.ofNat", [.c "UInt64" [], .nat _, _] => some (zero, zero)
        | "OfNat.ofNat", [.c "Nat" [], .nat k, _] => some ((k, []), zero)
        | "List.nil", [_] => some (zero, zero)
        | "ite", [_, c, _, t, e] => do let l ← cond (chk P T n G) c; let (r, m) ← chk P T n G t; let (s, k) ← chk P T n G e; some (top r s, top l (top m k))
        | "Nat.casesOn", [_, .bv i, z, .lam _ s] => do
          let g ← G[i]?; let j := g.2.length - 1
          if g = var j then do let (r, m) ← chk P T n G z; let (q, l) ← chk P T n (var j :: G.map (down j)) s; some (top r (up j q), top m (up j l)) else none
        | "Prod.mk", [_, _, a, b] => do let (r, m) ← chk P T n G a; let (s, l) ← chk P T n G b; some (add r s, top m l)
        | "Prod.casesOn", [_, _, _, a, .lam _ (.lam _ b)] => do let (s, m) ← chk P T n G a; let (r, l) ← chk P T n (s :: s :: G) b; some (r, top m l)
        | "len", as => do let (_, m) ← args (chk P T n G) as; some (zero, m)
        | "rd", as => do let (_, m) ← args (chk P T n G) as; some (zero, m)
        | "len'", as => do let (gs, m) ← args (chk P T n G) as; some (gs.headD zero, m)
        | "put", as => do let (gs, m) ← args (chk P T n G) as; let r := gs.headD zero; some ((r.1 + 1, r.2), top (r.1 + 1, r.2) m)
        | "bnew", as => do let (_, m) ← args (chk P T n G) as; some (zero, m)
        | "bsize", as => do let (_, m) ← args (chk P T n G) as; some (zero, m)
        | "bget", as => do let (_, m) ← args (chk P T n G) as; some (zero, m)
        | "bset", as => do let (gs, m) ← args (chk P T n G) as; some (gs.headD zero, m)
        | "bpush", as => do let (gs, m) ← args (chk P T n G) as; let r := gs.headD zero; some ((r.1 + 1, r.2), top (r.1 + 1, r.2) m)
        | f, [_, _, _, _, a, b] => if bins.contains f then do let m ← two (chk P T n G) a b; some (zero, m) else none
        | _, _ => none
    | _ => none
def deep : Nat := 200
def start (a : Nat) : List F := (List.range a).reverse.map var
/-- the table is right for the program; functions that are not in it may not be called by one that is -/
def ok (P : Prog) (T : Table) : Bool := ((own ++ bins).all fun n => (P.lookup n).isNone) && P.all fun (n, x) =>
  match T.lookup n with
  | none => true
  | some (R, M) => R.2.length = M.2.length && match strip R.2.length x with
    | none => false
    | some b => match chk P T deep (start R.2.length) b with | none => false | some (r, m) => le r R && le m M
/-! ## The checker is right -/
def size : V → Nat
  | .l x => x.length
  | .b x => x.length
  | .n k => k
  | .p a b => size a + size b
  | _ => 0
def small : V → Prop
  | .l x => x.length < 2 ^ 64
  | .p a b => small a ∧ small b
  | _ => True
/-- the forms are bounds for these values -/
def Fit (p : Nat → Nat) (G : List F) (env : List V) : Prop := ∀ (i : Nat) (u : V), env[i]? = some u → small u ∧ ∃ g, G[i]? = some g ∧ size u ≤ val g p
theorem Fit.cons {p G env g u} (h : Fit p G env) (s : small u) (l : size u ≤ val g p) : Fit p (g :: G) (u :: env) := by
  intro i w hw; cases i with
  | zero => cases hw; exact ⟨s, g, rfl, l⟩
  | succ i => exact h i w hw
theorem spine_apps (n : String) (ls : List Nat) (as : List X) : spine (apps (.c n ls) as) = (.c n ls, as) := by
  have go : ∀ (as bs : List X) (f : X), spine f = (.c n ls, bs) → spine (apps f as) = (.c n ls, bs ++ as) := by
    intro as; induction as with
    | nil => intro bs f h; simpa [apps] using h
    | cons a as ih => intro bs f h; have := ih (bs ++ [a]) (.app f a) (by simp [spine, h]); simpa [apps] using this
  simpa using go as [] (.c n ls) rfl
theorem mem_of_lookup {β : Type} {n : String} {x : β} : ∀ {P : List (String × β)}, P.lookup n = some x → (n, x) ∈ P
  | (m, y) :: P, h => by
    rw [List.lookup_cons] at h; split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)
theorem sub_val (p : Nat → Nat) : ∀ (c : List Nat) (gs : List F) (vs : List V), gs.length = c.length → vs.length = c.length → Fit p gs vs → dot c (fun i => size (vs.getD i (.w 0))) ≤ val (sub c gs) p
  | [], _, _, _, _, _ => by simp [dot]
  | a :: c, g :: gs, u :: vs, h1, h2, h => by
    have r := sub_val p c gs vs (by simpa using h1) (by simpa using h2) (fun i w hw => h (i + 1) w hw)
    obtain ⟨_, g', e, l⟩ := h 0 u rfl; cases e; have := Nat.mul_le_mul_left a l
    simp only [sub, val_add, dot, List.getD_cons_zero, List.getD_cons_succ]; simp only [val, dot_mul, Nat.mul_add] at *; omega
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
theorem put1_val (k : Nat) (f : F) (p) : val (put1 (k, []) f) p = k + val f p := by simp only [val, put1]; omega
theorem start_fit (vs : List V) (s : ∀ u ∈ vs, small u) : Fit (fun i => size (vs.getD i (.w 0))) (start vs.length) vs.reverse := by
  intro i u h
  have hi : i < vs.length := by have := (List.getElem?_eq_some_iff.1 h).1; simpa using this
  refine ⟨s u (List.mem_reverse.1 (List.mem_of_getElem? h)), var (vs.length - 1 - i), by simp [start, List.getElem?_reverse, hi, show vs.length - 1 - i < vs.length by omega], ?_⟩
  rw [List.getElem?_reverse hi] at h; simp only [val, var, dot_var, List.getD_eq_getElem?_getD, h]; simp
theorem prim_ok {n vs w} (h : ExprSpec.prim n vs = some w) : (own ++ bins).contains n = true := by
  unfold ExprSpec.prim at h; split at h <;> first | rfl | cases h
theorem bin_ok {n a b z} (h : binV n a b = some z) : (own ++ bins).contains n = true ∧ bins.contains n = true := by
  unfold binV at h; split at h <;> first | exact ⟨rfl, rfl⟩ | cases h
theorem evL_len {P env xs ws} (h : EvL P env xs ws) : xs.length = ws.length := by
  match h with
  | .nil => rfl
  | .cons _ b => simp [evL_len b]
theorem ev_bv {P env i w} (h : Ev P env (.bv i) w) : env[i]? = some w := by
  generalize hx : X.bv i = x at h
  cases h
  case bv h => cases hx; exact h
  all_goals first | (cases hx; done) | (have := congrArg spine hx; simp [spine_apps, spine] at this)
theorem chk_bin {P T k G n ls t1 t2 t3 i a b} (h : bins.contains n = true) (o : P.lookup n = none) : chk P T (k + 1) G (apps (.c n ls) [t1, t2, t3, i, a, b]) = (two (chk P T k G) a b).bind fun m => some (zero, m) := by
  have : n = "HAdd.hAdd" ∨ n = "HSub.hSub" ∨ n = "HMul.hMul" ∨ n = "HAnd.hAnd" ∨ n = "HOr.hOr" ∨ n = "HShiftLeft.hShiftLeft" ∨ n = "HShiftRight.hShiftRight" ∨ n = "HXor.hXor" ∨ n = "HDiv.hDiv" ∨ n = "HMod.hMod" := by simpa [bins] using h
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [chk, spine_apps, o]; rfl)
theorem chk_nat {P T k G ls M d z Y s r m} (o : P.lookup "Nat.casesOn" = none) (h : chk P T (k + 1) G (apps (.c "Nat.casesOn" ls) [M, d, z, .lam Y s]) = some (r, m)) :
    ∃ i j r1 m1 r2 m2, d = .bv i ∧ G[i]? = some (var j) ∧ chk P T k G z = some (r1, m1) ∧ chk P T k (var j :: G.map (down j)) s = some (r2, m2) ∧ r = top r1 (up j r2) ∧ m = top m1 (up j m2) := by
  simp only [chk, spine_apps, o] at h
  cases d with
  | bv i =>
    dsimp only [Option.isSome, Bool.false_eq_true] at h; simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨g, h0, h⟩ := Option.bind_eq_some_iff.1 h; split at h
    · rename_i e; obtain ⟨⟨r1, m1⟩, c1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨⟨r2, m2⟩, c2, h⟩ := Option.bind_eq_some_iff.1 h; cases h
      exact ⟨i, _, r1, m1, r2, m2, rfl, by rw [h0, ← e], c1, c2, rfl, rfl⟩
    · cases h
  | _ => cases h
theorem val_var (j p) : val (var j) p = p j := by simp [val, var, dot_var]
section
variable {P : Prog} {T : Table} (hT : ok P T = true)
include hT
set_option maxHeartbeats 2000000
theorem mine {n : String} (h : (own ++ bins).contains n = true) : P.lookup n = none := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT; simpa using hT.1 n (by simpa using h)
theorem body {n x R M} (h : P.lookup n = some x) (t : T.lookup n = some (R, M)) : ∃ b r m, R.2.length = M.2.length ∧ strip R.2.length x = some b ∧ chk P T deep (start R.2.length) b = some (r, m) ∧ le r R = true ∧ le m M = true := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT; have := hT.2 _ (mem_of_lookup h); simp only [t, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨h1, h2⟩ := this; split at h2
  · cases h2
  · split at h2
    · cases h2
    · simp only [Bool.and_eq_true] at h2; exact ⟨_, _, _, h1, by assumption, by assumption, h2.1, h2.2⟩
mutual
/-- **the sizes and the lists are as the checker says**, if M is not over nano's limit -/
theorem grow : ∀ {env x w}, Ev P env x w → ∀ (n : Nat) (G : List F) (p : Nat → Nat) (r m : F), Fit p G env → chk P T n G x = some (r, m) → val m p ≤ 2 ^ 21 → Cap.Ev P env x w ∧ size w ≤ val r p ∧ small w
  | _, _, _, .bv (i := i) h, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .bv (i := i) h, n + 1, G, p, r, m, hf, hc, _ => by
    obtain ⟨s, g, e, l⟩ := hf i _ h; simp only [chk, spine, e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨.bv h, l, s⟩
  | _, _, _, .lt a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .lt a b, n + 1, G, p, r, m, hf, hc, hm => by
    simp only [chk, spine] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p
    obtain ⟨a1, a2, a3⟩ := grow a n G p r1 m1 hf c1 (by omega); obtain ⟨b1, b2, b3⟩ := grow b n _ p r2 m2 (hf.cons a3 a2) c2 (by omega); exact ⟨.lt a1 b1, b2, b3⟩
  | _, _, _, .litU, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .litU, n + 1, G, p, r, m, hf, hc, _ => ⟨.litU, Nat.zero_le _, trivial⟩
  | _, _, _, .litN, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .litN (k := k), n + 1, G, p, r, m, hf, hc, _ => by
    simp only [chk, spine_apps, mine hT (n := "OfNat.ofNat") rfl] at hc; cases hc; exact ⟨.litN, by simp [size, val, dot], trivial⟩
  | _, _, _, .bin h a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .bin h a b, n + 1, G, p, r, m, hf, hc, hm => by
    obtain ⟨o1, o2⟩ := bin_ok h; rw [chk_bin o2 (mine hT o1)] at hc; simp only [two] at hc
    obtain ⟨l, hc, hx⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; cases hx; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; exact ⟨.bin h (grow a n G p r1 m1 hf c1 (by omega)).1 (grow b n G p r2 m2 hf c2 (by omega)).1, Nat.zero_le _, trivial⟩
  | _, _, _, .iteT c t, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .iteT c t, n + 1, G, p, r, m, hf, hc, hm => by
    simp only [chk, spine_apps, mine hT (n := "ite") rfl] at hc
    obtain ⟨l, c0, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t1 := val_top l (top m1 m2) p; have t2 := val_top m1 m2 p; have t3 := val_top r1 r2 p
    obtain ⟨a1, a2, a3⟩ := grow t n G p r1 m1 hf c1 (by omega); exact ⟨.iteT (growB c n G p l hf c0 (by omega)) a1, by omega, a3⟩
  | _, _, _, .iteF c t, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .iteF c t, n + 1, G, p, r, m, hf, hc, hm => by
    simp only [chk, spine_apps, mine hT (n := "ite") rfl] at hc
    obtain ⟨l, c0, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t1 := val_top l (top m1 m2) p; have t2 := val_top m1 m2 p; have t3 := val_top r1 r2 p
    obtain ⟨a1, a2, a3⟩ := grow t n G p r2 m2 hf c2 (by omega); exact ⟨.iteF (growB c n G p l hf c0 (by omega)) a1, by omega, a3⟩
  | _, _, _, .mk a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .mk a b, n + 1, G, p, r, m, hf, hc, hm => by
    simp only [chk, spine_apps, mine hT (n := "Prod.mk") rfl] at hc
    obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; have s := val_add r1 r2 p
    obtain ⟨a1, a2, a3⟩ := grow a n G p r1 m1 hf c1 (by omega); obtain ⟨b1, b2, b3⟩ := grow b n G p r2 m2 hf c2 (by omega)
    exact ⟨.mk a1 b1, by simp only [size]; omega, a3, b3⟩
  | _, _, _, .cases a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .cases a b, n + 1, G, p, r, m, hf, hc, hm => by
    simp only [chk, spine_apps, mine hT (n := "Prod.casesOn") rfl] at hc
    obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; obtain ⟨a1, a2, s1, s2⟩ := grow a n G p r1 m1 hf c1 (by omega); simp only [size] at a2
    obtain ⟨b1, b2, b3⟩ := grow b n _ p r2 m2 ((hf.cons (g := r1) s1 (by omega)).cons (g := r1) s2 (by omega)) c2 (by omega); exact ⟨.cases a1 b1, b2, b3⟩
  | _, _, _, .natZ a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .natZ a b, n + 1, G, p, r, m, hf, hc, hm => by
    have gb := grow b n; obtain ⟨i, j, r1, m1, r2, m2, rfl, h0, c1, c2, rfl, rfl⟩ := chk_nat (mine hT rfl) hc
    have t1 := val_top m1 (up j m2) p; have t2 := val_top r1 (up j r2) p
    obtain ⟨b1, b2, b3⟩ := gb G p r1 m1 hf c1 (by omega); exact ⟨.natZ (.bv (ev_bv a)) b1, by omega, b3⟩
  | _, _, _, .natS a b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .natS a b, n + 1, G, p, r, m, hf, hc, hm => by
    have gb := grow b n; obtain ⟨i, j, r1, m1, r2, m2, rfl, h0, c1, c2, rfl, rfl⟩ := chk_nat (mine hT rfl) hc
    have t1 := val_top m1 (up j m2) p; have t2 := val_top r1 (up j r2) p
    obtain ⟨_, g, e, l⟩ := hf i _ (ev_bv a); rw [h0] at e; cases e; rw [val_var] at l; simp only [size] at l
    have q : 1 ≤ p j := by omega
    have u1 := val_up m2 j p q; have u2 := val_up r2 j p q
    have fit : Fit (less j p) (G.map (down j)) _ := fun i u h => by
      obtain ⟨s, g, e, l⟩ := hf i u h; exact ⟨s, down j g, by simp [e], by rw [val_down g j p q]; exact l⟩
    obtain ⟨b1, b2, b3⟩ := gb _ (less j p) r2 m2 (fit.cons (g := var j) (u := .n _) trivial (by rw [val_var]; simp only [size, less, if_true]; omega)) c2 (by omega); exact ⟨.natS (.bv (ev_bv a)) b1, by omega, b3⟩
  | _, _, _, .nil, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .nil, n + 1, G, p, r, m, hf, hc, _ => ⟨.nil, Nat.zero_le _, by simp [small]⟩
  | _, _, _, .prim a h, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .prim a h, n + 1, G, p, r, m, hf, hc, hm => by
    have ga := growL a n G p; have o := mine hT (prim_ok h)
    unfold ExprSpec.prim at h; split at h <;> cases h <;> simp only [chk, spine_apps, o] at hc
    all_goals obtain ⟨⟨gs, l⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    · obtain ⟨a1, _, _⟩ := ga gs l hf c1 (by omega); exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), Nat.zero_le _, trivial⟩
    · obtain ⟨a1, a2, _⟩ := ga gs l hf c1 (by omega); exact ⟨.prim a1 rfl (.len (a2 0 _ rfl).1), Nat.zero_le _, trivial⟩
    · obtain ⟨a1, a2, _⟩ := ga gs l hf c1 (by omega); obtain ⟨s, g, e, q⟩ := a2 0 _ rfl
      have hd : gs.headD zero = g := by cases gs with | nil => cases e | cons => cases e; rfl
      exact ⟨.prim a1 rfl (.len s), by rw [hd]; exact q, trivial⟩
    · have t := val_top ((gs.headD zero).1 + 1, (gs.headD zero).2) l p
      obtain ⟨a1, a2, _⟩ := ga gs l hf c1 (by omega); obtain ⟨s, g, e, q⟩ := a2 0 _ rfl
      have hd : gs.headD zero = g := by cases gs with | nil => cases e | cons => cases e; rfl
      rw [hd] at t hm ⊢; simp only [size] at q; have v1 : val (g.1 + 1, g.2) p = val g p + 1 := by simp only [val]; omega
      exact ⟨.prim a1 rfl (.put (show _ < 2 ^ 21 by omega)), by rw [v1]; simp only [size, List.length_append, List.length_singleton]; omega, by simp only [small, List.length_append, List.length_singleton]; omega⟩
    · obtain ⟨a1, _, _⟩ := ga gs l hf c1 (by omega); exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), Nat.zero_le _, trivial⟩
    · obtain ⟨a1, _, _⟩ := ga gs l hf c1 (by omega); exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), Nat.zero_le _, trivial⟩
    · obtain ⟨a1, _, _⟩ := ga gs l hf c1 (by omega); exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), Nat.zero_le _, trivial⟩
    · obtain ⟨a1, a2, _⟩ := ga gs l hf c1 (by omega); obtain ⟨s, g, e, q⟩ := a2 0 _ rfl
      have hd : gs.headD zero = g := by cases gs with | nil => cases e | cons => cases e; rfl
      exact ⟨.prim a1 rfl (.no (by decide) (by decide) (by decide) (by decide)), by rw [hd]; simpa [size] using q, trivial⟩
    · have t := val_top ((gs.headD zero).1 + 1, (gs.headD zero).2) l p
      obtain ⟨a1, a2, _⟩ := ga gs l hf c1 (by omega); obtain ⟨s, g, e, q⟩ := a2 0 _ rfl
      have hd : gs.headD zero = g := by cases gs with | nil => cases e | cons => cases e; rfl
      rw [hd] at t hm ⊢; simp only [size] at q; have v1 : val (g.1 + 1, g.2) p = val g p + 1 := by simp only [val]; omega
      exact ⟨.prim a1 rfl (.push (show _ < 2 ^ 21 by omega)), by rw [v1]; simp only [size, List.length_append, List.length_singleton]; omega, trivial⟩
  | _, _, _, .call a h1 h2 b, 0, _, _, _, _, _, hc, _ => by cases hc
  | _, _, _, .call (vs := vs) a h1 h2 b, n + 1, G, p, r, m, hf, hc, hm => by
    have ga := growL a n G p; have gb := grow b deep
    simp only [chk, spine_apps, h1, Option.isSome_some, if_true] at hc
    obtain ⟨⟨R, M⟩, ht, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨gs, l⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; dsimp only at hc; split at hc
    · rename_i q; cases hc
      have t := val_top l (put1 (M.1, []) (sub M.2 gs)) p
      obtain ⟨a1, a2, a3⟩ := ga gs l hf c1 (by omega)
      obtain ⟨b', r', m', _, g2, g3, g4, g5⟩ := body hT h1 ht
      rw [← q.1, a3] at g2 g3; rw [h2] at g2; cases g2
      have s1 := sub_val p R.2 gs vs q.1 (by omega) a2; have s2 := sub_val p M.2 gs vs q.2 (by omega) a2
      have v1 := val_le g4 (fun i => size (vs.getD i (.w 0))); have v2 := val_le g5 (fun i => size (vs.getD i (.w 0)))
      rw [put1_val] at t ⊢
      have e : ∀ f : F, val f (fun i => size (vs.getD i (.w 0))) = f.1 + dot f.2 fun i => size (vs.getD i (.w 0)) := fun _ => rfl
      have e1 := e R; have e2 := e M; clear e
      obtain ⟨b1, b2, b3⟩ := gb _ _ r' m' (start_fit vs fun u hu => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hu; exact (a2 i u hi).1) g3 (by omega)
      exact ⟨.call a1 h1 h2 b1, by omega, b3⟩
    · cases hc
theorem growB : ∀ {env x q}, EvB P env x q → ∀ (n : Nat) (G : List F) (p : Nat → Nat) (m : F), Fit p G env → cond (chk P T n G) x = some m → val m p ≤ 2 ^ 21 → Cap.EvB P env x q
  | _, _, _, .eq a b, n, G, p, m, hf, hc, hm => by
    simp only [cond, spine_apps, two] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; exact .eq (grow a n G p r1 m1 hf c1 (by omega)).1 (grow b n G p r2 m2 hf c2 (by omega)).1
  | _, _, _, .lt a b, n, G, p, m, hf, hc, hm => by
    simp only [cond, spine_apps, two] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; exact .lt (grow a n G p r1 m1 hf c1 (by omega)).1 (grow b n G p r2 m2 hf c2 (by omega)).1
  | _, _, _, .eqN a b, n, G, p, m, hf, hc, hm => by
    simp only [cond, spine_apps, two] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; exact .eqN (grow a n G p r1 m1 hf c1 (by omega)).1 (grow b n G p r2 m2 hf c2 (by omega)).1
  | _, _, _, .ltN a b, n, G, p, m, hf, hc, hm => by
    simp only [cond, spine_apps, two] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; exact .ltN (grow a n G p r1 m1 hf c1 (by omega)).1 (grow b n G p r2 m2 hf c2 (by omega)).1
theorem growL : ∀ {env xs ws}, EvL P env xs ws → ∀ (n : Nat) (G : List F) (p : Nat → Nat) (gs : List F) (m : F), Fit p G env → args (chk P T n G) xs = some (gs, m) → val m p ≤ 2 ^ 21 → Cap.EvL P env xs ws ∧ Fit p gs ws ∧ gs.length = ws.length
  | _, _, _, .nil, _, _, _, _, _, _, hc, _ => by cases hc; exact ⟨.nil, fun i u h => by simp at h, rfl⟩
  | _, _, _, .cons a b, n, G, p, gs, m, hf, hc, hm => by
    simp only [args] at hc; obtain ⟨⟨r1, m1⟩, c1, hc⟩ := Option.bind_eq_some_iff.1 hc; obtain ⟨⟨r2, m2⟩, c2, hc⟩ := Option.bind_eq_some_iff.1 hc; cases hc; try dsimp only at hm ⊢
    have t := val_top m1 m2 p; obtain ⟨a1, a2, a3⟩ := grow a n G p r1 m1 hf c1 (by omega); obtain ⟨b1, b2, b3⟩ := growL b n G p r2 m2 hf c2 (by omega)
    exact ⟨.cons a1 b1, b2.cons a3 a2, by simp [b3]⟩
end
/-- **no list of the program gets over the limit** on this input, if M of `m` is not over it -/
theorem fits {src : List UInt8} {o} {x : List UInt8} {f : List UInt8 → List UInt8} (read : emitXs src = .ok o) (hP : P = progOf o) (hv : Ev P [.l x] mainX (.l (f x))) {k : Nat} (hk : x.length ≤ k)
    {r m : F} (hc : chk P T 9 [var 0] mainX = some (r, m)) (hm : k < 2 ^ 64 ∧ m.1 + m.2.getD 0 0 * k ≤ 2 ^ 21 ∧ m.2.length ≤ 1) : NoCap src x := by
  subst hP; obtain ⟨h0, hm, h1⟩ := hm; have hx : x.length < 2 ^ 64 := by omega
  refine noCap_of read hx (grow hT hv 9 [var 0] (fun _ => x.length) r m (fun i u h => ?_) hc ?_).1
  · cases i with
    | zero => cases h; exact ⟨hx, var 0, rfl, by simp [val, var, dot, size]⟩
    | succ i => simp at h
  · have : ∀ c : List Nat, c.length ≤ 1 → dot c (fun _ => x.length) = c.getD 0 0 * x.length := by
      intro c h; match c, h with | [], _ => simp [dot] | [a], _ => simp [dot]
    have q := Nat.mul_le_mul_left (m.2.getD 0 0) hk; have e := this _ h1; simp only [val, e]; omega
end
/-- the same for one part of a program, where its variables are known. M: how long a list gets there at most; it is 0 where nothing is written -/
theorem part {P : Prog} {T : Table} (hT : ok P T = true) {env : List V} {x : X} {w : V} (s : ∀ u ∈ env, small u) (h : Ev P env x w) (M : F := (0, List.replicate 12 0))
    (hc : (match chk P T 30 ((List.range env.length).map var) x with | some (_, m) => le m M | none => false) = true) (hm : val M (fun i => size (env.getD i (.w 0))) ≤ 2 ^ 21 := by simp [Grow.val, dot, List.replicate]) : Cap.Ev P env x w := by
  split at hc
  · rename_i r m e
    exact (grow hT h 30 _ (fun i => size (env.getD i (.w 0))) r m (fun i u h => by
      have hi := (List.getElem?_eq_some_iff.1 h).1
      exact ⟨s u (List.mem_of_getElem? h), var i, by simp [hi], by rw [val_var]; simp [List.getD_eq_getElem?_getD, h]⟩) e (Nat.le_trans (val_le hc _) hm)).1
  · cases hc
theorem small_w {env : List V} (s : ∀ u ∈ env, small u) (c : UInt64) : ∀ u ∈ (.w c :: env), small u := fun u hu => by rcases List.mem_cons.1 hu with rfl | hu; exact trivial; exact s u hu
theorem yes {P : Prog} {env : List V} {c : X} {q q' : Bool} (h : Cap.EvB P env c q) (hq : q = q') : Cap.EvB P env c q' := hq ▸ h
/-- the arguments of a call, one after the other -/
macro "args! " xs:term,* : term => do xs.getElems.foldrM (fun x t => `(.cons $x $t)) (← `(.nil))
/-- a function whose result is a number, with n arguments -/
def w (n : Nat) : F × F := ((0, List.replicate n 0), (0, List.replicate n 0))
/-- one whose result is a list: k bytes and c times the arguments -/
def l (k : Nat) (c : List Nat) : F × F := ((k, c), (k, c))
/-- `NoCap` for the program that nano's proof tool made, from a table -/
macro "room " t:term:max x:term:max h:term:max : tactic => `(tactic| exact fits (T := $t) (by decide +kernel) $(Lean.mkIdent `NanoUser.nano.reads) rfl ($(Lean.mkIdent `NanoUser.nano.computes) $x) $h (r := _) (m := _) (by rfl) (by decide +kernel))
end Grow
