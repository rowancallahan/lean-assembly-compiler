/- Nano/Parser/ShOrd: the ORDER of the number shapes, for the parser's model (`numJ`, `joinS`: the code's `v219`, `v216`) and for the types of `ParSpec`.
A plain number (`none`) lies below every number shape, one from 256 on (`big`) below UInt64, Nat and UInt32, one from 2^32 on (`huge`) below UInt64 and Nat; the join of two shapes is the larger one.
What lies below another shape is a chain (`chain`).  So the join of two smaller types exists if that of the larger ones does (`join_le`). -/
import Nano.Parser.ParSpec
namespace ParRun
open ParSpec

/-- `v219`: a plain number of the shape `a` can have the type `b` -/
def numJ (a b : Option Sh) : Bool :=
  if a = none then b = some .uw || b = some .nt || b = some .b8 || b = some .big || b = some .w32 || b = some .huge
  else if a = some .big then b = some .uw || b = some .nt || b = some .w32 || b = some .huge
  else if a = some .huge then b = some .uw || b = some .nt else false
/-- `v216`: the common shape of two nodes; a plain number takes UInt64, Nat or, below 256 or 2^32, UInt8 or UInt32 from the other -/
def joinS (a b : Option Sh) : Option (Option Sh) :=
  if a = b then some a else if numJ a b then some b else if numJ b a then some a else none
/-- a value of the shape `a` can be given where `w` is asked for; `any` is one word that is no buffer -/
def fitS (a : Option Sh) (w : Sh) : Bool :=
  if w = .any then a = none || a = some .uw || a = some .b8 || a = some .big || a = some .w32 || a = some .huge || a = some .any else joinS a (some w) = some (some w)

/-! ## the order, by a finite table -/
def cd : Option Sh → Fin 11
  | none => 0 | some .uw => 1 | some .bf => 2 | some .ls => 3 | some .nt => 4 | some .b8 => 5 | some .big => 6 | some .w32 => 7 | some .huge => 8 | some .any => 9 | some (.p _ _) => 10
def tab (a b : Fin 11) : Bool :=
  if a = 0 then b = 1 || b = 4 || b = 5 || b = 6 || b = 7 || b = 8 else if a = 6 then b = 1 || b = 4 || b = 7 || b = 8 else if a = 8 then b = 1 || b = 4 else false
theorem numJ_tab (a b : Option Sh) : numJ a b = tab (cd a) (cd b) := by
  rcases a with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [numJ, tab, cd]
theorem cd_inj {a b : Option Sh} (h : cd a = cd b) (hp : cd a ≠ 10) : a = b := by
  rcases a with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [cd] at h hp ⊢

theorem numJ_trans {a b c : Option Sh} (h : numJ a b = true) (h' : numJ b c = true) : numJ a c = true := by
  rw [numJ_tab] at *; exact (by decide : ∀ a b c, tab a b = true → tab b c = true → tab a c = true) _ _ _ h h'
theorem numJ_anti {a b : Option Sh} (hn : a ≠ b) (h : numJ b a = true) : numJ a b = false := by
  rw [numJ_tab] at *
  have := (by decide : ∀ a b, tab b a = true → tab a b = false ∨ (a = b ∧ a ≠ 10)) _ _ h
  exact this.resolve_right fun e => hn (cd_inj e.1 e.2)
theorem chain {x y a : Option Sh} (hx : numJ x a = true) (hy : numJ y a = true) : x = y ∨ numJ x y = true ∨ numJ y x = true := by
  rw [numJ_tab] at hx hy; rw [numJ_tab, numJ_tab]
  rcases (by decide : ∀ x y a, tab x a = true → tab y a = true → (x = y ∧ x ≠ 10) ∨ tab x y = true ∨ tab y x = true) _ _ _ hx hy with h | h
  · exact .inl (cd_inj h.1 h.2)
  · exact .inr h

theorem joinS_some {a b w : Option Sh} (h : joinS a b = some w) : (a = b ∧ w = a) ∨ (numJ a b = true ∧ w = b) ∨ (numJ b a = true ∧ w = a) := by
  unfold joinS at h
  split at h
  · cases h; exact .inl ⟨‹_›, rfl⟩
  split at h
  · cases h; exact .inr (.inl ⟨‹_›, rfl⟩)
  split at h
  · cases h; exact .inr (.inr ⟨‹_›, rfl⟩)
  · cases h
theorem joinS_self (a : Option Sh) : joinS a a = some a := by simp [joinS]
theorem joinS_lt {a b : Option Sh} (h : numJ a b = true) : joinS a b = some b := by
  by_cases e : a = b
  · rw [e]; exact joinS_self _
  · simp [joinS, e, h]
theorem joinS_gt {a b : Option Sh} (h : numJ b a = true) : joinS a b = some a := by
  by_cases e : a = b
  · rw [e]; exact joinS_self _
  · simp [joinS, e, numJ_anti e h, h]

/-- the join of two smaller shapes exists and is smaller, or the same if both were (`p`, `q`: one may be smaller) -/
theorem join_le {p q : Bool} {x a y b w : Option Sh} (hx : a = x ∨ (p = true ∧ numJ x a = true)) (hy : b = y ∨ (q = true ∧ numJ y b = true)) (h : joinS a b = some w) :
    ∃ z, joinS x y = some z ∧ (w = z ∨ ((p || q) = true ∧ numJ z w = true)) := by
  have two : ∀ {c : Option Sh}, numJ x c = true → numJ y c = true → ∃ z, joinS x y = some z ∧ numJ z c = true := fun h1 h2 => by
    rcases chain h1 h2 with rfl | h | h
    · exact ⟨_, joinS_self _, h1⟩
    · exact ⟨_, joinS_lt h, h2⟩
    · exact ⟨_, joinS_gt h, h1⟩
  rcases joinS_some h with ⟨rfl, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rcases hx with rfl | ⟨rfl, hx⟩ <;> rcases hy with rfl | ⟨rfl, hy⟩
    · exact ⟨_, joinS_self _, .inl rfl⟩
    · exact ⟨_, joinS_gt hy, .inl rfl⟩
    · exact ⟨_, joinS_lt hx, .inl rfl⟩
    · obtain ⟨z, h1, h2⟩ := two hx hy; exact ⟨z, h1, .inr ⟨rfl, h2⟩⟩
  · have nx : numJ x w = true := hx.elim (fun e => e ▸ n) fun h => numJ_trans h.2 n
    rcases hy with rfl | ⟨rfl, hy⟩
    · exact ⟨_, joinS_lt nx, .inl rfl⟩
    · obtain ⟨z, h1, h2⟩ := two nx hy; exact ⟨z, h1, .inr ⟨by simp, h2⟩⟩
  · have ny : numJ y w = true := hy.elim (fun e => e ▸ n) fun h => numJ_trans h.2 n
    rcases hx with rfl | ⟨rfl, hx⟩
    · exact ⟨_, joinS_gt ny, .inl rfl⟩
    · obtain ⟨z, h1, h2⟩ := two hx ny; exact ⟨z, h1, .inr ⟨by simp, h2⟩⟩

/-! ## the types of the rules -/
/-- the type of an operand of this shape -/
def tyO : Option Sh → Ty | none => .lit | some s => .s s
theorem tyO_join (a b : Option Sh) : (tyO a).join (tyO b) = (joinS a b).map tyO := by
  rcases a with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first
    | rfl
    | (simp [tyO, Ty.join, joinS, numJ]; done)
    | (simp only [tyO, Ty.join, joinS, numJ, Ty.s.injEq, Option.some.injEq]; split <;> simp [tyO])
theorem joinS_fits {a : Option Sh} {s : Sh} : joinS a (some s) = some (some s) ↔ a = some s ∨ numJ a (some s) = true :=
  ⟨fun h => (joinS_some h).elim (fun h => .inl h.1) fun h => h.elim (fun h => .inr h.1) fun h => .inl h.2.symm, fun h => h.elim (fun e => by rw [e]; exact joinS_self _) joinS_lt⟩
/-- a value of this type fits a parameter or a result of the shape `s` -/
theorem fitS_match (a : Option Sh) (s : Sh) : tyMatch (.sh s) (tyO a) = fitS a s := by
  rcases a with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> cases s <;> first
    | rfl
    | (simp [tyO, tyMatch, fitS, joinS, numJ]; done)
    | (rename_i a b c d; by_cases h : Sh.p a b = Sh.p c d
       · cases h; simp [tyO, tyMatch, fitS, joinS]
       · have h' : ¬ Sh.p c d = Sh.p a b := fun e => h e.symm
         simp only [Sh.p.injEq] at h h'; simp [tyO, tyMatch, fitS, joinS, numJ, h, h'])
/-- an operand of an operator or a comparison is a number -/
theorem isNum_sh {o : Option Sh} (h : isNum (tyO o) = true) : o ≠ some .ls ∧ ∀ l r, o ≠ some (.p l r) := by
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [tyO, isNum, isU] at h ⊢
/-- two numbers with a common type: both are numbers; two UInt64 exactly if the common one is -/
theorem joinS_num {a b w : Option Sh} (h : joinS a b = some w) (hw : w = none ∨ w = some .uw ∨ w = some .nt ∨ w = some .b8 ∨ w = some .big ∨ w = some .w32 ∨ w = some .huge) :
    isNum (tyO a) = true ∧ isNum (tyO b) = true := by
  have low : ∀ {x : Option Sh}, numJ x w = true → isNum (tyO x) = true := fun {x} h => by
    rcases x with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | (rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [numJ] at h)
  have self : isNum (tyO w) = true := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases joinS_some h with ⟨rfl, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨self, self⟩
  · exact ⟨low n, self⟩
  · exact ⟨self, low n⟩
theorem joinS_noU {a b : Option Sh} {w : Sh} (hw : w = .b8 ∨ w = .w32 ∨ w = .nt) (h : joinS a b = some (some w)) : ¬ (isU (tyO a) = true ∧ isU (tyO b) = true) := by
  have : isU (tyO (some w)) = false := by rcases hw with rfl | rfl | rfl <;> rfl
  rintro ⟨h1, h2⟩
  rcases joinS_some h with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at this <;> simp_all
end ParRun
