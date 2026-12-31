/- Bytes.lean: how a value of a user's type is written as bytes (Testing/notes/TREES.md, 5).  Accepted by the owner as the START, 2026-12-30; to be made more precise later: MUST_FIX_TYPE_ENCODING.md stays open.
  a number      in its own width, the lowest byte first: `UInt8` 1 byte, `UInt64` 8
  a structure   its fields in order, no gaps
  an enum       one byte for the case, in the order of the declaration
  a tree        that byte, then the fields of the case, a tree inside in its place
  a list        its length as 8 bytes, then the elements
PROVED for each type here (`Clear`): different values never give the same bytes, and the end of a value can be seen from the bytes.  Lists have fewer than 2^64 elements.
Nothing in nano writes these bytes by itself. -/
abbrev Bytes := List UInt8
/-- what the theorem says: if the bytes of `a` and of `b`, with anything behind them, are the same, then `a = b` and what stands behind them is the same -/
def Clear (enc : α → Bytes) (ok : α → Prop := fun _ => True) : Prop := ∀ a b (r s : Bytes), ok a → ok b → enc a ++ r = enc b ++ s → a = b ∧ r = s

def u8 (n : UInt8) : Bytes := [n]
def u64 (n : UInt64) : Bytes := [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8, (n >>> 32).toUInt8, (n >>> 40).toUInt8, (n >>> 48).toUInt8, (n >>> 56).toUInt8]
def list (enc : α → Bytes) (l : List α) : Bytes := u64 l.length.toUInt64 ++ l.flatMap enc

inductive Colour where | red | green | blue
structure Tag where (kind : UInt8) (colour : Colour) (name : List UInt8) (id : UInt64)     -- a byte, an enum and a list in a structure
inductive Expr where | num (n : UInt64) | tag (t : Tag) | add (a b : Expr)

def Colour.enc : Colour → Bytes | .red => [0] | .green => [1] | .blue => [2]
def Tag.enc (t : Tag) : Bytes := u8 t.kind ++ t.colour.enc ++ list u8 t.name ++ u64 t.id
def Expr.enc : Expr → Bytes | .num n => 0 :: u64 n | .tag t => 1 :: t.enc | .add a b => 2 :: a.enc ++ b.enc

/-! ## The proofs -/
theorem u64_inj (a b : UInt64) (h : u64 a = u64 b) : a = b := by
  simp only [u64, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at h
  rw [← UInt64.toNat_inj]; have := a.toNat_lt; have := b.toNat_lt; omega
theorem u8_clear : Clear u8 := fun a b r s _ _ h => by simpa [u8] using h
theorem u64_clear : Clear u64 := fun a b r s _ _ h => by
  have := List.append_inj h (by simp [u64]); exact ⟨u64_inj _ _ this.1, this.2⟩
theorem elems_clear {enc : α → Bytes} {ok : α → Prop} (he : Clear enc ok) : ∀ (a b : List α) (r s : Bytes), (∀ x ∈ a, ok x) → (∀ x ∈ b, ok x) → a.length = b.length →
    a.flatMap enc ++ r = b.flatMap enc ++ s → a = b ∧ r = s
  | [], [], r, s, _, _, _, h => ⟨rfl, by simpa using h⟩
  | x :: a, y :: b, r, s, ha, hb, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h1, h⟩ := he x y _ _ (ha x (by simp)) (hb y (by simp)) h
    obtain ⟨h2, h⟩ := elems_clear he a b r s (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) (by simpa using hl) h
    exact ⟨by rw [h1, h2], h⟩
def Short (ok : α → Prop) (l : List α) : Prop := l.length < 2 ^ 64 ∧ ∀ x ∈ l, ok x
theorem list_clear {enc : α → Bytes} {ok : α → Prop} (he : Clear enc ok) : Clear (list enc) (Short ok) := fun a b r s ha hb h => by
  simp only [list, List.append_assoc] at h
  obtain ⟨hl, h⟩ := u64_clear _ _ _ _ trivial trivial h
  have hl : a.length = b.length := by
    have := congrArg UInt64.toNat hl
    simpa [Nat.toUInt64, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] using this
  exact elems_clear he a b r s ha.2 hb.2 hl h
theorem Colour.clear : Clear Colour.enc := fun a b r s _ _ h => by cases a <;> cases b <;> simp_all [Colour.enc]
def Tag.Ok (t : Tag) : Prop := t.name.length < 2 ^ 64
theorem Tag.clear : Clear Tag.enc Tag.Ok := fun a b r s ha hb h => by
  simp only [Tag.enc, List.append_assoc] at h
  obtain ⟨h1, h⟩ := u8_clear _ _ _ _ trivial trivial h
  obtain ⟨h2, h⟩ := Colour.clear _ _ _ _ trivial trivial h
  obtain ⟨h3, h⟩ := list_clear u8_clear _ _ _ _ ⟨ha, fun _ _ => trivial⟩ ⟨hb, fun _ _ => trivial⟩ h
  obtain ⟨h4, h⟩ := u64_clear _ _ _ _ trivial trivial h
  exact ⟨by cases a; cases b; simp_all, h⟩
def Expr.Ok : Expr → Prop | .num _ => True | .tag t => t.Ok | .add a b => a.Ok ∧ b.Ok
theorem Expr.clear : Clear Expr.enc Expr.Ok := by
  intro a; induction a with
  | num n => intro b r s _ _ h; cases b with
    | num k => simp only [enc, List.cons_append, List.cons.injEq, true_and] at h
               obtain ⟨h1, h⟩ := u64_clear _ _ _ _ trivial trivial h; exact ⟨by rw [h1], h⟩
    | tag _ => simp [enc] at h
    | add _ _ => simp [enc] at h
  | tag t => intro b r s ha hb h; cases b with
    | tag u => simp only [enc, List.cons_append, List.cons.injEq, true_and] at h
               obtain ⟨h1, h⟩ := Tag.clear _ _ _ _ ha hb h; exact ⟨by rw [h1], h⟩
    | num _ => simp [enc] at h
    | add _ _ => simp [enc] at h
  | add x y hx hy => intro b r s ha hb h; cases b with
    | add x' y' => simp only [enc, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
                   obtain ⟨h1, h⟩ := hx _ _ _ ha.1 hb.1 h; obtain ⟨h2, h⟩ := hy _ _ _ ha.2 hb.2 h; exact ⟨by rw [h1, h2], h⟩
    | num _ => simp [enc] at h
    | tag _ => simp [enc] at h

#guard (Expr.add (.num 258) (.tag ⟨7, .green, [104, 105], 1⟩)).enc == [2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 7, 1, 2, 0, 0, 0, 0, 0, 0, 0, 104, 105, 1, 0, 0, 0, 0, 0, 0, 0]
#print axioms Expr.clear
