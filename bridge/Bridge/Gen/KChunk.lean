/- Bridge.Gen.KChunk: recombining per-range kernel facts. A list is cut at increasing points `a = c₀ ≤ c₁ ≤ … ≤ cᵣ`
(the last at or past its end); a fact about every range `(l.drop cⱼ).take (cⱼ₊₁ - cⱼ)` gives it for `l.drop a`. -/
namespace Bridge.Gen.KChunk

/-- every range of `l.drop a` cut at `cs` satisfies `p` (the last cut at or past the end) -/
def RangesAll {α : Type} (l : List α) (p : α → Bool) : Nat → List Nat → Prop
  | a, [] => l.length ≤ a
  | a, b :: cs => a ≤ b ∧ ((l.drop a).take (b - a)).all p = true ∧ RangesAll l p b cs

theorem drop_split {α : Type} (l : List α) {a b : Nat} (h : a ≤ b) :
    l.drop a = (l.drop a).take (b - a) ++ l.drop b := by
  conv => lhs; rw [← List.take_append_drop (b - a) (l.drop a)]
  rw [List.drop_drop]; congr 2; omega

theorem ranges_all {α : Type} {l : List α} {p : α → Bool} : ∀ {a : Nat} {cs : List Nat}, RangesAll l p a cs →
    (l.drop a).all p = true
  | a, [], h => by simp [List.drop_eq_nil_of_le h]
  | a, b :: cs, ⟨hab, h1, h2⟩ => by rw [drop_split l hab, List.all_append, h1, ranges_all h2]; rfl

/-- every range's `flatMap f` is the given piece -/
def RangesFlat {α β : Type} (l : List α) (f : α → List β) : Nat → List Nat → List (List β) → Prop
  | a, [], [] => l.length ≤ a
  | a, b :: cs, H :: Hs => a ≤ b ∧ ((l.drop a).take (b - a)).flatMap f = H ∧ RangesFlat l f b cs Hs
  | _, _, _ => False

theorem ranges_flat {α β : Type} {l : List α} {f : α → List β} : ∀ {a : Nat} {cs : List Nat} {Hs : List (List β)},
    RangesFlat l f a cs Hs → (l.drop a).flatMap f = Hs.flatten
  | a, [], [], h => by simp [List.drop_eq_nil_of_le h]
  | a, b :: cs, H :: Hs, ⟨hab, h1, h2⟩ => by rw [drop_split l hab, List.flatMap_append, h1, ranges_flat h2]; rfl
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

/-- every range's `filterMap f` is the given piece -/
def RangesFM {α β : Type} (l : List α) (f : α → Option β) : Nat → List Nat → List (List β) → Prop
  | a, [], [] => l.length ≤ a
  | a, b :: cs, H :: Hs => a ≤ b ∧ ((l.drop a).take (b - a)).filterMap f = H ∧ RangesFM l f b cs Hs
  | _, _, _ => False

theorem ranges_fm {α β : Type} {l : List α} {f : α → Option β} : ∀ {a : Nat} {cs : List Nat} {Hs : List (List β)},
    RangesFM l f a cs Hs → (l.drop a).filterMap f = Hs.flatten
  | a, [], [], h => by simp [List.drop_eq_nil_of_le h]
  | a, b :: cs, H :: Hs, ⟨hab, h1, h2⟩ => by rw [drop_split l hab, List.filterMap_append, h1, ranges_fm h2]; rfl
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

end Bridge.Gen.KChunk
