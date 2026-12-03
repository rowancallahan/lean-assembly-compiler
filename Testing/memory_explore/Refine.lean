/- Proof-gated memory, option K (MEMORY_DESIGN §4), a worked toy: an in-place nano loop (`bset` in a buffer) and a
Lean theorem that it computes the pure `List.map`.  The nano def is ordinary nano source (B2 compiles it:
Testing/memory_explore/addk.lean); since nano source IS Lean, the refinement is stated about the very same def. -/
import Nano.Main.Prelude

/-- in place: b[i] += k for i = i0 .. size-1 (nano source, fuel-bounded) -/
def addk : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, b, i, k => b
  | n + 1, b, i, k => if i < bsize b then addk n (bset b i (bget b i + k)) (i + 1) k else b

/-- the loop invariant: from index i the suffix is mapped, the prefix untouched -/
theorem addk_inv (k : UInt64) : ∀ (n : Nat) (b : Buf) (i : Nat), i ≤ b.length → b.length < 2 ^ 63 →
    b.length - i ≤ n → addk n b i.toUInt64 k = b.take i ++ (b.drop i).map (· + k)
  | 0, b, i, hi, _, hn => by
    have : i = b.length := by omega
    subst this; simp [addk]
  | n + 1, b, i, hi, hl, hn => by
    unfold addk
    by_cases hlt : i < b.length
    · have hc : i.toUInt64 < bsize b := by
        unfold bsize; rw [UInt64.lt_iff_toNat_lt]; simp; omega
      rw [if_pos hc]
      have hiu : (i.toUInt64).toNat = i := by simp; omega
      have e1 : i.toUInt64 + 1 = (i + 1).toUInt64 := by simp
      rw [e1]
      have hlen : (bset b i.toUInt64 (bget b i.toUInt64 + k)).length = b.length := by simp [bset]
      rw [addk_inv k n _ (i + 1) (by rw [hlen]; omega) (by rw [hlen]; exact hl) (by rw [hlen]; omega)]
      simp only [bset, bget, hiu]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      apply List.ext_getElem
      · simp; omega
      · intro j h1 h2
        simp only [List.getElem_append, List.length_take, List.getElem_take, List.getElem_map, List.getElem_drop,
          List.getElem_set, List.length_set]
        by_cases hj : j < i
        · simp [hj, show j < i + 1 by omega, show ¬ i = j by omega, Nat.min_eq_left (show i + 1 ≤ b.length by omega),
            Nat.min_eq_left (show i ≤ b.length by omega)]
        · by_cases hj2 : j = i
          · subst hj2; simp [Nat.min_eq_left (show j + 1 ≤ b.length by omega), Nat.min_eq_left (show j ≤ b.length by omega)]
          · simp [hj, show ¬ j < i + 1 by omega, show ¬ i = i + 1 + (j - (i + 1)) by omega,
              Nat.min_eq_left (show i + 1 ≤ b.length by omega), Nat.min_eq_left (show i ≤ b.length by omega),
              show i + (j - i) = i + 1 + (j - (i + 1)) by omega]
    · have : i = b.length := by omega
      subst this
      have hc : ¬ (b.length.toUInt64 < bsize b) := by unfold bsize; simp
      rw [if_neg hc]; simp

/-- **the refinement** (a user's lemma under option K): the in-place loop is the pure map -/
theorem addk_refines (b : Buf) (k : UInt64) (hl : b.length < 2 ^ 63) :
    addk (b.length + 1) b 0 k = b.map (· + k) := by
  have := addk_inv k (b.length + 1) b 0 (by omega) hl (by omega)
  simpa using this

/-- how the gate would be stated: a per-program premise of the joint theorem, discharged by such lemmas -/
structure Refines (impl : Buf → UInt64 → Buf) (spec : Buf → UInt64 → Buf) : Prop where
  eq : ∀ b k, b.length < 2 ^ 63 → impl b k = spec b k

theorem addk_gate : Refines (fun b k => addk (b.length + 1) b 0 k) (fun b k => b.map (· + k)) :=
  ⟨fun b k hl => addk_refines b k hl⟩
