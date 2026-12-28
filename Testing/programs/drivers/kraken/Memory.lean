/- Shared by X64.lean and Arm.lean: real memory, the page tables that lie in it, and what a program sees. Both have a `translate`, a walk through the tables of their processor, and say with `Room`, `Places.Good`, `allowed`, `Loaded` and
   `box_tables` what it gives. prove_kraken.sh puts the files behind one another. -/
noncomputable section
open Classical
/-- `h : some a = some y` or `h : none = some y` -/
macro "same " h:ident : tactic => `(tactic| first | (have h' := Option.some.inj $h; clear $h; subst h') | exact absurd $h (by simp only [reduceCtorEq, not_false_eq_true]))
/-- each term closes the next goal -/
macro "exacts " "[" ts:term,* "]" : tactic => do let ts := ts.getElems; `(tactic| ($[exact $ts]*))
inductive Way | read | write | exec
/-- all addresses; never unfolded -/
@[irreducible] def addresses : List Nat := List.range (2 ^ 64)
/-- the program's memory: every address that it may read, with the byte that lies there -/
def view (real : Nat → UInt8) (cr3 : Nat) : DataMem :=
  .ofList (addresses.filterMap fun a => match translate real cr3 a with | some g => if g.user then some (BitVec.ofNat 64 a, real g.place) else none | none => none)
/-- real memory after an instruction that has left the program's memory as `d` -/
def back (real : Nat → UInt8) (cr3 : Nat) (d : DataMem) (at' : Nat) : UInt8 :=
  if h : ∃ b : UInt8, ∃ a < 2 ^ 64, ∃ g, translate real cr3 a = some g ∧ g.user = true ∧ g.place = at' ∧ d[BitVec.ofNat 64 a]? = some b then h.choose else real at'
/-! ## memory -/
def Near (d : DataMem) (W : Nat → Prop) (e : DataMem) : Prop := ∀ x : BitVec 64, ¬ W x.toNat → e[x]? = d[x]?
theorem store_near (d m : DataMem) (V : Nat → Prop) (a : BitVec 64) (n : Nat) (i : Int) (h : Near d V m) (w : ∀ j < n, V ((a.toNat + j) % 2 ^ 64)) : Near d V (Mem.storeInt m a n i) := by
  intro x hx; rw [← h x hx]
  have : x ∉ (Int.toBytes n i).At a := by
    rw [mem_At_iff]; rintro ⟨j, hj, rfl⟩; rw [Int.toBytes_length] at hj; exact hx (by have := w j hj; simpa [BitVec.toNat_add] using this)
  show (m.union _)[x]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none this, Option.none_or]
theorem mem_addresses {a : Nat} : a ∈ addresses ↔ a < 2 ^ 64 := by unfold addresses; exact List.mem_range
theorem view_get (real : Nat → UInt8) (cr3 : Nat) (x : BitVec 64) : (view real cr3)[x]? = match translate real cr3 x.toNat with | some g => if g.user then some (real g.place) else none | none => none := by
  have key : ∀ a u, (x, u) ∈ addresses.filterMap (fun a => match translate real cr3 a with | some g => if g.user then some (BitVec.ofNat 64 a, real g.place) else none | none => none) → a = x.toNat →
      (match translate real cr3 a with | some g => if g.user then some (real g.place) else none | none => none) = some u := by
    intro a u h e; subst e; obtain ⟨b, hb, k⟩ := List.mem_filterMap.1 h; rw [mem_addresses] at hb
    split at k <;> try cases k
    split at k <;> cases k
    rename_i g t q; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, t, if_pos q]
  generalize e : (match translate real cr3 x.toNat with | some g => if g.user then some (real g.place) else none | none => none) = o
  unfold view
  cases o with
  | some u =>
    refine Std.ExtHashMap.getElem?_ofList_of_mem (k := x) (by simp) ?_ ?_
    · have q : addresses.Pairwise (· < ·) := by unfold addresses; exact List.pairwise_lt_range
      refine (q.imp_of_mem (S := fun a b => a < b ∧ b < 2 ^ 64) fun _ hb k => ⟨k, mem_addresses.1 hb⟩).filterMap _ fun a b ⟨l, m⟩ u hu v hv => ?_
      split at hu <;> try cases hu
      split at hu <;> cases hu
      split at hv <;> try cases hv
      split at hv <;> cases hv
      rw [beq_eq_false_iff_ne]; intro e; have e := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt (Nat.lt_trans l m)] at e; omega
    · refine List.mem_filterMap.2 ⟨x.toNat, mem_addresses.2 x.isLt, ?_⟩
      split at e <;> try cases e
      split at e <;> cases e
      rename_i g t q; simp only [t, if_pos q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | none =>
    refine Std.ExtHashMap.getElem?_ofList_of_contains_eq_false ?_
    rw [← Bool.not_eq_true, List.contains_iff_mem]; intro h; obtain ⟨⟨a, u⟩, k, q⟩ := List.mem_map.1 h; cases q
    rw [key _ u k rfl] at e; cases e
