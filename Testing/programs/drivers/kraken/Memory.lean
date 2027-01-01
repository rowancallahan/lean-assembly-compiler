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
theorem storeBytes_near (d m : DataMem) (V : Nat → Prop) (a : BitVec 64) (bs : List UInt8) (h : Near d V m) (w : ∀ j < bs.length, V ((a.toNat + j) % 2 ^ 64)) : Near d V (Mem.storeBytes m a bs) := by
  intro x hx; rw [← h x hx]
  have : x ∉ bs.At a := by
    rw [mem_At_iff]; rintro ⟨j, hj, rfl⟩; exact hx (by have := w j hj; simpa [BitVec.toNat_add] using this)
  show (m.union _)[x]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none this, Option.none_or]
theorem store_near (d m : DataMem) (V : Nat → Prop) (a : BitVec 64) (n : Nat) (i : Int) (h : Near d V m) (w : ∀ j < n, V ((a.toNat + j) % 2 ^ 64)) : Near d V (Mem.storeInt m a n i) :=
  storeBytes_near d m V a _ h (by rwa [Int.toBytes_length])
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
/-! ## Kraken's effects, the same for both processors -/
/-- the values that Kraken leaves open: any -/
abbrev Choice := Nat → (α : Type) → [NondetSupportingType α] → α
/-- Kraken's effects, with every access looked up; `none`: stopped -/
def resolve (ok : Way → Nat → Prop) (c : Choice) : Effects → Nat → Option MachineState
  | .done a, _ => some a
  | @Kraken.Effects.undefined _ α _ f, k => resolve ok c (f (c k α)) (k + 1)
  | .require_read_access s f, k => if ∀ a, s.lower.val ≤ a → a < s.upper.val → ok .read a then resolve ok c (f ()) k else none
  | .require_write_access s f, k => if ∀ a, s.lower.val ≤ a → a < s.upper.val → ok .write a then resolve ok c (f ()) k else none
  | .require_exec_access p f, k => if ∀ j < (p.upper - p.lower).toBitVec.toNat, ok .exec ((p.lower.toBitVec.toNat + j) % 2 ^ 64) then resolve ok c (f ()) k else none
  | .unimplemented _, _ | .gp_unaligned _ _, _ | .divide_error, _ | .unaligned_sp _, _ | .nonmem_load _ _ _ _, _ | .nonmem_store _ _ _ _, _ | .nonmem_rmw _ _ _ _ _, _ => none
/-- at every end of this tree memory is `d` except in `W` and where the tree has asked to write -/
def Honest (d : DataMem) (W : Nat → Prop) : Effects → Prop
  | .done a => Near d W a.data.dmem
  | @Kraken.Effects.undefined _ α _ f => ∀ v : α, Honest d W (f v)
  | .require_read_access _ f | .require_exec_access _ f => Honest d W (f ())
  | .require_write_access s f => Honest d (fun a => W a ∨ s.lower.val ≤ a ∧ a < s.upper.val) (f ())
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _ | .nonmem_load _ _ _ _ | .nonmem_store _ _ _ _ | .nonmem_rmw _ _ _ _ _ => True
theorem resolve_near (ok : Way → Nat → Prop) (c : Choice) (d : DataMem) (e : Effects) : ∀ (k : Nat) (W : Nat → Prop) (t : MachineState), Honest d W e → (∀ a, W a → ok .write a) → resolve ok c e k = some t → Near d (ok .write) t.data.dmem := by
  induction e with
  | done a => intro k W t h w r; cases r; exact fun x hx => h x fun q => hx (w _ q)
  | undefined f ih => intro k W t h w r; exact ih _ _ W t (h _) w r
  | require_read_access s f ih | require_exec_access s f ih => intro k W t h w r; rw [resolve] at r; split at r; exacts [ih () k W t h w r, nomatch r]
  | require_write_access s f ih => intro k W t h w r; rw [resolve] at r; split at r; exacts [ih () k _ t h (fun a q => q.elim (w a) fun q => by rename_i v _; exact v a q.1 q.2) r, nomatch r]
  | _ => intro k W t h w r; cases r
theorem ask_read (d : DataMem) (W : Nat → Prop) (a : BitVec 64) (n : UInt64) (f : Unit → Effects) (h : Honest d W (f ())) : Honest d W (require_access require_read_access a n f) := by
  unfold require_access; dsimp only; split <;> exact h
theorem ask_write (d : DataMem) (W : Nat → Prop) (a : BitVec 64) (n : UInt64) (f : Unit → Effects)
    (h : ∀ V : Nat → Prop, (∀ x, W x → V x) → (∀ j < n.toNat, V ((a.toNat + j) % 2 ^ 64)) → Honest d V (f ())) : Honest d W (require_access require_write_access a n f) := by
  have hn := n.toNat_lt; have ha := a.isLt
  unfold require_access; dsimp only; split <;> rename_i q <;> simp only [UInt64.size, Fin.val_castSucc, BitVec.toFin, BitVec.val_toFin] at q
  · refine h _ (fun x q => Or.inl q) fun j hj => Or.inr ?_
    simp only [Fin.val_castSucc, BitVec.val_toFin]; omega
  · refine h _ (fun x k => Or.inl (Or.inl k)) fun j hj => ?_
    simp only [UInt64.size, Fin.val_castSucc, BitVec.val_toFin, Fin.val_last, Fin.val_zero]
    by_cases k : a.toNat + j < 2 ^ 64
    · exact Or.inl (Or.inr (by omega))
    · exact Or.inr (by omega)
theorem bytes_small {n : Nat} (v : BitVec n) (k : Nat) (h : k < 2 ^ 64) : (v.toBytes k).length < 2 ^ 64 := by
  rw [show (v.toBytes k).length = k from Int.toBytes_length _ _]; exact h
theorem loadBytes_ok {d : DataMem} {W : Nat → Prop} {s : MachineData} {a : BitVec 64} {n : Nat} {f : List UInt8 → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.loadBytes a n f) := by
  refine ask_read _ _ _ _ _ ?_; split; exacts [k _ _ h, trivial]
theorem storeBytes_ok {d : DataMem} {W : Nat → Prop} {s : MachineData} {a : BitVec 64} {b : List UInt8} {f : MachineData → Effects} (n : b.length < 2 ^ 64) (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.storeBytes a b f) := by
  refine ask_write _ _ _ _ _ fun V l r => ?_; split
  · refine k _ _ (storeBytes_near d _ V a _ (fun x hx => h x fun q => hx (l _ q)) ?_)
    rwa [show (UInt64.ofNat b.length).toNat = b.length by simpa using n] at r
  · trivial
/-- one byte stored where the box allows it and the memory has a byte -/
theorem store_one (ok : Way → Nat → Prop) (c : Choice) (s : MachineData) (b : UInt8) (f : MachineData → Effects) (k : Nat) (i : Int) (w : ok .write 0x82000000) (h : Mem.loadInt s.dmem (0x82000000 : BitVec 64) 1 = some i) :
    resolve ok c (s.storeBytes 0x82000000 [b] f) k = resolve ok c (f { s with dmem := Mem.storeBytes s.dmem 0x82000000 [b] }) k := by
  have q0 : ((0x82000000 : BitVec 64).toFin.castSucc : AddressBound).val = 0x82000000 := by decide
  have q1 : (UInt64.ofNat [b].length).toNat = 1 := rfl
  obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 h
  unfold MachineData.storeBytes Kraken.Effects.storeBytes Kraken.require_access; dsimp only
  rw [dif_pos (by rw [q0, q1]; decide), resolve, if_pos (by intro a h3 h4; dsimp only at h3 h4; rw [q0] at h3 h4; rw [q1] at h4; have e : a = 0x82000000 := by omega
                                                            rwa [e]), show [b].length = 1 from rfl, hv]
theorem store_seven (m : DataMem) (a : BitVec 64) : Mem.storeInt m a 1 7 = Mem.storeBytes m a [7] := by
  unfold Mem.storeInt; rw [show Int.toBytes 1 7 = [7] by decide]
