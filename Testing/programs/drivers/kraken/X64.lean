/- **Whatever code runs in the box: only output and work change, and nothing outside the four areas matters.** For Kraken's model of x86-64 (AeneasVerif/kraken @ 120924f9, MIT; not copied, not changed).
   Kraken has one flat memory and lets every access pass. This is a layer around it: real memory, in which the page tables lie as bytes; before each instruction the program's memory is what `translate` (proofs/boxtables.lean)
   finds readable through those bytes; each access that Kraken asks for is looked up in them again, and if ring 3 may not do it the program is stopped; after the instruction the program's memory is written back to where the tables say.
   prove_kraken.sh puts this file behind nano/boxtables.lean and its proof. -/
abbrev Room := Places.Small
/-- ring 3 may do this at address `a`, by the tables that lie in real memory -/
def may (real : Nat → UInt8) (cr3 : Nat) (w : Way) (a : Nat) : Prop :=
  ∃ g, translate real cr3 a = some g ∧ g.user = true ∧ match w with | .read => True | .write => g.write = true | .exec => g.exec = true
/-- the values that Kraken leaves open: any -/
abbrev Choice := Nat → (α : Type) → [NondetSupportingType α] → α
/-- Kraken's effects, with every access looked up; `none`: stopped -/
def resolve (ok : Way → Nat → Prop) (c : Choice) : Effects → Nat → Option MachineState
  | .done a, _ => some a
  | @Effects.undefined α _ f, k => resolve ok c (f (c k α)) (k + 1)
  | .require_read_access s f, k => if ∀ a, s.lower.val ≤ a → a < s.upper.val → ok .read a then resolve ok c (f ()) k else none
  | .require_write_access s f, k => if ∀ a, s.lower.val ≤ a → a < s.upper.val → ok .write a then resolve ok c (f ()) k else none
  | .require_exec_access p f, k => if ∀ j < (p.upper - p.lower).toBitVec.toNat, ok .exec ((p.lower.toBitVec.toNat + j) % 2 ^ 64) then resolve ok c (f ()) k else none
  | .unimplemented _, _ | .gp_unaligned _ _, _ | .nonmem_load _ _ _ _, _ | .nonmem_store _ _ _ _, _ => none
/-! ## an instruction of Kraken changes memory only where it has asked -/
/-- at every end of this tree memory is `d` except in `W` and where the tree has asked to write -/
def Honest (d : DataMem) (W : Nat → Prop) : Effects → Prop
  | .done a => Near d W a.data.dmem
  | @Effects.undefined α _ f => ∀ v : α, Honest d W (f v)
  | .require_read_access _ f | .require_exec_access _ f => Honest d W (f ())
  | .require_write_access s f => Honest d (fun a => W a ∨ s.lower.val ≤ a ∧ a < s.upper.val) (f ())
  | .unimplemented _ | .gp_unaligned _ _ | .nonmem_load _ _ _ _ | .nonmem_store _ _ _ _ => True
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
section
variable {d : DataMem} {W : Nat → Prop} {s : MachineData}
theorem load_ok {a : BitVec 64} {w : Width} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.load a w f) := by
  refine ask_read _ _ _ _ _ ?_; split; exacts [k _ _ h, trivial]
theorem loadAvx_ok {a : BitVec 64} {w : AvxWidth} {f : w.type → MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.loadAvx a w f b) := by
  unfold MachineData.loadAvx; split; exact True.intro
  refine ask_read _ _ _ _ _ ?_; split; exacts [k _ _ h, trivial]
theorem store_ok {a : BitVec 64} {w : Width} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.store a v f) := by
  refine ask_write _ _ _ _ _ fun V l r => ?_; split
  · exact k _ _ (store_near d _ V a _ _ (fun x hx => h x fun q => hx (l _ q)) (by cases w <;> exact r))
  · trivial
theorem storeAvx_ok {a : BitVec 64} {w : AvxWidth} {v : w.type} {f : MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.storeAvx a v f b) := by
  unfold MachineData.storeAvx; split; exact True.intro
  refine ask_write _ _ _ _ _ fun V l r => ?_; split
  · exact k _ _ (store_near d _ V a _ _ (fun x hx => h x fun q => hx (l _ q)) (by cases w <;> exact r))
  · trivial
variable [Labels] [AddressSize] {p : Std.Rco Int64}
theorem rm_ok {w} {o : RegOrMem w} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f) := by
  cases o; exacts [k _ _ h, load_ok h k]
theorem operand_ok {w} {o : Operand w} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f) := by
  cases o; exacts [rm_ok h k, k _ _ h]
theorem rel_ok {o : RelRegOrMem} {f : BitVec 64 → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f) := by
  cases o; exacts [k _ _ h, k _ _ h, load_ok h k]
theorem avx_ok {w} {o : AvxRegOrMem w} {f : w.type → MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f b) := by
  cases o; exacts [k _ _ h, loadAvx_ok h k]
theorem set_ok {w} {o : Dst w} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.set o v p f) := by
  cases o; exacts [k _ _ h, store_ok h k]
theorem setAvx_ok {w} {o : AvxDst w} {v : w.type} {f : MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.setAvx o v p f b) := by
  cases o; exacts [k _ _ h, storeAvx_ok h k]
theorem setAvxLegacy_ok {w} {o : AvxDst w} {v : w.type} {f : MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.setAvxLegacy o v p f b) := by
  cases o; exacts [k _ _ h, storeAvx_ok h k]
omit [Labels] [AddressSize] in
theorem reg_ok {w} {o : Reg w} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f) := k _ _ h
omit [Labels] [AddressSize] in
theorem open_ok {α : Type} [NondetSupportingType α] {f : α → Effects} (h : ∀ v, Honest d W (f v)) : Honest d W (undefined f) := h
omit [Labels] in
theorem step_ok {r : Reg64} {n : Int} (h : Near d W s.dmem) : Near d W (s.stepString r n).dmem := h
omit [Labels] in
theorem rep_ok {g : MachineData → (MachineData → Effects) → Effects} {l : List Reg64} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t))
    (q : ∀ V t (f : MachineData → Effects), Near d V t.dmem → (∀ V t, Near d V t.dmem → Honest d V (f t)) → Honest d V (g t f)) : Honest d W (MachineData.repString g l s f) := by
  unfold MachineData.repString; dsimp only; split <;> rename_i e <;> clear e
  · intro b; refine k _ _ ?_; cases b; exact h
    generalize Reg64.rcx :: l = l; clear k q; rw [if_pos rfl]; induction l generalizing s with | nil => exact h | cons a l ih => exact ih (s := s.stepString a 0) h
  · generalize BitVec.toNat _ = n; induction n generalizing s W with
    | zero => exact k _ _ h
    | succ n ih => exact q _ _ _ h fun V t e => ih (s := t.stepString .rcx (-1)) e
/-- follows a tree of effects from its root -/
syntax "follow " term ", " term : tactic
macro_rules | `(tactic| follow $n, $j) => `(tactic| repeat' first
  | assumption
  | (with_reducible refine rep_ok ?_ $n fun _ _ _ _ q => ?_; all_goals follow q, q)
  | with_reducible refine load_ok ?_ fun _ _ _ => ?_ | with_reducible refine rm_ok ?_ fun _ _ _ => ?_ | with_reducible refine operand_ok ?_ fun _ _ _ => ?_ | with_reducible refine rel_ok ?_ fun _ _ _ => ?_ | with_reducible refine avx_ok ?_ fun _ _ _ => ?_
  | with_reducible refine store_ok ?_ fun _ _ _ => ?_ | with_reducible refine set_ok ?_ fun _ _ _ => ?_ | with_reducible refine setAvx_ok ?_ fun _ _ _ => ?_ | with_reducible refine setAvxLegacy_ok ?_ fun _ _ _ => ?_
  | with_reducible refine reg_ok ?_ fun _ _ _ => ?_ | with_reducible refine open_ok fun _ => ?_
  | with_reducible refine $n _ _ ?_ | with_reducible refine $j _ _ _ ?_
  | with_reducible refine fun (_ : _) => ?_ | split)
end
theorem operation_ok [Labels] [AddressSize] {d : DataMem} {W : Nat → Prop} {s : MachineData} {p : Std.Rco Int64} {w} (i : Operation w) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} (h : Near d W s.dmem)
    (hn : ∀ V t, Near d V t.dmem → Honest d V (next t)) (hj : ∀ a V t, Near d V t.dmem → Honest d V (jmp a t)) : Honest d W (i.interp p s next jmp) := by
  cases i
  all_goals (try cases ‹Option (Dst w)›); all_goals dsimp only [Operation.interp]
  all_goals follow hn, hj
theorem avxOperation_ok [Labels] [AddressSize] {d : DataMem} {W : Nat → Prop} {s : MachineData} {p : Std.Rco Int64} {w} (i : AvxOperation w) {next : MachineData → Effects} (h : Near d W s.dmem)
    (hn : ∀ V t, Near d V t.dmem → Honest d V (next t)) : Honest d W (i.interp p s next) := by
  cases i
  all_goals dsimp only [AvxOperation.interp]
  all_goals follow hn, hn
theorem instr_ok [Labels] (i : Instr) (d : DataMem) (s : MachineData) (p : Std.Rco Int64) (n : Int64) (h : s.dmem = d) : Honest d (fun _ => False) (i.interp s p (fun t => .done ⟨t, n⟩) (fun a t => .done ⟨t, a⟩)) := by
  have h : Near d (fun _ => False) s.dmem := fun x _ => by rw [h]
  cases i with
  | regular a o op => letI : AddressSize := ⟨a⟩; exact operation_ok op (next := fun t => .done ⟨t, n⟩) (jmp := fun a t => .done ⟨t, a⟩) h (fun _ _ k => k) fun _ _ _ k => k
  | avx a o op => letI : AddressSize := ⟨a⟩; exact avxOperation_ok op (next := fun t => .done ⟨t, n⟩) h fun _ _ k => k

