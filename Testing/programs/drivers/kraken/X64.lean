/- **Whatever code runs in the box: only output and work change, and nothing outside the four areas matters.** For Kraken's model of x86-64 (AeneasVerif/kraken @ 0ed346cb, MIT; not copied, not changed).
   Kraken has one flat memory and lets every access pass. This is a layer around it: real memory, in which the page tables lie as bytes; before each instruction the program's memory is what `translate` (proofs/boxtables.lean)
   finds readable through those bytes; each access that Kraken asks for is looked up in them again, and if ring 3 may not do it the program is stopped; after the instruction the program's memory is written back to where the tables say.
   prove_kraken.sh puts this file behind nano/boxtables.lean and its proof. -/
abbrev Room := Places.Small
/-- ring 3 may do this at address `a`, by the tables that lie in real memory -/
def may (real : Nat → UInt8) (cr3 : Nat) (w : Way) (a : Nat) : Prop :=
  ∃ g, translate real cr3 a = some g ∧ g.user = true ∧ match w with | .read => True | .write => g.write = true | .exec => g.exec = true
/-! ## an instruction of Kraken changes memory only where it has asked -/
section
variable {d : DataMem} {W : Nat → Prop} {s : MachineData}
theorem load_ok {a : BitVec 64} {w : Width} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.load a w f) := loadBytes_ok h fun _ _ e => k _ _ e
theorem loadAvx_ok {a : BitVec 64} {w : AvxWidth} {f : w.type → MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.loadAvx a w f b) := by
  unfold MachineData.loadAvx; split; exacts [True.intro, loadBytes_ok h fun _ _ e => k _ _ e]
theorem store_ok {a : BitVec 64} {w : Width} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.store a v f) := storeBytes_ok (bytes_small _ _ (by cases w <;> decide)) h k
theorem storeAvx_ok {a : BitVec 64} {w : AvxWidth} {v : w.type} {f : MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.storeAvx a v f b) := by
  unfold MachineData.storeAvx; split; exacts [True.intro, storeBytes_ok (bytes_small _ _ (by cases w <;> decide)) h k]
/-- an atomic exchange with memory -/
theorem rmw_ok {a : BitVec 64} {w : Width} {o : w.type → Option w.type} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V v t, Near d V t.dmem → Honest d V (f v t)) : Honest d W (s.rmw a w o f) := by
  refine ask_read _ _ _ _ _ (ask_write _ _ _ _ _ fun V l r => ?_); split
  · dsimp only; split
    · exact k _ _ _ (store_near d _ V a _ _ (fun x hx => h x fun q => hx (l _ q)) (by cases w <;> exact r))
    · exact k _ _ _ fun x hx => h x fun q => hx (l _ q)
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
theorem count_ok {o : AvxShiftCount} {f : Nat → MachineData → Effects} {b : Bool} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interp s p f b) := by
  cases o with
  | regOrMem r => exact avx_ok (o := r) h fun v t e => k (BitVec.toNat (v.take 64)) t e
  | imm8 v => exact k _ _ h
/-- a test of one bit, which may also write it; the bit may lie in a word next to the one that is named -/
theorem bit_ok {w} {o : RegOrMem w} {i : Operand w} {u : Option (w.type → w.type → w.type)} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.bitTest o i p u f) := by
  unfold MachineData.bitTest; refine operand_ok h fun b s h => ?_
  cases o with
  | reg r => dsimp only; split <;> exact fun _ => k _ _ h
  | mem a =>
    refine load_ok h fun v s h => ?_
    cases u
    · exact fun _ => k _ _ h
    · exact store_ok h fun V t e _ => k V _ e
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
  | assumption | exact True.intro
  | (with_reducible refine rep_ok ?_ $n fun _ _ _ _ q => ?_; all_goals follow q, q)
  | with_reducible refine loadBytes_ok ?_ fun _ _ _ => ?_ | (with_reducible refine storeBytes_ok ?_ ?_ fun _ _ _ => ?_; (first | (rw [List.length_reverse]; exact bytes_small _ _ (by cases ‹Width› <;> decide)) | exact bytes_small _ _ (by first | decide | (cases ‹Width› <;> decide) | (cases ‹AvxWidth› <;> decide))))
  | with_reducible refine load_ok ?_ fun _ _ _ => ?_ | with_reducible refine rm_ok ?_ fun _ _ _ => ?_ | with_reducible refine operand_ok ?_ fun _ _ _ => ?_ | with_reducible refine rel_ok ?_ fun _ _ _ => ?_ | with_reducible refine avx_ok ?_ fun _ _ _ => ?_
  | with_reducible refine store_ok ?_ fun _ _ _ => ?_ | with_reducible refine set_ok ?_ fun _ _ _ => ?_ | with_reducible refine setAvx_ok ?_ fun _ _ _ => ?_ | with_reducible refine setAvxLegacy_ok ?_ fun _ _ _ => ?_
  | with_reducible refine bit_ok ?_ fun _ _ _ => ?_ | with_reducible refine count_ok ?_ fun _ _ _ => ?_
  | with_reducible refine rmw_ok ?_ fun _ _ _ _ => ?_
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

