/- **Whatever code runs in the box: only output and work change, and nothing outside the four areas matters.** For Kraken's model of x86-64 (AeneasVerif/kraken @ 120924f9, MIT; not copied, not changed).
   Kraken has one flat memory and lets every access pass. This is a layer around it: real memory, in which the page tables lie as bytes; before each instruction the program's memory is what `translate` (proofs/boxtables.lean)
   finds readable through those bytes; each access that Kraken asks for is looked up in them again, and if ring 3 may not do it the program is stopped; after the instruction the program's memory is written back to where the tables say.
   prove_kraken.sh puts this file behind nano/boxtables.lean and its proof. -/
noncomputable section
open Classical
/-- `h : some a = some y` or `h : none = some y` -/
macro "same " h:ident : tactic => `(tactic| first | (have h' := Option.some.inj $h; clear $h; subst h') | exact absurd $h (by simp only [reduceCtorEq, not_false_eq_true]))
/-- each term closes the next goal -/
macro "exacts " "[" ts:term,* "]" : tactic => do let ts := ts.getElems; `(tactic| ($[exact $ts]*))
inductive Way | read | write | exec
/-- ring 3 may do this at address `a`, by the tables that lie in real memory -/
def may (real : Nat → UInt8) (cr3 : Nat) (w : Way) (a : Nat) : Prop :=
  ∃ g, translate real cr3 a = some g ∧ g.user = true ∧ match w with | .read => True | .write => g.write = true | .exec => g.exec = true
/-- all addresses; never unfolded -/
@[irreducible] def addresses : List Nat := List.range (2 ^ 64)
/-- the program's memory: every address that it may read, with the byte that lies there -/
def view (real : Nat → UInt8) (cr3 : Nat) : DataMem :=
  .ofList (addresses.filterMap fun a => match translate real cr3 a with | some g => if g.user then some (BitVec.ofNat 64 a, real g.place) else none | none => none)
/-- real memory after an instruction that has left the program's memory as `d` -/
def back (real : Nat → UInt8) (cr3 : Nat) (d : DataMem) (at' : Nat) : UInt8 :=
  if h : ∃ b : UInt8, ∃ a < 2 ^ 64, ∃ g, translate real cr3 a = some g ∧ g.user = true ∧ g.place = at' ∧ d[BitVec.ofNat 64 a]? = some b then h.choose else real at'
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
/-- registers and flags (their `dmem` is not used and empty), the next instruction, real memory -/
structure Sys where (cpu : MachineData) (pc : Int64) (real : Nat → UInt8)
/-- the code: any function from what the program can read and the place of the instruction to an instruction of Kraken, its length and what its labels mean. A fixed list of instructions is one, and a decoder that reads the bytes, too -/
abbrev Fetch := DataMem → Int64 → Option (Labels × Instr × Int64)
def step (cr3 : Nat) (fetch : Fetch) (c : Choice) (s : Sys) : Option Sys :=
  match fetch (view s.real cr3) s.pc with
  | none => none
  | some (l, i, n) => (resolve (may s.real cr3) c (@Instr.interp l i { s.cpu with dmem := view s.real cr3 } ⟨s.pc, s.pc + n⟩ (fun t => .done ⟨t, s.pc + n⟩) (fun a t => .done ⟨t, a⟩)) 0).map fun t =>
      ⟨{ t.data with dmem := ∅ }, t.pc, back s.real cr3 t.data.dmem⟩
/-- n steps, or fewer if the program is stopped -/
def run (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) : Nat → Sys → Sys
  | 0, s => s
  | n + 1, s => match step cr3 fetch (c n) s with | some t => run cr3 fetch c n t | none => s

/-! ## an instruction of Kraken changes memory only where it has asked -/
def Near (d : DataMem) (W : Nat → Prop) (e : DataMem) : Prop := ∀ x : BitVec 64, ¬ W x.toNat → e[x]? = d[x]?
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
theorem store_near (d m : DataMem) (V : Nat → Prop) (a : BitVec 64) (n : Nat) (i : Int) (h : Near d V m) (w : ∀ j < n, V ((a.toNat + j) % 2 ^ 64)) : Near d V (Mem.storeInt m a n i) := by
  intro x hx; rw [← h x hx]
  have : x ∉ (Int.toBytes n i).At a := by
    rw [mem_At_iff]; rintro ⟨j, hj, rfl⟩; rw [Int.toBytes_length] at hj; exact hx (by have := w j hj; simpa [BitVec.toNat_add] using this)
  show (m.union _)[x]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none this, Option.none_or]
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

/-! ## what the program sees and what it leaves -/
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
theorem place_eq (p : Places) (a : Nat) (y : Page) (h : allowed p a = some y) (u : y.user = true) :
    (p.code ≤ y.place ∧ y.place < p.code + 2 * MiB ∧ y.write = false) ∨ (p.input ≤ y.place ∧ y.place < p.input + 2 * MiB ∧ y.write = false) ∨
    (p.output ≤ y.place ∧ y.place < p.output + 16 * MiB ∧ y.write = true) ∨ (p.work ≤ y.place ∧ y.place < p.work + p.pages * (2 * MiB) ∧ y.write = true) := by
  unfold allowed at h; repeat' split at h
  all_goals same h
  · exact .inl ⟨by simp only; omega, by simp only; omega, rfl⟩
  · exact .inr (.inl ⟨by simp only; omega, by simp only; omega, rfl⟩)
  · exact .inr (.inr (.inl ⟨by simp only; omega, by simp only; omega, rfl⟩))
  · exact .inr (.inr (.inr ⟨by simp only; omega, by simp only; omega, rfl⟩))
  · cases u
theorem place_inj (p : Places) (g : p.Good) (a b : Nat) (y z : Page) (h : allowed p a = some y) (k : allowed p b = some z) (u : y.user = true) (w : z.user = true) (e : y.place = z.place) : a = b := by
  obtain ⟨-, -, -, -, -, -, -⟩ := g.low; obtain ⟨-, -, i1⟩ := g.input; obtain ⟨-, -, o1, o2⟩ := g.output; obtain ⟨-, -, w1, w2, w3⟩ := g.work
  unfold Apart at *; unfold allowed at h k; repeat' split at h
  all_goals same h
  all_goals try cases u
  all_goals repeat' split at k
  all_goals same k
  all_goals try cases w
  all_goals simp only at e; omega
variable {p : Places} (hp : p.Small) (g : p.Good)
include hp g
theorem tables_same {r1 r2 : Nat → UInt8} (h1 : Loaded p r1) (h2 : Loaded p r2) : translate r1 p.tables = translate r2 p.tables := by
  funext a; by_cases h : a < 2 ^ 64
  · rw [box_tables p hp g r1 h1 a h, box_tables p hp g r2 h2 a h]
  · unfold translate; rw [if_neg (by omega), if_neg (by omega)]
/-- the four areas, and the two of them that may change -/
def Mine (p : Places) (q : Nat) : Prop := (p.code ≤ q ∧ q < p.code + 2 * MiB) ∨ (p.input ≤ q ∧ q < p.input + 2 * MiB) ∨ (p.output ≤ q ∧ q < p.output + 16 * MiB) ∨ (p.work ≤ q ∧ q < p.work + p.pages * (2 * MiB))
def Writable (p : Places) (q : Nat) : Prop := (p.output ≤ q ∧ q < p.output + 16 * MiB) ∨ (p.work ≤ q ∧ q < p.work + p.pages * (2 * MiB))
theorem step_safe {fetch : Fetch} {c : Choice} {s t : Sys} (hl : Loaded p s.real) (h : step p.tables fetch c s = some t) (q : Nat) (hq : ¬ Writable p q) : t.real q = s.real q := by
  unfold step at h; split at h; cases h
  rename_i l i n _; obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  have near := resolve_near _ _ _ _ _ _ _ (@instr_ok l i _ { s.cpu with dmem := view s.real p.tables } ⟨s.pc, s.pc + n⟩ (s.pc + n) rfl) (fun _ k => k.elim) hm
  show back _ _ _ q = _; unfold back; split
  · rename_i k; obtain ⟨a, ha, y, hy, u, rfl, hb⟩ := k.choose_spec
    have y' := hy; rw [box_tables p hp g _ hl a ha] at y'
    have : ¬ may s.real p.tables .write a := by
      rintro ⟨z, hz, -, w⟩; rw [hy] at hz; cases hz
      rcases place_eq p a y y' u with k | k | k | k
      · exact absurd w (by simp [k.2.2])
      · exact absurd w (by simp [k.2.2])
      · exact hq (.inl ⟨k.1, k.2.1⟩)
      · exact hq (.inr ⟨k.1, k.2.1⟩)
    have e := near (BitVec.ofNat 64 a) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha])
    rw [hb, view_get, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hy] at e; simp only [u, if_true] at e; exact Option.some.inj e
  · rfl
theorem step_loaded {fetch : Fetch} {c : Choice} {s t : Sys} (hl : Loaded p s.real) (h : step p.tables fetch c s = some t) : Loaded p t.real := fun k hk => by
  rw [step_safe hp g hl h _ ?_, hl k hk]
  obtain ⟨o, -⟩ := g.output; obtain ⟨w, -⟩ := g.work; unfold Apart at *; rintro (q | q) <;> omega
/-- **Whatever code runs, for as long as it likes: real memory outside output and work stays as it was.** For every fetch, start, choice of what Kraken leaves open and number of steps; so the tables, the supervisor's page, the code and the input, too. -/
theorem box_safe (fetch : Fetch) (c : Nat → Choice) (n : Nat) : ∀ s : Sys, Loaded p s.real → ∀ q, ¬ Writable p q → (run p.tables fetch c n s).real q = s.real q := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih => intro s hl q hq; rw [run]; split
                 · rename_i t h; rw [ih t (step_loaded hp g hl h) q hq, step_safe hp g hl h q hq]
                 · rfl
/-- two machines that the program cannot tell apart: the same registers and the same bytes in the four areas -/
structure Alike (p : Places) (s t : Sys) : Prop where (cpu : s.cpu = t.cpu) (pc : s.pc = t.pc) (real : ∀ q, Mine p q → s.real q = t.real q) (left : Loaded p s.real) (right : Loaded p t.real)
theorem step_alike {fetch : Fetch} {c : Choice} {s t : Sys} (h : Alike p s t) : (step p.tables fetch c s = none ∧ step p.tables fetch c t = none) ∨ ∃ s' t', step p.tables fetch c s = some s' ∧ step p.tables fetch c t = some t' ∧ Alike p s' t' := by
  have T := tables_same hp g h.left h.right
  have V : view s.real p.tables = view t.real p.tables := by
    refine Std.ExtHashMap.ext_getElem? fun x => ?_
    rw [view_get, view_get, T, box_tables p hp g _ h.right _ x.isLt]; split <;> try rfl
    rename_i y hy; split <;> try rfl
    rename_i u; rw [h.real y.place]; rcases place_eq p _ y hy u with k | k | k | k
    exacts [.inl ⟨k.1, k.2.1⟩, .inr (.inl ⟨k.1, k.2.1⟩), .inr (.inr (.inl ⟨k.1, k.2.1⟩)), .inr (.inr (.inr ⟨k.1, k.2.1⟩))]
  have M : may s.real p.tables = may t.real p.tables := by unfold may; rw [T]
  have B : ∀ d q, Mine p q → back s.real p.tables d q = back t.real p.tables d q := fun d q k => by unfold back; rw [T, h.real q k]
  cases f : fetch (view t.real p.tables) t.pc with
  | none => left; unfold step; rw [V, h.pc, f]; exact ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨l, i, n⟩ := x
    cases m : resolve (may t.real p.tables) c (@Instr.interp l i { t.cpu with dmem := view t.real p.tables } ⟨t.pc, t.pc + n⟩ (fun u => .done ⟨u, t.pc + n⟩) (fun a u => .done ⟨u, a⟩)) 0 with
    | none => left; unfold step; rw [V, M, h.cpu, h.pc, f]; dsimp only; rw [m]; exact ⟨rfl, rfl⟩
    | some m' =>
      have e0 : step p.tables fetch c s = some ⟨{ m'.data with dmem := ∅ }, m'.pc, back s.real p.tables m'.data.dmem⟩ := by unfold step; rw [V, M, h.cpu, h.pc, f]; dsimp only; rw [m]; rfl
      have e1 : step p.tables fetch c t = some ⟨{ m'.data with dmem := ∅ }, m'.pc, back t.real p.tables m'.data.dmem⟩ := by unfold step; rw [f]; dsimp only; rw [m]; rfl
      exact .inr ⟨_, _, e0, e1, rfl, rfl, B _, step_loaded hp g h.left e0, step_loaded hp g h.right e1⟩
/-- **Nothing outside the four areas can be noticed:** two machines that differ only there do the same in every step. -/
theorem box_blind (fetch : Fetch) (c : Nat → Choice) (n : Nat) : ∀ s t : Sys, Alike p s t → Alike p (run p.tables fetch c n s) (run p.tables fetch c n t) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => intro s t h; rw [run, run]; rcases step_alike (fetch := fetch) (c := c n) hp g h with ⟨a, b⟩ | ⟨s', t', a, b, k⟩ <;> rw [a, b]; exacts [h, ih _ _ k]
/-- and no byte that the program has written gets lost: it lies where the tables say -/
theorem back_keeps {real : Nat → UInt8} (hl : Loaded p real) (d : DataMem) (a : Nat) (ha : a < 2 ^ 64) (y : Page) (h : translate real p.tables a = some y) (u : y.user = true) (b : UInt8) (hb : d[BitVec.ofNat 64 a]? = some b) :
    back real p.tables d y.place = b := by
  have k : ∃ b : UInt8, ∃ a < 2 ^ 64, ∃ g, translate real p.tables a = some g ∧ g.user = true ∧ g.place = y.place ∧ d[BitVec.ofNat 64 a]? = some b := ⟨b, a, ha, y, h, u, rfl, hb⟩
  unfold back; rw [dif_pos k]; obtain ⟨a', ha', y', h', u', e, hb'⟩ := k.choose_spec
  rw [box_tables p hp g _ hl _ ha'] at h'; rw [box_tables p hp g _ hl _ ha] at h; cases place_inj p g _ _ _ _ h' h u' u e; rw [hb] at hb'; exact (Option.some.inj hb').symm
omit hp g in
/-- Kraken's effects for `mov byte ptr [0x82000000], 7` at 0x80000000, if the box allows them -/
theorem poke (l : Labels) (c : Choice) (ok : Way → Nat → Prop) (s : MachineData) (i : Int) (pc : Int64) (hp : pc = 0x80000000) (h1 : ∀ j < 8, ok .exec (0x80000000 + j)) (h2 : ok .write 0x82000000) (h : Mem.loadInt s.dmem (0x82000000 : BitVec 64) 1 = some i) :
    resolve ok c (@Instr.interp l (.regular .W64 .W8 (.mov (.mem { base := none, idx := none, disp := .int64 0x82000000 }) (.imm (.int64 7)))) s ⟨pc, pc + 8⟩ (fun t => .done ⟨t, pc + 8⟩) (fun a t => .done ⟨t, a⟩)) 0 =
      some ⟨{ s with dmem := Mem.storeInt s.dmem 0x82000000 1 7 }, pc + 8⟩ := by
  have ad : BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits (0 + 0 + Int64.toInt 0x82000000)) = 0x82000000 := by decide
  have seven : (BitVec.truncate Width.W8.bits (Int64.toBitVec 7)).toInt = 7 := by decide
  have len : (pc + 8 - pc).toBitVec.toNat = 8 := by rw [hp]; decide
  have pcn : pc.toBitVec.toNat = 0x80000000 := by rw [hp]; decide
  have q0 : ((0x82000000 : BitVec 64).toFin.castSucc : AddressBound).val = 0x82000000 := by decide
  have q1 : (UInt64.ofNat Width.W8.bytes).toNat = 1 := by decide
  unfold Instr.interp; rw [resolve, if_pos (by intro j hj; rw [len] at hj; have := h1 j hj; rwa [pcn, Nat.mod_eq_of_lt (by omega)])]
  dsimp only [Operation.interp, Operand.interp, MachineData.set, AddrExpr.interp, ConstExpr.interp!]
  rw [ad]; unfold MachineData.store require_access; dsimp only
  rw [dif_pos (by rw [q0, q1]; decide), resolve, if_pos (by intro a h3 h4; dsimp only at h3 h4; rw [q0] at h3 h4; rw [q1] at h4; have e : a = 0x82000000 := by omega
                                                            rwa [e])]
  rw [show Width.W8.bytes = 1 from rfl, h]; dsimp only [resolve]; rw [seven]
/-- the model is not empty: `mov byte ptr [0x82000000], 7` at the beginning of the code is carried out, and the byte is at the beginning of the output area in real memory -/
theorem box_runs (c : Choice) (s : Sys) (hl : Loaded p s.real) (hc : s.pc = 0x80000000) :
    ∃ t, step p.tables (fun _ _ => some (⟨fun _ => none⟩, .regular .W64 .W8 (.mov (.mem { base := none, idx := none, disp := .int64 0x82000000 }) (.imm (.int64 7))), 8)) c s = some t ∧ t.real p.output = 7 := by
  have tr := fun a h => box_tables p hp g s.real hl a h
  have ex : ∀ j < 8, may s.real p.tables .exec (0x80000000 + j) := fun j hj => ⟨_, by rw [tr _ (by omega)]; unfold allowed; rw [if_pos (by omega)], by simp only, by simp only⟩
  have at0 : translate s.real p.tables 0x82000000 = some ⟨p.output, true, true, false⟩ := by rw [tr _ (by decide)]; unfold allowed; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.sub_self, Nat.add_zero]
  have sees : (view s.real p.tables)[2181038080#64]? = some (s.real p.output) := by rw [view_get, show (2181038080#64).toNat = 0x82000000 by decide, at0]; simp only [if_true]
  have load : Mem.loadInt (view s.real p.tables) (0x82000000 : BitVec 64) 1 = some (Int.ofBytes [s.real p.output]) := by
    unfold Mem.loadInt Mem.loadBytes; simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Std.ExtHashMap.get?_eq_getElem?, BitVec.ofNat_eq_ofNat, BitVec.add_zero, sees]; rfl
  refine ⟨_, by unfold step; dsimp only; rw [poke _ c _ { s.cpu with dmem := view s.real p.tables } _ s.pc hc ex ⟨_, at0, rfl, rfl⟩ load, Option.map_some], ?_⟩
  refine back_keeps hp g hl _ 0x82000000 (by decide) ⟨p.output, true, true, false⟩ at0 (by simp only) 7 ?_
  unfold Mem.storeInt Mem.storeBytes; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by decide)]
  rw [show (Int.toBytes 1 7)[(BitVec.ofNat 64 0x82000000 - 0x82000000).toNat]? = some 7 by decide, Option.some_or]
end
