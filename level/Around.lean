-- SPDX-License-Identifier: GPL-2.0-only
import Any
/-! # An instruction of Kraken does not notice memory that it is not given
Kraken stops an instruction (`nonmem_load`, `nonmem_store`) that touches an address which its memory does not have. So if it goes on with a small memory, it does the same with any larger one, and leaves all that was not in the small one as it is. That is `instr_both`, for every instruction that Kraken knows. The proof follows an instruction from ask to ask, twice at once, in the way of nano's `instr_ok` (Honest, `follow`). -/
set_option autoImplicit false
namespace Level
open Box.X64 (Way Choice resolve)
/-- a small memory `d` and a large one `e`: where the small one has a byte, the large one has the same; elsewhere it has what `F` has. And the small one still has all addresses `K` -/
structure Twin (K : BitVec 64 → Prop) (F d e : DataMem) : Prop where
  same : ∀ (x : BitVec 64), e[x]? = (d[x]?).or F[x]?
  keys : ∀ (x : BitVec 64), K x → (d[x]?).isSome = true
/-- two trees of effects, of the same instruction in the small memory and in the large one: they ask the same, and end with the same registers; where the small one is stuck, nothing is said -/
inductive Both (K : BitVec 64 → Prop) (F : DataMem) : Effects → Effects → Prop
  | done {t : MachineData} {e : DataMem} {pc : Int64} : Twin K F t.dmem e → Both K F (.done ⟨t, pc⟩) (.done ⟨{ t with dmem := e }, pc⟩)
  | undefined {α : Type} [NondetSupportingType α] {f g : α → Effects} : (∀ (x : α), Both K F (f x) (g x)) → Both K F (.undefined f) (.undefined g)
  | read {s : Std.Rco AddressBound} {f g : Unit → Effects} : Both K F (f ()) (g ()) → Both K F (.require_read_access s f) (.require_read_access s g)
  | write {s : Std.Rco AddressBound} {f g : Unit → Effects} : Both K F (f ()) (g ()) → Both K F (.require_write_access s f) (.require_write_access s g)
  | exec {s : Std.Rco Int64} {f g : Unit → Effects} : Both K F (f ()) (g ()) → Both K F (.require_exec_access s f) (.require_exec_access s g)
  | not_known {m : String} {e : Effects} : Both K F (.unimplemented m) e
  | not_aligned {a : BitVec 64} {w : Nat} {e : Effects} : Both K F (.gp_unaligned a w) e
  | no_load {d : DataMem} {a : BitVec 64} {w : Width} {f : w.type → DataMem → Effects} {e : Effects} : Both K F (.nonmem_load d a w f) e
  | no_store {d : DataMem} {a : BitVec 64} {w : Width} {b : w.type} {f : DataMem → Effects} {e : Effects} : Both K F (.nonmem_store d a b f) e
/-- if the small one comes to an end, so does the large one, at the same -/
theorem resolve_both {K : BitVec 64 → Prop} {F : DataMem} {ok ok' : Way → Nat → Prop} (le : ∀ (w : Way) (a : Nat), ok w a → ok' w a) {c : Choice} {a b : Effects} (h : Both K F a b) : ∀ {k : Nat} {t : MachineState}, resolve ok c a k = some t →
    ∃ (e : DataMem), (resolve ok' c b k = some ⟨{ t.data with dmem := e }, t.pc⟩) ∧ (Twin K F t.data.dmem e) := by
  induction h with
  | done h => intro k t r; cases r; exact ⟨_, rfl, h⟩
  | undefined _ ih => intro k t r; exact ih _ r
  | read _ ih | write _ ih | exec _ ih =>
    intro k t r; rw [resolve] at r; split at r
    · rename_i q; obtain ⟨e, h1, h2⟩ := ih r; refine ⟨e, ?_, h2⟩; rw [resolve, if_pos]; exact h1
      first | exact fun a x y => le _ _ (q a x y) | exact fun a x => le _ _ (q a x)
    · cases r
  | _ => intro k t r; cases r
/-! ## Memory -/
theorem loads {d e : DataMem} (h : ∀ (x : BitVec 64) (b : UInt8), d[x]? = some b → e[x]? = some b) {a : BitVec 64} {n : Nat} {i : Int} (l : Mem.loadInt d a n = some i) : Mem.loadInt e a n = some i := by
  unfold Mem.loadInt at *; obtain ⟨bs, l0, rfl⟩ := Option.map_eq_some_iff.1 l
  have key : ∀ (L : List Nat) (bs : List UInt8), (L.map fun i => d.get? (a + .ofNat _ i)).mapM id = some bs → (L.map fun i => e.get? (a + .ofNat _ i)).mapM id = some bs := fun L => by
    induction L with
    | nil => intro bs h; exact h
    | cons j L ih =>
      intro bs k; simp only [List.map_cons, List.mapM_cons, id, Option.bind_eq_bind, Option.bind_eq_some_iff] at k ⊢
      obtain ⟨b, h1, bs', h2, h3⟩ := k; exact ⟨b, h _ _ h1, bs', ih _ h2, h3⟩
  rw [show Mem.loadBytes e a n = some bs from key _ _ l0]; rfl
section
variable {K : BitVec 64 → Prop} {F : DataMem}
theorem Twin.sub {d e : DataMem} (h : Twin K F d e) (x : BitVec 64) (b : UInt8) (g : d[x]? = some b) : e[x]? = some b := by rw [h.same, g]; rfl
theorem Twin.store {d e : DataMem} (h : Twin K F d e) (a : BitVec 64) (n : Nat) (i : Int) : Twin K F (Mem.storeInt d a n i) (Mem.storeInt e a n i) := by
  have get : ∀ (m : DataMem) (x : BitVec 64), (Mem.storeInt m a n i)[x]? = (((Int.toBytes n i).At a)[x]?).or m[x]? := fun m x => by
    show (m.union _)[x]? = _; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  exact ⟨fun x => by rw [get, get, h.same, Option.or_assoc], fun x k => by rw [get, Option.isSome_or, h.keys x k, Bool.or_true]⟩
variable {s : MachineData} {D : DataMem}
theorem both_read {a : BitVec 64} {n : UInt64} {f g : Unit → Effects} (h : Both K F (f ()) (g ())) : Both K F (require_access require_read_access a n f) (require_access require_read_access a n g) := by
  unfold require_access; dsimp only; split; exacts [.read h, .read (.read h)]
theorem both_write {a : BitVec 64} {n : UInt64} {f g : Unit → Effects} (h : Both K F (f ()) (g ())) : Both K F (require_access require_write_access a n f) (require_access require_write_access a n g) := by
  unfold require_access; dsimp only; split; exacts [.write h, .write (.write h)]
theorem both_load {a : BitVec 64} {w : Width} {f g : w.type → MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (s.load a w f) (MachineData.load { s with dmem := D } a w g) := by
  refine both_read ?_; dsimp only; split
  · rename_i i e; rw [loads h.sub e]; exact k _ _ _ h
  · exact .no_load
theorem both_loadAvx {a : BitVec 64} {w : AvxWidth} {f g : w.type → MachineData → Effects} {b : Bool} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (s.loadAvx a w f b) (MachineData.loadAvx { s with dmem := D } a w g b) := by
  unfold MachineData.loadAvx; split; exact .not_aligned
  refine both_read ?_; dsimp only; split
  · rename_i i e; rw [loads h.sub e]; exact k _ _ _ h
  · exact .not_known
theorem both_store {a : BitVec 64} {w : Width} {v : w.type} {f g : MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (g { t with dmem := D })) : Both K F (s.store a v f) (MachineData.store { s with dmem := D } a v g) := by
  refine both_write ?_; dsimp only; split
  · rename_i i e; rw [loads h.sub e]; exact k _ _ (h.store _ _ _)
  · exact .no_store
theorem both_storeAvx {a : BitVec 64} {w : AvxWidth} {v : w.type} {f g : MachineData → Effects} {b : Bool} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (g { t with dmem := D })) : Both K F (s.storeAvx a v f b) (MachineData.storeAvx { s with dmem := D } a v g b) := by
  unfold MachineData.storeAvx; split; exact .not_aligned
  refine both_write ?_; dsimp only; split
  · rename_i i e; rw [loads h.sub e]; exact k _ _ (h.store _ _ _)
  · exact .not_known
variable [Labels] [AddressSize] {p : Std.Rco Int64}
theorem both_rm {w : Width} {o : RegOrMem w} {f g : w.type → MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (o.interp s p f) (o.interp { s with dmem := D } p g) := by
  cases o; exacts [k _ _ _ h, both_load h k]
theorem both_operand {w : Width} {o : Operand w} {f g : w.type → MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (o.interp s p f) (o.interp { s with dmem := D } p g) := by
  cases o; exacts [both_rm h k, k _ _ _ h]
theorem both_rel {o : RelRegOrMem} {f g : BitVec 64 → MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (v : BitVec 64) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (o.interp s p f) (o.interp { s with dmem := D } p g) := by
  cases o; exacts [k _ _ _ h, k _ _ _ h, both_load h k]
theorem both_avx {w : AvxWidth} {o : AvxRegOrMem w} {f g : w.type → MachineData → Effects} {b : Bool} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (o.interp s p f b) (o.interp { s with dmem := D } p g b) := by
  cases o; exacts [k _ _ _ h, both_loadAvx h k]
theorem both_set {w : Width} {o : Dst w} {v : w.type} {f g : MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (g { t with dmem := D })) : Both K F (s.set o v p f) (MachineData.set { s with dmem := D } o v p g) := by
  cases o; exacts [k (s.setReg _ v) _ h, both_store h k]
theorem both_setAvx {w : AvxWidth} {o : AvxDst w} {v : w.type} {f g : MachineData → Effects} {b : Bool} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (g { t with dmem := D })) : Both K F (s.setAvx o v p f b) (MachineData.setAvx { s with dmem := D } o v p g b) := by
  cases o; exacts [k (s.setAvxReg _ v) _ h, both_storeAvx h k]
theorem both_setAvxLegacy {w : AvxWidth} {o : AvxDst w} {v : w.type} {f g : MachineData → Effects} {b : Bool} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (g { t with dmem := D })) : Both K F (s.setAvxLegacy o v p f b) (MachineData.setAvxLegacy { s with dmem := D } o v p g b) := by
  cases o; exacts [k (s.setAvxLegacyReg _ v) _ h, both_storeAvx h k]
omit [Labels] [AddressSize] in
theorem both_reg {w : Width} {o : Reg w} {f g : w.type → MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (v : w.type) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f v t) (g v { t with dmem := D })) : Both K F (o.interp s p f) (o.interp { s with dmem := D } p g) := k _ _ _ h
omit [Labels] in
theorem both_rep {g g' : MachineData → (MachineData → Effects) → Effects} {l : List Reg64} {f f' : MachineData → Effects} (h : Twin K F s.dmem D) (k : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (f' { t with dmem := D }))
    (q : ∀ (t : MachineData) (D : DataMem) (f f' : MachineData → Effects), Twin K F t.dmem D → (∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (f t) (f' { t with dmem := D })) → Both K F (g t f) (g' { t with dmem := D } f')) :
    Both K F (MachineData.repString g l s f) (MachineData.repString g' l { s with dmem := D } f') := by
  unfold MachineData.repString; dsimp only; split
  · refine .undefined fun b => ?_; cases b
    · exact k _ _ h
    · simp only [if_true]; have : ∀ (l : List Reg64) (s : MachineData), Twin K F s.dmem D → (Twin K F (l.foldl (fun s r => s.stepString r 0) s).dmem D) ∧ (l.foldl (fun s r => s.stepString r 0) { s with dmem := D } = { l.foldl (fun s r => s.stepString r 0) s with dmem := D }) := fun l => by
        induction l with
        | nil => exact fun s h => ⟨h, rfl⟩
        | cons r l ih => exact fun s h => ih (s.stepString r 0) h
      obtain ⟨h1, h2⟩ := this (Reg64.rcx :: l) s h; rw [h2]; exact k _ _ h1
  · rename_i e; clear e; generalize BitVec.toNat _ = n; induction n generalizing s D with
    | zero => exact k _ _ h
    | succ n ih => exact q _ _ _ _ h fun t D e => ih (s := t.stepString .rcx (-1)) e
omit [Labels] [AddressSize] in
theorem both_open {α : Type} {i : NondetSupportingType α} {f g : α → Effects} (h : ∀ (v : α), Both K F (f v) (g v)) : Both K F (@Effects.undefined α i f) (@Effects.undefined α i g) := .undefined h
/-- follows both trees from their roots -/
syntax "pursue " term ", " term : tactic
macro_rules | `(tactic| pursue $n, $j) => `(tactic| repeat' first
  | assumption
  | (with_reducible refine both_rep ?_ $n fun _ _ _ _ _ q => ?_; all_goals pursue q, q)
  | with_reducible refine both_load ?_ fun _ _ _ _ => ?_ | with_reducible refine both_rm ?_ fun _ _ _ _ => ?_ | with_reducible refine both_operand ?_ fun _ _ _ _ => ?_ | with_reducible refine both_rel ?_ fun _ _ _ _ => ?_ | with_reducible refine both_avx ?_ fun _ _ _ _ => ?_
  | with_reducible refine both_store ?_ fun _ _ _ => ?_ | with_reducible refine both_set ?_ fun _ _ _ => ?_ | with_reducible refine both_setAvx ?_ fun _ _ _ => ?_ | with_reducible refine both_setAvxLegacy ?_ fun _ _ _ => ?_
  | with_reducible refine both_reg ?_ fun _ _ _ _ => ?_ | with_reducible refine both_open fun _ => ?_
  | with_reducible exact .not_known
  | with_reducible refine $n _ _ ?_ | with_reducible refine $j _ _ _ ?_
  | with_reducible refine fun (_ : _) => ?_ | split)
end
theorem operation_both [Labels] [AddressSize] {K : BitVec 64 → Prop} {F D : DataMem} {s : MachineData} {p : Std.Rco Int64} {w : Width} (i : Operation w) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} (h : Twin K F s.dmem D)
    (hn : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (next t) (next { t with dmem := D })) (hj : ∀ (a : Int64) (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (jmp a t) (jmp a { t with dmem := D })) :
    Both K F (i.interp p s next jmp) (i.interp p { s with dmem := D } next jmp) := by
  cases i
  all_goals (try cases ‹Option (Dst w)›); all_goals (try cases ‹ShiftCountExpr›); all_goals dsimp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, MachineData.setReg, MachineData.stringPtr, MachineData.stepString]
  all_goals pursue hn, hj
theorem avxOperation_both [Labels] [AddressSize] {K : BitVec 64 → Prop} {F D : DataMem} {s : MachineData} {p : Std.Rco Int64} {w : AvxWidth} (i : AvxOperation w) {next : MachineData → Effects} (h : Twin K F s.dmem D)
    (hn : ∀ (t : MachineData) (D : DataMem), Twin K F t.dmem D → Both K F (next t) (next { t with dmem := D })) : Both K F (i.interp p s next) (i.interp p { s with dmem := D } next) := by
  cases i
  all_goals dsimp only [AvxOperation.interp, MachineData.setReg, MachineData.setAvxReg, MachineData.setAvxLegacyReg]
  all_goals pursue hn, hn
/-- **every instruction that Kraken knows** -/
theorem instr_both [Labels] (i : Instr) {K : BitVec 64 → Prop} {F D : DataMem} {s : MachineData} (p : Std.Rco Int64) (n : Int64) (h : Twin K F s.dmem D) :
    Both K F (i.interp s p (fun t => .done ⟨t, n⟩) (fun a t => .done ⟨t, a⟩)) (i.interp { s with dmem := D } p (fun t => .done ⟨t, n⟩) (fun a t => .done ⟨t, a⟩)) := by
  cases i with
  | regular a o op => letI : AddressSize := ⟨a⟩; exact .exec (operation_both op (next := fun t => .done ⟨t, n⟩) (jmp := fun a t => .done ⟨t, a⟩) h (fun _ _ k => .done k) fun _ _ _ k => .done k)
  | avx a o op => letI : AddressSize := ⟨a⟩; exact .exec (avxOperation_both op (next := fun t => .done ⟨t, n⟩) h fun _ _ k => .done k)
end Level
