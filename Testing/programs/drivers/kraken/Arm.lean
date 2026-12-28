/- The box around Kraken's model of AArch64 (AeneasVerif/kraken @ 120924f9): as X64.lean, but only `load` and `store` touch memory. Between Memory.lean and Run.lean. -/
/-- EL0 may do this at address `a`. It may execute wherever UXN is 0, also where it may not read -/
def may (real : Nat → UInt8) (cr3 : Nat) (w : Way) (a : Nat) : Prop :=
  ∃ g, translate real cr3 a = some g ∧ match w with | .read => g.user = true | .write => g.user = true ∧ g.write = true | .exec => g.exec = true
/-- the values that Kraken leaves open: any -/
abbrev Choice := Nat → (α : Type) → [NondetSupportingType α] → α
/-- Kraken's effects, with every access looked up; `none`: stopped -/
def resolve (ok : Way → Nat → Prop) (c : Choice) : Effects → Nat → Option MachineState
  | .done a, _ => some a
  | @Effects.undefined α _ f, k => resolve ok c (f (c k α)) (k + 1)
  | .require_read_access a w f, k => if ∀ j < w.bytes, ok .read ((a.toNat + j) % 2 ^ 64) then resolve ok c (f ()) k else none
  | .require_write_access a w f, k => if ∀ j < w.bytes, ok .write ((a.toNat + j) % 2 ^ 64) then resolve ok c (f ()) k else none
  | .require_exec_access p f, k => if ∀ j < (p.upper - p.lower).toBitVec.toNat, ok .exec ((p.lower.toBitVec.toNat + j) % 2 ^ 64) then resolve ok c (f ()) k else none
  | .unimplemented _, _ | .unaligned_sp _, _ | .nonmem_load _ _ _ _, _ | .nonmem_store _ _ _ _, _ => none
/-- at every end of this tree memory is `d` except in `W` and where the tree has asked to write -/
def Honest (d : DataMem) (W : Nat → Prop) : Effects → Prop
  | .done a => Near d W a.data.dmem
  | @Effects.undefined α _ f => ∀ v : α, Honest d W (f v)
  | .require_read_access _ _ f | .require_exec_access _ f => Honest d W (f ())
  | .require_write_access a w f => Honest d (fun x => W x ∨ ∃ j < w.bytes, x = (a.toNat + j) % 2 ^ 64) (f ())
  | .unimplemented _ | .unaligned_sp _ | .nonmem_load _ _ _ _ | .nonmem_store _ _ _ _ => True
theorem resolve_near (ok : Way → Nat → Prop) (c : Choice) (d : DataMem) (e : Effects) : ∀ (k : Nat) (W : Nat → Prop) (t : MachineState), Honest d W e → (∀ a, W a → ok .write a) → resolve ok c e k = some t → Near d (ok .write) t.data.dmem := by
  induction e with
  | done a => intro k W t h w r; cases r; exact fun x hx => h x fun q => hx (w _ q)
  | undefined f ih => intro k W t h w r; exact ih _ _ W t (h _) w r
  | require_read_access _ _ f ih | require_exec_access _ f ih => intro k W t h w r; rw [resolve] at r; split at r; exacts [ih () k W t h w r, nomatch r]
  | require_write_access a b f ih => intro k W t h w r; rw [resolve] at r; split at r; exacts [ih () k _ t h (fun x q => q.elim (w x) fun ⟨j, hj, e⟩ => by rename_i v _; rw [e]; exact v j hj) r, nomatch r]
  | _ => intro k W t h w r; cases r
section
variable {d : DataMem} {W : Nat → Prop} {s : MachineData}
theorem load_ok {a : BitVec 64} {w : MemWidth} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.load a w f) := by
  unfold MachineData.load Honest; split; exacts [k _ _ h, trivial]
theorem store_ok {a : BitVec 64} {w : MemWidth} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.store a v f) := by
  unfold MachineData.store Honest; split
  · exact k _ _ (store_near d _ _ a _ _ (fun x hx => h x fun q => hx (.inl q)) fun j hj => .inr ⟨j, hj, rfl⟩)
  · trivial
variable [Labels] {p : Std.Rco Int64}
theorem eval_same (o : AddrExpr) : (o.eval s p).2.dmem = s.dmem := by
  unfold AddrExpr.eval; dsimp only; repeat' split
  all_goals rfl
theorem eval_near {o : AddrExpr} {a : BitVec 64} {t : MachineData} (e : o.eval s p = (a, t)) (h : Near d W s.dmem) : Near d W t.dmem := by
  have q := eval_same (s := s) (p := p) o; rw [e] at q; rw [show t.dmem = s.dmem from q]; exact h
omit [Labels] in
theorem sp_ok {o : AddrExpr} {f : Unit → Effects} (h : Honest d W (f ())) : Honest d W (o.checkSPAlignment s f) := by
  unfold AddrExpr.checkSPAlignment; repeat' split
  all_goals first | exact h | exact True.intro
omit [Labels] in
theorem spu_ok {o : UnscaledAddrExpr} {f : Unit → Effects} (h : Honest d W (f ())) : Honest d W (o.checkSPAlignment s f) := by
  unfold UnscaledAddrExpr.checkSPAlignment; repeat' split
  all_goals first | exact h | exact True.intro
theorem addr_load_ok {w : MemWidth} {o : AddrExpr} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interpLoad s p f) := by
  unfold AddrExpr.interpLoad; refine sp_ok ?_; cases e : o.eval s p; exact load_ok (eval_near e h) k
theorem addr_store_ok {w : MemWidth} {o : AddrExpr} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (o.interpStore s p v f) := by
  unfold AddrExpr.interpStore; refine sp_ok ?_; cases e : o.eval s p; exact store_ok (eval_near e h) k
theorem un_load_ok {w : MemWidth} {o : UnscaledAddrExpr} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interpLoad s p f) := spu_ok (load_ok h k)
theorem un_store_ok {w : MemWidth} {o : UnscaledAddrExpr} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (o.interpStore s p v f) := spu_ok (store_ok h k)
theorem lit_load_ok {w : MemWidth} {o : AddrOrLit} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (o.interpLoad s p f) := by
  cases o with
  | addr a => exact addr_load_ok h k
  | lit l => cases l; exacts [load_ok h k, k _ _ h]
end
/-- follows a tree of effects from its root -/
macro "follow " n:term ", " j:term : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible refine load_ok ?_ fun _ _ _ => ?_ | with_reducible refine store_ok ?_ fun _ _ _ => ?_ | with_reducible refine sp_ok ?_
  | with_reducible refine addr_load_ok ?_ fun _ _ _ => ?_ | with_reducible refine un_load_ok ?_ fun _ _ _ => ?_ | with_reducible refine lit_load_ok ?_ fun _ _ _ => ?_
  | with_reducible refine addr_store_ok ?_ fun _ _ _ => ?_ | with_reducible refine un_store_ok ?_ fun _ _ _ => ?_
  | with_reducible refine $n _ _ ?_ | with_reducible refine $j _ _ _ ?_
  | exact eval_near rfl (by assumption) | split)
theorem operation_ok [Labels] {d : DataMem} {W : Nat → Prop} {s : MachineData} {p : Std.Rco Int64} {w} (i : Operation w) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} (h : Near d W s.dmem)
    (hn : ∀ V t, Near d V t.dmem → Honest d V (next t)) (hj : ∀ a V t, Near d V t.dmem → Honest d V (jmp a t)) : Honest d W (i.interp p s next jmp) := by
  cases i
  all_goals dsimp only [Operation.interp, MachineData.setRegOrZr, MachineData.setRegOrSp]
  all_goals follow hn, hj
theorem instr_ok [Labels] (i : Instr) (d : DataMem) (s : MachineData) (p : Std.Rco Int64) (n : Int64) (h : s.dmem = d) : Honest d (fun _ => False) (i.interp s p (fun t => .done ⟨t, n⟩) (fun a t => .done ⟨t, a⟩)) := by
  have h : Near d (fun _ => False) s.dmem := fun x _ => by rw [h]
  exact operation_ok i.operation (next := fun t => .done ⟨t, n⟩) (jmp := fun a t => .done ⟨t, a⟩) h (fun _ _ k => k) fun _ _ _ k => k
