/- The box around Kraken's model of AArch64 (AeneasVerif/kraken @ 0ed346cb): as X64.lean, but only `load` and `store` touch memory. Between Memory.lean and Run.lean. -/
/-- EL0 may do this at address `a`. It may execute wherever UXN is 0, also where it may not read -/
def may (real : Nat → UInt8) (cr3 : Nat) (w : Way) (a : Nat) : Prop :=
  ∃ g, translate real cr3 a = some g ∧ match w with | .read => g.user = true | .write => g.user = true ∧ g.write = true | .exec => g.exec = true
section
variable {d : DataMem} {W : Nat → Prop} {s : MachineData}
theorem load_ok {a : BitVec 64} {w : MemWidth} {f : w.type → MachineData → Effects} (h : Near d W s.dmem) (k : ∀ v t, Near d W t.dmem → Honest d W (f v t)) : Honest d W (s.load a w f) := loadBytes_ok h fun _ _ e => k _ _ e
theorem store_ok {a : BitVec 64} {w : MemWidth} {v : w.type} {f : MachineData → Effects} (h : Near d W s.dmem) (k : ∀ V t, Near d V t.dmem → Honest d V (f t)) : Honest d W (s.store a v f) := storeBytes_ok (bytes_small _ _ (by cases w <;> decide)) h k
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
