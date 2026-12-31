/- `sfence.vma x0, x0` empties the TLB, whatever is in it. -/
import Restricted.WayOps
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

abbrev Tlb := RegisterType Register.tlb

def withTlb (u : St) (w : Tlb) : St := { u with regs := u.regs.insert .tlb w }

theorem read_tlb (u : St) (w : Tlb) : readReg .tlb (withTlb u w) = .ok w (withTlb u w) := by
  have : (withTlb u w).regs.get? .tlb = some w := by
    simp [withTlb, Std.ExtDHashMap.get?_insert]
  simp only [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, this]
  rfl

theorem write_tlb (u : St) (w x : Tlb) :
    writeReg .tlb x (withTlb u w) = .ok () (withTlb u x) := by
  have : (u.regs.insert .tlb w).insert .tlb x = u.regs.insert .tlb x := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases h : Register.tlb = k
    · subst h; simp
    · simp [Std.ExtDHashMap.get?_insert, h]
  change EStateM.Result.ok () { u with regs := (u.regs.insert .tlb w).insert .tlb x } = _
  rw [this]; rfl

theorem run_bind {α β} {x : SailM α} {g : α → SailM β} {s t : St} {a : α} {r}
    (h : x s = .ok a t) (k : g a t = r) : (x >>= g) s = r := by
  change EStateM.bind x g s = r
  unfold EStateM.bind
  rw [h]; exact k

/-- A loop over 0..63 whose `i`th turn empties entry `i` empties the TLB. -/
theorem loop_flush (u : St) (v : Tlb) (r : IntRange) (h0 : r.start = 0) (h1 : r.step = 1)
    (h2 : r.stop = 63) (f : Int → Unit → SailM (ForInStep Unit))
    (turn : ∀ (i : Int) (w : Tlb), 0 ≤ i → i ≤ 63 →
      f i () (withTlb u w) = .ok (.yield ()) (withTlb u (w.set! i.toNat none))) :
    (forIn r () f : SailM Unit) (withTlb u v) =
      .ok () (withTlb u (Vector.replicate _ none)) := by
  change IntRange.forIn' r () (fun i _ b => f i b) (withTlb u v) = _
  unfold IntRange.forIn'
  have key : ∀ (b : Unit) (i : Int) (hs : (i - r.start) % r.step = 0) (w : Tlb), 0 ≤ i → i ≤ 64 →
      (∀ (j : Nat) (hj : j < 64), j < i.toNat → w[j] = none) →
      IntRange.forIn'.loop r (fun i _ b => f i b) b i hs (withTlb u w) =
        .ok () (withTlb u (Vector.replicate _ none)) := by
    intro b i hs
    induction b, i, hs using IntRange.forIn'.loop.induct r with
    | case1 b i hs h ih =>
      intro w lo hi done
      have le : i ≤ 63 := by
        have : (if r.step > 0 then r.start ≤ i ∧ i ≤ r.stop else r.stop ≤ i ∧ i ≤ r.start) ∧
            (i - r.start) % r.step = 0 := h
        rw [h0, h1, h2, if_pos (by decide)] at this
        exact this.1.2
      rw [IntRange.forIn'.loop, dif_pos h]
      refine run_bind (turn i w lo le) ?_
      dsimp only
      refine ih () _ (by omega) (by omega) (fun j hj lt => ?_)
      rw [Vector.set!_eq_setIfInBounds, Vector.getElem_setIfInBounds]
      split
      · rfl
      · exact done j hj (by omega)
    | case2 b i hs h =>
      intro w lo hi done
      have out : ¬ i ≤ 63 := by
        intro c
        apply h
        show (if r.step > 0 then r.start ≤ i ∧ i ≤ r.stop else r.stop ≤ i ∧ i ≤ r.start) ∧
          (i - r.start) % r.step = 0
        rw [h0, h1, h2, if_pos (by decide)]
        exact ⟨⟨by omega, c⟩, by omega⟩
      have : w = Vector.replicate _ none := by
        ext1 j hj
        rw [Vector.getElem_replicate]
        exact done j hj (by omega)
      rw [IntRange.forIn'.loop, dif_neg h, this]
      rfl
  exact key _ _ _ v (by omega) (by omega) (fun j _ lt => by omega)

theorem flush_all (u : St) (v : Tlb) (h : u.regs.get? .tlb = some v) :
    flush_TLB none none u = .ok () (withTlb u (Vector.replicate _ none)) := by
  have start : u = withTlb u v := by
    have : u.regs.insert .tlb v = u.regs := by
      apply Std.ExtDHashMap.ext_get?
      intro k
      by_cases e : Register.tlb = k
      · subst e; simp [h]
      · simp [Std.ExtDHashMap.get?_insert, e]
    unfold withTlb; rw [this]
  conv => lhs; rw [start]
  unfold flush_TLB
  dsimp only
  refine run_bind (read_tlb u v) ?_
  simp only [pure_bind]
  refine run_bind (loop_flush u v _ rfl rfl (by simp [Vector.length]) _ (fun i w lo hi => ?turn)) ?rest
  case turn =>
    refine run_bind (read_tlb u w) ?_
    have n : i.toNat < 64 := by omega
    have at_ : w[i]! = w[i.toNat]! := by
      have : (i.toNat : Int) = i := by omega
      rfl
    cases e : w[i]! with
    | none =>
      have : w.set! i.toNat none = w := by
        ext1 j hj
        rw [Vector.set!_eq_setIfInBounds, Vector.getElem_setIfInBounds]
        split
        · rename_i q
          subst q
          rw [at_, getElem!_pos w i.toNat n] at e
          exact e.symm
        · rfl
      rw [this]; rfl
    | some entry =>
      have yes : flush_TLB_Entry entry none none = true := by rfl
      simp only [yes, if_true, bind_assoc, pure_bind]
      refine run_bind (read_tlb u w) ?_
      refine run_bind (write_tlb u w _) ?_
      rfl
  case rest => exact run_bind (read_tlb u _) rfl

theorem exec_sfence {u : St} {m} (h : Mach u m) (v : Tlb) (hv : u.regs.get? .tlb = some v) :
    execute (.Make_instruction_S (.SFENCE_VMA (reg 0#5, reg 0#5))) u =
      .ok (.Retire_Success ()) (withTlb u (Vector.replicate _ none)) := by
  have priv : readReg .cur_privilege u = .ok .Machine u := by
    simp only [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, h.priv]
    rfl
  have x0 : bne (reg 0#5) zreg = false := by rfl
  show execute_Make_instruction_S (.SFENCE_VMA (reg 0#5, reg 0#5)) u = _
  unfold execute_Make_instruction_S
  simp only [x0, Bool.false_eq_true, ite_false, pure_bind]
  refine run_bind (a := .ok RETIRE_SUCCESS) (t := withTlb u (Vector.replicate _ none)) ?_ rfl
  rw [@run_lift_bind Scope.all]
  refine run_bind priv ?_
  dsimp only
  rw [@run_lift_bind Scope.all]
  exact run_bind (flush_all u v hv) rfl

end Restricted
