/- Middle layer, byte arrays: `AStmt` (`Proven/ArrCode.lean`: 8 variables, byte loads/stores into named
blocks, `while`) to abstract operations, and its correctness from the interface laws only.

Variables `v_i` live in `avar i` (`r11 .. r14`, `r7 .. r10`), expression temporaries are `r0 .. r6`;
block `b` is region `R[b]`, its base address held in variable `bv[b]` (never assigned). -/
import Nano.Base.Compiler.Exp
import Nano.Base.Compiler.Mem

namespace Proven.Mach


namespace Machine
variable (M : Machine)



/-- the machine state represents `σ` -/
structure Rel (bv : List (Fin 8)) (R : List Region) (σ : AState) (s : M.S) : Prop where
  env : ∀ i, M.get s (avar i) = σ.env i
  hlen : σ.heap.length = R.length
  bvlen : bv.length = R.length
  base : ∀ b (hb : b < R.length), σ.env (bv.getD b 0) = BitVec.ofNat 64 R[b].base
  blen : ∀ b (hb : b < R.length), (σ.heap[b]?.getD []).length = R[b].len
  bytes : ∀ b (hb : b < R.length), bytes (M.mem s) R[b].base R[b].len = (σ.heap[b]?.getD []).map some

theorem Rel.regs {bv R σ} {s s' : M.S} (r : M.Rel bv R σ s) (hm : M.mem s' = M.mem s)
    (he : ∀ i, M.get s' (avar i) = M.get s (avar i)) : M.Rel bv R σ s' :=
  ⟨fun i => by rw [he, r.env], r.hlen, r.bvlen, r.base, r.blen, fun b hb => by rw [hm]; exact r.bytes b hb⟩






end Machine
end Proven.Mach
