/- A trip can be followed by another: what `box_trip` ends in is what `MStart` asks of the machine. -/
import Restricted.WayJoin
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted
open Proven (xval xset)

/-- What the caller does before it calls `down` again: it sets registers. -/
def setRegs (l : List (Fin 32)) (x : Fin 32 → BitVec 64) (u : St) : St :=
  l.foldl (fun u i => { u with regs := xset u.regs i (x i) }) u

theorem body_setRegs (x : Fin 32 → BitVec 64) (l : List (Fin 32)) :
    ∀ {u : St} {a : A}, Body u a →
      Body (setRegs l x u) { a with x := l.foldl (fun y i => upd y i (x i)) a.x } := by
  induction l with
  | nil => exact fun h => h
  | cons i l ih => exact fun h => ih (h.gpr i (x i))

theorem upd_all (x y : Fin 32 → BitVec 64) (x0 : x 0 = 0#64) (y0 : y 0 = 0#64) :
    (List.finRange 32).foldl (fun y i => upd y i (x i)) y = x := by
  have key : ∀ (l : List (Fin 32)) (y : Fin 32 → BitVec 64) (j),
      l.foldl (fun y i => upd y i (x i)) y j = if j ∈ l ∧ j ≠ 0 then x j else y j := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro y j
      rw [List.foldl_cons, ih]
      unfold upd
      by_cases h : j = i
      · subst h; by_cases z : j = 0 <;> simp [z]
      · simp [h]
  funext j
  rw [key]
  by_cases z : j = 0
  · subst z; simp [x0, y0]
  · simp [z, List.mem_finRange]

theorem body_pc {u : St} {a : A} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .PC v } { a with pc := v } := by
  have h : Body u { a with pc := v } := A.pc_body h
  write1 Register.PC

/-- The state `z` after a trip, with the caller's registers `x`, memory `m` and `pc = down`. -/
def called (z : St) (x : Fin 32 → BitVec 64) (B : Nat) (m : Bytes) : St :=
  let u := setRegs (List.finRange 32) x { z with mem := m }
  { u with regs := u.regs.insert .PC (BitVec.ofNat 64 B) }

theorem mpp_cli (m : BitVec 64) :
    _get_Mstatus_MPP (m &&& 18446744073709551607#64) = _get_Mstatus_MPP m := by
  unfold _get_Mstatus_MPP Sail.BitVec.extractLsb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']

/-- After a trip, every condition of `MStart` that concerns the machine holds again. What is left to
the caller: the values of its registers, its memory, and jumping to `down`. -/
theorem next_trip {z : St} {a' : A} (r : Rep z a') (off : ∀ i < 64, a'.cfg[i]! = 0#8)
    (mpp : _get_Mstatus_MPP a'.m ≠ 2#2) {B : Nat} {P lo hi pc0 : BitVec 64}
    {v x : Fin 32 → BitVec 64} {m : Bytes} (x0 : x 0 = 0#64) (base : Base B) (code : CodeAt m B)
    (area : Area (lo >>> 2) (hi >>> 2) B P) (a0 : x 10 = P) (a1 : x 11 = lo) (a2 : x 12 = hi)
    (lo4 : lo.toNat % 4 = 0) (hi4 : hi.toNat % 4 = 0) (lt : lo.toNat < hi.toNat)
    (hi32 : hi.toNat < 0x100000000)
    (codeOut : B + 4 * boxCode.length ≤ lo.toNat ∨ hi.toNat ≤ B)
    (word : Word m P.toNat pc0) (pc04 : pc0.toNat % 4 = 0)
    (words : ∀ i : Fin 32, 1 ≤ i.val → i.val < 32 →
      Word m (P + BitVec.ofNat 64 (8 * i.val)).toNat (v i))
    (v0 : v 0 = 0#64) (clint : Clear lo.toNat hi.toNat 0x2000000 0xC0000)
    (sig : Clear lo.toNat hi.toNat 0xC000000 0x20) :
    MStart (called z x B m) { a' with pc := BitVec.ofNat 64 B, x := x, mem := m }
      B P lo hi pc0 v := by
  have body : Body (called z x B m) { a' with pc := BitVec.ofNat 64 B, x := x, mem := m } := by
    have h := body_setRegs x (List.finRange 32) (r.1.store m)
    rw [upd_all x _ x0 (by have := r.1.x 0; simpa [xval] using this.symm)] at h
    exact body_pc h _
  have rep : Rep (called z x B m) { a' with pc := BitVec.ofNat 64 B, x := x, mem := m } :=
    ⟨body, by unfold called; simp [Std.ExtDHashMap.get?_insert]⟩
  refine ⟨rep, base, code, rfl, area, a0, a1, a2, lo4, hi4, lt, hi32, codeOut, off, ?_, word, pc04,
    words, v0, clint, sig, fun b h => ?_⟩
  · rw [mpp_cli]; exact mpp
  · rw [body.mach.htif] at h; cases h

end Restricted
