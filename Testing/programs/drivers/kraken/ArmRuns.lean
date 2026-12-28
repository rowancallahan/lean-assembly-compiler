omit hp g in
/-- Kraken's effects for `strb w0, [x1]` at 0x80000000, x1 = 0x82000000, if the box allows them -/
theorem poke (l : Labels) (c : Choice) (ok : Way → Nat → Prop) (s : MachineData) (i : Int) (pc : Int64) (hp : pc = 0x80000000) (r1 : s.regs.X1 = 0x82000000) (r0 : s.regs.X0 = 7) (h1 : ∀ j < 4, ok .exec (0x80000000 + j)) (h2 : ok .write 0x82000000)
    (h : Mem.loadInt s.dmem (0x82000000 : BitVec 64) 1 = some i) :
    resolve ok c (@Instr.interp l ⟨.W32, .STRB (.low (.reg .X0) .W32) { base := .low (.reg .X1) .W64, off := .imm { imm := .int64 0, index := none } }⟩ s ⟨pc, pc + 4⟩ (fun t => .done ⟨t, pc + 4⟩) (fun a t => .done ⟨t, a⟩)) 0 =
      some ⟨{ s with dmem := Mem.storeInt s.dmem 0x82000000 1 7 }, pc + 4⟩ := by
  have len : (pc + 4 - pc).toBitVec.toNat = 4 := by rw [hp]; decide
  have pcn : pc.toBitVec.toNat = 0x80000000 := by rw [hp]; decide
  have a1 : s.regs.getRegOrSp (.low (.reg .X1) .W64) = (0x82000000 : BitVec 64) := by unfold Reg64s.getRegOrSp Reg64s.getRegOrSp64 Reg64s.getXReg; dsimp only [RegOrSp.base]; rw [r1]; decide
  have a0 : s.regs.getRegOrZr (.low (.reg .X0) .W32) = (7 : BitVec 32) := by unfold Reg64s.getRegOrZr Reg64s.getRegOrZr64 Reg64s.getXReg; dsimp only [RegOrZr.base]; rw [r0]; decide
  have ad : BitVec.ofInt 64 (BitVec.signed (0x82000000 : BitVec 64) + Int64.toInt 0) = 0x82000000 := by decide
  have seven : (BitVec.take (7 : BitVec 32) MemWidth.W8.bits).toInt = 7 := by decide
  unfold Instr.interp; rw [resolve, if_pos (by intro j hj; rw [len] at hj; have := h1 j hj; rwa [pcn, Nat.mod_eq_of_lt (by omega)])]
  dsimp only [Operation.interp, AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!]
  rw [a1, a0, ad]; unfold MachineData.store
  rw [resolve, if_pos (by intro j hj; have e : j = 0 := by { have : j < 1 := hj; omega }
                          rw [e]; exact h2)]
  rw [show MemWidth.W8.bytes = 1 from rfl, h]; dsimp only [resolve]; rw [seven]
/-- the model is not empty: `strb w0, [x1]` at the beginning of the code, with x1 = 0x82000000 and w0 = 7, is carried out, and the byte is at the beginning of the output area in real memory -/
theorem box_runs (c : Choice) (s : Sys) (hl : Loaded p s.real) (hc : s.pc = 0x80000000) (r1 : s.cpu.regs.X1 = 0x82000000) (r0 : s.cpu.regs.X0 = 7) :
    ∃ t, step p.tables (fun _ _ => some (⟨fun _ => none⟩, ⟨.W32, .STRB (.low (.reg .X0) .W32) { base := .low (.reg .X1) .W64, off := .imm { imm := .int64 0, index := none } }⟩, 4)) c s = some t ∧ t.real p.output = 7 := by
  have tr := fun a h => box_tables p hp g s.real hl a h
  have ex : ∀ j < 4, may s.real p.tables .exec (0x80000000 + j) := fun j hj => ⟨_, by rw [tr _ (by omega)]; unfold allowed; rw [if_pos (by omega)], by simp only⟩
  have at0 : translate s.real p.tables 0x82000000 = some ⟨p.output, true, true, false⟩ := by rw [tr _ (by decide)]; unfold allowed; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.sub_self, Nat.add_zero]
  have sees : (view s.real p.tables)[2181038080#64]? = some (s.real p.output) := by rw [view_get, show (2181038080#64).toNat = 0x82000000 by decide, at0]; simp only [if_true]
  have load : Mem.loadInt (view s.real p.tables) (0x82000000 : BitVec 64) 1 = some (Int.ofBytes [s.real p.output]) := by
    unfold Mem.loadInt Mem.loadBytes; simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Std.ExtHashMap.get?_eq_getElem?, BitVec.ofNat_eq_ofNat, BitVec.add_zero, sees]; rfl
  refine ⟨_, by unfold step; dsimp only; rw [poke _ c _ { s.cpu with dmem := view s.real p.tables } _ s.pc hc r1 r0 ex ⟨_, at0, rfl, rfl⟩ load, Option.map_some], ?_⟩
  refine back_keeps hp g hl _ 0x82000000 (by decide) ⟨p.output, true, true, false⟩ at0 (by simp only) 7 ?_
  unfold Mem.storeInt Mem.storeBytes; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by decide)]
  rw [show (Int.toBytes 1 7)[(BitVec.ofNat 64 0x82000000 - 0x82000000).toNat]? = some 7 by decide, Option.some_or]
end
