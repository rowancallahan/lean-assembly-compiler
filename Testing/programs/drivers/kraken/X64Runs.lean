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
