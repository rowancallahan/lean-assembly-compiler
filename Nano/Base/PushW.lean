/- Nano/Base/PushW: the words a run of leaf operands pushes (step B of Testing/notes/CODE_SIZE_2.md). A word is a constant or
a frame slot; Gen (`g78`), its reference relation (GenRef), the J template (NdSem) and the run lemmas all read this one list, so a
new kind of word is one more constructor here and one more case in `pwB` (GenRef), `pwJ` and its run lemma (GrpRun). -/

namespace PushW

inductive PW where
  /-- a constant -/
  | c (v : UInt64)
  /-- the word in frame slot k -/
  | s (k : Nat)

/-- the words of LOCAL k w -/
def slotsW : Nat → Nat → List PW
  | _, 0 => []
  | k, w + 1 => .s k :: slotsW (k + 1) w

@[simp] theorem slotsW_len : ∀ (w k : Nat), (slotsW k w).length = w
  | 0, _ => rfl
  | w + 1, k => by simp [slotsW, slotsW_len w (k + 1)]

/-- a group's limit in words: every store offset stays below 2048 -/
def cap : Nat := 240

end PushW
