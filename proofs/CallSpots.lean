-- SPDX-License-Identifier: GPL-2.0-only
import CallLines
/-! # nano/next/call.lean: for each tool: where its status stands, 102 in front, 108 behind, 110 nowhere; the number of its program; its place in the list of the specification -/
namespace Call
def spots : List (String × UInt8 × Nat × Nat) := [("cat", 102, 1, 0), ("comm", 102, 42, 1), ("diff", 108, 43, 2), ("grep", 108, 3, 3), ("join", 102, 44, 4), ("paste", 102, 45, 5), ("patch", 108, 46, 6), ("printf", 102, 47, 7), ("sed", 108, 48, 8), ("tr", 102, 49, 9), ("tsort", 102, 50, 10), ("asa", 102, 30, 11), ("basename", 102, 23, 12), ("cal", 102, 24, 13), ("cksum", 102, 31, 15), ("cmp", 102, 20, 16), ("cut", 102, 32, 17), ("dd", 102, 33, 18), ("dirname", 102, 25, 19), ("du", 102, 21, 20), ("echo", 110, 2, 21), ("expand", 102, 34, 22), ("expr", 102, 26, 23), ("false", 102, 27, 24), ("fold", 102, 35, 25), ("head", 102, 4, 27), ("help", 102, 22, 28), ("hex", 102, 17, 29), ("iconv", 102, 36, 30), ("nl", 102, 37, 31), ("od", 102, 38, 32), ("sha256sum", 102, 18, 33), ("sort", 102, 5, 34), ("strings", 102, 19, 35), ("tail", 102, 7, 36), ("test", 102, 28, 37), ("true", 102, 29, 38), ("unexpand", 102, 39, 39), ("uniq", 102, 40, 40), ("uuencode", 102, 41, 41), ("wc", 102, 6, 42)]
theorem spots_table : ∀ p ∈ spots, placeOf (txt p.1) = p.2.1 ∧ progOf (txt p.1) = p.2.2.1 := by decide +kernel
theorem spots_place : ∀ p ∈ spots, ∀ m ∈ ((Prompt.all []).map (·.1)).take p.2.2.2, m ≠ txt p.1 := by decide +kernel
theorem spot (i : Nat) (n : String) (a : UInt8) (b k : Nat) (h : spots[i]? = some (n, a, b, k)) : (placeOf (txt n) = a ∧ progOf (txt n) = b) ∧ ∀ m ∈ ((Prompt.all []).map (·.1)).take k, m ≠ txt n := by
  have q := List.mem_of_getElem? h
  have h1 := spots_table _ q; have h2 := spots_place _ q; dsimp only at h1 h2; exact ⟨h1, h2⟩
end Call
