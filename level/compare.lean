-- SPDX-License-Identifier: GPL-2.0-only
import Level
/-! # Does Level.lean say what QEMU has done?
compare.lean MEMORY CASES RESULTS: MEMORY are the 2 MiB of ring 0 at 0x10000000 as they lay in QEMU after the run: the very tables that it used. For each case: `iretq`, then the instruction it leads to, then the trap; and every number that min.S has noted. TEST. -/
open Level
def base := 0x10000000
def num (b : ByteArray) (a : Nat) : Nat := (List.range 8).foldr (fun i r => (b.get! (a + i)).toNat + 256 * r) 0
def rights : Rights := ⟨0x80010035, base + 0x6000, 0x24, 0xD00, 0, base + 0x800, 0x9F, base + 0x1000, 0xEFF, base + 0xA00, 0x67, 0, 0x400, 40⟩
/-- the number of the trap, its code, and the state in our code. A fault in the delivery is delivered itself -/
def deliver (s : State Unit) (why : Cause) (n rip back : Nat) (code : Option Nat) : Option (Nat × Nat × State Unit) :=
  match trap s why n rip code with
  | .goes t => some (n, code.getD 0, t)
  | .unsaid => none
  | .fault k c => match trap s .other k back (some c) with | .goes t => some (k, c, t) | _ => none
def hasCode (n : Nat) : Bool := n = 8 ∨ (10 ≤ n ∧ n ≤ 14) ∨ n = 17 ∨ n = 21 ∨ n = 29 ∨ n = 30
def main (args : List String) : IO UInt32 := do
  let [m, c, r] := args | throw (.userError "compare.lean MEMORY CASES RESULTS")
  let m ← IO.FS.readBinFile m; let c ← IO.FS.readBinFile c; let r ← IO.FS.readBinFile r; let u ← IO.FS.readBinFile "user.bin"
  let mem : Mem := fun q => if base ≤ q ∧ q < base + m.size then m.get! (q - base) else 0
  let mut ss := 0; let mut same := 0; let mut left := 0; let mut own := 0; let mut bad := 0; let mut down := 0; let mut kinds : List (Nat × Nat) := []; let mut iret := 0; let mut ext := 0
  for i in [0:num c 0] do
    let f := fun k => num c (64 + 48 * i + 8 * k); let g := fun k => num r (80 * i + 8 * k)
    let s0 : State Unit := ⟨⟨0, 8, f 5, base + 0xA000 - 40, ss⟩, (), rights, mem, ⟨⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩, ⟨0x1B, 0, 3⟩⟩⟩
    let s := s0.write (base + 0xA000 - 40) ([f 0, f 1, f 2, f 3, f 4].flatMap bytes)
    if iret = 0 ∧ g 3 = 8 ∧ g 2 / 0x10000 = base / 0x10000 then iret := g 2      -- where the one `iretq` lies
    let (what, user) := match iretq s with
      | .unsaid => (none, false)
      | .fault n k => (deliver s .other n iret iret (some k), false)
      | .goes t =>
        let q := t.at'.rip
        if base + 0x200000 ≤ q ∧ q < base + 0x201000 ∧ q % 16 = 0 then (deliver t .asked ((q % 0x1000) / 16) (q + 2) q none, false)      -- `int n` lies there
        else if base + 0x280000 ≤ q ∧ q < base + 0x280400 ∧ q % 64 = 0 then      -- a real fault; for 14 the code is the reason: from ring 3 (4), reading
          let n := (q % 0x400) / 64; let at' := if n = 1 then q + 1 else q
          (deliver t .other n at' at' (if n = 13 then some 0 else if n = 14 then some (if t.ring = 3 then 4 else 0) else none), false)
        else if base + 0x290000 ≤ q ∧ q < base + 0x2A0000 ∧ q % 64 = 0 then      -- `mov eax, x` (5 bytes), `mov` to a segment (2), `int 0x80`; x is taken from the program itself
          let a := q - base - 0x200000; let which := [Which.ds, .es, .fs, .gs].getD ((a - 0x90000) / 0x4000) .ds; let x := num u (a + 1) % 2 ^ 32
          (match loadSeg which x t with
            | .goes t => deliver t .asked 0x80 (q + 9) (q + 7) none
            | .fault n k => deliver t .other n (q + 5) (q + 5) (some k)
            | .unsaid => none, false)
        else if t.ring = 3 then      -- any code of ring 3: what QEMU says it was at the end must be possible, and then our trap must fit
          let e : Frame := ⟨g 2, g 3, g 4, g 5, g 6⟩
          (if e.cs % 4 = 3 ∧ e.ss % 4 = 3 ∧ held e.flags = held t.at'.flags then deliver { t with at' := e } .other (g 0) e.rip e.rip (if hasCode (g 0) then some (g 1) else none) else some (999, 0, t), true)
        else (none, false)
    match what with
    | none => left := left + 1; ss := if g 3 % 4 = 0 then g 6 else 0
    | some (n, k, t) =>
      let e := frameAt { t with at' := { t.at' with } } (t.at'.rsp + (if hasCode n then 8 else 0))
      let rf := fun x => x &&& 0x3EFFFF      -- RF in the flags that are put away: left out, see README
      let ours := [n, k, e.rip, e.cs, rf e.flags, e.rsp, e.ss, t.at'.rsp + (if hasCode n then 48 else 40), t.at'.flags]
      let theirs := [g 0, g 1, g 2, g 3, rf (g 4), g 5, g 6, g 7, g 8]
      if ours = theirs then same := same + 1
      -- a fault in the delivery of a trap that nobody asked for: QEMU leaves bit 0 of the code, EXT, always 0
      else if k % 2 = 1 ∧ base + 0x280000 ≤ f 0 ∧ ours.set 1 (k - 1) = theirs then ext := ext + 1 else
        bad := bad + 1; if bad ≤ 40 then IO.println s!"BAD case {i} {[f 0, f 1, f 2, f 3, f 4, f 5].map (fun x => String.ofList (Nat.toDigits 16 x))}: here {ours.map (fun x => String.ofList (Nat.toDigits 16 x))}, QEMU {theirs.map (fun x => String.ofList (Nat.toDigits 16 x))}"
      if user then own := own + 1
      if g 3 % 4 ≠ 0 then down := down + 1
      kinds := if kinds.any (·.1 = n) then kinds.map (fun (a, b) => if a = n then (a, b + 1) else (a, b)) else (n, 1) :: kinds
      ss := t.at'.ss
  IO.println s!"{num c 0} cases: {same} the same, {bad} not, {ext} but for the bit EXT; {left} of which Level.lean says nothing. {down} got out of ring 0, {own} ran other code in ring 3. Traps (number, how often): {kinds.mergeSort (fun a b => a.1 ≤ b.1)}"
  return if bad = 0 ∧ left = 290 ∧ ext = 27 then 0 else 1      -- 290: the cases of run.py for which Level.lean means to say nothing; one that says nothing of more would else look good
