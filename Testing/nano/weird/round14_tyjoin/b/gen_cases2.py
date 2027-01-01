#!/usr/bin/env python3
import json
M = "def m (x : List UInt8) : List UInt8 := "
cases = []
def add(name, src): cases.append({"name": name, "src": src})

# non-tail-call arm mismatches (real type disagreement, no CONTINUE to hide behind)
add("p1b_mis_step_notail_u8_u64", "def f : Nat -> UInt8 -> UInt64\n  | 0, b => b.toUInt64\n  | n+1, b => b\n" + M + "[(f 3 (rd x 0).toUInt8).toUInt8]")
add("p1b_mis_step_notail_u64_u8", "def f : Nat -> UInt64 -> UInt8\n  | 0, b => b.toUInt8\n  | n+1, b => b\n" + M + "[f 3 (rd x 0)]")
add("p1b_mis_zero_notail_u8_u64", "def f : Nat -> UInt8 -> UInt64\n  | 0, b => b\n  | n+1, b => b.toUInt64\n" + M + "[(f 3 (rd x 0).toUInt8).toUInt8]")
add("p1b_ctrl_notail", "def f : Nat -> UInt8 -> UInt64\n  | 0, b => b.toUInt64\n  | n+1, b => b.toUInt64\n" + M + "[(f 3 (rd x 0).toUInt8).toUInt8]")
add("p1b_mis_buf_vs_lst_zero", "def f : Nat -> Buf -> Buf\n  | 0, b => ([] : List UInt8)\n  | n+1, b => bpush b 1\n" + M + "[(bget (f 3 bnew) 0).toUInt8]")
add("p1b_ctrl_buf2", "def f : Nat -> Buf -> Buf\n  | 0, b => b\n  | n+1, b => bpush b 1\n" + M + "[(bget (f 3 bnew) 0).toUInt8]")
add("p1b_mis_lst_vs_buf_zero", "def f : Nat -> List UInt8 -> List UInt8\n  | 0, b => (bnew : Buf)\n  | n+1, b => b ++ [1]\n" + M + "f 3 x")

# match arm non-ascribed anonymous-constructor "late type" probe
struct5 = "structure RA where\n  a : UInt64\nstructure RB where\n  a : UInt64\n"
add("p2b_ctrl_anon", struct5 + "def f (b : UInt8) : RA := match b with\n  | 0 => ⟨1⟩\n  | _ => ⟨b.toUInt64⟩\n" + M + "[(f (rd x 0).toUInt8).a.toUInt8]")
add("p2b_mis_anon_cross", struct5 + "def f (b : UInt8) : RA := match b with\n  | 0 => ⟨1⟩\n  | _ => (⟨b.toUInt64⟩ : RB)\n" + M + "[(f (rd x 0).toUInt8).a.toUInt8]")

# match arm: Nat vs UInt64 (both numerals context) real ambiguity probe, explicit mismatch this time
add("p2b_mis_nat_vs_u64_real", "def f (b : UInt8) : Nat := match b with\n  | 0 => (5 : UInt64).toNat\n  | _ => (b : UInt64)\n" + M + "[1]")  # second arm: b:UInt8 coerced? actually invalid Lean (no coe) -- check
add("p2b_mis_nat_arm_is_u64", "def f (b : UInt8) : Nat := match b with\n  | 0 => 5\n  | _ => b.toUInt64\n" + M + "[1]")  # second arm literally UInt64 not Nat

# list element: Nat element (illegal, List UInt8 wants UInt8) vs control
add("p3b_mis_nat_list_elem", "def h (b:UInt8): Nat := b.toNat\n" + M + "[(h (rd x 0).toUInt8), (rd x 1).toUInt8]")

with open("cases_b.json", "w") as fh:
    json.dump(cases, fh, indent=1)
print(len(cases))
