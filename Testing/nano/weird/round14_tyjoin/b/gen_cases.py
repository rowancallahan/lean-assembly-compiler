#!/usr/bin/env python3
"""Generate the cross-product of positions x type-pairs x control/mismatch for the
loop-accumulator, match-arm, list-element and Bool/Option/struct/enum-mechanism audit."""
import json

M = "def m (x : List UInt8) : List UInt8 := "
cases = []

def add(name, src):
    cases.append({"name": name, "src": src})

# ---------- POSITION 1: loop accumulator vs declared result type ----------
# scalar types: UInt64(u64) UInt8(u8) Nat(nat) List UInt8(lst) Buf(buf)
add("p1_ctrl_u64", "def f : Nat -> UInt64 -> UInt64\n  | 0, b => b\n  | n+1, b => f n (b + 1)\n" + M + "[(f 3 (rd x 0)).toUInt8]")
add("p1_ctrl_u8",  "def f : Nat -> UInt8 -> UInt8\n  | 0, b => b\n  | n+1, b => f n (b + 1)\n" + M + "[f 3 (rd x 0).toUInt8]")
add("p1_ctrl_nat", "def f : Nat -> Nat -> Nat\n  | 0, b => b\n  | n+1, b => f n (b + 1)\ndef g (b : UInt8) : Nat := b.toNat\ndef h (n : Nat) : UInt8 := if n < 256 then n.toUInt8 else 255\n" + M + "[h (f 3 (g (rd x 0).toUInt8))]")
add("p1_ctrl_lst", "def f : Nat -> List UInt8 -> List UInt8\n  | 0, b => b\n  | n+1, b => f n (b ++ [1])\n" + M + "f 3 x")
add("p1_ctrl_buf", "def f : Nat -> Buf -> Buf\n  | 0, b => b\n  | n+1, b => f n (bpush b 1)\ndef m (x : List UInt8) : List UInt8 := [(bget (f 3 bnew) 0).toUInt8]")

# mismatch: declared result type T1, but an arm's real value is T2 (both cases should be rejected by real Lean
# too UNLESS literal ambiguity bridges them -- those are the genuinely interesting cases)
add("p1_mis_zero_big_u8", "def f : Nat -> UInt8 -> UInt8\n  | 0, b => 300\n  | n+1, b => f n (b + 1)\n" + M + "[f 3 (rd x 0).toUInt8]")
add("p1_mis_step_big_u8", "def f : Nat -> UInt8 -> UInt8\n  | 0, b => b\n  | n+1, b => 300\n" + M + "[f 3 (rd x 0).toUInt8]")
add("p1_mis_zero_big_nat", "def f : Nat -> Nat -> Nat\n  | 0, b => 300\n  | n+1, b => f n (b + 1)\ndef h (n : Nat) : UInt8 := if n < 256 then n.toUInt8 else 255\n" + M + "[h (f 3 0)]")
add("p1_mis_zero_u8_as_u64", "def f : Nat -> UInt8 -> UInt64\n  | 0, b => b\n  | n+1, b => f n b.toUInt64\n" + M + "[(f 3 (rd x 0).toUInt8).toUInt8]")  # real Lean rejects (UInt8 where UInt64 expected)
add("p1_mis_step_u8_as_u64", "def f : Nat -> UInt8 -> UInt64\n  | 0, b => b.toUInt64\n  | n+1, b => f n b\n" + M + "[(f 3 (rd x 0).toUInt8).toUInt8]")  # real Lean rejects: step returns UInt8 not UInt64
add("p1_mis_lst_as_buf", "def f : Nat -> Buf -> List UInt8\n  | 0, b => []\n  | n+1, b => f n b\n" + M + "f [] (rd x 0)")  # declared List UInt8 per-state? invalid signature mixing; adjust below
add("p1_mis_cont_ok_ctrl", "def f : Nat -> UInt8 -> UInt8\n  | 0, b => b\n  | n+1, b => f n b\n" + M + "[f 3 (rd x 0).toUInt8]")  # CONTINUE (tail self-call) in step arm: .bot join control

# ---------- POSITION 2: match arms of different real types ----------
add("p2_ctrl_u64", "def f (b : UInt8) : UInt64 := match b with\n  | 0 => 1\n  | _ => b.toUInt64 + 1\n" + M + "[(f (rd x 0).toUInt8).toUInt8]")
add("p2_mis_u64_vs_u8", "def f (b : UInt8) : UInt64 := match b with\n  | 0 => b\n  | _ => b.toUInt64\n" + M + "[(f (rd x 0).toUInt8).toUInt8]")  # first arm UInt8 not UInt64: Lean should refuse
add("p2_mis_u8_vs_u64", "def f (b : UInt8) : UInt8 := match b with\n  | 0 => b.toUInt64\n  | _ => b\n" + M + "[f (rd x 0).toUInt8]")  # first arm UInt64 not UInt8

struct2 = "structure PA where\n  a : UInt64\nstructure PB where\n  a : UInt64\n"
add("p2_ctrl_struct", struct2 + "def f (b : UInt8) : PA := match b with\n  | 0 => ({ a := 1 } : PA)\n  | _ => ({ a := b.toUInt64 } : PA)\n" + M + "[(f (rd x 0).toUInt8).a.toUInt8]")
add("p2_mis_struct_pa_pb", struct2 + "def f (b : UInt8) : PA := match b with\n  | 0 => ({ a := 1 } : PA)\n  | _ => ({ a := b.toUInt64 } : PB)\n" + M + "[(f (rd x 0).toUInt8).a.toUInt8]")  # second arm PB not PA

enum2 = "inductive EA where\n  | r | s\ninductive EB where\n  | r | s\n"
add("p2_ctrl_enum", enum2 + "def f (b : UInt8) : EA := match b with\n  | 0 => EA.r\n  | _ => EA.s\ndef g (c : EA) : UInt8 := match c with\n  | .r => 1\n  | .s => 2\n" + M + "[g (f (rd x 0).toUInt8)]")
add("p2_mis_enum_ea_eb", enum2 + "def f (b : UInt8) : EA := match b with\n  | 0 => EA.r\n  | _ => EB.s\ndef g (c : EA) : UInt8 := match c with\n  | .r => 1\n  | .s => 2\n" + M + "[g (f (rd x 0).toUInt8)]")  # second arm EB not EA

add("p2_ctrl_option", "def f (b : UInt8) : Option UInt8 := match b with\n  | 0 => none\n  | _ => some b\n" + M + "match f (rd x 0).toUInt8 with\n  | none => [0]\n  | some c => [c]")
add("p2_mis_option_vs_plain", "def f (b : UInt8) : Option UInt8 := match b with\n  | 0 => none\n  | _ => b\n" + M + "match f (rd x 0).toUInt8 with\n  | none => [0]\n  | some c => [c]")  # second arm UInt8 not Option UInt8

# nat/u64 late-type ambiguity in match arms (both arms numerals, Nat vs UInt64 context)
add("p2_ctrl_nat_lit", "def f (b : UInt8) : Nat := match b with\n  | 0 => 5\n  | _ => b.toNat\ndef h (n : Nat) : UInt8 := if n < 256 then n.toUInt8 else 255\n" + M + "[h (f (rd x 0).toUInt8)]")
add("p2_mis_nat_vs_u64", "def f (b : UInt8) : Nat := match b with\n  | 0 => (5 : UInt64).toNat\n  | _ => b.toNat\n" + M + "[1]")  # control-ish; both arms legally Nat via toNat

# ---------- POSITION 3: list literal elements ----------
add("p3_ctrl_u8", M + "[(rd x 0).toUInt8, (rd x 1).toUInt8, (rd x 2).toUInt8]")
add("p3_mis_u64_elem", M + "[(rd x 0).toUInt8, rd x 1]")  # second element UInt64 not UInt8: Lean should refuse
add("p3_ctrl_lit_small", M + "[7, (rd x 0).toUInt8]")
add("p3_mis_lit_big", M + "[300, (rd x 0).toUInt8]")       # 300 as UInt8 element (Lean wraps/accepts, nano?)
add("p3_mis_nat_elem", "def h (n : Nat) : UInt8 := if n < 256 then n.toUInt8 else 255\n" + M + "[h 5, (rd x 0).toUInt8]")  # control, both resolve UInt8
add("p3_ctrl_cons", M + "(rd x 0).toUInt8 :: (rd x 1).toUInt8 :: []")
add("p3_mis_cons_u64", M + "(rd x 0).toUInt8 :: (rd x 1) :: []")   # second cons elem UInt64: Lean should refuse
add("p3_ctrl_append", M + "[(rd x 0).toUInt8] ++ [(rd x 1).toUInt8]")
add("p3_mis_append_u64", M + "[(rd x 0).toUInt8] ++ [rd x 1]")     # second list element UInt64: Lean should refuse

# ---------- POSITION 4: Bool/Option/struct/enum mechanism ----------
# Bool at loop accumulator
add("p4_ctrl_bool_loop", "def f : Nat -> Bool -> Bool\n  | 0, b => b\n  | n+1, b => f n (!b)\n" + M + "if f 3 ((rd x 0) == 0) then [1] else [2]")
add("p4_mis_bool_as_u64_loop", "def f : Nat -> Bool -> UInt64\n  | 0, b => b\n  | n+1, b => f n true\n" + M + "[(f 3 ((rd x 0) == 0)).toUInt8]")  # Bool used where UInt64 expected: Lean refuses
add("p4_mis_u64_as_bool_loop", "def f : Nat -> UInt64 -> Bool\n  | 0, b => b\n  | n+1, b => f n (b+1)\n" + M + "if f 3 (rd x 0) then [1] else [2]")  # UInt64 used where Bool expected: Lean refuses

# Bool at match arm
add("p4_ctrl_bool_match", "def f (b : UInt8) : Bool := match b with\n  | 0 => true\n  | _ => false\n" + M + "if f (rd x 0).toUInt8 then [1] else [2]")
add("p4_mis_bool_match_u64arm", "def f (b : UInt8) : Bool := match b with\n  | 0 => true\n  | _ => b.toUInt64\n" + M + "if f (rd x 0).toUInt8 then [1] else [2]")  # second arm UInt64 not Bool

# Bool at list element (list is List UInt8 only; put a Bool in directly -- always ill-typed; as a telltale use cast)
add("p4_mis_bool_list_elem", M + "[(rd x 0) == 0, (rd x 1).toUInt8]")  # first element Bool not UInt8

# Option/struct/enum at loop accumulator (confirm control accepted + a cross mismatch)
add("p4_ctrl_option_loop", "def f : Nat -> Option UInt8 -> Option UInt8\n  | 0, o => o\n  | n+1, o => f n o\n" + M + "match f 2 (some (rd x 0).toUInt8) with\n  | none => [0]\n  | some c => [c]")
add("p4_mis_option_as_plain_loop", "def f : Nat -> Option UInt8 -> UInt8\n  | 0, o => o\n  | n+1, o => 5\n" + M + "[f 2 (some (rd x 0).toUInt8)]")  # zero arm returns Option UInt8, not UInt8: Lean refuses

struct4 = "structure QA where\n  a : UInt8\nstructure QB where\n  a : UInt8\n"
add("p4_ctrl_struct_loop", struct4 + "def f : Nat -> QA -> QA\n  | 0, q => q\n  | n+1, q => f n q\n" + M + "[(f 2 ({ a := (rd x 0).toUInt8 } : QA)).a]")
add("p4_mis_struct_cross_loop", struct4 + "def f : Nat -> QA -> QA\n  | 0, q => q\n  | n+1, q => ({ a := q.a } : QB)\n" + M + "[(f 2 ({ a := (rd x 0).toUInt8 } : QA)).a]")  # step arm QB not QA

enum4 = "inductive FA where\n  | r | s\n"
add("p4_ctrl_enum_loop", enum4 + "def f : Nat -> FA -> FA\n  | 0, c => c\n  | n+1, c => f n c\ndef g (c : FA) : UInt8 := match c with\n  | .r => 1\n  | .s => 2\n" + M + "[g (f 2 FA.r)]")

with open("cases_all.json", "w") as fh:
    json.dump(cases, fh, indent=1)
print(f"{len(cases)} cases written")
