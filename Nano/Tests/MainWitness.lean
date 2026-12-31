/- Nano/Tests/MainWitness: NON-VACUITY of `NanoMain.compiler_correctG`, per stage, kernel-checked (`decide +kernel`).
For five small sources: the lexer run `C.s10 x = ts`, ParSpec's acceptance `refParse ts = some p` with `serialize p = a`,
the ownership stage's output `C.o41 a = b` (b = a, or a with the frees that the stage writes) with `LinearK p` (explicit slot kinds `Ks`), and Gen's acceptance
`C.g41 x b ≠ []`.  So the premises of `stage_ok` hold and Gen emits non-empty code, and `mC x ≠ []` follows from the
single parser run `C.y16 ts = a` (checked natively, NOT in the kernel: Par1's fixed layout puts the tokens at word 201,792,
and one kernel `bget` at that index alone costs 28 s / 5.5 GB; see Testing/notes/archive/NANO_V2_MAIN.md). -/
import Nano.Lexer.DsSound
import Nano.Lexer.NlSound
import Nano.Lexer.Lex2Sound
import Nano.Main.SemCore
import Nano.Main.SemDefs
import Nano.Lexer.DsTop
namespace NanoMain.Witness
open ParSpec

/-- what each witness shows; `b`: the words behind the ownership stage -/
def Acc (x : List UInt8) (ts a : List UInt64) (b : List UInt64 := a) : Prop :=
  DsSpec.LexesD x ts ∧
  (∃ p, ParsesProgram ts p ∧ serialize p = a ∧ LinearK p ∧ C.o41 (serialize p) = b ∧ C.g41 x b ≠ []) ∧
  (C.y16 ts = a → mC x ≠ [])

/-- `t0`: the lexer's words -/
theorem stagesD (x : List UInt8) (t0 ts a b : List UInt64) (Ks : List (List Nat)) (hx : x.length < 2 ^ 31) (hl : C.s10 x = t0)
    (hd : C.t10 t0 = ts) (hlen : t0.length < 2 ^ 24)
    (hp : (refParse ts).map (fun p => (serialize p, OwnSpec.progOk [] [] Ks p)) = some (a, true))
    (hK : (Ks.all fun K => K.all (· ≤ 2)) = true) (hu : (C.u10 a == a) = true) (ho : (C.o41 a == b) = true)
    (hg : (C.g41 x b).isEmpty = false) (hlay : (C.l10 x == 1) = true) : Acc x ts a b := by
  have hne : C.g41 x b ≠ [] := by intro e; simp [e] at hg
  have hoa : C.o41 a = b := by simpa using ho
  have hua : C.u10 a = a := by simpa using hu
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.1 hp
  simp only [Prod.mk.injEq] at hp2
  obtain ⟨hp2, hpo⟩ := hp2
  have hts : ts ≠ [] := by rintro rfl; simp [refParse_nil] at hp1
  have hlin : LinearK p := ⟨Ks, hpo, fun K hK' k hk => by
    simp only [List.all_eq_true, decide_eq_true_eq] at hK; exact hK K hK' k hk⟩
  refine ⟨?_, ⟨p, hp1, hp2, hlin, hp2 ▸ hoa, hne⟩, fun hy => ?_⟩
  · have hL := LexSpec.s10_sound x hx t0 hl (by rintro rfl; exact hts (hd.symm.trans (by decide)))
    have := DsSpec.t10_sound t0 (by omega) (NanoMain.lexesN_tokWF hL) (by rw [hd]; exact hts)
    rw [hd] at this
    exact ⟨t0, hL, this⟩
  · simp only [mC, hlay, ite_true, hl, hd, hy, hua, hoa]; exact hne

theorem stages (x : List UInt8) (ts a : List UInt64) (Ks : List (List Nat)) (hx : x.length < 2 ^ 31) (hl : C.s10 x = ts)
    (hd : C.t10 ts = ts) (hlen : ts.length < 2 ^ 24)
    (hp : (refParse ts).map (fun p => (serialize p, OwnSpec.progOk [] [] Ks p)) = some (a, true))
    (hK : (Ks.all fun K => K.all (· ≤ 2)) = true) (hu : (C.u10 a == a) = true) (ho : (C.o41 a == a) = true)
    (hg : (C.g41 x a).isEmpty = false) (hlay : (C.l10 x == 1) = true) : Acc x ts a := stagesD x ts ts a a Ks hx hl hd hlen hp hK hu ho hg hlay

set_option maxRecDepth 100000

/-- `def m (x : List UInt8) : List UInt8 := []` -/
def x1 : List UInt8 := "def m (x : List UInt8) : List UInt8 := []".toUTF8.toList
def t1 : List UInt64 := [1, 14, 1, 109, 0, 6, 14, 1, 120, 0, 8, 37, 38, 7, 8, 37, 38, 9, 30, 31]
def a1 : List UInt64 := [2, 20, 0, 0, 0, 0, 1, 9, 5, 21]
set_option maxHeartbeats 800000 in
theorem w1 : Acc x1 t1 a1 := stages x1 t1 a1 [[]] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- ParSpec's ex1: two defs, BIN/CONST, prims RD/PUT/BNEW, a call -/
def x2 : List UInt8 := ex1.toUTF8.toList
def a2 : List UInt64 := [2, 20, 0, 2, 2, 0, 1, 3, 1, 2, 0, 1, 3, 3, 2, 1, 1, 1, 3, 21, 20, 1, 0, 0, 0, 1, 9, 4, 9, 5, 8, 0, 2, 9, 2, 1, 0, 1, 2, 21]
set_option maxHeartbeats 800000 in
theorem w2 : Acc x2 (C.s10 x2) a2 := stages x2 (C.s10 x2) a2 [[0, 0], []] (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- ParSpec's ex3: a fuel loop with CONTINUE, `len'`, `len` -/
def x3 : List UInt8 := ex3.toUTF8.toList
def a3 : List UInt64 := [2, 20, 0, 2, 2, 1, 1, 10, 2, 1, 1, 4, 2, 2, 1, 1, 9, 3, 11, 3, 1, 2, 1, 1, 1, 1, 2, 1, 1, 21, 20, 1, 0, 0, 0, 1, 9, 4, 9, 5, 8, 0, 2, 9, 1, 1, 0, 21]
set_option maxHeartbeats 800000 in
theorem w3 : Acc x3 (C.s10 x3) a3 := stages x3 (C.s10 x3) a3 [[0, 0], []] (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- reading a list that the program built (`ParSpec.bltNd`): 300 comes back as 44; the list is freed behind the call (`b4`: `let t := put [] 300; .. let z := free t; ..`) -/
def x4 : List UInt8 := "def f (x : List UInt8) (o : List UInt8) : UInt64 := rd o 0 >>> 1 + len o\ndef m (x : List UInt8) : List UInt8 := put [] (f x (put [] 300))".toUTF8.toList
def a4 : List UInt64 := ((refParse (C.s10 x4)).map serialize).getD []
def b4 : List UInt64 := a4.take 34 ++ [20, 1, 0, 3, 0, 1, 9, 4, 9, 5, 5, 0, 1, 9, 4, 9, 5, 1, 300, 5, 2, 1, 8, 0, 1, 2, 0, 1, 5, 1, 1, 9, 10, 2, 0, 1, 2, 2, 1, 21]
set_option maxHeartbeats 800000 in
theorem w4 : Acc x4 (C.s10 x4) a4 b4 := stagesD x4 (C.s10 x4) (C.s10 x4) a4 b4 [[1], []] (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sem4 : (refParse (C.s10 x4)).map (fun p => (Sem κC p [5]).toOption) = some (some [23]) := by decide +kernel

/-- the same with `Bytes` (`BytSpec`): the word `def` of `f` becomes 21, `Bytes` becomes `List UInt8` -/
def x5 : List UInt8 := "def f (o : Bytes) : UInt64 := rd o 0 >>> 1 + len o\ndef m (x : List UInt8) : List UInt8 := put [] (f (put [] 300))".toUTF8.toList
def a5 : List UInt64 := ((refParse (C.t10 (C.s10 x5))).map serialize).getD []
set_option maxHeartbeats 800000 in
theorem w5 : Acc x5 (C.t10 (C.s10 x5)) a5 b4 := stagesD x5 (C.s10 x5) (C.t10 (C.s10 x5)) a5 b4 [[1], []] (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sem5 : (refParse (C.t10 (C.s10 x5))).map (fun p => (Sem κC p [5]).toOption) = some (some [23]) := by decide +kernel
theorem marks5 : (C.s10 x5).take 1 = [1] ∧ (C.t10 (C.s10 x5)).take 1 = [21] ∧ BytSpec.has 200 (C.s10 x5) = true ∧ BytSpec.has 200 (C.t10 (C.s10 x5)) = false := by decide +kernel

/-- the meaning is not trivial either: ex1 on input [5] is `put [] (5 + 2 * 3)`, ex3 on 4 bytes is `put [] 4` -/
theorem sem2 : (refParse (C.s10 x2)).map (fun p => (Sem κC p [5]).toOption) = some (some [11]) := by decide +kernel
theorem sem3 : (refParse (C.s10 x3)).map (fun p => (Sem κC p [1, 2, 3, 4]).toOption) = some (some [4]) := by decide +kernel

end NanoMain.Witness
