#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""replay.py OUT [x86]: for base.sh: the modules of ../proofs about the trusted base, as they are, for the text of the changed base (base.py). Only numbers are changed: how many programs there are, which one gives records, how much room the fonts and files have. What stands on the shell, or on what is new in this base, is left out: see DESKTOP_BASE.md"""
import os, re, sys
import base
H = os.path.dirname(os.path.abspath(__file__)); P = H + "/../proofs/"; O = sys.argv[1]; read = lambda n: open(P + n + ".lean").read()
def put(f, t):      # only if it has changed: so make does what is needed
    if not os.path.exists(f) or open(f).read() != t: open(f, "w").write(t)
def ed(t, *rs):
    for a, b in rs: assert t.count(a) >= 1, a; t = t.replace(a, b)
    return t
def piece(n, a, b): t = read(n); i = t.index(a); return t[i:t.index(b, i)]
LE4 = "def le4 (n : Nat) : List UInt8 := " + piece("Path", "def four (n : Nat)", "\n").split(":= ")[1] + "\n"
HAPPEN = """/-- what a wait ends with: a key, or none after all; or the timer, and then the time, 16 bytes, or a clock that fails -/
inductive Happen where | key (k : Option UInt64) | tick (t : Option (List UInt8))
"""
MACHINE = [("/-! ## The firmware, and what is wanted of it -/\n", "/-! ## The firmware, and what is wanted of it -/\n" + HAPPEN), ("  key : Nat → Option UInt64\n", "  /-- what the waits end with, one after the other -/\n  happens : Nat → Happen\n  /-- the timer that CreateEvent makes -/\n  timer : UInt64\n"),
    ("def output : UInt64", "def runtime : UInt64 := F.w8 (F.system + 88)\n/-- GetTime, UEFI 2.10, 4.5 and 8.3 -/\ndef time : UInt64 := F.w8 (F.runtime + 24)\ndef output : UInt64"), ("(F.info, 40)]", "(F.info, 40), (F.runtime, 32)]"),
    ("  | wait (a b) : c.reg 0 = F.fn 96 → c.reg 1 = 1 → c.reg 2 = F.real a → canRead a 8 → ld8 c.mem a = F.w8 (F.input + 16) → ", """  | make (a) : c.reg 0 = F.fn 80 → c.reg 1 = 0x80000000 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → c.reg 10 = F.real a → canWrite a 8 → Asks F c
  | every : c.reg 0 = F.fn 88 → c.reg 1 = F.timer → c.reg 2 = 1 → c.reg 8 = 5000000 → Asks F c
  | now (a) : c.reg 0 = F.time → c.reg 1 = F.real a → c.reg 2 = 0 → canWrite a 16 → Asks F c
  | wait (a b) : c.reg 0 = F.fn 96 → c.reg 1 = 2 → c.reg 2 = F.real a → canRead a 16 → ld8 c.mem a = F.w8 (F.input + 16) → ld8 c.mem (a + 8) = F.timer → """),
    ("  /-- WaitForEvent, on one event -/\n", """  /-- CreateEvent: a timer, without a function to call -/
  make : ∀ a, c.reg 0 = F.fn 80 → c.reg 1 = 0x80000000 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → c.reg 10 = F.real a → canWrite a 8 → But c.mem c'.mem a 8 ∧ s' = s ∧ (c'.reg 0 = 0 → ld8 c'.mem a = F.timer)
  /-- SetTimer: again and again, after 5000000 times 100 ns -/
  every : c.reg 0 = F.fn 88 → c.reg 1 = F.timer → c.reg 2 = 1 → c.reg 8 = 5000000 → c'.mem = c.mem ∧ s' = s
  /-- GetTime: 16 bytes, or it fails; then what lies in the place for them is not known -/
  now : ∀ a, c.reg 0 = F.time → c.reg 1 = F.real a → c.reg 2 = 0 → canWrite a 16 → But c.mem c'.mem a 16 ∧ s' = s ∧
    match F.happens (k - 1) with | .tick (some t) => c'.reg 0 = 0 ∧ slice c'.mem a 16 = t | .tick none => c'.reg 0 ≠ 0 | .key _ => True
  /-- WaitForEvent, on the event for keys and on the timer: it says which one, 0 for the first -/
"""),
    ("  wait : ∀ a b, c.reg 0 = F.fn 96 → c.reg 1 = 1 → c.reg 2 = F.real a → canRead a 8 → ld8 c.mem a = F.w8 (F.input + 16) → c.reg 8 = F.real b → canWrite b 8 → But c.mem c'.mem b 8 ∧ s' = s\n",
     "  wait : ∀ a b, c.reg 0 = F.fn 96 → c.reg 1 = 2 → c.reg 2 = F.real a → canRead a 16 → ld8 c.mem a = F.w8 (F.input + 16) → ld8 c.mem (a + 8) = F.timer → c.reg 8 = F.real b → canWrite b 8 → But c.mem c'.mem b 8 ∧ s' = s ∧\n    (c'.reg 0 = 0 → match F.happens (k - 1) with | .key _ => ld8 c'.mem b = 0 | .tick _ => ld8 c'.mem b ≠ 0)\n"),
    ("match F.key (k - 1) with | none => c'.reg 0 ≠ 0 | some x => c'.reg 0 = 0 ∧ (slice c'.mem a 4) = four x", "match F.happens (k - 1) with | .key none => c'.reg 0 ≠ 0 | .key (some x) => c'.reg 0 = 0 ∧ (slice c'.mem a 4) = four x | .tick _ => True"),
    ("/-- the functions of the firmware are different ones", "  /-- and the three for the timer -/\n  ticks : F.able → Asks F c → c.reg 0 = F.fn 80 ∨ c.reg 0 = F.fn 88 ∨ c.reg 0 = F.fn 96 → c'.reg 0 = 0\n/-- the functions of the firmware are different ones"), ("F.w8 (F.output + 8)] ∧", "F.w8 (F.output + 8), F.fn 80, F.fn 88, F.time] ∧")]
STEADY = "(V + 112 ≤ i ∧ i < V + 144) ∨ V + 4096 ≤ i"
READS = [(STEADY, "((V + 112 ≤ i ∧ i < V + 144) ∨ (V + 256 ≤ i ∧ i < V + 272) ∨ (V + 280 ≤ i ∧ i < V + 288)) ∨ V + 4096 ≤ i"), ("structure Home ", "structure Home0 "), ("theorem Home.move {F P m m'} (h : Home F P m) (e : ∀ i, Steady i → m' i = m i) : Home F P m' := by", "theorem Home0.move {F P m m'} (h : Home0 F P m) (e : ∀ i, Steady i → m' i = m i) : Home0 F P m' := by"),
    ("/-- the machine at the head of the loop does", """/-- and what is new: the two events to wait for, and GetTime -/
structure Home (F : Firm) (P : Progs) (m : Mem) : Prop extends Home0 F P m where
  first : ld8 m (V + 256) = F.w8 (F.input + 16)
  second : ld8 m (V + 264) = F.timer
  time : ld8 m (V + 280) = F.time
theorem Home.move {F P m m'} (h : Home F P m) (e : ∀ i, Steady i → m' i = m i) : Home F P m' := by
  have g : ∀ a x, ld8 m a = x → (V + 256 ≤ a ∧ a + 8 ≤ V + 272) ∨ (V + 280 ≤ a ∧ a + 8 ≤ V + 288) → ld8 m' a = x := fun a x h q => by
    rw [← h]; exact ld_congr fun i i1 i2 => e i (by unfold Steady; clear h; omega)
  exact ⟨h.toHome0.move e, g _ _ h.first (by decide), g _ _ h.second (by decide), g _ _ h.time (by decide)⟩
/-- the machine at the head of the loop does""")]
FIXED = ("(F.info, 40)]", "(F.info, 40), (F.runtime, 32)]")
READY = [("Path.four, ", ""), ("import Scanning\n", "import Scanning\ndef Base.begin1 : List UInt8 := Base.rcd 3 2 384 0\n"), FIXED, ("  home : Home F P m\n", "  home : Home0 F P m\n"), ("  font : slice m (Code.W + FONT) font.length = font\n", "  font : slice m (Code.W + FONT) font.length = font\n  system : ld8 m (V + 40) = F.system\n  make : ld8 m (V + 4176) = F.fn 80\n  every : ld8 m (V + 4184) = F.fn 88\n"),
    (".num 0 (15 + 384", ".num 0 (2 + 384"), ("1649267441679", "1649267441666"), (".st 11 216 3, .jmp loop]", ".st 11 216 3, .jmp 119]"), ("behind loop, c', s, t", "behind 119, c', s, t"), ("fun x h i1 i2 => ?_, fun j hj => ?_, ?_, ?_⟩", "fun x h i1 i2 => ?_, fun j hj => ?_, ?_, ?_, L _ _ KL.system (by decide), L _ _ (ld_look K.know.boot 80 (by decide)) (by decide), L _ _ (ld_look K.know.boot 88 (by decide)) (by decide)⟩")]
NAMES = ["Many", "Base", "Machine", "Pieces", "Reads", "Moves", "Calls", "Gates", "Drawing", "Begins", "Finding", "Scanning", "Ready", "Round"]
EDITS = {"Base": [("import ProgramDrive\n", ""), (piece("Base", "theorem w4_eq", "def four"), ""), (piece("Base", "theorem rcd_eq", "theorem rcd_nat"), "")], "Machine": MACHINE, "Reads": READS, "Ready": READY, "Scanning": [("Path.four", "Base.le4")], "Many": [("=> 42", "=> 3")], "Drawing": [("import Paint\n", ""), ("namespace Asm\n", "namespace Base\n" + piece("Paint", "def lit : ", "/--") + "end Base\nnamespace Asm\n")],
    "Begins": [("import Turns\n", "import Drawing\nnamespace Base\n" + piece("Start", "def INFO", "\n") + "\n" + piece("Paint", "def FONT", "\n") + "\n" + LE4 + "end Base\n"), ("font.length ≤ 65536", "font.length ≤ 1048576"), FIXED]}
CUT = {"Gates": "def keyCode", "Ready": "/-! ## The start as the model wants it"}      # from here on it is about something else: a wait for keys only (base/Wait.lean), and the disks as the shell sees them
ROUND = "-- SPDX-License-Identifier: GPL-2.0-only\nimport Drawing\nimport Wait\n/-! # One turn of the loop: `round` of ../proofs/Turns.lean -/\nnamespace Asm\nopen Code Base\nvariable {F : Firm} {P : Progs}\n" + piece("Turns", "/-- the world of the model", "theorem runs_more") + piece("Turns", "theorem reg_is", "/-- **one turn of the loop**") + "end Asm\n"
NEW = "heard s (F.happens t.length)"
EDITS["Round"] = [("pressedKey s (F.letter t.length)", NEW), ("Good (sc :: t) ∧ ∀ p' c'", "(Good (sc :: t) ∧ (¬F.able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, sc :: t⟩)) ∧ ∀ p' c'"), ("obtain ⟨g, k⟩ := key", "obtain ⟨⟨g, st⟩, k⟩ := key"), ("exact key_ok A G.at' G.own g fun", "exact wait_ok A G.at' G.own g st fun")]
OWN = NAMES + ["BaseCode"] + ["Part", "Sem86", "Bytes", "Calls86", "System", "Image"]; mine = lambda t: re.sub(r"(?m)^import (\w+)$", lambda m: "import B" + m[1] if m[1] in OWN else m[0], t)      # their names here: with a B, for desk/proofs has some of the same
for n in NAMES:
    t = ed(ROUND if n == "Round" else read(n), *EDITS.get(n, [])); t = t[:t.index(CUT[n])] + "end Asm\n" if n in CUT else t
    t = re.sub(r"(=|≠|sem|program|rcd 3|rcd_nat 3|cmpi \d) 15\b", r"\1 2", t).replace("0x11000", "0x101000"); put(f"{O}/B{n}.lean", mine(t))
WAIT, SAME, RIGHT = (open(f"{H}/base/{n}.lean").read() for n in ("Wait", "Same", "Right"))
for f in os.listdir(H + "/base"):
  if f.endswith(".lean"): put(f"{O}/{f}", mine(open(f"{H}/base/{f}").read()))
if sys.argv[2:] == ["x86"]:
    code = lambda n: open(f"{H}/../code/{n}.lean").read()
    A3 = "rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; "
    SYSTEM = [("import Shelf\nimport Ready\n", "import Ready\nimport Claim\n"), ("open Proven.Top X86K Code Asm Base Shelf\n", "open Proven.Top X86K Code Asm Base\n"),
        ("  | wait a b h1 h2 h3 h4 h5 h6 h7 => " + A3 + "rw [m] at h5; rw [r8] at h6; exact .wait a b h1 h2 h3 h4 h5 h6 h7\n", "  | wait a b h1 h2 h3 h4 h5 h0 h6 h7 => " + A3 + "rw [m] at h5 h0; rw [r8] at h6; exact .wait a b h1 h2 h3 h4 h5 h0 h6 h7\n"
         "  | make a h1 h2 h3 h4 h5 h6 h7 => " + A3 + "rw [r8] at h4; rw [r9] at h5; rw [r10] at h6; exact .make a h1 h2 h3 h4 h5 h6 h7\n  | every h1 h2 h3 h4 => " + A3 + "rw [r8] at h4; exact .every h1 h2 h3 h4\n  | now a h1 h2 h3 h4 => " + A3 + "exact .now a h1 h2 h3 h4\n"),
        ("obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h", "obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h"), ("at h2 h3 h4 h5 h6 h7 h8 h9 h10\n", "at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14\n"), ("h7, h8, h9, fun y z => h10 y (q z)⟩", "h7, h8, h9, h10, h11, h12, fun y z => h13 y (q z), fun y z => h14 y (q z)⟩")]
    s = ed(code("System"), *SYSTEM); i, j = s.index("/-- each picture that was on the screen when"), s.index("/-- **how the machine is when the base begins**"); s = s[:i] + s[j:s.index("/-- **the screen can be trusted, for the bytes")]
    g = ed(code("Image"), ("small : font.length ≤ 65536", "small : font.length ≤ 1048576"), ("g6 : PROGRAMS - START = 81920", f"g6 : PROGRAMS - START = {0x3000 + 0x101000}"), ("g7 : PROGRAMS = 2147565568", f"g7 : PROGRAMS = {0x80003000 + 0x101000}")); g = g[:g.index("/-- **all that is assumed, in one list.**")]
    for n, u in ("Part", code("Part")), ("Sem86", code("Sem86")), ("Bytes", code("Bytes")), ("Calls86", code("Calls86")), ("System", s), ("Image", g):
        put(f"{O}/B{n}.lean", mine(u.replace("0x11000", "0x101000") + ("end Bytes\n" if n in ("System", "Image") else "")))
    for n in ["Assumed86", "Wrong86" if base.BAD else "OnX86", "OneAnswer"]: put(f"{O}/{n}.lean", mine(open(H + (f"/base/bad/{base.BAD}86.lean" if n == "Wrong86" else f"/base/x86/{n}.lean")).read()))
if base.BAD:      # the same files for a base with a mistake; what is changed in them is only this
    def again(f, *rs): t = ed(open(f"{O}/{f}.lean").read(), *rs); put(f"{O}/{f}.lean", t)
    W = base.FIRST if base.BAD == "first" else base.LATE; own = lambda t: t.replace("(W + ", "(Code.W + ")
    if base.BAD == "first":
        again("BReady", W, ("1649267441666", "0"), ("12884901888", "21474836480"), ("rcd 3 2 384 0", "rcd 5 0 0 0")); names = ["Right"]
    else:
        again("Wait", (own(W[0]), own(W[1])), ("  | .tick t => { s with mem := write (write s.mem (CELLS + 40) (t.getD (List.replicate 16 0))) (CELLS + 32) (word 1) }", "  | .tick _ => { s with mem := write (write s.mem (CELLS + 24) (word 0)) (CELLS + 32) (word 0) }"),
            (WAIT[WAIT.index("        have l16"):WAIT.index("      rw [at_217]")], """        have T3 := T2.move (c' := ⟨q, z, write c2.mem (Code.W + (CELLS + 24)) (word 0)⟩) (CELLS + 24) _ (by rw [word_len]; decide) rfl
        exact ⟨by decide +kernel, k _ (T3.move (CELLS + 32) (word 0) (by rw [word_len]; decide) rfl)⟩
"""))
        again("Same", ("def made : Happen → Desk.Event := event\n", "def made : Happen → Desk.Event | .key x => event (.key x) | .tick _ => .key 0\n"), ("  | tick t => cases t with | none => exact List.length_replicate | some t => exact h t rfl\n", "  | tick t => exact (by decide : (0 : Nat) < 65536)\n"),
            (SAME[SAME.index("    refine ⟨?_, L.screen⟩; show Base.write M.mem (Base.CELLS + 32)"):SAME.index("theorem letter_small")], """    refine ⟨?_, L.screen⟩; show Base.write M.mem (Base.CELLS + 24) (Desk.le8 0 ++ Desk.le8 0) = Base.write (Base.write s.mem (Base.CELLS + 24) (Base.word 0)) (Base.CELLS + 32) (Base.word 0)
    have := write_append s.mem (Base.CELLS + 24) (Base.word 0) (Base.word 0)
    rw [L.mem, le8_same 0 (by decide)]; exact this.symm
"""))
        again("Right", (RIGHT[RIGHT.index("/-- **the claim is true of our base."):RIGHT.index("end Asm")], "")); names = []
    for n in names: os.remove(f"{O}/{n}.lean")
    put(f"{O}/Wrong.lean", mine(open(f"{H}/base/bad/{base.BAD}.lean").read()))
put(O + "/BBaseCode.lean", re.sub(r"(?s)/-- base.lean CODEDIR.*", "", base.b))
