-- SPDX-License-Identifier: GPL-2.0-only
import Ways
import BaseCode
/-! # The programs, one line for each
In the order of `Code.names` in start/base.lean: the name, the function of our text, and for which inputs it always answers. code/x86.sh proves each line from nano's own proof of that text. -/
namespace Shelf
structure Prog where
  name : String
  m : List UInt8 → List UInt8
  /-- for an input of at most 1 MiB with this it does not give up -/
  ok : List UInt8 → Prop
/-- its output is not over nano's limit -/
def short (m : List UInt8 → List UInt8) (x : List UInt8) : Prop := (m x).length ≤ 2 ^ 21
def always (_ : List UInt8) : Prop := True
def shelf : List Prog := [
  ⟨"step", Step.m, short Step.m⟩,
  ⟨"cat", Tool.cat.m, short Tool.cat.m⟩,
  ⟨"echo", Tool.echo.m, short Tool.echo.m⟩,
  ⟨"grep", Tool.grep.m, short Tool.grep.m⟩,
  ⟨"head", Tool.head.m, short Tool.head.m⟩,
  ⟨"sort", Tool.sort.m, fun x => short Tool.sort.m x ∧ (x.drop 1).count 10 ≤ 100000⟩,
  ⟨"wc", Tool.wc.m, short Tool.wc.m⟩,
  ⟨"tail", Tool.tail.m, short Tool.tail.m⟩,
  ⟨"fat", Fat.m, always⟩,
  ⟨"pixels", Pixels.m, short Pixels.m⟩,
  ⟨"dir", Dir.m, always⟩,
  ⟨"path", Path.m, fun x => x.length ≤ 2 ^ 17⟩,
  ⟨"list", Entries.m, always⟩,
  ⟨"once", Once.m, always⟩,
  ⟨"tree", Tree.m, fun x => (rd x 3 * 65536 + rd x 4 * 256 + rd x 5).toNat ≤ 500000⟩,
  ⟨"drive", Drive.m, always⟩,
  ⟨"swap", Swap.m, always⟩,
  ⟨"hex", Tool.hex.m, short Tool.hex.m⟩,
  ⟨"sha256sum", Tool.sha256sum.m, short Tool.sha256sum.m⟩,
  ⟨"strings", Tool.strings.m, short Tool.strings.m⟩,
  ⟨"cmp", Tool.cmp.m, short Tool.cmp.m⟩,
  ⟨"du", Tool.du.m, short Tool.du.m⟩,
  ⟨"help", Tool.help.m, short Tool.help.m⟩,
  ⟨"basename", Tool.basename.m, short Tool.basename.m⟩,
  ⟨"cal", Tool.cal.m, short Tool.cal.m⟩,
  ⟨"dirname", Tool.dirname.m, short Tool.dirname.m⟩,
  ⟨"expr", Tool.expr.m, short Tool.expr.m⟩,
  ⟨"false", Tool.false.m, short Tool.false.m⟩,
  ⟨"test", Tool.test.m, short Tool.test.m⟩,
  ⟨"true", Tool.true.m, short Tool.true.m⟩,
  ⟨"asa", Tool.asa.m, short Tool.asa.m⟩,
  ⟨"cksum", Tool.cksum.m, short Tool.cksum.m⟩,
  ⟨"cut", Tool.cut.m, short Tool.cut.m⟩,
  ⟨"dd", Tool.dd.m, short Tool.dd.m⟩,
  ⟨"expand", Tool.expand.m, short Tool.expand.m⟩,
  ⟨"fold", Tool.fold.m, short Tool.fold.m⟩,
  ⟨"iconv", Tool.iconv.m, short Tool.iconv.m⟩,
  ⟨"nl", Tool.nl.m, short Tool.nl.m⟩,
  ⟨"od", Tool.od.m, short Tool.od.m⟩,
  ⟨"unexpand", Tool.unexpand.m, short Tool.unexpand.m⟩,
  ⟨"uniq", Tool.uniq.m, short Tool.uniq.m⟩,
  ⟨"uuencode", Tool.uuencode.m, short Tool.uuencode.m⟩]
theorem in_order : shelf.map (·.name) = Code.names := rfl
theorem many : shelf.length = MANY := rfl
/-- **a tool gives up only if its output is too long, or, `sort`, its lines too many** -/
def tidy (k : UInt8) (p : Prog) : Prop := p.m = Step.program k ∧ ∀ x, (Step.program k x).length ≤ 2 ^ 21 → (k = 5 → (x.drop 1).count 10 ≤ 100000) → p.ok x
theorem tools_by : ∀ n < Step.names.length, ∃ h : Step.place (n + 1).toUInt8 < shelf.length, tidy (n + 1).toUInt8 shelf[Step.place (n + 1).toUInt8] := by
  intro n hn
  repeat (rcases n with _ | n; · first | exact ⟨by decide, rfl, fun x h _ => h⟩ | exact ⟨by decide, rfl, fun x h q => ⟨h, q rfl⟩⟩)
  exact absurd hn (by simp only [Step.names, List.length_cons, List.length_nil]; omega)
theorem tools (k : UInt8) (h1 : 1 ≤ k) (h2 : k ≤ TOOLS) : ∃ h : Step.place k < shelf.length, tidy k shelf[Step.place k] := by
  have n1 := UInt8.le_iff_toNat_le.1 h1; have n2 := UInt8.le_iff_toNat_le.1 h2; simp only [UInt8.reduceToNat] at n1 n2
  have e : (k.toNat - 1 + 1).toUInt8 = k := by rw [Nat.sub_add_cancel n1]; simp
  have := tools_by (k.toNat - 1) (by simp only [Step.names, List.length_cons, List.length_nil]; omega); rw [e] at this; exact this
/-- the functions of our programs, by their numbers -/
def our (k : Nat) (x : List UInt8) : List UInt8 := (shelf[k]?.map (·.m x)).getD []
theorem our_of {k : Nat} {n m ok} (h : shelf[k]? = some ⟨n, m, ok⟩) (x : List UInt8) : our k x = m x := by unfold our; rw [h]; rfl
theorem our_inner (x : List UInt8) : our 0 x = Step.m x ∧ our 8 x = Fat.m x ∧ our 9 x = Pixels.m x ∧ our 10 x = Dir.m x ∧ our 11 x = Path.m x ∧ our 12 x = Entries.m x ∧ our 13 x = Once.m x ∧ our 14 x = Tree.m x ∧ our 15 x = Drive.m x ∧ our 16 x = Swap.m x :=
  ⟨our_of (n := "step") rfl x, our_of (n := "fat") rfl x, our_of (n := "pixels") rfl x, our_of (n := "dir") rfl x, our_of (n := "path") rfl x, our_of (n := "list") rfl x, our_of (n := "once") rfl x, our_of (n := "tree") rfl x, our_of (n := "drive") rfl x, our_of (n := "swap") rfl x⟩
theorem our_tool (k : UInt8) (h1 : 1 ≤ k) (h2 : k ≤ TOOLS) (x : List UInt8) : our (Step.place k) x = Step.program k x := by
  obtain ⟨h, t, _⟩ := tools k h1 h2; unfold our; rw [List.getElem?_eq_getElem h, ← t]; rfl
end Shelf
