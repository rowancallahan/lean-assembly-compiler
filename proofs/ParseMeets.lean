-- SPDX-License-Identifier: GPL-2.0-only
import ParseTape
import ParseSize
/-! # nano/parse.lean answers what spec/Shell.lean says that the typed text means -/
namespace Parse
open Shell (Piece Word Tok Res Simple Cmd)
theorem said_no {c : UInt64} {why : List UInt8} (x : List UInt8) (h : Why c why) : say x (c >>> 32) (put [] 1) = 1 :: why := by rw [say_app, h.2.2]; rfl
theorem said_k {k c : UInt64} {why : List UInt8} (x : List UInt8) (h : Why c why) (e : c >>> 32 = k) : say x k (put [] 1) = 1 :: why := by rw [← e]; exact said_no x h
theorem known01 (n) : ∀ x i t p z, known n x i t p z = 0 ∨ known n x i t p z = 1 := by
  induction n with
  | zero => intros; exact .inl rfl
  | succ n ih => intro x i t p z; rw [known]; split; exact .inl rfl; split; exact .inr rfl; exact ih _ _ _ _ _
/-- **`parse` answers what the specification says**, for every text that can be typed: `tools` are the names of the tools, `old` the variables that are set -/
theorem parse_eq (tools old : List (List UInt8)) (l : List UInt8) (ht : ∀ a ∈ tools, ToolOk a) (ho : ∀ a ∈ old, Shell.isName a = true) (hl : Typed l) (hb : (names tools ++ names old ++ l).length < 2 ^ 28) :
    Parse.m (names tools ++ names old ++ l) = (Shell.read tools old l).code := by
  generalize hx : names tools ++ names old ++ l = x at hb ⊢
  have R0 : Rest x 0 (names tools ++ (names old ++ l)) := ⟨by omega, by simp, by simp [← hx]⟩
  have lt : tools.length < len' x := by have := names_len tools; have := congrArg List.length hx; simp only [List.length_append] at this; unfold len'; omega
  have lo : old.length < len' x := by have := names_len old; have := congrArg List.length hx; simp only [List.length_append] at this; unfold len'; omega
  have ll : l.length < len' x := by have := names_len old; have := congrArg List.length hx; simp only [List.length_append] at this; unfold len'; omega
  have okO : ∀ a ∈ old, NameOk a := fun a ha => ⟨by rintro rfl; exact absurd (ho _ ha) (by decide), fun b hb => (name_all (ho a ha) b hb).1⟩
  have okT : ∀ a ∈ tools, NameOk a := fun a ha => (ht a ha).name
  have R1 := ends_eq tools (len' x) x 0 _ okT R0 lt
  rw [Parse.m, Shell.read]
  unfold Shell.deep Parse.tape Parse.all
  generalize (4000 : Nat) = fuel
  generalize hv : ends (len' x) x 0 = v at R1 ⊢
  have R2 := ends_eq old (len' x) x v _ okO R1 lo
  generalize ends (len' x) x v = s at R2 ⊢
  have LX := lex_eq (len' x) (l.length + 1) .plain none l x s [] R2 hl ll (Nat.lt_succ_self _) (fun z => absurd rfl z)
  have LG := lex_good (l.length + 1) .plain none l
  rw [show opn none = [] from rfl, List.append_nil, show mq .plain = 0 from rfl, show fl none = 0 from rfl, show dig none = 0 from rfl] at LX
  generalize lex (len' x) x s 0 0 0 [] = gl at LX ⊢
  obtain ⟨t0, r0⟩ := gl
  dsimp only
  cases hs : Shell.lex (l.length + 1) .plain none l with
  | more => rw [hs] at LX; rw [if_pos (by rw [show r0 = _ from LX]; decide)]; rfl
  | no why =>
    rw [hs] at LX; have LX : Why _ why := LX
    rw [if_neg (by simpa using LX.2.1), if_pos (by have h : 4294967296 ≤ r0 := LX.1; simp only [bne_iff_ne, ne_eq]; intro z; rw [z] at h; exact absurd h (by decide))]
    exact said_no x LX
  | ok ts =>
    rw [hs] at LX; have LX : (t0, r0) = ([] ++ toks ts, 0) := LX
    rw [List.nil_append] at LX; cases LX
    obtain ⟨gs, sz⟩ := LG ts hl (fun z => absurd rfl z) good_nil hs
    have sl := congrArg List.length hx; simp only [List.length_append] at sl
    have sz : (toks ts).length ≤ 3 * l.length + 1 := by simp only [opn, List.length_nil] at sz; omega
    have szL : L ts ≤ 3 * l.length + 1 := sz
    rw [if_neg (by decide), if_neg (by decide)]
    have T0 : Rest (toks ts) 0 (toks ts) := ⟨by omega, by simp, by simp⟩
    show _ = Res.code (if Shell.lines ts = [] then _ else _)
    by_cases q : Shell.lines ts = []
    · rw [if_pos q, if_pos ((lines_at T0).end'.2 (by rw [q]; rfl))]; rfl
    rw [if_neg q, if_neg fun z => q (toks_nil.1 ((lines_at T0).end'.1 z))]
    have G := (go_eq (t := toks ts) fuel).2.2.2.2 ts 0 (put [] 0) T0 gs
    have Z := (list_len fuel).2.2.2.2 ts
    show _ = Res.code (Shell.list fuel ts >>= _)
    generalize go fuel (toks ts) 4 0 (put [] 0) = g at G ⊢
    obtain ⟨o, e⟩ := g
    dsimp only
    cases hg : Shell.list fuel ts with
    | more => rw [hg] at G; rw [if_pos (by rw [show e = _ from G]; decide)]; rfl
    | no why =>
      rw [hg] at G; have G : Why e why := G
      rw [if_neg (by simpa using G.2.1), if_pos G.1]; exact said_no x G
    | ok cr =>
      obtain ⟨c, r⟩ := cr
      rw [hg] at G; obtain ⟨G1, G2, -, G4⟩ := G
      have G1 : o = 0 :: c.code := G1
      have G4 : FineC c := G4
      have Z := Z c r hg
      clear hg
      have cl : c.code.length < 2 ^ 31 := by clear G1 G2 G4 R0 R1 R2 T0; omega
      clear Z szL sz sl
      have low := G2.low; dsimp only at low G2
      rw [if_neg (by intro z; rw [eq_of_beq z] at low; exact low (by decide)), if_neg low]
      show _ = Res.code (if r ≠ [] then _ else _)
      by_cases q1 : r = []
      case neg => rw [if_pos (G2.lt.2 fun z => q1 (toks_nil.1 z)), if_pos q1]; exact said_k x (by decide +kernel : Why 68719476736 (txt "then, else, fi, do or done without its beginning")) (by decide)
      rw [if_neg fun z => G2.lt.1 z (by rw [q1]; rfl), if_neg (not_not_intro q1)]
      have ol : o.length < 2 ^ 32 := by rw [G1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt cl) (by decide)
      have O0 : Rest o 0 (0 :: c.code) := ⟨ol, by simp, by simp [G1]⟩
      have O1 : Rest o 1 c.code := O0.next
      have f1 := O1.fuel
      -- the tools
      have E1 : (Parse.tools (len' o) x o 1 == 0) = !(c.tools.all (isNamed tools)) := by
        rw [tools_eq c.code (knT tools) (len' o) x o 1 O1 f1 fun q s h => known_eq tools (len' x) x 0 o q 15 _ s (by decide) okT R0 h lt]
        have := tools_code ht c [] G4; rw [List.append_nil] at this; rw [this]; simp [toolsL]
      show _ = Res.code (if ¬ (c.tools.all (isNamed tools)) = true then _ else _)
      rw [E1]
      cases c.tools.all (isNamed tools) with
      | false => rw [if_pos (by rfl), if_pos (by decide)]; exact said_k x (by decide +kernel : Why 90194313216 (txt "no such tool; help lists them")) (by decide)
      | true =>
      rw [if_neg (c := (!true) = true) (by decide), if_neg (c := ¬ true = true) (by decide)]
      -- the names
      have hok : ∀ y u, Shell.isName y = true → ((old.any fun n => (n ++ [4]).isPrefixOf (y ++ 4 :: u)) || givesL (y ++ 4 :: u) (0 :: c.code)) = decide (y ∈ old ++ c.sets) := by
        intro y u hy
        have g := gives_code y u hy c [] G4; rw [List.append_nil] at g
        rw [show (0 :: c.code) = [0] ++ c.code from rfl, gives_skip _ [0] (by decide) (by decide), g]
        have : (old.any fun n => (n ++ [4]).isPrefixOf (y ++ 4 :: u)) = decide (y ∈ old) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
          constructor
          · rintro ⟨n, hn, h⟩; rw [pre4 n y u (name_not (ho n hn) 4 (by decide)) (name_not hy 4 (by decide))] at h; rw [of_decide_eq_true h]; exact hn
          · intro h; exact ⟨y, h, by rw [pre4 y y u (name_not hy 4 (by decide)) (name_not hy 4 (by decide))]; simp⟩
        rw [this]; simp [givesL]
      have E2 : (vars (len' o) x v o 1 == 0) = !(c.reads.all fun y => decide (y ∈ old ++ c.sets)) := by
        rw [vars_eq c.code (fun s => (old.any fun n => (n ++ [4]).isPrefixOf s) || givesL s (0 :: c.code)) x v (len' o) o 1 O1 f1]
        · have := vars_code (ok := fun s => (old.any fun n => (n ++ [4]).isPrefixOf s) || givesL s (0 :: c.code)) (Q := fun y => decide (y ∈ old ++ c.sets)) hok c [] G4; rw [List.append_nil] at this; rw [this]; simp [varsL]
        · intro q s h
          rw [gives_eq (0 :: c.code) (len' o) o 0 q s O0 h O0.fuel]
          have K := known_eq old (len' x) x v o q 4 _ s (by decide) okO R1 h.at lo
          rw [← K]; rcases known01 (len' x) x v o q 4 with w | w <;> rw [show (4 : UInt8).toUInt64 = 4 from rfl, w] <;> simp
      show _ = Res.code (if ¬ (c.reads.all fun y => decide (y ∈ old ++ c.sets)) = true then _ else _)
      rw [E2]
      cases c.reads.all fun y => decide (y ∈ old ++ c.sets) with
      | false => rw [if_pos (by rfl), if_pos (by decide)]; exact said_k x (by decide +kernel : Why 94489280512 (txt "a name that nothing sets")) (by decide)
      | true =>
      rw [if_neg (c := (!true) = true) (by decide), if_neg (c := ¬ true = true) (by decide)]
      -- the stars
      have E3 : (stars (len' o) o 1 0 == 0) = !c.starOk := by
        have := stars_eq c.code (len' o) o 1 false O1 f1; rw [show (if false = true then (1 : UInt64) else 0) = 0 from rfl] at this; rw [this]
        have := stars_code c [] G4; rw [List.append_nil] at this; rw [this]; simp [starsL]
      show _ = Res.code (if ¬ c.starOk = true then _ else _)
      rw [E3]
      cases c.starOk with
      | false => rw [if_pos (by rfl), if_pos (by decide)]; exact said_k x (by decide +kernel : Why 98784247808 (txt "no / and no variable behind * or ?")) (by decide)
      | true => rw [if_neg (c := (!true) = true) (by decide), if_neg (c := ¬ true = true) (by decide)]; exact G1
end Parse
