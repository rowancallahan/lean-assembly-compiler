-- SPDX-License-Identifier: GPL-2.0-only
import Scan
import Many
/-! # nano/step.lean finds the tool, the words and the file on the tape -/
namespace Step
/-- what stands on the tape from an item on -/
def back (its : List (Bool × Text)) (cs : List ICmd) : List UInt8 := encItems its ++ tapeOf cs
def Letters (t : Text) : Prop := ∀ b ∈ t, 32 ≤ b
def tag (f : Bool) : UInt8 := if f then 2 else 1
theorem back_cons (f : Bool) (t : Text) (its : List (Bool × Text)) (cs : List ICmd) : back ((f, t) :: its) cs = (tag f :: t) ++ back its cs := by simp [back, encItems, tag]
theorem past_eq (t : Text) : ∀ (n : Nat) (x : List UInt8) (p q : UInt64), Seg x p q t → Letters t → rd x q < 4 → t.length ≤ n → past n x p = q := by
  induction t with
  | nil => intro n x p q h _ h0 _; cases h.nil_eq; cases n <;> simp [past, h0]
  | cons b t ih =>
    intro n x p q h hl h0 hn; obtain ⟨_, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb : ¬ b.toUInt64 < 4 := by have := UInt8.le_iff_toNat_le.1 (hl b (by simp)); simp [UInt64.lt_iff_toNat_lt] at this ⊢; omega
      rw [past, h2, if_neg hb]; exact ih n x _ q h3 (fun c hc => hl c (by simp [hc])) h0 (by simpa using hn)
/-- the byte at a place where the tape goes on with `r` -/
theorem rd_head {x p z r} (h : Seg x p z r) (hz : rd x z = 0) : rd x p = (r.head?.getD 0).toUInt64 := by
  cases r with
  | nil => rw [h.nil_eq, hz]; rfl
  | cons b r => exact h.cons.2.1
theorem back_head (its : List (Bool × Text)) (cs : List ICmd) : (back its cs).head?.getD 0 = match its with | i :: _ => tag i.1 | [] => (match cs with | _ :: _ => 3 | [] => 0) := by
  cases its with
  | cons i its => obtain ⟨f, t⟩ := i; rw [back_cons]; rfl
  | nil => cases cs <;> rfl
theorem back_small (its : List (Bool × Text)) (cs : List ICmd) : ((back its cs).head?.getD 0).toUInt64 < 4 := by
  rw [back_head]; cases its with
  | cons i its => obtain ⟨f, t⟩ := i; cases f <;> (dsimp only; decide)
  | nil => cases cs <;> (dsimp only; decide)
/-- one item, or the tool: its letters, and the place behind them -/
theorem item_step {x p z k t its cs} (h : Seg x p z (k :: t ++ back its cs)) (hz : rd x z = 0) (ht : Letters t) :
    Seg x (p + 1) (after x p) t ∧ Seg x (after x p) z (back its cs) ∧ rd x p = k.toUInt64 ∧ (after x p).toNat = p.toNat + 1 + t.length := by
  obtain ⟨_, h2, h3, h4⟩ := h.cons
  obtain ⟨q, g1, g2⟩ := Seg.append h3
  have : after x p = q := past_eq t _ x _ q g1 ht (by rw [rd_head g2 hz]; exact back_small its cs) g1.fuel
  rw [this]; exact ⟨g1, g2, h2, by have := g1.le; omega⟩
def Its (its : List (Bool × Text)) : Prop := ∀ i ∈ its, Letters i.2
theorem encItems_len (its : List (Bool × Text)) : its.length ≤ (encItems its).length := by
  induction its with
  | nil => simp
  | cons i its ih => simp [encItems] at ih ⊢; omega
/-- `seek`: the first item of the kind `f`, or the end of the command -/
theorem seek_eq (f : Bool) (its : List (Bool × Text)) : ∀ (n : Nat) (x : List UInt8) (p z : UInt64) (cs : List ICmd), Seg x p z (back its cs) → rd x z = 0 → Its its → its.length ≤ n →
    (∃ u t r, its = u ++ (f, t) :: r ∧ (∀ i ∈ u, i.1 = !f) ∧ Seg x p (seek n x (tag f).toUInt64 p) (encItems u) ∧ Seg x (seek n x (tag f).toUInt64 p) z (tag f :: t ++ back r cs) ∧ rd x (seek n x (tag f).toUInt64 p) = (tag f).toUInt64) ∨
    ((∀ i ∈ its, i.1 = !f) ∧ Seg x p (seek n x (tag f).toUInt64 p) (encItems its) ∧ Seg x (seek n x (tag f).toUInt64 p) z (tapeOf cs) ∧ rd x (seek n x (tag f).toUInt64 p) ≠ (tag f).toUInt64) := by
  induction its with
  | nil =>
    intro n x p z cs h hz _ _
    have hr := rd_head h hz; rw [back_head] at hr
    have hs : seek n x (tag f).toUInt64 p = p := by cases n with
      | zero => rfl
      | succ n => rw [seek, hr]; cases cs <;> simp
    rw [hs]; have hle := h.le
    refine .inr ⟨by simp, Seg.none h.1 (by omega), by simpa [back, encItems] using h, ?_⟩
    rw [hr]; cases cs <;> cases f <;> (dsimp only; decide)
  | cons i its ih =>
    intro n x p z cs h hz hi hn; obtain ⟨g, t⟩ := i
    rw [back_cons] at h
    obtain ⟨h1, h2, h3, h4⟩ := item_step h hz (hi (g, t) (by simp))
    have hle := h.le
    cases n with
    | zero => simp at hn
    | succ n =>
      by_cases hg : g = f
      · subst hg
        have hs : seek (n + 1) x (tag g).toUInt64 p = p := by rw [seek, h3]; simp
        rw [hs]; exact .inl ⟨[], t, its, rfl, by simp, Seg.none h.1 (by omega), h, h3⟩
      · have hs : seek (n + 1) x (tag f).toUInt64 p = seek n x (tag f).toUInt64 (after x p) := by rw [seek, h3, if_neg]; cases g <;> cases f <;> simp at hg ⊢ <;> decide
        have hg' : g = !f := by cases g <;> cases f <;> simp at hg ⊢
        have first : Seg x p (after x p) (encItems [(g, t)]) := by
          have : encItems [(g, t)] = [tag g] ++ t := by simp [encItems, tag]
          rw [this]; refine Seg.join (k := p + 1) ?_ h1
          obtain ⟨_, _, c3, c4⟩ := h.cons
          refine ⟨h.1, ?_, by simp [c4], by have := c3.le; omega⟩
          have a1 := h.2.1; have a2 := c3.2.1; rw [a1, a2]; simp
        have join : ∀ (u : List (Bool × Text)) q, Seg x (after x p) q (encItems u) → Seg x p q (encItems ((g, t) :: u)) := fun u q hu => (Seg.join first hu).of_eq (by simp [encItems])
        rw [hs]
        rcases ih n x _ z cs h2 hz (fun i hi' => hi i (by simp [hi'])) (by simpa using hn) with ⟨u, t', r, k1, k2, k3, k4, k5⟩ | ⟨k2, k3, k4, k5⟩
        · exact .inl ⟨(g, t) :: u, t', r, by rw [k1]; rfl, fun i hi => by rcases List.mem_cons.1 hi with rfl | hi; exact hg'; exact k2 i hi, join u _ k3, k4, k5⟩
        · exact .inr ⟨fun i hi => by rcases List.mem_cons.1 hi with rfl | hi; exact hg'; exact k2 i hi, join its _ k3, k4, k5⟩
theorem seek_end (its : List (Bool × Text)) : ∀ (n : Nat) (x : List UInt8) (p z : UInt64) (cs : List ICmd), Seg x p z (back its cs) → rd x z = 0 → Its its → its.length ≤ n →
    Seg x (seek n x 3 p) z (tapeOf cs) := by
  induction its with
  | nil =>
    intro n x p z cs h hz _ _
    have hr := rd_head h hz; rw [back_head] at hr
    have hs : seek n x 3 p = p := by cases n with
      | zero => rfl
      | succ n => rw [seek, hr]; cases cs <;> simp
    rw [hs]; simpa [back, encItems] using h
  | cons i its ih =>
    intro n x p z cs h hz hi hn; obtain ⟨g, t⟩ := i
    rw [back_cons] at h
    obtain ⟨h1, h2, h3, h4⟩ := item_step h hz (hi (g, t) (by simp))
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [seek, h3, if_neg (by cases g <;> decide)]
      exact ih n x _ z cs h2 hz (fun i hi' => hi i (by simp [hi'])) (by simpa using hn)
/-- the words of a command -/
def argsOf (its : List (Bool × Text)) : List Text := (its.filter (!·.1)).map (·.2)
theorem argsOf_skip (u r : List (Bool × Text)) (h : ∀ i ∈ u, i.1 = true) : argsOf (u ++ r) = argsOf r := by
  have : u.filter (!·.1) = [] := List.filter_eq_nil_iff.2 fun i hi => by simp [h i hi]
  simp [argsOf, this]
theorem fuel_items {x p z its cs} (h : Seg x p z (back its cs)) : its.length ≤ len' x := Nat.le_trans (Nat.le_trans (encItems_len its) (by simp [back])) h.fuel
/-- the three loops over the words -/
theorem words_eq (m : Nat) : ∀ (its : List (Bool × Text)) (n : Nat) (x : List UInt8) (p z : UInt64) (cs : List ICmd), its.length ≤ m → Seg x p z (back its cs) → rd x z = 0 → Its its → its.length ≤ n →
    (∀ a : UInt64, a.toNat + its.length < 2 ^ 40 → (args n x p a).toNat = a.toNat + (argsOf its).length) ∧
    (∀ a : UInt64, a.toNat + (encItems its).length < 2 ^ 40 → (size1 n x p a).toNat = a.toNat + (words (argsOf its)).length ∧ (words (argsOf its)).length ≤ (encItems its).length) ∧
    (∀ o, word n x p o = o ++ words (argsOf its)) := by
  induction m with
  | zero =>
    intro its n x p z cs hm h hz hi _
    have : its = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have hr := rd_head h hz; rw [back_head] at hr
    have hs : ∀ n, seek n x 1 p = p := fun n => by cases n with
      | zero => rfl
      | succ n => rw [seek, hr]; cases cs <;> simp
    have h1 : ¬ (rd x p == 1) = true := by rw [hr]; cases cs <;> (dsimp only; decide)
    refine ⟨fun a _ => ?_, fun a _ => ?_, fun o => ?_⟩ <;> cases n <;> simp [args, size1, word, hs, h1, argsOf, words]
  | succ m ih =>
    intro its n x p z cs hm h hz hi hn
    cases n with
    | zero =>
      have : its = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨fun a _ => by simp [args, argsOf], fun a _ => by simp [size1, argsOf, words], fun o => by simp [word, argsOf, words]⟩
    | succ n =>
      rcases seek_eq false its (len' x) x p z cs h hz hi (fuel_items h) with ⟨u, t, r, k1, k2, k3, k4, k5⟩ | ⟨k2, _, _, k5⟩
      · rw [show (tag false).toUInt64 = 1 from rfl] at k3 k4 k5
        have hu : argsOf its = t :: argsOf r := by rw [k1, argsOf_skip _ _ (by simpa using k2)]; rfl
        have he : (encItems its).length = (encItems u).length + 1 + t.length + (encItems r).length := by rw [k1]; simp [encItems]; omega
        have hl : its.length = u.length + 1 + r.length := by rw [k1]; simp; omega
        obtain ⟨g1, g2, g3, g4⟩ := item_step k4 hz (hi (false, t) (by rw [k1]; simp))
        obtain ⟨i1, i2, i3⟩ := ih r n x (after x (seek (len' x) x 1 p)) z cs (by omega) g2 hz (fun i hi' => hi i (by rw [k1]; simp [hi'])) (by omega)
        refine ⟨fun a ha => ?_, fun a ha => ?_, fun o => ?_⟩
        · have e := add_nat a 1 (by simp; omega)
          rw [args]; simp only [k5]; rw [if_pos (by decide), i1 _ (by rw [e]; simp; omega), e, hu]; simp; omega
        · have e1 : (after x (seek (len' x) x 1 p) - seek (len' x) x 1 p).toNat = 1 + t.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), g4]; omega
          have e := add_nat a (after x (seek (len' x) x 1 p) - seek (len' x) x 1 p) (by rw [e1]; omega)
          obtain ⟨j1, j2⟩ := i2 (a + (after x (seek (len' x) x 1 p) - seek (len' x) x 1 p)) (by rw [e, e1]; omega)
          rw [size1]; simp only [k5]; rw [if_pos (by decide), j1, e, e1, hu]
          simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at j2 ⊢; omega
        · rw [word]; simp only [k5]; rw [if_pos (by decide), i3, copy_all g1, hu]; simp [words, put]
      · rw [show (tag false).toUInt64 = 1 from rfl] at k5
        have hu : argsOf its = [] := by have := argsOf_skip its [] (by simpa using k2); simpa [argsOf] using this
        have h1 : ¬ (rd x (seek (len' x) x 1 p) == 1) = true := by simpa using k5
        refine ⟨fun a _ => ?_, fun a _ => ?_, fun o => ?_⟩
        · rw [args]; rw [if_neg h1, hu]; rfl
        · rw [size1]; rw [if_neg h1, hu]; simp [words]
        · rw [word]; rw [if_neg h1, hu]; simp [words]
/-! ## The command that an item list stands for -/
theorem add_args (its : List (Bool × Text)) : ∀ c : Command, (its.foldl add c).args = c.args ++ argsOf its ∧ (its.foldl add c).tool = c.tool := by
  induction its with
  | nil => intro c; simp [argsOf]
  | cons i its ih =>
    intro c; obtain ⟨f, t⟩ := i; rw [List.foldl_cons, (ih _).1, (ih _).2]
    cases f <;> simp [add, argsOf]
theorem cmd_args (c : ICmd) : c.cmd.args = argsOf c.items ∧ c.cmd.tool = c.tool := by
  obtain ⟨h1, h2⟩ := add_args c.items ⟨c.tool, [], none⟩; exact ⟨by rw [ICmd.cmd, h1]; rfl, h2⟩
theorem add_file (its : List (Bool × Text)) : ∀ c : Command, (∀ i ∈ its, i.1 = false) → (its.foldl add c).file = c.file := by
  induction its with
  | nil => intro c _; rfl
  | cons i its ih => intro c h; obtain ⟨f, t⟩ := i; have : f = false := h (f, t) (by simp); subst this; rw [List.foldl_cons, ih _ fun i hi => h i (by simp [hi])]; rfl
theorem count_zero (its : List (Bool × Text)) (h : fileCount its = 0) : ∀ i ∈ its, i.1 = false := by
  intro i hi; have := List.eq_nil_of_length_eq_zero h; have := List.filter_eq_nil_iff.1 this i hi; simpa using this
theorem cmd_file (c : ICmd) (h : fileCount c.items ≤ 1) : (∀ u t r, c.items = u ++ (true, t) :: r → (∀ i ∈ u, i.1 = false) → c.cmd.file = some t) ∧ ((∀ i ∈ c.items, i.1 = false) → c.cmd.file = none) := by
  refine ⟨fun u t r q hu => ?_, fun q => by rw [ICmd.cmd, add_file _ _ q]⟩
  have : fileCount r = 0 := by
    rw [q] at h; simp only [fileCount, List.filter_append, List.length_append, List.filter_cons, if_true, List.length_cons] at h; unfold fileCount; omega
  rw [ICmd.cmd, q, List.foldl_append, List.foldl_cons, add_file r _ (count_zero r this)]; rfl

/-! ## The name of the tool -/
theorem named_eq (t : Text) : ∀ (n : Nat) (x : List UInt8) (p q s : UInt64), Seg x p q t → Letters t → rd x q < 4 → (∀ b ∈ letters n s, 32 ≤ b) → (letters n s).length < n → (named n x p s = 1 ↔ t = letters n s) := by
  intro n; induction n generalizing t with
  | zero => intro x p q s _ _ _ _ h; simp at h
  | succ n ih =>
    intro x p q s h hl h0 hs hn
    rw [named, letters] at *; simp only [beq_iff_eq]
    by_cases s0 : s = 0
    · simp only [s0, if_true]
      cases t with
      | nil => rw [h.nil_eq, if_pos h0]; simp
      | cons b t =>
        have hb : ¬ b.toUInt64 < 4 := by have := UInt8.le_iff_toNat_le.1 (hl b (by simp)); simp [UInt64.lt_iff_toNat_lt] at this ⊢; omega
        rw [h.cons.2.1, if_neg hb]; simp
    · simp only [s0, if_false] at hs hn ⊢
      have e : (s &&& 255) = (s &&& 255).toUInt8.toUInt64 := by
        have : (s &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        apply UInt64.toNat_inj.1; simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; omega
      generalize (s &&& 255).toUInt8 = c at *
      rw [e]
      cases t with
      | nil =>
        rw [h.nil_eq, if_neg]; simp
        intro z; rw [z] at h0; have := UInt8.le_iff_toNat_le.1 (hs c (by simp)); simp [UInt64.lt_iff_toNat_lt] at this h0; omega
      | cons b t =>
        obtain ⟨_, h2, h3, _⟩ := h.cons
        rw [h2]; simp only [u8c]
        by_cases hb : b = c
        · rw [if_pos hb, ih t x _ q _ h3 (fun d hd => hl d (by simp [hd])) h0 (fun d hd => hs d (by simp [hd])) (by simpa using hn)]; simp [hb]
        · rw [if_neg hb]; simp [hb]
/-- **the tools, by their numbers**: the first one is 1. The same order in `tool` of nano/step.lean and in `table` of Loop.lean -/
def names : List Text := [txt "cat", txt "echo", txt "grep", txt "head", txt "sort", txt "wc", txt "tail", txt "hex", txt "sha256sum", txt "strings", txt "cmp", txt "du", txt "help", txt "basename", txt "cal", txt "dirname", txt "expr", txt "false", txt "test", txt "true", txt "asa", txt "cksum", txt "cut", txt "dd", txt "expand", txt "fold", txt "iconv", txt "nl", txt "od", txt "unexpand", txt "uniq", txt "uuencode"]
/-- the number of a tool; 0: there is none with this name -/
def number (t : Text) : UInt64 := UInt64.ofNat ((names.idxOf t + 1) % (names.length + 1))
theorem number_none {t : Text} (h : t ∉ names) : number t = 0 := by unfold number; rw [List.idxOf_eq_length h, Nat.mod_self]; rfl
theorem tool_all {x p q t} (h : Seg x p q t) (hl : Letters t) (h0 : rd x q < 4) : tool x p = if t = txt "ls" then 254 else if t = txt "find" then 255 else number t := by
  have key9 : ∀ (s : UInt64) (w : Text), letters 9 s = w → (∀ b ∈ w, 32 ≤ b) → w.length < 9 → (named 9 x p s = 1 ↔ t = w) := fun s w e1 e2 e3 => by
    have := named_eq t 9 x p q s h hl h0 (by rw [e1]; exact e2) (by rw [e1]; exact e3); rw [e1] at this; exact this
  have key : ∀ (s : UInt64) (w : Text), letters 8 s = w → (∀ b ∈ w, 32 ≤ b) → w.length < 8 → (named 8 x p s = 1 ↔ t = w) := fun s w e1 e2 e3 => by
    have := named_eq t 8 x p q s h hl h0 (by rw [e1]; exact e2) (by rw [e1]; exact e3); rw [e1] at this; exact this
  have sha : (rd x p == 115 && named 9 x (p + 1) 0x6d75733635326168 == 1) = true ↔ t = txt "sha256sum" := by
    have e : letters 9 0x6d75733635326168 = txt "ha256sum" := by decide +kernel
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    cases t with
    | nil => constructor
             · intro z; rw [← h.nil_eq] at h0; rw [z.1] at h0; exact absurd h0 (by decide)
             · intro z; exact absurd z (by decide)
    | cons b t =>
      have key := named_eq t 9 x (p + 1) q 0x6d75733635326168 h.cons.2.2.1 (fun d hd => hl d (by simp [hd])) h0 (by rw [e]; decide) (by rw [e]; decide)
      rw [e] at key; rw [key, h.cons.2.1, show (115 : UInt64) = (115 : UInt8).toUInt64 from rfl, u8c, show txt "sha256sum" = 115 :: txt "ha256sum" by decide +kernel, List.cons.injEq]
  unfold tool; simp only [sha]; simp only [beq_iff_eq]
  simp only [key 0x746163 (txt "cat") (by decide +kernel) (by decide) (by decide), key 0x6f686365 (txt "echo") (by decide +kernel) (by decide) (by decide), key 0x70657267 (txt "grep") (by decide +kernel) (by decide) (by decide), key 0x64616568 (txt "head") (by decide +kernel) (by decide) (by decide), key 0x646e6966 (txt "find") (by decide +kernel) (by decide) (by decide), key 0x74726f73 (txt "sort") (by decide +kernel) (by decide) (by decide), key 0x6377 (txt "wc") (by decide +kernel) (by decide) (by decide), key 0x6c696174 (txt "tail") (by decide +kernel) (by decide) (by decide), key 0x73676e69727473 (txt "strings") (by decide +kernel) (by decide) (by decide), key 0x706d63 (txt "cmp") (by decide +kernel) (by decide) (by decide), key 0x7564 (txt "du") (by decide +kernel) (by decide) (by decide), key 0x706c6568 (txt "help") (by decide +kernel) (by decide) (by decide), key 0x786568 (txt "hex") (by decide +kernel) (by decide) (by decide), key 0x617361 (txt "asa") (by decide +kernel) (by decide) (by decide), key 0x6d75736b63 (txt "cksum") (by decide +kernel) (by decide) (by decide), key 0x747563 (txt "cut") (by decide +kernel) (by decide) (by decide), key 0x6464 (txt "dd") (by decide +kernel) (by decide) (by decide), key 0x646e61707865 (txt "expand") (by decide +kernel) (by decide) (by decide), key 0x646c6f66 (txt "fold") (by decide +kernel) (by decide) (by decide), key 0x766e6f6369 (txt "iconv") (by decide +kernel) (by decide) (by decide), key 0x6c6e (txt "nl") (by decide +kernel) (by decide) (by decide), key 0x646f (txt "od") (by decide +kernel) (by decide) (by decide), key9 0x646e617078656e75 (txt "unexpand") (by decide +kernel) (by decide) (by decide), key 0x71696e75 (txt "uniq") (by decide +kernel) (by decide) (by decide), key9 0x65646f636e657575 (txt "uuencode") (by decide +kernel) (by decide) (by decide), key9 0x656d616e65736162 (txt "basename") (by decide +kernel) (by decide) (by decide), key 0x6c6163 (txt "cal") (by decide +kernel) (by decide) (by decide), key 0x656d616e726964 (txt "dirname") (by decide +kernel) (by decide) (by decide), key 0x72707865 (txt "expr") (by decide +kernel) (by decide) (by decide), key 0x65736c6166 (txt "false") (by decide +kernel) (by decide) (by decide), key 0x74736574 (txt "test") (by decide +kernel) (by decide) (by decide), key 0x65757274 (txt "true") (by decide +kernel) (by decide) (by decide), key 0x736c (txt "ls") (by decide +kernel) (by decide) (by decide)]
  by_cases c : t = txt "ls"
  · subst c; decide
  by_cases c' : t = txt "find"
  · subst c'; decide
  simp only [if_neg c, if_neg c']
  by_cases n : t ∈ names
  · exact (by decide +kernel : ∀ t ∈ names, (if t = txt "cat" then 1 else if t = txt "echo" then 2 else if t = txt "grep" then 3 else if t = txt "head" then 4 else if t = txt "sort" then 5 else if t = txt "wc" then 6 else if t = txt "tail" then 7 else if t = txt "hex" then 8 else if t = txt "sha256sum" then 9 else if t = txt "strings" then 10 else if t = txt "cmp" then 11 else if t = txt "du" then 12 else if t = txt "help" then 13 else if t = txt "basename" then 14 else if t = txt "cal" then 15 else if t = txt "dirname" then 16 else if t = txt "expr" then 17 else if t = txt "false" then 18 else if t = txt "test" then 19 else if t = txt "true" then 20 else if t = txt "asa" then 21 else if t = txt "cksum" then 22 else if t = txt "cut" then 23 else if t = txt "dd" then 24 else if t = txt "expand" then 25 else if t = txt "fold" then 26 else if t = txt "iconv" then 27 else if t = txt "nl" then 28 else if t = txt "od" then 29 else if t = txt "unexpand" then 30 else if t = txt "uniq" then 31 else if t = txt "uuencode" then 32 else 0 : UInt64) = number t) t n
  · rw [number_none n]; simp only [names, List.mem_cons, List.not_mem_nil, or_false, not_or] at n; simp [n]
theorem tool_eq {x p q t} (h : Seg x p q t) (hl : Letters t) (h0 : rd x q < 4) (hn : ¬ Lists t) : tool x p = number t := by rw [tool_all h hl h0, if_neg (fun z => hn (.inl z)), if_neg (fun z => hn (.inr z))]
theorem tool_ls {x p q t} (h : Seg x p q t) (hl : Letters t) (h0 : rd x q < 4) (hn : Lists t) : 253 < tool x p ∧ (tool x p == 255) = decide (t = txt "find") := by rw [tool_all h hl h0]; rcases hn with rfl | rfl <;> decide
theorem number_cases (t : Text) : number t = 0 ∨ t ∈ names := by by_cases h : t ∈ names; exact .inr h; exact .inl (number_none h)
/-- what holds for the names, and where there is none, holds always -/
theorem by_name {P : Text → Prop} (h : ∀ t ∈ names, P t) (h0 : ∀ t, number t = 0 → t ∉ names → P t) (t : Text) : P t := by
  by_cases c : t ∈ names
  · exact h t c
  · exact h0 t ((number_cases t).resolve_right c) c
theorem filed_eq (t : Text) : filed (number t) = if OfFiles t then 1 else 0 :=
  by_name (P := fun t => filed (number t) = if OfFiles t then 1 else 0) (by decide +kernel) (fun t h c => by rw [h, if_neg (fun z => c (by rcases z with rfl | rfl <;> decide))]; rfl) t
theorem filed_one (t : Text) : (filed (number t) == 1) = decide (OfFiles t) ∧ (filed (number t) == 0) = !decide (OfFiles t) := by rw [filed_eq]; by_cases c : OfFiles t <;> simp [c]
theorem files_number {t : Text} (h : OfFiles t) : number t ≠ 0 ∧ number t ≠ 2 ∧ number t ≠ 5 ∧ ¬ Lists t := by rcases h with rfl | rfl <;> decide +kernel
theorem number_echo (t : Text) : number t = 2 ↔ t = txt "echo" :=
  by_name (P := fun t => number t = 2 ↔ t = txt "echo") (by decide +kernel) (fun t h c => by rw [h]; exact ⟨fun z => absurd z (by decide), fun z => absurd (by rw [z]; decide) c⟩) t
theorem number_late (t : Text) : (11 < number t ∧ number t < 21) ↔ t = txt "du" ∨ t ∈ alone :=
  by_name (P := fun t => (11 < number t ∧ number t < 21) ↔ t = txt "du" ∨ t ∈ alone) (by decide +kernel) (fun t h c => by
    rw [h]; exact ⟨fun z => absurd z.1 (by decide), fun z => absurd ((by decide +kernel : ∀ t ∈ txt "du" :: alone, t ∈ names) t (List.mem_cons.2 z)) c⟩) t
theorem not_eight (t : Text) : ¬ 253 < number t := by_name (P := fun t => ¬ 253 < number t) (by decide +kernel) (fun t h _ => by rw [h]; decide) t
theorem not_ls {t : Text} (h : number t ≠ 0) : ¬ Lists t := by rintro (rfl | rfl) <;> exact h (by decide)
end Step
