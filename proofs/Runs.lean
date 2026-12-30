-- SPDX-License-Identifier: GPL-2.0-only
import Loop
/-! # A whole line of commands through the loop = `run` of the specification -/
namespace Step
/-- the specification's step for one command, after its tool is known and its input `inp` has been read -/
def rest1 (D : Disk) (inp : Option Text) (c : Command) : Except Text (UInt8 × Text) :=
  match (if OfFiles c.tool then (if c.args = [] then (match inp with | some i => .ok [i] | none => .error (c.tool ++ sayInput)) else files D limit c.args).map (fun fs => toolOf (number c.tool) [] fs [])
    else if number c.tool = 2 then .ok (toolOf 2 c.args [] []) else match inp with | some i => .ok (toolOf (number c.tool) c.args [] i) | none => .error (c.tool ++ sayInput) : Except Text (UInt8 × Text)) with
  | .error e => .error e
  | .ok R => if fits c.tool inp R.2 then .ok R else .error (c.tool ++ sayBig)
theorem number_sort (n : Text) : number n = 5 ↔ n = txt "sort" := by
  constructor
  · intro h; have hm := ((lookup_eq n).2 (by rw [h]; decide)).1; simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with q | q | q | q | q | q | q | q | q | q | q | q | q <;> rw [q] at h ⊢ <;> revert h <;> decide +kernel
  · intro h; rw [h]; decide +kernel
/-- only `sort` looks at its input -/
theorem fits_eq (n : Text) (inp : Option Text) (out i : Text) (k : UInt64) (hk : number n = k) (h : k ≠ 5 ∨ i = inp.getD []) : fits n inp out = (out.length ≤ limit ∧ ¬(k = 5 ∧ 100000 < i.count 10)) := by
  unfold fits; rw [← number_sort, hk]; rcases h with h | h
  · simp [h]
  · rw [h]
theorem no_ten {c : ICmd} (ok : Ok c) : ∀ w ∈ c.cmd.args, 10 ∉ w := by
  intro w hw h; rw [(cmd_args c).1] at hw; simp only [argsOf, List.mem_map, List.mem_filter] at hw; obtain ⟨i, ⟨h1, _⟩, rfl⟩ := hw
  exact absurd (ok.items i h1 10 h) (by decide)
theorem run1_eq (D : Disk) (before : Option Text) (c : Command) : run1 D before c =
    if number c.tool = 0 then .error (c.tool ++ sayTools) else match c.file with
    | none => rest1 D before c
    | some p => match _root_.read D limit p with | .error e => .error e | .ok f => rest1 D (some f) c := by
  obtain ⟨l1, l2⟩ := lookup_eq c.tool
  have fin : ∀ inp : Option Text, number c.tool ≠ 0 → (do
      let need : Except Text Text := match inp with | some i => .ok i | none => .error (c.tool ++ sayInput)
      let (s, out) ← if OfFiles c.tool then (if c.args = [] then need.map ([·]) else files D limit c.args).map (toolOf (number c.tool) [] · [])
        else if c.tool = txt "echo" then .ok (toolOf (number c.tool) c.args [] []) else need.map (toolOf (number c.tool) c.args [])
      if fits c.tool inp out then .ok (s, out) else .error (c.tool ++ sayBig)) = rest1 D inp c := by
    intro inp h0
    unfold rest1; simp only [number_echo]
    by_cases c1 : OfFiles c.tool
    · simp only [if_pos c1]
      by_cases c2 : c.args = []
      · simp only [if_pos c2]; cases inp <;> rfl
      · simp only [if_neg c2]; cases files D limit c.args <;> rfl
    · simp only [if_neg c1]
      by_cases c2 : c.tool = txt "echo"
      · simp only [if_pos c2, (number_echo _).2 c2]; rfl
      · simp only [if_neg c2]; cases inp <;> rfl
  unfold run1
  by_cases h : number c.tool = 0
  · rw [l1 h, if_pos h]
  · rw [(l2 h).2, if_neg h]
    cases c.file with
    | none => exact fin before h
    | some p => dsimp only; cases _root_.read D limit p with
      | error e => rfl
      | ok f => exact fin (some f) h

variable {x ev : List UInt8} {t : St} {s a d b g : UInt64}
/-- the word or the file that `seek` finds -/
theorem place_eq (h : Here x ev t s a d b g) (c : ICmd) (is : List ICmd) (hl : t.line = tapeOf (c :: is)) (ok : Ok c) :
    (∀ w ws, c.cmd.args = w :: ws → Seg x (seek (len' x) x 1 (after x a) + 1) (after x (seek (len' x) x 1 (after x a))) w) ∧
    (∀ p, c.cmd.file = some p → Seg x (seek (len' x) x 2 (after x a) + 1) (after x (seek (len' x) x 2 (after x a))) p) := by
  have F := first_eq h c is hl ok.tool
  have hz := h.line0
  have fuel := fuel_items F.items
  have s1 := seek_eq false c.items (len' x) x _ _ is F.items hz ok.items fuel
  have s2 := seek_eq true c.items (len' x) x _ _ is F.items hz ok.items fuel
  rw [show (tag false).toUInt64 = 1 from rfl] at s1; rw [show (tag true).toUInt64 = 2 from rfl] at s2
  refine ⟨fun w ws hw => ?_, fun p hp => ?_⟩
  · rw [(cmd_args c).1] at hw
    rcases s1 with ⟨u, y, r, k1, k2, _, k4, _⟩ | ⟨k2, _, _, _⟩
    · rw [k1, argsOf_skip _ _ (by simpa using k2)] at hw
      have : y = w := by simp [argsOf] at hw; exact hw.1
      subst this; exact (item_step k4 hz (ok.items (false, y) (by rw [k1]; simp))).1
    · have := argsOf_skip c.items [] (by simpa using k2); rw [List.append_nil] at this; rw [this] at hw; simp [argsOf] at hw
  · rcases s2 with ⟨u, w, r, k1, k2, _, k4, _⟩ | ⟨k2, _, _, _⟩
    · have := (cmd_file c ok.one).1 u w r k1 (by simpa using k2); rw [hp] at this; have := Option.some.inj this; subst this
      exact (item_step k4 hz (ok.items (true, p) (by rw [k1]; simp))).1
    · have := (cmd_file c ok.one).2 (by simpa using k2); rw [hp] at this; simp at this
theorem argsOf_cons (its : List (Bool × Text)) (w : Text) (ws : List Text) (h : argsOf its = w :: ws) : ∃ u r, its = u ++ (false, w) :: r ∧ (∀ i ∈ u, i.1 = true) ∧ argsOf r = ws := by
  induction its with
  | nil => simp [argsOf] at h
  | cons i its ih =>
    obtain ⟨f, y⟩ := i
    cases f with
    | false => simp [argsOf] at h; exact ⟨[], its, by rw [h.1]; rfl, by simp, by simpa [argsOf] using h.2⟩
    | true => obtain ⟨u, r, h1, h2, h3⟩ := ih (by simpa [argsOf] using h); exact ⟨(true, y) :: u, r, by rw [h1]; rfl, by simpa using h2, h3⟩
theorem ok_drop {c : ICmd} (ok : Ok c) (u r : List (Bool × Text)) (w : Text) (hc : c.items = u ++ (false, w) :: r) : Ok (drop1 u r c) := by
  refine ⟨ok.tool, fun i hi => ok.items i (by rw [hc]; simp [drop1] at hi ⊢; rcases hi with hi | hi <;> simp [hi]), ?_, ?_, ?_⟩
  · have := ok.one; rw [hc] at this; simp [fileCount, drop1] at this ⊢; exact this
  · have := ok.few; rw [hc] at this; simp [drop1] at this ⊢; omega
  · have := ok.short; simp only [ICmd.enc] at this ⊢; rw [hc] at this; simp [drop1, encItems] at this ⊢; omega
def encFiles (gs : List Text) : List UInt8 := gs.flatMap fun f => size4 f.length ++ f
theorem files_cons (D : Disk) (room : Nat) (w : Text) (l : List Text) : files D room (w :: l) = match _root_.read D room w with
    | .error e => .error e
    | .ok f => match files D (room - (f.length + 4)) l with | .error e => .error e | .ok fs => .ok (f :: fs) := by
  rw [files]; cases _root_.read D room w with
  | error e => rfl
  | ok f => dsimp only; show (files D (room - (f.length + 4)) l >>= fun fs => .ok (f :: fs)) = _; cases files D (room - (f.length + 4)) l <;> rfl
theorem outcome_same (t t' : St) (c c' : ICmd) (is : List ICmd) (h1 : t'.cols = t.cols) (h2 : t'.rows = t.rows) (h3 : t'.used = t.used) (h4 : t'.said = t.said) (h5 : t'.grid = t.grid) (h6 : c'.tool = c.tool) (R : Except Text (UInt8 × Text)) :
    outcome t' c' is R = outcome t c is R := by
  cases R with
  | error e => simp only [outcome, St.finish, h1, h2, h5]
  | ok R => simp only [outcome, St.after, h1, h2, h3, h4, h5, h6]
theorem encFiles_snoc (gs : List Text) (f : Text) : encFiles (gs ++ [f]) = encFiles gs ++ (size4 f.length ++ f) := by simp [encFiles]
/-- `cat` asks for its files one after the other -/
theorem cat_loop (D : Disk) (k : Nat) : ∀ (t : St) (c : ICmd) (is : List ICmd) (u r : List (Bool × Text)) (w : Text) (gs : List Text), (argsOf r).length = k → Now t c is → Upto 254 c → OfFiles c.tool → c.items = u ++ (false, w) :: r → (∀ i ∈ u, i.1 = true) →
    (0 :: encFiles gs).length ≤ 900001 + 4 * gs.length → gs.length + k < 255 →
    Reach D (k + 2) (output 1 (size4 (900001 - (0 :: encFiles gs).length) ++ w) { t with phase := 4, text := 0 :: encFiles gs })
      (outcome t c is (match files D (900001 - (0 :: encFiles gs).length) (w :: argsOf r) with
        | .error e => .error e
        | .ok fs => if (toolOf (number c.tool) [] (gs ++ fs) []).2.length ≤ limit ∧ ¬(number c.tool = 5 ∧ 100000 < ([] : Text).count 10) then .ok (toolOf (number c.tool) [] (gs ++ fs) []) else .error (c.tool ++ sayBig))) := by
  induction k with
  | zero =>
    intro t c is u r w gs hk N wl hn hc hu hg hgk
    have ok := N.ok c (by simp)
    have hw : w.length ≤ 254 := wl (false, w) (by rw [hc]; simp)
    have N4 := N.with 4 (0 :: encFiles gs) (by omega)
    have hargs : c.cmd.args = w :: argsOf r := by rw [(cmd_args c).1, hc, argsOf_skip _ _ hu]; rfl
    generalize hroom : 900001 - (0 :: encFiles gs).length = room at *
    have room1 : room ≤ 900000 := by simp at hroom; omega
    refine Reach.next (by decide) (by simp [size4]; omega) (takes_file N4.small room1 hw (by show 1 + room + (0 :: encFiles gs).length ≤ _; omega)) ?_
    rw [reply_file D room w _ (by omega) (by omega), files_cons]
    -- the two errors
    have bad : ∀ (b : Bool) (n : Nat), Reach D n (m (input [if b then 1 else 0] { t with phase := 4, text := 0 :: encFiles gs })) (outcome t c is (.error (w ++ if b then sayBig else sayFile))) := by
      intro b n
      obtain ⟨s, a, d, b', g, H, e⟩ := here4 N4.small N4.zero N4.said rfl [if b then 1 else 0] (by simp)
      rw [e, came_bad N4.small.fit H c is N4.tape ok w b ?_ rfl]; exact Reach.refl _ _
      have := (place_eq H c is N4.tape ok).1 w _ hargs
      rw [H.phase]; exact this
    cases hD : D w with
    | none => simp only [_root_.read, hD, Option.map_none, fileEvent]; exact bad false _
    | some f =>
      by_cases hf : f.length ≤ room
      · simp only [_root_.read, hD, Option.map_some, if_pos hf, fileEvent]
        obtain ⟨s, a, d, b', g, H, e⟩ := here4 N4.small N4.zero N4.said rfl (2 :: f) (by simp only [List.length_cons]; omega)
        rw [e, came_cat H rfl c is N4.tape ok u r w hc hu (files_number hn).2.2.2 f rfl (by show (0 :: encFiles gs).length + 4 + f.length < _; omega)]
        have tx : (0 :: encFiles gs) ++ (size4 f.length ++ f) = 0 :: encFiles (gs ++ [f]) := by rw [encFiles_snoc]; rfl
        have txl : (0 :: encFiles (gs ++ [f])).length = (0 :: encFiles gs).length + (f.length + 4) := by rw [← tx, List.length_append]; simp [size4]
        dsimp only; rw [tx]
        have bound : (0 :: encFiles (gs ++ [f])).length ≤ 900001 + 4 * (gs ++ [f]).length := by rw [txl]; simp only [List.length_append, List.length_cons, List.length_nil] at hg hroom ⊢; omega
        -- it was the last one: `cat` itself is asked for
        have hr : argsOf r = [] := List.eq_nil_of_length_eq_zero hk
        rw [hr]; simp only [files]
        have hb : block [] (gs ++ [f]) [] = 0 :: encFiles (gs ++ [f]) := by simp [block, words, encFiles]
        have := reach_tool D N (files_number hn).1 [] (gs ++ [f]) [] (0 :: encFiles (gs ++ [f])) (by rw [if_neg (files_number hn).2.1, hb]) (fun _ => ⟨rfl, rfl⟩) (fun z => absurd hn z)
          ⟨by simp, by simp, by rw [hb]; simp only [List.length_append, List.length_cons, List.length_nil] at bound hgk ⊢; omega⟩ (by rw [hb]; simp only [List.length_append, List.length_cons, List.length_nil] at bound hgk ⊢; omega) (fun z => absurd z (files_number hn).2.1) (by simp)
        exact this
      · simp only [_root_.read, hD, Option.map_some, if_neg hf, fileEvent]; exact bad true _
  | succ k ih =>
    intro t c is u r w gs hk N wl hn hc hu hg hgk
    have ok := N.ok c (by simp)
    have hw : w.length ≤ 254 := wl (false, w) (by rw [hc]; simp)
    have N4 := N.with 4 (0 :: encFiles gs) (by omega)
    have hargs : c.cmd.args = w :: argsOf r := by rw [(cmd_args c).1, hc, argsOf_skip _ _ hu]; rfl
    generalize hroom : 900001 - (0 :: encFiles gs).length = room at *
    have room1 : room ≤ 900000 := by simp at hroom; omega
    refine Reach.next (by decide) (by simp [size4]; omega) (takes_file N4.small room1 hw (by show 1 + room + (0 :: encFiles gs).length ≤ _; omega)) ?_
    rw [reply_file D room w _ (by omega) (by omega), files_cons]
    -- the two errors
    have bad : ∀ (b : Bool) (n : Nat), Reach D n (m (input [if b then 1 else 0] { t with phase := 4, text := 0 :: encFiles gs })) (outcome t c is (.error (w ++ if b then sayBig else sayFile))) := by
      intro b n
      obtain ⟨s, a, d, b', g, H, e⟩ := here4 N4.small N4.zero N4.said rfl [if b then 1 else 0] (by simp)
      rw [e, came_bad N4.small.fit H c is N4.tape ok w b ?_ rfl]; exact Reach.refl _ _
      have := (place_eq H c is N4.tape ok).1 w _ hargs
      rw [H.phase]; exact this
    cases hD : D w with
    | none => simp only [_root_.read, hD, Option.map_none, fileEvent]; exact bad false _
    | some f =>
      by_cases hf : f.length ≤ room
      · simp only [_root_.read, hD, Option.map_some, if_pos hf, fileEvent]
        obtain ⟨s, a, d, b', g, H, e⟩ := here4 N4.small N4.zero N4.said rfl (2 :: f) (by simp only [List.length_cons]; omega)
        rw [e, came_cat H rfl c is N4.tape ok u r w hc hu (files_number hn).2.2.2 f rfl (by show (0 :: encFiles gs).length + 4 + f.length < _; omega)]
        have tx : (0 :: encFiles gs) ++ (size4 f.length ++ f) = 0 :: encFiles (gs ++ [f]) := by rw [encFiles_snoc]; rfl
        have txl : (0 :: encFiles (gs ++ [f])).length = (0 :: encFiles gs).length + (f.length + 4) := by rw [← tx, List.length_append]; simp [size4]
        dsimp only; rw [tx]
        have bound : (0 :: encFiles (gs ++ [f])).length ≤ 900001 + 4 * (gs ++ [f]).length := by rw [txl]; simp only [List.length_append, List.length_cons, List.length_nil] at hg hroom ⊢; omega
        -- the next one
        obtain ⟨w2, ws, hr⟩ := List.exists_cons_of_ne_nil (show argsOf r ≠ [] from fun z => by rw [z] at hk; simp at hk)
        obtain ⟨u', r', q1, q2, q3⟩ := argsOf_cons r w2 ws hr
        rw [hr]; dsimp only
        have okd := ok_drop ok u r w hc
        have N' : Now { t with line := tapeOf (drop1 u r c :: is) } (drop1 u r c) is := by
          refine ⟨⟨⟨N.small.fit.c0, N.small.fit.c1⟩, ?_, N.small.said, N.small.text, N.small.grid⟩, rfl, fun e he => ?_, N.said⟩
          · have := N.small.line; rw [N.tape] at this; simp only [tapeOf, List.flatMap_cons, List.length_append, ICmd.enc, hc, drop1, encItems, List.flatMap_append, List.length_cons] at this ⊢; omega
          · rcases List.mem_cons.1 he with rfl | he
            · exact okd
            · exact N.ok e (by simp [he])
        have := ih { t with line := tapeOf (drop1 u r c :: is) } (drop1 u r c) is (u ++ u') r' w2 (gs ++ [f]) (by rw [q3]; rw [hr] at hk; simpa using hk) N' (fun i hi => wl i (by rw [hc]; simp only [drop1, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi; exact .inl hi; exact .inr (.inr hi))) hn (by simp [drop1, q1])
          (fun i hi => by rcases List.mem_append.1 hi with hi | hi; exact hu i hi; exact q2 i hi) bound (by simp; omega)
        rw [q3, outcome_same t { t with line := tapeOf (drop1 u r c :: is) } c (drop1 u r c) is rfl rfl rfl rfl rfl rfl] at this
        have er : 900001 - (0 :: encFiles (gs ++ [f])).length = room - (f.length + 4) := by rw [txl, ← hroom]; omega
        rw [er] at this ⊢
        cases hF : files D (room - (f.length + 4)) (w2 :: ws) with
        | error e => rw [hF] at this; exact this
        | ok fs => rw [hF] at this; simp only [List.append_assoc, List.singleton_append] at this ⊢; exact this
      · simp only [_root_.read, hD, Option.map_some, if_neg hf, fileEvent]; exact bad true _
/-- a command whose input is known -/
theorem ready (D : Disk) {t c is} (N : Now t c is) (wl : Upto 254 c) (hn : number c.tool ≠ 0) (inp : Option Text) (hp : (t.phase = 1 ∧ inp = none ∧ c.cmd.file = none) ∨ (t.phase = 2 ∧ inp = some t.text)) (hl : t.text.length ≤ 900000) (hbg : ¬ Begins inp.isNone c) (hd : ¬ Due inp.isNone c) :
    Reach D (c.items.length + 1) (m (input [] t)) (outcome t c is (rest1 D inp c.cmd)) := by
  have ok := N.ok c (by simp)
  obtain ⟨a1, a2, _⟩ := ok.args; have a3 := N.args
  have ht : c.cmd.tool = c.tool := (cmd_args c).2
  have hlen : (inp.getD []).length ≤ 900000 := by rcases hp with ⟨_, q, _⟩ | ⟨_, q⟩ <;> rw [q] <;> simp; exact hl
  -- what is asked for
  obtain ⟨s, a, d, b, g, i, e, k, H, hi, em⟩ : ∃ s a d b g i e k, Here (input [] t) [] t s a d b g ∧ Inp (input [] t) inp i e k ∧ m (input [] t) = cmd (input [] t) s a d b i e g k := by
    rcases hp with ⟨q1, q2, _⟩ | ⟨q1, q2⟩
    · obtain ⟨s, a, d, b, g, H, e⟩ := here1 N.small N.zero N.said q1 [] (by simp)
      exact ⟨s, a, d, b, g, 0, 0, 0, H, ⟨by rw [q2]; exact Seg.none H.small (by simp), by rw [q2]; rfl⟩, e⟩
    · obtain ⟨s, a, d, b, g, H, e⟩ := here2 N.small N.zero N.said q1 [] (by simp)
      exact ⟨s, a, d, b, g, b + 4, g, 1, H, ⟨by rw [q2]; exact H.text, by rw [q2]; rfl⟩, e⟩
  obtain ⟨z1, z2⟩ := first_byte [] t (by simp)
  rw [em, cmd_eq N.small.fit H c is N.tape ok inp hi z1 z2 (by omega) (not_ls hn) hbg hd, if_neg hn]
  split
  · rename_i q1 q2; exfalso; rcases hp with ⟨_, _, q⟩ | ⟨_, q⟩
    · rw [q] at q2; simp at q2
    · simp at q
  · rename_i inp _ _ _
    unfold rest1; rw [ht]
    by_cases c1 : OfFiles c.tool
    · rw [if_pos c1]
      cases hw : c.cmd.args with
      | cons w ws =>
        obtain ⟨u, r, q1, q2, q3⟩ := argsOf_cons c.items w ws (by rw [← (cmd_args c).1]; exact hw)
        have few : (argsOf r).length + 1 < 256 := by rw [q3]; have := a2; rw [hw] at this; simpa using this
        have il : (argsOf r).length + 2 ≤ c.items.length + 1 := by
          have : (argsOf r).length ≤ r.length := by simp only [argsOf, List.length_map]; exact List.length_filter_le _ _
          rw [q1]; simp; omega
        have := (cat_loop D (argsOf r).length t c is u r w [] rfl N wl c1 q1 q2 (by simp [encFiles]) (by simp; omega)).more il
        rw [q3] at this; simp only [encFiles, List.flatMap_nil, List.length_cons, List.length_nil, List.nil_append] at this
        rw [show 900001 - (0 + 1) = limit from rfl] at this
        simp only [decide_eq_true c1, reduceCtorEq, if_false]
        cases hF : files D limit (w :: ws) with
        | error e => rw [hF] at this; exact this
        | ok fs => rw [hF] at this; simp only [Except.map, fits_eq c.tool inp _ [] _ rfl (.inl (files_number c1).2.2.1)]; exact this
      | nil =>
        simp only [decide_eq_true c1, if_true]
        rw [if_neg (files_number c1).2.1]
        cases inp with
        | none => exact Reach.refl _ _
        | some i =>
          simp only [Option.getD_some] at hlen
          have := reach_tool D N hn [] [i] [] (block [] [i] []) (by rw [if_neg (files_number c1).2.1]) (fun _ => ⟨rfl, rfl⟩) (fun z => absurd c1 z)
            ⟨by simp, by simp, by simp [block, words, size4]; omega⟩ (by simp [block, words, size4]; omega) (fun z => absurd z (files_number c1).2.1) (by simp)
          simp only [Except.map, fits_eq c.tool _ _ [] _ rfl (.inl (files_number c1).2.2.1), if_pos c1]; exact this.more (by omega)
    · rw [if_neg c1]
      have c1' : decide (OfFiles c.tool) = false := by simpa using c1
      simp only [c1']
      by_cases c2 : number c.tool = 2
      · rw [if_pos c2, if_pos c2]
        have := reach_tool D N hn c.cmd.args [] [] (words c.cmd.args) (by rw [if_pos c2]) (fun z => absurd z c1) (fun _ => rfl) ⟨a2, a1, by simp [block]; omega⟩ (by simp [block]; omega) (fun _ => ⟨rfl, rfl⟩) (no_ten ok)
        rw [c2] at this; simp only [fits_eq c.tool inp _ [] 2 c2 (.inl (by decide))]; exact this.more (by omega)
      · rw [if_neg c2, if_neg c2]
        cases inp with
        | none => exact Reach.refl _ _
        | some i =>
          simp only [Option.getD_some] at hlen; dsimp only; rw [if_neg c1]
          refine Reach.more ?_ (Nat.le_add_left 1 _)
          simp only [fits_eq c.tool (some i) _ i _ rfl (.inr rfl)]
          exact reach_tool D N hn c.cmd.args [] i (block c.cmd.args [] i) (by rw [if_neg c2]) (fun z => absurd z c1) (fun _ => rfl) ⟨a2, a1, by simp [block]; omega⟩ (by simp [block]; omega) (fun z => absurd z c2) (no_ten ok)
theorem file_mem (its : List (Bool × Text)) (p : Text) : ∀ c : Command, (its.foldl add c).file = some p → c.file = some p ∨ (true, p) ∈ its := by
  induction its with
  | nil => intro c h; exact .inl h
  | cons i its ih =>
    intro c h; obtain ⟨f, y⟩ := i
    rcases ih _ h with q | q
    · cases f with
      | false => exact .inl q
      | true => simp [add] at q; exact .inr (by simp [q])
    · exact .inr (by simp [q])
/-- **One command** through the loop: `run1` of the specification -/
theorem one_cmd (D : Disk) {t c is} (N : Now t c is) (wl : Upto 254 c) (before : Option Text) (hp : (t.phase = 1 ∧ before = none) ∨ (t.phase = 2 ∧ before = some t.text ∧ c.cmd.file = none)) (hl : t.text.length ≤ 900000) (hls : ¬ Lists c.tool) (hbg : ¬ Begins before.isNone c) (hd : ¬ Due before.isNone c) :
    Reach D (c.items.length + 3) (m (input [] t)) (outcome t c is (run1 D before c.cmd)) := by
  have ok := N.ok c (by simp)
  have ht : c.cmd.tool = c.tool := (cmd_args c).2
  rw [run1_eq, ht]
  by_cases h0 : number c.tool = 0
  · rw [if_pos h0]
    obtain ⟨z1, z2⟩ := first_byte [] t (by simp)
    rcases hp with ⟨q1, q2⟩ | ⟨q1, q2, _⟩
    · obtain ⟨s, a, d, b, g, H, e⟩ := here1 N.small N.zero N.said q1 [] (by simp)
      rw [e, cmd_eq (i := 0) (e := 0) (k := 0) N.small.fit H c is N.tape ok none ⟨Seg.none H.small (by simp), rfl⟩ z1 z2 (by simp) hls (by simpa [q2] using hbg) (by simpa [q2] using hd), if_pos h0]; exact Reach.refl _ _
    · obtain ⟨s, a, d, b, g, H, e⟩ := here2 N.small N.zero N.said q1 [] (by simp)
      rw [e, cmd_eq (k := 1) N.small.fit H c is N.tape ok (some t.text) ⟨H.text, rfl⟩ z1 z2 (by simp; omega) hls (by simpa [q2] using hbg) (by simpa [q2] using hd), if_pos h0]; exact Reach.refl _ _
  · rw [if_neg h0]
    cases hf : c.cmd.file with
    | none =>
      refine (ready D N wl h0 before ?_ hl hbg hd).more (by omega)
      rcases hp with ⟨q1, q2⟩ | ⟨q1, q2, _⟩
      · exact .inl ⟨q1, q2, hf⟩
      · exact .inr ⟨q1, q2⟩
    | some p =>
      rcases hp with ⟨q1, q2⟩ | ⟨_, _, q⟩
      · subst q2; dsimp only
        have hw : p.length ≤ 254 := by
          rcases file_mem _ _ _ hf with q | q
          · simp at q
          · exact wl _ q
        obtain ⟨z1, z2⟩ := first_byte [] t (by simp)
        have N3 := N.with 3 [] (by simp)
        obtain ⟨s, a, d, b, g, H, e⟩ := here1 N.small N.zero N.said q1 [] (by simp)
        rw [e, cmd_eq (i := 0) (e := 0) (k := 0) N.small.fit H c is N.tape ok none ⟨Seg.none H.small (by simp), rfl⟩ z1 z2 (by simp) hls hbg hd, if_neg h0, hf]; dsimp only
        refine Reach.next (by decide) (by simp [size4]; omega) (takes_file N3.small (by decide) hw (by simp)) ?_
        rw [reply_file D 900000 p _ (by decide) (by omega)]
        have bad : ∀ (b : Bool) (n : Nat), Reach D n (m (input [if b then 1 else 0] { t with phase := 3, text := [] })) (outcome t c is (.error (p ++ if b then sayBig else sayFile))) := by
          intro b n
          obtain ⟨s, a, d, b', g, H, e⟩ := here3 N3.small N3.zero N3.said rfl [if b then 1 else 0] (by simp)
          rw [e, came_bad N3.small.fit H c is N3.tape ok p b ?_ rfl]; exact Reach.refl _ _
          have := (place_eq H c is N3.tape ok).2 p hf
          rw [H.phase]; exact this
        cases hD : D p with
        | none => simp only [_root_.read, hD, Option.map_none, fileEvent]; exact bad false _
        | some f =>
          by_cases hs : f.length ≤ limit
          · have hs' : f.length ≤ 900000 := hs
            simp only [_root_.read, hD, Option.map_some, if_pos hs, if_pos hs', fileEvent]
            obtain ⟨s, a, d, b', g, H, e⟩ := here3 N3.small N3.zero N3.said rfl (2 :: f) (by simp only [List.length_cons]; omega)
            rw [e, came_input H rfl f rfl]
            have N2 := N.with 2 f (by omega)
            refine Reach.next (by decide) (by simp) (takes_go N2.small) ?_
            rw [reply_go]
            have := ready D N2 wl h0 (some f) (.inr ⟨rfl, rfl⟩) hs' (fun z => by have := z.1; simp at this) (fun z => by have := z.1; simp at this)
            rw [outcome_same t _ c c is] at this
            · exact this
            all_goals rfl
          · have hs' : ¬ f.length ≤ 900000 := hs
            simp only [_root_.read, hD, Option.map_some, if_neg hs, if_neg hs', fileEvent]; exact bad true _
      · rw [hf] at q; simp at q

/-! ## All commands of a line -/
theorem run1_ok (D : Disk) (before : Option Text) (c : Command) (st : UInt8) (out : Text) (h : run1 D before c = .ok (st, out)) : out.length ≤ limit ∧ c.tool ∈ names := by
  rw [run1_eq] at h
  have key : ∀ inp, rest1 D inp c = .ok (st, out) → out.length ≤ limit := by
    intro inp h; unfold rest1 at h; split at h
    · simp at h
    · split at h
      · rename_i R _ hR; simp at h; subst h; exact hR.1
      · simp at h
  split at h
  · simp at h
  · rename_i h0; refine ⟨?_, ((lookup_eq c.tool).2 h0).1⟩
    split at h
    · exact key _ h
    · split at h
      · simp at h
      · exact key _ h
theorem word1_ok (n : Text) (hn : n ∈ names) (st : UInt8) (s : Text) (hs : Plain s) : Plain (s ++ word1 n st) ∧ (word1 n st).length ≤ 15 := by
  unfold word1; split
  · simpa using hs
  · have hd : ∀ b ∈ digits st.toNat, 32 ≤ b ∧ b < 127 := fun b hb => by
      have := digits_plain _ b hb; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
    have hn' : (∀ b ∈ n, 32 ≤ b ∧ b < 127) ∧ n.length ≤ 9 := by
      have : ∀ n ∈ names, (∀ b ∈ n, 32 ≤ b ∧ b < 127) ∧ n.length ≤ 9 := by decide
      exact this n hn
    have dl := digits_len 3 st.toNat (by have := st.toNat_lt; omega)
    have dn : digits st.toNat ≠ [] := by rw [digits]; split <;> simp
    refine ⟨⟨fun b hb => ?_, ?_⟩, by simp; omega⟩
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | ((hb | hb) | hb) | hb
      · exact hs.1 b hb
      · subst hb; decide
      · exact hn'.1 b hb
      · subst hb; decide
      · exact hd b hb
    · rw [List.getLast?_append, List.getLast?_append]
      cases hz : (digits st.toNat).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hz) dn
      | some z => simp; intro q; have := (digits_plain _ z (List.mem_of_getLast? hz)).1; rw [q] at this; exact absurd this (by decide)
/-- the lines that the specification answers with, when `sd` has been said about statuses before -/
def answered (sc : Screen) (used : Nat) (sd : Text) : Except Text (Text × Text) → List Line
  | .error e => [.message e]
  | .ok (out, said) => fit sc (sc.rows - (used + ((status (sd ++ said)).flatMap (Line.rows sc)).length + 2)) (outputLines [] out) ++ status (sd ++ said)
/-- the state then: after an output it is kept, with the rows of a page -/
def St.ended (t : St) (sc : Screen) (used : Nat) (sd : Text) (R : Except Text (Text × Text)) : St := match R with
  | .error _ => t.finish (rowsBytes t.cols.toNat (answered sc used sd R))
  | .ok (out, said) => t.close (sc.rows - (used + ((status (sd ++ said)).flatMap (Line.rows sc)).length + 2)).toUInt8 out (rowsBytes t.cols.toNat (answered sc used sd R))
theorem run_cons (D : Disk) (before : Option Text) (c : Command) (l : List Command) : run D before (c :: l) = match run1 D before (meant before.isNone c) with
    | .error e => .error e
    | .ok (st, out) => match run D (some out) l with | .error e => .error e | .ok (last, said) => .ok (last, word1 (meant before.isNone c).tool st ++ said) := by
  rw [run]; dsimp only; cases run1 D before (meant before.isNone c) with
  | error e => rfl
  | ok R => obtain ⟨st, out⟩ := R; dsimp only; show (run D (some out) l >>= fun R => _) = _; cases run D (some out) l <;> rfl
/-- `ls` and `find` put at most two `/` behind a word -/
theorem meant_upto (f : Bool) (c : ICmd) (h : Upto 200 c) : Upto 254 (c.meant f) := by
  have e := slashed_len c.tool []
  unfold ICmd.meant; split
  · intro i hi; rcases List.mem_append.1 hi with hi | hi
    · split at hi <;> simp at hi; subst hi; simp at e ⊢; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; have := h j hj; have := slashed_len c.tool j.2; unfold slash1; split; omega; show (slashed c.tool j.2).length ≤ 254; omega
  · split
    · intro i hi; rcases List.mem_append.1 hi with hi | hi
      · have := h i (List.dropLast_subset _ hi); omega
      · simp at hi; subst hi; dsimp only
        cases hl : c.items.getLast? with
        | none => simp
        | some j => have := h j (List.mem_of_getLast? hl); simp; omega
    · intro i hi; have := h i hi; omega
/-- **A whole line** through the loop: `run` of the specification, and the lines of `answer` -/
theorem run_all (D : Disk) (sc : Screen) (cs : List ICmd) : ∀ (t : St) (before : Option Text), Small t → t.line = tapeOf cs → (∀ c ∈ cs, Ok c ∧ c.items.length < 255 ∧ c.enc.length < 2 ^ 18) → (∀ c ∈ cs, Upto 200 c) → 3 * t.line.length < 2 ^ 12 → Plain t.said → t.said.length + 15 * cs.length < 4000 → sc.cols = t.cols.toNat → sc.rows = t.rows.toNat →
    t.text.length ≤ 900000 → ((t.phase = 1 ∧ before = none ∧ cs ≠ []) ∨ (t.phase = 2 ∧ before = some t.text ∧ ∀ c ∈ cs, c.cmd.file = none)) → (∀ c ∈ cs.tail, c.cmd.file = none) → (∀ c ∈ cs.head?, ¬ Begins before.isNone c) →
    Reach D (cs.map fun c => c.items.length + 6).sum (m (input [] t)) (output 4 [] (t.ended sc t.used.toNat t.said (run D before (cs.map ICmd.cmd)))) := by
  induction cs with
  | nil =>
    intro t before S hl _ _ _ hs hsl hc hr ht hp _ _
    rcases hp with ⟨_, _, q⟩ | ⟨q1, q2, _⟩
    · exact absurd rfl q
    · have hz : 0 ∉ t.said := fun q => absurd (hs.1 0 q).1 (by decide)
      obtain ⟨s, a, d, b, g, H, e⟩ := here2 S (by rw [hl]; simp [tapeOf]) hz q1 [] (by simp)
      have h0 : rd (input [] t) a = 0 := by have h1 := H.line; have h2 := H.line0; rw [hl] at h1; rw [← Seg.nil_eq h1] at h2; exact h2
      rw [e, cmd, if_pos (by rw [h0]; rfl), done_eq S.fit H sc hc hr H.text (by omega) hs (by omega)]
      simp only [List.map_nil, run, q2, St.ended, answered, Option.getD_some, List.append_nil]; exact Reach.refl _ _
  | cons c is ih =>
    intro t0 before S0 hl0 hok0 hw h2 hs hsl hc hr ht hp hf hb
    have hb := hb c rfl
    have hz : 0 ∉ t0.said := fun q => absurd (hs.1 0 q).1 (by decide)
    obtain ⟨o1, o2, o3⟩ := hok0 c (by simp)
    obtain ⟨m1, m2⟩ := meant_ok before.isNone c o1 o2 o3
    have hok : ∀ e ∈ c.meant before.isNone :: is, Ok e := fun e he => by rcases List.mem_cons.1 he with rfl | he; exact m1; exact (hok0 e (by simp [he])).1
    have hfile : before.isNone = false → (c.meant before.isNone).cmd.file = c.cmd.file := by
      intro z; rw [meant_cmd _ c o1.one, z]; unfold _root_.meant; split
      · rfl
      · rw [if_neg (by simp)]
    -- `ls` is made a `cat` first
    obtain ⟨t, S, hl, ht0, first⟩ : ∃ t, Small t ∧ t.line = tapeOf (c.meant before.isNone :: is) ∧ t = { t0 with line := tapeOf (c.meant before.isNone :: is) } ∧ Reach D 1 (m (input [] t0)) (m (input [] t)) := by
      have S : Small { t0 with line := tapeOf (c.meant before.isNone :: is) } := ⟨⟨S0.fit.c0, S0.fit.c1⟩, by rw [hl0] at h2; simp only [tapeOf, List.flatMap_cons, List.length_append] at h2 m2 ⊢; omega, S0.said, S0.text, S0.grid⟩
      refine ⟨_, S, rfl, rfl, ?_⟩
      by_cases q : Lists c.tool
      · have N0 : Now t0 c is := ⟨S0, hl0, fun e he => (hok0 e he).1, hz⟩
        have go : m (input [] t0) = output 4 [] { t0 with line := tapeOf (c.meant before.isNone :: is) } := by
          rcases hp with ⟨q1, _⟩ | ⟨q1, _⟩
          · obtain ⟨s, a, d, b, g, H, e⟩ := here1 N0.small N0.zero N0.said q1 [] (by simp)
            rw [e, ls_eq H c is N0.tape o1 q]
          · obtain ⟨s, a, d, b, g, H, e⟩ := here2 N0.small N0.zero N0.said q1 [] (by simp)
            rw [e, ls_eq H c is N0.tape o1 q]
        rw [go]; refine Reach.next (by decide) (by simp) (takes_go S) ?_; rw [reply_go]; exact Reach.refl _ _
      by_cases y : Due before.isNone c
      · have N0 : Now t0 c is := ⟨S0, hl0, fun e he => (hok0 e he).1, hz⟩
        have q1 : t0.phase = 1 ∧ before = none := by
          rcases hp with ⟨q1, q2, _⟩ | ⟨_, q2, _⟩
          · exact ⟨q1, q2⟩
          · have := y.1; rw [q2] at this; simp at this
        obtain ⟨s, a, d, b, g, H, e⟩ := here1 N0.small N0.zero N0.said q1.1 [] (by simp)
        have go := named2_eq (o := before) (i := 0) (e := 0) (k := 0) H c is N0.tape o1 q ⟨by rw [q1.2]; exact Seg.none H.small (by simp), by rw [q1.2]; rfl⟩ hb y
        rw [e, go]; refine Reach.next (by decide) (by simp) (takes_go S) ?_; rw [reply_go]; exact Reach.refl _ _
      · have e : c.meant before.isNone = c := by unfold ICmd.meant; rw [if_neg q, if_neg y]
        have : t0 = { t0 with line := tapeOf (c.meant before.isNone :: is) } := by rw [e, ← hl0]
        rw [← this]; exact Reach.refl _ _
    have ml := meant_len before.isNone c
    refine Reach.more (Reach.trans first (b' := (is.map fun c => c.items.length + 6).sum + 1 + ((c.meant before.isNone).items.length + 3)) ?_) (by rw [List.map_cons, List.sum_cons]; omega)
    have hs : Plain t.said := by rw [ht0]; exact hs
    have hsl : t.said.length + 15 * (c :: is).length < 4000 := by rw [ht0]; exact hsl
    have hc : sc.cols = t.cols.toNat := by rw [ht0]; exact hc
    have hr : sc.rows = t.rows.toNat := by rw [ht0]; exact hr
    have ht : t.text.length ≤ 900000 := by rw [ht0]; exact ht
    have hp : (t.phase = 1 ∧ before = none) ∨ (t.phase = 2 ∧ before = some t.text ∧ ∀ e ∈ c :: is, e.cmd.file = none) := by
      rw [ht0]; rcases hp with ⟨q1, q2, _⟩ | q; exact .inl ⟨q1, q2⟩; exact .inr q
    have same : t0.ended sc = t.ended sc ∧ t0.used = t.used ∧ t0.said = t.said := by rw [ht0]; exact ⟨rfl, rfl, rfl⟩
    rw [same.1, same.2.1, same.2.2]
    have hz : 0 ∉ t.said := fun q => absurd (hs.1 0 q).1 (by decide)
    have N : Now t (c.meant before.isNone) is := ⟨S, hl, hok, hz⟩
    have one := one_cmd D N (meant_upto _ c (hw c (by simp))) before (by rcases hp with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩; exact .inl ⟨q1, q2⟩; exact .inr ⟨q1, q2, by rw [hfile (by rw [q2]; rfl)]; exact q3 c (by simp)⟩) ht (meant_not _ c o1.one).1 (meant_begins _ c o1.one hb) (meant_not _ c o1.one).2
    rw [List.map_cons, run_cons, ← meant_cmd _ c o1.one]
    cases hR : run1 D before (c.meant before.isNone).cmd with
    | error e => rw [hR] at one; exact one.more (by omega)
    | ok R =>
      obtain ⟨st, out⟩ := R; rw [hR] at one
      obtain ⟨o1, o2⟩ := run1_ok D before (c.meant before.isNone).cmd st out hR
      rw [(cmd_args (c.meant before.isNone)).2] at o2 ⊢
      obtain ⟨w1, w2⟩ := word1_ok (c.meant before.isNone).tool o2 st t.said hs
      refine Reach.trans one ?_
      have o1 : out.length ≤ 900000 := o1
      simp only [List.length_cons] at hsl
      have tl : (tapeOf is).length < 2 ^ 12 := by have := S.line; rw [hl] at this; simp only [tapeOf, List.flatMap_cons, List.length_append] at this ⊢; omega
      have tl2 : 3 * (tapeOf is).length < 2 ^ 12 := by rw [hl0] at h2; simp only [tapeOf, List.flatMap_cons, List.length_append] at h2 ⊢; omega
      have S' : Small (t.after (c.meant before.isNone) is st out) := ⟨⟨S.fit.c0, S.fit.c1⟩, tl, by simp only [St.after, List.length_append]; omega, by simp only [St.after]; omega, S.grid⟩
      refine Reach.next (by decide) (by simp) (takes_go S') ?_
      rw [reply_go]
      have := ih (t.after (c.meant before.isNone) is st out) (some out) S' rfl (fun e he => hok0 e (by simp [he])) (fun e he => hw e (by simp [he])) tl2 w1 (by simp only [St.after, List.length_append]; omega) hc hr o1 (.inr ⟨rfl, rfl, hf⟩) (fun e he => hf e (List.mem_of_mem_tail he)) (fun e _ z => by have := z.1; simp at this)
      have e1 : (t.after (c.meant before.isNone) is st out).ended sc = t.ended sc := rfl
      rw [e1] at this
      cases hL : run D (some out) (is.map ICmd.cmd) with
      | error e => rw [hL] at this; dsimp only; rw [hL]; exact this
      | ok R =>
        dsimp only; rw [hL]
        obtain ⟨last, said⟩ := R; rw [hL] at this
        simp only [St.ended, answered, St.after, List.append_assoc] at this ⊢; exact this
/-! ## `du` and `help` in the beginning -/
theorem fold_tool (its : List (Bool × Text)) (n : Text) : ∀ c : Command, its.foldl add { c with tool := n } = { its.foldl add c with tool := n } := by
  induction its with
  | nil => intro c; rfl
  | cons i its ih => intro c; rw [List.foldl_cons, List.foldl_cons, ← ih]; congr 1; unfold add; split <;> rfl
theorem beginI_cmd (cs : List ICmd) : (beginI cs).map ICmd.cmd = _root_.begin (cs.map ICmd.cmd) := by
  cases cs with
  | nil => rfl
  | cons c l =>
    have ht : c.cmd.tool = c.tool := (cmd_args c).2
    rw [beginI, List.map_cons, _root_.begin, ht]; split
    · rename_i q
      have e : (⟨txt "find", c.items⟩ : ICmd).cmd = { c.cmd with tool := txt "find" } := fold_tool c.items (txt "find") ⟨c.tool, [], none⟩
      have e2 : (⟨c.tool, []⟩ : ICmd).cmd = { c.cmd with args := [] } := by rw [show (⟨c.tool, []⟩ : ICmd).cmd = ⟨c.tool, [], none⟩ from rfl, ← ht, ← q.1]
      rw [List.map_cons, List.map_cons, e, e2]; dsimp only; rw [ht]
    · split <;> rfl
/-- the commands with which the line begins are as good as those that were typed, and few -/
theorem beginI_ok (cs : List ICmd) (h : ∀ c ∈ cs, Ok c ∧ c.items.length < 255 ∧ c.enc.length < 2 ^ 17) (hf : ∀ c ∈ cs.tail, c.cmd.file = none) (h0 : cs ≠ []) :
    (∀ c ∈ beginI cs, Ok c ∧ c.items.length < 255 ∧ c.enc.length < 2 ^ 18) ∧ (∀ c ∈ (beginI cs).tail, c.cmd.file = none) ∧ beginI cs ≠ [] ∧ (∀ c ∈ (beginI cs).head?, ¬ Begins true c) ∧
      (tapeOf (beginI cs)).length ≤ (tapeOf cs).length + 10 ∧ (beginI cs).length ≤ cs.length + 1 ∧ ((beginI cs).map fun c => c.items.length + 6).sum ≤ (cs.map fun c => c.items.length + 6).sum + 6 := by
  cases cs with
  | nil => exact absurd rfl h0
  | cons c l =>
    have hl : ∀ e ∈ l, Ok e ∧ e.items.length < 255 ∧ e.enc.length < 2 ^ 18 := fun e he => by obtain ⟨a1, a2, a3⟩ := h e (by simp [he]); exact ⟨a1, a2, by omega⟩
    obtain ⟨o1, o2, o3⟩ := h c (by simp)
    have k : Letters (txt "find") ∧ Letters (txt "echo") ∧ (txt "find").length = 4 ∧ (txt "echo").length = 4 := by unfold Letters; decide
    have el : ∀ c : ICmd, c.enc.length = 1 + c.tool.length + (encItems c.items).length := fun c => by simp [ICmd.enc]; omega
    have e0 : (encItems []).length = 0 := rfl
    have ec := el c
    rw [beginI]; split
    · rename_i q
      have e1 := el ⟨txt "find", c.items⟩; have e2 := el ⟨c.tool, []⟩
      have tl : c.tool.length = 2 := by rw [q.2]; decide
      dsimp only at e1 e2
      refine ⟨fun e he => ?_, fun e he => ?_, by simp, fun e he z => ?_, ?_, by simp, by simp; omega⟩
      · simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
        · exact ⟨⟨k.1, o1.items, o1.one, o1.few, by omega⟩, o2, by omega⟩
        · exact ⟨⟨o1.tool, by unfold Its; simp, by simp [fileCount], by simp, by omega⟩, by simp, by omega⟩
        · exact hl e he
      · simp only [List.tail_cons, List.mem_cons] at he; rcases he with rfl | he
        · rfl
        · exact hf e he
      · simp at he; subst he; have := z.2.2; revert this; dsimp only; decide
      · simp only [tapeOf, List.flatMap_cons, List.length_append]; omega
    · split
      · have e1 := el ⟨txt "echo", []⟩
        dsimp only at e1
        rename_i q
        refine ⟨fun e he => ?_, fun e he => ?_, by simp, fun e he z => ?_, ?_, by simp, by simp; omega⟩
        · simp only [List.mem_cons] at he; rcases he with rfl | rfl | he
          · exact ⟨⟨k.2.1, by unfold Its; simp, by simp [fileCount], by simp, by omega⟩, by simp, by omega⟩
          · exact ⟨o1, o2, by omega⟩
          · exact hl e he
        · simp only [List.tail_cons, List.mem_cons] at he; rcases he with rfl | he
          · exact q.1
          · exact hf e he
        · simp at he; subst he; have := z.2.2; revert this; dsimp only; decide
        · simp only [tapeOf, List.flatMap_cons, List.length_append]; omega
      · rename_i q1 q2
        refine ⟨fun e he => ?_, hf, by simp, fun e he z => ?_, by omega, by simp, by omega⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨o1, o2, by omega⟩
          · exact hl e he
        · simp at he; subst he; obtain ⟨_, z1, z2 | z2⟩ := z
          · exact q1 ⟨z1, z2⟩
          · exact q2 ⟨z1, z2⟩
/-- one round, and the line has them -/
theorem begin_step (D : Disk) {t c is} (N : Now t c is) (hp : t.phase = 1) (hl : (tapeOf (beginI (c :: is))).length < 2 ^ 12) :
    Reach D 1 (m (input [] t)) (m (input [] { t with line := tapeOf (beginI (c :: is)) })) := by
  by_cases q : Begins true c
  · obtain ⟨s, a, d, b, g, H, e⟩ := here1 N.small N.zero N.said hp [] (by simp)
    rw [e, begin_eq (o := none) (i := 0) (e := 0) (k := 0) H c is N.tape (N.ok c (by simp)) ⟨Seg.none H.small (by simp), rfl⟩ q]
    refine Reach.next (by decide) (by simp) (takes_go ⟨⟨N.small.fit.c0, N.small.fit.c1⟩, hl, N.small.said, N.small.text, N.small.grid⟩) ?_; rw [reply_go]; exact Reach.refl _ _
  · have : beginI (c :: is) = c :: is := by
      rw [beginI, if_neg (fun z => q ⟨rfl, z.1, .inl z.2⟩), if_neg (fun z => q ⟨rfl, z.1, .inr z.2⟩)]
    rw [this, ← N.tape]; exact Reach.refl _ _
end Step
