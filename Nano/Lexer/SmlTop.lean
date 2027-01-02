/- Nano/Lexer/SmlTop: the scope frame, the small forms, and the stages after them up to the match (`C.t50`) meet `DsSpec.dsM` (`t50_sound`). -/
import Nano.Lexer.OpSound
import Nano.Lexer.SmlSound9
attribute [local instance 2000] List.decidableBAll
namespace DsSpec
open C

/-- the frame writes only words it reads -/
theorem frame_mem : ∀ (f : Nat) (ts : List UInt64) (ph : Nat) (st : List (List UInt64)) (b : List UInt64), frame f ts ph st = some b → ∀ w ∈ b, w ∈ ts
  | 0, _, _, _, _, h => by cases h
  | _ + 1, [], _, _, _, h => by simp only [frame] at h; cases h; simp
  | f + 1, k :: r, ph, st, b, h => by
    have R : ∀ {ph st}, frame f r ph st = some b → ∀ w ∈ b, w ∈ k :: r := fun h w hw => List.mem_cons_of_mem _ (frame_mem f _ _ _ _ h w hw)
    have T : ∀ {n r' ph st}, splitTok r = some (n, r') → frame f r' ph st = some b → ∀ w ∈ b, w ∈ k :: r := fun e h w hw =>
      List.mem_cons_of_mem _ (by rw [splitTok_app e]; exact List.mem_append_right _ (frame_mem f _ _ _ _ h w hw))
    simp only [frame] at h
    split at h
    · split at h
      · split at h
        · rename_i e; exact T e h
        · cases h
      · cases h
    split at h
    · split at h
      · exact R h
      split at h
      · exact R h
      · cases h
    split at h
    · split at h
      · rename_i e; split at h
        · exact T e h
        · cases h
      · cases h
    split at h
    · split at h
      · split at h
        · split at h
          · exact R h
          · cases h
        · exact R h
      · cases h
    split at h
    · cases h
    split at h
    · rename_i a r' e
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      intro w hw; rw [splitTok_app e]
      rcases List.mem_append.1 hw with hw | hw
      · exact List.mem_append_left _ hw
      · exact List.mem_append_right _ (frame_mem f _ _ _ _ h1 w hw)
    · cases h
/-- the frame writes whole tokens -/
theorem frame_tks : ∀ (f : Nat) (ts : List UInt64) (ph : Nat) (st : List (List UInt64)) (b : List UInt64), frame f ts ph st = some b → ∃ L, SmlSpec.Tks L ∧ L.flatten = b
  | 0, _, _, _, _, h => by cases h
  | _ + 1, [], _, _, _, h => by simp only [frame] at h; cases h; exact ⟨[], SmlSpec.tks_nil, rfl⟩
  | f + 1, k :: r, ph, st, b, h => by
    have R : ∀ {r ph st}, frame f r ph st = some b → ∃ L, SmlSpec.Tks L ∧ L.flatten = b := fun h => frame_tks f _ _ _ _ h
    simp only [frame] at h
    repeat' (split at h)
    all_goals first | exact R h | cases h | skip
    rename_i a r' e
    obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨L, h2, rfl⟩ := frame_tks f _ _ _ _ h1
    exact ⟨a :: L, SmlSpec.tks_cons.2 ⟨SmlSpec.splitTok_tkW e, h2⟩, rfl⟩
/-- a whole token of bytes -/
def TkB (a : List UInt64) : Prop := SmlSpec.TkW a ∧ ∀ w ∈ a, w.toNat < 256
theorem tkB_own : SmlSpec.Own TkB where
  ks := fun k hk => ⟨SmlSpec.own_tks.ks k hk, by
    rcases (by simpa using hk) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩
  nm := fun a ha => ⟨SmlSpec.own_tks.nm a ha, by
    rcases (by simpa using ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SmlSpec.U, SmlSpec.M1, SmlSpec.M2, SmlSpec.FA, SmlSpec.FB, SmlSpec.OP, SmlSpec.PT, SmlSpec.PY, SmlSpec.PZ]⟩
  tn := fun k => ⟨SmlSpec.tk_tn k, fun w hw => by
    simp only [SmlSpec.tn, SmlSpec.T0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten, List.mem_replicate] at hw
    rcases hw with ((rfl | rfl | rfl) | ⟨l, ⟨-, rfl⟩, hw⟩) | rfl <;> try decide
    rcases (by simpa using hw) with rfl | rfl <;> decide⟩
/-- the small forms behind the frame: what they meet, and that the words stay bytes -/
theorem small_ok {ts b : List UInt64} (f : Nat) {ph : Nat} {st : List (List UInt64)} (hf : frame f ts ph st = some b) (hl : b.length < 16777216) (hB : DotSpec.By b) (h : t545 b ≠ []) :
    SmlSpec.sml b = some (t545 b) ∧ (t545 b).length < 16777216 ∧ DotSpec.By (t545 b) := by
  obtain ⟨L, h1, rfl⟩ := frame_tks f _ _ _ _ hf
  obtain ⟨h2, h3⟩ := SmlSpec.t545_sound hl h1 rfl h
  refine ⟨h2, h3, fun w hw => ?_⟩
  obtain ⟨R, h4, h5⟩ := SmlSpec.sml_all tkB_own h1 (fun a ha => .inl ⟨h1 a ha, fun w hw => hB w (List.mem_flatten.2 ⟨a, ha, hw⟩)⟩) h2
  rw [h4] at hw; obtain ⟨a, ha, hw⟩ := List.mem_flatten.1 hw; exact (h5 a ha).2 w hw
theorem t352_nil : t352 [] = [] := by decide
/-- **the scope frame, the small forms, the operator forms, then `t128`, meet `dsM`** (the fuel-loop steps after it and `t10_sound`:
WildSound.lean) -/
theorem t50_sound (t : Buf) (ht : t.length < 16777216) (hB : DotSpec.By t) (h : t50 t ≠ []) : dsM t = some (t50 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  have te : t128 [] = [] := by decide
  have tb : t430 [] = [] := by decide
  have tl : t309 [] = [] := by decide
  have tk : t446 [] = [] := by decide
  have t9 : C.t97 [] = [] := by decide
  -- behind the frame
  have main : ∀ b, frame (t.length + 1) t 0 [] = some b → b.length < 16777216 → t128 (t430 (t446 (t309 (t97 (t352 (t545 b)))))) ≠ [] → dsM t = some (t128 (t430 (t446 (t309 (t97 (t352 (t545 b))))))) := by
    intro b hf hl h
    unfold dsM
    rw [hf, Option.bind_some]
    obtain ⟨s1, s2, s3⟩ := small_ok _ hf hl (fun w hw => hB w (frame_mem _ _ _ _ _ hf w hw)) (by intro e; rw [e, t352_nil, t9, tl, tk, tb, te] at h; exact h rfl)
    rw [s1, Option.bind_some]
    have hq := PrjSpec.t352_sound _ s2 s3 (by intro e; rw [e, t9, tl, tk, tb, te] at h; exact h rfl)
    rw [← Option.bind_assoc, hq.1, Option.bind_some]
    have ho := OpSpec.t97_sound _ hq.2 (by intro e; rw [e, tl, tk, tb, te] at h; exact h rfl)
    rw [ho.1, Option.bind_some]
    have hc := LstSpec.t309_sound _ ho.2 (by intro e; rw [e, tk, tb, te] at h; exact h rfl)
    rw [hc.1, Option.bind_some]
    have hk := BldSpec.t446_sound _ hc.2 (by intro e; rw [e, tb, te] at h; exact h rfl)
    rw [hk.1, Option.bind_some]
    have hb := BldSpec.t430_sound _ hk.2 (by intro e; rw [e, te] at h; exact h rfl)
    rw [hb.1, Option.bind_some]
    exact t128_sound _ hb.2 h
  unfold t50 at h ⊢
  rw [ite_eq_left hb] at h ⊢
  by_cases h19 : t19 16777216 t 0 = 1
  · rw [ite_eq_left (bT h19)] at h ⊢
    have := t19_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h19 0 (.inl rfl) []
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    exact main t this ht h
  rw [ite_eq_right (bN h19)] at h ⊢
  by_cases h192 : t19 16777216 t 0 = 2
  · rw [ite_eq_left (bT h192)] at h ⊢
    have hne : t16 16777216 t 0 0 bnew 0 bnew ≠ [] := by
      intro e; rw [e] at h
      exact h (by decide)
    obtain ⟨body, g1, g2, g3⟩ := t16_sound 16777216 t 0 0 bnew 0 bnew [] (t.length + 1) ht (by simp) (by simp) (by decide)
      (sr0 t) (by simp) (by simp [bnew]) hne
    simp only [UInt64.toNat_zero, List.drop_zero, List.map_nil] at g1
    rw [g3] at h ⊢
    simp only [bnew, List.nil_append] at h ⊢
    exact main body g1 (by omega) h
  · rw [ite_eq_right (bN h192)] at h; exact absurd rfl h

end DsSpec
