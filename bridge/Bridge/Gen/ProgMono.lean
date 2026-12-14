/- Bridge.Gen.ProgMono (GEN-FACTS): `progOkB` / `entryOkB` / `bodyOkB` are monotone in the fuel `kf`, so one `kf` can
be shared with the other `ProgCk` conjuncts; and `emitXs_ren_prog` from every fuel on. -/
import Bridge.Gen.RenProg

namespace Bridge.Gen.ProgMono
open ConLeche Bridge Bridge.Real
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Close (renameProg)

variable {sig : String → Option (List Sh × Sh)} {k k' : Nat}

theorem xsh_le' (hk : k ≤ k') {Γ : List Sh} {e : X} {s : Sh} (h : xsh sig k Γ e = some s) :
    xsh sig k' Γ e = some s :=
  XshOk.xsh_le h k' hk

theorem bodyOkB_mono (hk : k ≤ k') {d : Name} {ps : List Sh} {res : Sh} {b : X}
    (h : Gen.bodyOkB sig k d ps res b = true) : Gen.bodyOkB sig k' d ps res b = true := by
  unfold Gen.bodyOkB at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, xsh_le' hk h2⟩
  · right
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
      exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, xsh_le' hk h5⟩, xsh_le' hk h6⟩, h7⟩, h8⟩
    · cases h

theorem entryOkB_mono (hk : k ≤ k') {e : String × X × X} (h : Gen.entryOkB sig k e = true) :
    Gen.entryOkB sig k' e = true := by
  unfold Gen.entryOkB at h ⊢
  split at h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨xsh_le' hk h.1, bodyOkB_mono hk h.2⟩
    · cases h
  · cases h

/-- **`progOkB` is monotone in the fuel** -/
theorem progOkB_mono (hk : k ≤ k') {o : List (String × X × X)} (h : Gen.progOkB k o = true) :
    Gen.progOkB k' o = true := by
  unfold Gen.progOkB at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨fun e he => entryOkB_mono hk (h1 e he), h2⟩, h3⟩, xsh_le' hk h4⟩

/-- `emitXs_ren_prog` from every fuel on -/
theorem emitXs_ren_prog_ge {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ kf0, ∀ kf, kf0 ≤ kf → Gen.progOkB kf (renameProg o) = true ∧ GenMain.sigFlatB (renameProg o) = true := by
  obtain ⟨kf0, hp, hf⟩ := RenProg.emitXs_ren_prog h
  exact ⟨kf0, fun kf hk => ⟨progOkB_mono hk hp, hf⟩⟩

end Bridge.Gen.ProgMono
