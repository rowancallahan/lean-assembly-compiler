-- SPDX-License-Identifier: GPL-2.0-only
import Sealed
/-! # The header of the encrypted disk (LOGIN.md)
One block, 512 bytes: 32 bytes that say what it is, 32 random bytes (the salt), and 448 encrypted bytes: the 64 of the disk key, then 384 zeros. Two runs of `seal.lean` open it: the first makes a key from what was typed and the salt, the second decrypts and looks at the zeros -/
set_option autoImplicit false
namespace Header
abbrev Text := List UInt8
/-- what was typed, up to 32 letters, filled up with zeros -/
def full (line : Text) : Text := line ++ List.replicate (32 - line.length) 0
/-- **from password to key, the simple way**: AES with the password as its key, on 64 bytes that the salt gives. It is fast, also for who tries passwords. A slow way (PBKDF2) would come in this place -/
def derive (salt line : Text) : Text := Xts.encrypt (full line ++ salt) 0 (List.replicate 64 0)
def salt (h : Text) : Text := (h.drop 32).take 32
def body (h : Text) : Text := h.drop 64
/-- the 448 bytes, decrypted with what was typed -/
def plain (h line : Text) : Text := Xts.decrypt (derive (salt h) line) 0 (body h)
/-- a line is accepted by a header if the last 384 bytes come out as zeros -/
def accepts (h line : Text) : Bool := decide (Seal.Zeros (plain h line))
/-- the disk key, if the line is accepted -/
def opened (h line : Text) : Option Text := if accepts h line then some ((plain h line).take 64) else none
/-- the header for this mark, salt, password and disk key -/
def make (mark salt line key : Text) : Text := mark ++ (salt ++ Xts.encrypt (derive salt line) 0 (key ++ List.replicate 384 0))
theorem full_length {line : Text} (h : line.length ≤ 32) : (full line).length = 32 := by simp [full]; omega
theorem key_length {s line : Text} (h : line.length ≤ 32) (hs : s.length = 32) : (full line ++ s).length = 64 := by rw [List.length_append, full_length h, hs]
theorem derive_length (s line : Text) : (derive s line).length = 64 := by rw [derive, Xts.encrypt_length _ _ _ (by simp)]; simp
/-- two different passwords, of letters that can be typed, are two different AES keys -/
theorem full_injective {a b : Text} (za : (0 : UInt8) ∉ a) (zb : (0 : UInt8) ∉ b) (h : full a = full b) : a = b := by
  have f : ∀ (l : Text), (0 : UInt8) ∉ l → (full l).filter (· != 0) = l := fun l z => by
    unfold full; rw [List.filter_append, List.filter_eq_self.2 fun x hx => by simpa using fun (e : x = 0) => z (e ▸ hx), List.filter_eq_nil_iff.2 fun x hx => by simp [List.eq_of_mem_replicate hx], List.append_nil]
  rw [← f a za, h, f b zb]
theorem content_length {key : Text} (hk : key.length = 64) : (key ++ List.replicate 384 0).length = 448 := by rw [List.length_append, hk, List.length_replicate]
theorem made_parts {mark s line key : Text} (hm : mark.length = 32) (hs : s.length = 32) (hk : key.length = 64) :
    ((make mark s line key).length = 512) ∧ (salt (make mark s line key) = s) ∧ (body (make mark s line key) = Xts.encrypt (derive s line) 0 (key ++ List.replicate 384 0)) := by
  have l : (Xts.encrypt (derive s line) 0 (key ++ List.replicate 384 0)).length = 448 := by rw [Xts.encrypt_length _ _ _ (by rw [content_length hk]), content_length hk]
  unfold make salt body; revert l; generalize Xts.encrypt (derive s line) 0 (key ++ List.replicate 384 0) = c; intro l
  refine ⟨by simp only [List.length_append, hm, hs, l], ?_, ?_⟩
  · rw [List.drop_left' hm, List.take_left' hs]
  · rw [show 64 = mark.length + 32 by rw [hm], ← List.drop_drop, List.drop_left' rfl, List.drop_left' hs]
/-- **theorem B of LOGIN.md: the right password is always accepted, and the disk key comes out**. For each password, each salt, each disk key -/
theorem right_opens {mark s line key : Text} (hm : mark.length = 32) (hs : s.length = 32) (hk : key.length = 64) : (accepts (make mark s line key) line = true) ∧ (opened (make mark s line key) line = some key) := by
  obtain ⟨_, a, b⟩ := made_parts (line := line) hm hs hk
  have p : plain (make mark s line key) line = key ++ List.replicate 384 0 := by unfold plain; rw [a, b]; exact Xts.decrypt_encrypt _ _ _ (by rw [content_length hk])
  have z : accepts (make mark s line key) line = true := by unfold accepts; rw [p]; exact decide_eq_true (by unfold Seal.Zeros; exact List.drop_left' hk)
  exact ⟨z, by unfold opened; rw [z, p, List.take_left' hk]; rfl⟩
/-- **accepted means nothing but the 384 zeros** -/
theorem accepts_iff (h line : Text) : (accepts h line = true) ↔ ((plain h line).drop 64 = List.replicate 384 0) := decide_eq_true_iff
/-! ## The two runs of the program -/
/-- the answer to `sys`: 1 and the disk key, or 0 -/
def answer (h line : Text) : Text := match opened h line with | some key => 1 :: key | none => [0]
theorem first_run {h line : Text} (hh : h.length = 512) (hl : line.length ≤ 32) : Seal.m (Seal.input 0 (full line ++ salt h) 0 (List.replicate 64 0)) = derive (salt h) line := by
  rw [Seal.seal_is 0 (by decide) (key_length hl (by simp [salt, hh])) (by decide) (by simp) (by simp)]; rfl
theorem second_run {h : Text} (line : Text) (hh : h.length = 512) : Seal.m (Seal.input 2 (derive (salt h) line) 0 (body h)) = answer h line := by
  rw [Seal.look_at (derive_length _ _) (by decide) (by simp [body, hh])]; unfold answer opened accepts plain
  by_cases z : Seal.Zeros (Xts.decrypt (derive (salt h) line) 0 (body h)) <;> simp [z]
/-- **the first byte of the answer says exactly whether the line is accepted** -/
theorem answer_first (h line : Text) : (answer h line).head? = some (if accepts h line then 1 else 0) := by unfold answer opened; cases accepts h line <;> rfl
end Header
