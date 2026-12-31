-- SPDX-License-Identifier: GPL-2.0-only
import AES.RoundTrip
/-! # The mode XTS of IEEE 1619-2018 (5.3 and 5.4) for AES-256, for blocks of a disk whose length is a multiple of 16: no "ciphertext stealing". AES itself is `AES.encrypt` of lean-aes
The key has 64 bytes: the first 32 for the content, the others for the number of the block. -/
set_option autoImplicit false
namespace Xts
open AES (State Word Key)
abbrev Bytes := List UInt8
/-- 16 bytes of a list, from i on -/
def block (l : Bytes) (i : Nat) : State := let b := fun (k : Nat) => l.getD (i + k) 0; ⟨⟨b 0, b 1, b 2, b 3⟩, ⟨b 4, b 5, b 6, b 7⟩, ⟨b 8, b 9, b 10, b 11⟩, ⟨b 12, b 13, b 14, b 15⟩⟩
/-- 32 bytes of a list, from i on -/
def key (l : Bytes) (i : Nat) : Key := let w := fun (k : Nat) => (⟨l.getD (i + 4 * k) 0, l.getD (i + 4 * k + 1) 0, l.getD (i + 4 * k + 2) 0, l.getD (i + 4 * k + 3) 0⟩ : Word); ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩
/-- times x in GF(2^128): each bit goes one place up, byte 0 is the lowest; what falls out comes back as x^7 + x^2 + x + 1 -/
def double (t : State) : State :=
  let b := fun (k : Nat) => t.toList.getD k 0
  block ((List.range 16).map fun i => (b i <<< 1) ^^^ (if i = 0 then (if b 15 < 128 then (0 : UInt8) else 0x87) else b (i - 1) >>> 7)) 0
/-- the number of the block as 16 bytes, low one first -/
def number (n : Nat) : State := block ((List.range 16).map fun i => (n / 256 ^ i).toUInt8) 0
def tweak (k : Bytes) (n : Nat) : State := AES.encrypt (key k 32) (number n)
/-- `f` on 16 bytes after the other: before and after it the tweak is added, which is doubled each time. m pieces -/
def pieces (f : State → State) : Nat → State → Bytes → Bytes
  | 0, _, _ => []
  | m + 1, t, p => (f (block p 0 ^^^ t) ^^^ t).toList ++ pieces f m (double t) (p.drop 16)
/-- block n of the disk is encrypted; and back. If the length is no multiple of 16, the bytes behind the last whole 16 are left out, without a word: the theorems below ask for a multiple of 16, and `seal.lean` for one of 64, else it gives nothing and the base stops -/
def encrypt (k : Bytes) (n : Nat) (p : Bytes) : Bytes := pieces (AES.encrypt (key k 0)) (p.length / 16) (tweak k n) p
def decrypt (k : Bytes) (n : Nat) (c : Bytes) : Bytes := pieces (AES.decrypt (key k 0)) (c.length / 16) (tweak k n) c
/-! ## Decrypting undoes encrypting -/
theorem list_length (s : State) : s.toList.length = 16 := rfl
theorem block_list (s : State) (l : Bytes) : block (s.toList ++ l) 0 = s := rfl
theorem list_block {p : Bytes} (h : 16 ≤ p.length) : (block p 0).toList = p.take 16 := by
  match p, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
theorem add_add (s t : State) : s ^^^ t ^^^ t = s := AES.addRoundKey_addRoundKey s t
theorem pieces_length (f : State → State) (m : Nat) (t : State) (p : Bytes) : (pieces f m t p).length = 16 * m := by
  induction m generalizing t p with
  | zero => rfl
  | succ m ih => rw [pieces, List.length_append, list_length, ih]; omega
theorem pieces_back {f g : State → State} (h : ∀ (s : State), g (f s) = s) (m : Nat) (t : State) (p : Bytes) (l : p.length = 16 * m) : pieces g m t (pieces f m t p) = p := by
  induction m generalizing t p with
  | zero => exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | succ m ih =>
    rw [pieces, pieces, block_list, add_add, h, add_add, list_block (by omega), List.drop_left' (list_length _), ih (double t) (p.drop 16) (by rw [List.length_drop]; omega), List.take_append_drop]
theorem encrypt_length (k : Bytes) (n : Nat) (p : Bytes) (l : p.length % 16 = 0) : (encrypt k n p).length = p.length := by rw [encrypt, pieces_length]; omega
/-- for every key, every number and every block whose length is a multiple of 16 -/
theorem decrypt_encrypt (k : Bytes) (n : Nat) (p : Bytes) (l : p.length % 16 = 0) : decrypt k n (encrypt k n p) = p := by
  rw [decrypt, encrypt_length k n p l]; exact pieces_back (AES.decrypt_encrypt _) _ _ _ (by omega)
theorem encrypt_decrypt (k : Bytes) (n : Nat) (c : Bytes) (l : c.length % 16 = 0) : encrypt k n (decrypt k n c) = c := by
  have e : (decrypt k n c).length = c.length := by rw [decrypt, pieces_length]; omega
  rw [encrypt, e]; exact pieces_back (AES.encrypt_decrypt _) _ _ _ (by omega)
/-- two contents never become the same: nothing is lost -/
theorem encrypt_injective (k : Bytes) (n : Nat) {p q : Bytes} (l : p.length % 16 = 0) (l' : q.length % 16 = 0) (h : encrypt k n p = encrypt k n q) : p = q := by
  rw [← decrypt_encrypt k n p l, h, decrypt_encrypt k n q l']
/-! ## Computed by Lean's kernel: IEEE 1619-2018, Annex B, vector 10, the first 32 of its 512 bytes -/
def bytes (n m : Nat) : Bytes := (List.range m).map fun i => (n / 256 ^ (m - 1 - i)).toUInt8
theorem vector_10 : encrypt (bytes 0x27182818284590452353602874713526624977572470936999595749669676273141592653589793238462643383279502884197169399375105820974944592 64) 0xFF ((List.range 32).map Nat.toUInt8)
    = bytes 0x1c3b3a102f770386e4836c99e370cf9bea00803f5e482357a4ae12d414a3e63b 32 := by decide +kernel
end Xts
