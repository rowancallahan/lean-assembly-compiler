/* SPDX-License-Identifier: GPL-2.0-only
   HACL*'s C (MIT), the part an SSH program of ours could take over, against the vectors of RFC 7748, 8032, 8439 and FIPS 180-2. */
#include <stdio.h>
#include <string.h>
#include "Hacl_AEAD_Chacha20Poly1305.h"
#include "Hacl_Curve25519_51.h"
#include "Hacl_Ed25519.h"
#include "Hacl_Hash_SHA2.h"
static int bad;
static void is(const char *name, int ok) { printf("%-28s %s\n", name, ok ? "ok" : "FAILED"); bad += !ok; }
static void hex(const char *s, uint8_t *to) { for (; *s; s += 2) { unsigned v; sscanf(s, "%2x", &v); *to++ = v; } }
static int same(const uint8_t *got, const char *want) { uint8_t w[128]; hex(want, w); return !memcmp(got, w, strlen(want) / 2); }
int main(void) {
  uint8_t h[64], k[32], u[32], out[32];
  Hacl_Hash_SHA2_hash_256(h, (uint8_t *)"abc", 3); is("SHA-256 abc", same(h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
  Hacl_Hash_SHA2_hash_512(h, (uint8_t *)"abc", 3); is("SHA-512 abc", same(h, "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"));
  hex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k); hex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u);
  Hacl_Curve25519_51_scalarmult(out, k, u); is("X25519 RFC 7748", same(out, "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"));
  uint8_t sk[32], pk[32], sig[64];
  hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", sk); Hacl_Ed25519_secret_to_public(pk, sk); is("Ed25519 public key RFC 8032", same(pk, "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"));
  Hacl_Ed25519_sign(sig, sk, 0, sk); is("Ed25519 sign", same(sig, "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"));
  is("Ed25519 verify", Hacl_Ed25519_verify(pk, 0, sk, sig)); sig[3] ^= 1; is("Ed25519 planted", !Hacl_Ed25519_verify(pk, 0, sk, sig));
  uint8_t key[32], nonce[12], aad[12], tag[16], text[115], back[114], *m = (uint8_t *)"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
  hex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", key); hex("070000004041424344454647", nonce); hex("50515253c0c1c2c3c4c5c6c7", aad);
  Hacl_AEAD_Chacha20Poly1305_encrypt(text, tag, m, 114, aad, 12, key, nonce); is("ChaCha20-Poly1305 RFC 8439", same(text, "d31a8d34648e60db7b86afbc53ef7ec2") && same(tag, "1ae10b594f09e26a7e902ecbd0600691"));
  is("ChaCha20-Poly1305 opens", !Hacl_AEAD_Chacha20Poly1305_decrypt(back, text, 114, aad, 12, key, nonce, tag) && !memcmp(back, m, 114)); tag[0] ^= 1; is("ChaCha20-Poly1305 planted", Hacl_AEAD_Chacha20Poly1305_decrypt(back, text, 114, aad, 12, key, nonce, tag) != 0);
  printf("%d failed\n", bad); return bad != 0;
}
