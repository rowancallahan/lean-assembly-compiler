/* SPDX-License-Identifier: GPL-2.0-only
   The tests that libtomcrypt (in Dropbear) has of itself, and two vectors from RFC 7748 and RFC 8032 for Dropbear's curve25519.c. No random numbers. A test that is not compiled in counts as failed. SHA-1, MD5 and libtomcrypt's ChaCha20-Poly1305 are not in this Dropbear at all, and its CTR test does nothing. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tomcrypt.h"
#include "curve25519.h"
void dropbear_exit(const char *format, ...) { printf("dropbear_exit: %s\n", format); abort(); }      /* Dropbear's helpers end so */
void genrandom(unsigned char *to, unsigned int n) { (void)to; (void)n; puts("random numbers were asked for"); abort(); }      /* only key making would; none is made up */
static int bad;
static void is(const char *name, int ok) { printf("%-22s %s\n", name, ok ? "ok" : "FAILED"); bad += !ok; }
#define T(f) do { int r = f(); if (r != CRYPT_OK) printf("%s: %s\n", #f, error_to_string(r)); is(#f, r == CRYPT_OK); } while (0)
static void hex(const char *s, unsigned char *to) { for (; *s; s += 2) { unsigned v; sscanf(s, "%2x", &v); *to++ = v; } }
int main(void) {
  assert(register_hash(&sha256_desc) >= 0 && register_hash(&sha384_desc) >= 0 && register_hash(&sha512_desc) >= 0 && register_cipher(&aes_desc) >= 0);      /* hmac and ctr look them up by name */
  T(sha256_test); T(sha384_test); T(sha512_test); T(hmac_test); T(chacha_test); T(poly1305_test); T(aes_test);
  unsigned char k[32], u[32], want[32], out[32];
  hex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k); hex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u); hex("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", want);
  k[0] &= 248; k[31] &= 127; k[31] |= 64; dropbear_curve25519_scalarmult(out, k, u); is("x25519 RFC 7748", !memcmp(out, want, 32));
  unsigned char sk[32], pk[32], sig[64], wsig[64]; unsigned long len = 64;
  hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", sk); hex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", pk);
  hex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b", wsig);
  dropbear_ed25519_sign(pk, 0, sig, &len, sk, pk); is("ed25519 sign RFC 8032", len == 64 && !memcmp(sig, wsig, 64));
  is("ed25519 verify", dropbear_ed25519_verify(pk, 0, wsig, 64, pk) == 0); wsig[5] ^= 1; is("ed25519 planted", dropbear_ed25519_verify(pk, 0, wsig, 64, pk) != 0);
  printf("%d failed\n", bad); return bad != 0;
}
