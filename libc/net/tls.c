/* SPDX-License-Identifier: GPL-2.0-only
   A TLS 1.3 handshake of OpenSSL's client with its server in one program, over memory: no socket, no file, no clock (the time for the certificate is fixed). cert.h: a certificate and key made by build.sh, for this test only.
   With -DTEST_RANDOM, for the sandbox only: a source of "random" bytes that is NOT random, so that the test runs. A build without it is refused random numbers and fails, as it must. Never use such a build to talk to anybody. */
#include <assert.h>
#include <stdio.h>
#include <unistd.h>
#include <string.h>
#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#include "cert.h"
#ifdef TEST_RANDOM
long lb_host_random(void *to, long n) { static unsigned long x = 1; for (long i = 0; i < n; i++) { x = x * 6364136223846793005UL + 1442695040888963407UL; ((unsigned char *)to)[i] = x >> 56; } return n; }
#endif
int (*const needs_getentropy)(void *, size_t) = getentropy;      /* OpenSSL names it weakly, which alone does not bring it in from the library */
static void pump(SSL *from, SSL *to) { unsigned char b[4096]; int n; while ((n = BIO_read(SSL_get_wbio(from), b, sizeof b)) > 0) assert(BIO_write(SSL_get_rbio(to), b, n) == n); }
static SSL *side(SSL_CTX *c) { SSL *s = SSL_new(c); assert(s); BIO *in = BIO_new(BIO_s_mem()), *out = BIO_new(BIO_s_mem()); assert(in && out); BIO_set_mem_eof_return(in, -1); SSL_set_bio(s, in, out); return s; }
static int handshake(const char *host) {
  const unsigned char *p = cert_der; X509 *x = d2i_X509(0, &p, sizeof cert_der); assert(x);
  p = key_der; EVP_PKEY *k = d2i_AutoPrivateKey(0, &p, sizeof key_der); assert(k);
  SSL_CTX *cc = SSL_CTX_new(TLS_client_method()), *sc = SSL_CTX_new(TLS_server_method());
  if (!cc || !sc) { puts("no context"); return 0; }
  assert(SSL_CTX_use_certificate(sc, x) == 1 && SSL_CTX_use_PrivateKey(sc, k) == 1);
  assert(X509_STORE_add_cert(SSL_CTX_get_cert_store(cc), x) == 1); SSL_CTX_set_verify(cc, SSL_VERIFY_PEER, 0);
  X509_VERIFY_PARAM_set_time(SSL_CTX_get0_param(cc), CERT_TIME);
  SSL *c = side(cc), *s = side(sc); assert(SSL_set1_dnsname(c, host) == 1); SSL_set_connect_state(c); SSL_set_accept_state(s);
  for (int round = 0; round < 10 && !(SSL_is_init_finished(c) && SSL_is_init_finished(s)); round++) { SSL_do_handshake(c); pump(c, s); SSL_do_handshake(s); pump(s, c); }
  if (!SSL_is_init_finished(c) || !SSL_is_init_finished(s)) return 0;
  char got[64]; assert(SSL_write(c, "hello over tls", 14) == 14); pump(c, s); int n = SSL_read(s, got, sizeof got); assert(n == 14);
  assert(SSL_write(s, got, n) == n); pump(s, c); assert(SSL_read(c, got, sizeof got) == 14 && !memcmp(got, "hello over tls", 14));
  printf("%s, %s, group %s: %.14s\n", SSL_get_version(c), SSL_get_cipher_name(c), SSL_get0_group_name(c), got);
  return 1;
}
int main(void) {
  if (!handshake("test.local")) { printf("handshake failed\n"); return 1; }
  if (handshake("other.name")) { printf("a wrong name was accepted\n"); return 1; }
  printf("a wrong name is refused\n"); return 0;
}
