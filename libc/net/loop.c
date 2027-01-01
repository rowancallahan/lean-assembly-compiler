/* SPDX-License-Identifier: GPL-2.0-only
   A server and a client over lwIP's TCP, through its loopback interface, in one program: the client sends 30000 bytes, the server sends them back in capitals.
   Time is not asked for: lwIP's clock is a count of the rounds of the loop below. Nothing here is a real network. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "lwip/init.h"
#include "lwip/netif.h"
#include "lwip/stats.h"
#include "lwip/tcp.h"
#include "lwip/timeouts.h"
#define N 30000
static u32_t ms; u32_t sys_now(void) { return ms; }
static char out[N], back[N]; static int sent, echoed, got, closed;
static void push(struct tcp_pcb *p, const char *from, int *done, int end) {
  while (*done < end) { u16_t k = end - *done < TCP_MSS ? end - *done : TCP_MSS; if (k > tcp_sndbuf(p)) break; if (tcp_write(p, from + *done, k, TCP_WRITE_FLAG_COPY) != ERR_OK) break; *done += k; }
  assert(tcp_output(p) == ERR_OK);
}
static char held[N]; static int have; static struct tcp_pcb *served;
static err_t server_got(void *a, struct tcp_pcb *p, struct pbuf *b, err_t e) {
  (void)a; assert(e == ERR_OK); if (!b) { assert(tcp_close(p) == ERR_OK); served = 0; return ERR_OK; }
  assert(have + b->tot_len <= N); pbuf_copy_partial(b, held + have, b->tot_len, 0);
  for (int i = have; i < have + b->tot_len; i++) if (held[i] >= 'a' && held[i] <= 'z') held[i] -= 32;
  have += b->tot_len; tcp_recved(p, b->tot_len); pbuf_free(b); return ERR_OK;
}
static err_t taken(void *a, struct tcp_pcb *p, err_t e) { (void)a; assert(e == ERR_OK); served = p; tcp_recv(p, server_got); return ERR_OK; }
static err_t client_got(void *a, struct tcp_pcb *p, struct pbuf *b, err_t e) {
  (void)a; assert(e == ERR_OK); if (!b) return ERR_OK;
  assert(got + b->tot_len <= N); pbuf_copy_partial(b, back + got, b->tot_len, 0); got += b->tot_len; tcp_recved(p, b->tot_len); pbuf_free(b);
  if (got == N) { assert(tcp_close(p) == ERR_OK); closed = 1; } return ERR_OK;
}
static struct tcp_pcb *client;
static err_t connected(void *a, struct tcp_pcb *p, err_t e) { (void)a; (void)p; assert(e == ERR_OK); client = p; tcp_recv(p, client_got); return ERR_OK; }
int main(void) {
  const char *words = "a text over tcp, inside one program. ";
  for (int i = 0; i < N; i++) out[i] = words[i % strlen(words)];
  lwip_init();
  struct tcp_pcb *s = tcp_new(); assert(s && tcp_bind(s, IP_ADDR_ANY, 7) == ERR_OK); s = tcp_listen(s); assert(s); tcp_accept(s, taken);
  ip_addr_t to; IP4_ADDR(ip_2_ip4(&to), 127, 0, 0, 1);
  struct tcp_pcb *c = tcp_new(); assert(c && tcp_connect(c, &to, 7, connected) == ERR_OK);
  for (; !closed || served; ms++) {
    assert(ms < 200000);
    netif_poll_all(); sys_check_timeouts();
    if (client && !closed) push(client, out, &sent, N);
    if (served) push(served, held, &echoed, have);
  }
  long sum = 0; for (int i = 0; i < N; i++) { assert(back[i] == (out[i] >= 'a' && out[i] <= 'z' ? out[i] - 32 : out[i])); sum = (sum * 31 + back[i]) % 1000003; }
  printf("%.37s\n%d bytes there and back, sum %ld, %s TCP segments\n", back, got, sum, lwip_stats.tcp.xmit >= 2 * N / TCP_MSS ? "in many" : "in FEW");
  return 0;
}
