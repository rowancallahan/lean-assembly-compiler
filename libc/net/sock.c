// SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/* See sock.h. What a program asks of Linux for a raw ICMP socket, a UDP one, or a TCP one that it connects, answered with lwIP's raw interface. Fixed: 10.0.2.15/24, the gateway 10.0.2.2,
   and the name server there: musl asks it, by the two files below.
   THE CLOCK COUNTS ONLY THE WAITS THAT PASSED: a frame that comes does not move it, and while the program computes it stands. So a time measured between a question and its answer says nothing.
   The alarm is a plain call of the program's handler from inside a wait; a program that never waits gets none. */
#include <assert.h>
#include <string.h>
#include "lwip/etharp.h"
#include "lwip/init.h"
#include "lwip/netif.h"
#include "lwip/raw.h"
#include "lwip/tcp.h"
#include "lwip/timeouts.h"
#include "lwip/udp.h"
#include "netif/ethernet.h"
#include "sock.h"
#include "../../guest/guest.h"
enum { EINTR = 4, EBADF = 9, EAGAIN_ = 11, EINPROGRESS_ = 115, EALREADY_ = 114, EISCONN_ = 106, ENOMEM_ = 12, EINVAL_ = 22, EPIPE_ = 32, ENOTCONN_ = 107, ETIMEDOUT_ = 110, ECONNREFUSED_ = 111, ENOPROTOOPT_ = 92, EPROTONOSUPPORT_ = 93, AFNOSUPPORT_ = 97 };
struct from { unsigned short family, port; unsigned char ip[4], zero[8]; };      /* sockaddr_in */
enum { PACKETS = 32 };
static struct sock {
  int used; struct raw_pcb *raw; struct tcp_pcb *tcp; struct udp_pcb *udp;
  struct { ip_addr_t ip; u16_t port; } by[PACKETS];      /* who sent each datagram */
  struct pbuf *queue[PACKETS]; int first, count, offset;      /* what has come and not been read */
  int connected, ended, error, connecting, nowait;
} socks[8];
static const struct lb_wire *wire; static struct netif card; static u32_t now; u32_t sys_now(void) { return now; }
static long long alarm_at, alarm_every; static struct { void (*handler)(int); unsigned long flags; void *restorer; unsigned long mask; } on_alarm; static int interrupted;

static err_t link_out(struct netif *n, struct pbuf *p) { (void)n; static unsigned char f[1600]; assert(p->tot_len <= sizeof f); pbuf_copy_partial(p, f, p->tot_len, 0); wire->send(f, p->tot_len); return ERR_OK; }
static err_t card_init(struct netif *n) {
  n->name[0] = 'e'; n->name[1] = 'n'; n->output = etharp_output; n->linkoutput = link_out; n->mtu = 1500; n->hwaddr_len = 6; memcpy(n->hwaddr, wire->mac, 6);
  n->flags = NETIF_FLAG_BROADCAST | NETIF_FLAG_ETHARP | NETIF_FLAG_ETHERNET | NETIF_FLAG_LINK_UP; return ERR_OK;
}
static void alarm_rings(void) {
  alarm_at = alarm_every ? alarm_at + alarm_every : 0;
  if (on_alarm.handler == (void (*)(int))1) return;                /* SIG_IGN */
  if (!on_alarm.handler) lb_answer(231, 128 + 14, 0, 0, 0, 0, 0);  /* SIG_DFL: the program ends */
  if (!(on_alarm.flags & 0x10000000)) interrupted = 1;             /* no SA_RESTART */
  on_alarm.handler(14);
}
/* one step of waiting, at most `most` ms (< 0: any): a frame, or time that passes; then what is due */
static void step(long most) {
  static unsigned char f[1600];
  long slice = most >= 0 && most < 50 ? most : 50;
  if (alarm_at && alarm_at - now < slice) slice = alarm_at > now ? alarm_at - now : 0;
  long n = wire->receive(f, sizeof f, slice);
  if (n) { assert(n > 0 && n <= (long)sizeof f); struct pbuf *p = pbuf_alloc(PBUF_RAW, n, PBUF_POOL); if (p) { pbuf_take(p, f, n); if (card.input(p, &card) != ERR_OK) pbuf_free(p); } }
  else now += slice;
  sys_check_timeouts();
  if (alarm_at && now >= alarm_at) alarm_rings();
}
static void keep(struct sock *s, struct pbuf *p) { if (s->count == PACKETS) { pbuf_free(p); return; } s->queue[(s->first + s->count++) % PACKETS] = p; }
static void drop_first(struct sock *s) { pbuf_free(s->queue[s->first]); s->first = (s->first + 1) % PACKETS; s->count--; s->offset = 0; }
static u8_t raw_got(void *a, struct raw_pcb *pcb, struct pbuf *p, const ip_addr_t *from) {
  (void)pcb; (void)from; struct pbuf *c = pbuf_clone(PBUF_RAW, PBUF_RAM, p); if (c) keep(a, c); return 0;      /* 0: lwIP still answers pings to us */
}
static void udp_got(void *a, struct udp_pcb *pcb, struct pbuf *p, const ip_addr_t *from, u16_t port) {
  (void)pcb; struct sock *s = a; int i = (s->first + s->count) % PACKETS; if (s->count < PACKETS) { s->by[i].ip = *from; s->by[i].port = port; } keep(s, p);
}
static err_t tcp_got(void *a, struct tcp_pcb *p, struct pbuf *b, err_t e) {
  (void)p; assert(e == ERR_OK); struct sock *s = a; if (!b) { s->ended = 1; return ERR_OK; }
  if (s->count == PACKETS) return ERR_MEM;      /* lwIP gives it again later */
  keep(s, b); return ERR_OK;
}
static err_t tcp_done(void *a, struct tcp_pcb *p, err_t e) { (void)p; assert(e == ERR_OK); ((struct sock *)a)->connected = 1; return ERR_OK; }
static void tcp_broke(void *a, err_t e) { struct sock *s = a; s->tcp = 0; s->error = e == ERR_RST && !s->connected ? ECONNREFUSED_ : ETIMEDOUT_; s->ended = 1; }

static long do_socket(long domain, long type, long protocol) {
  if (domain != 2) return -AFNOSUPPORT_;
  struct sock *s = socks; while (s < socks + 8 && s->used) s++; if (s == socks + 8) return -ENOMEM_; memset(s, 0, sizeof *s);
  if ((type & 15) == 3 && protocol == 1) { s->raw = raw_new(IP_PROTO_ICMP); assert(s->raw); raw_recv(s->raw, raw_got, s); }
  else if ((type & 15) == 1) { s->tcp = tcp_new(); assert(s->tcp); tcp_arg(s->tcp, s); tcp_recv(s->tcp, tcp_got); tcp_err(s->tcp, tcp_broke); }
  else if ((type & 15) == 2 && (protocol == 0 || protocol == 17)) { s->udp = udp_new(); assert(s->udp); udp_recv(s->udp, udp_got, s); }
  else return -EPROTONOSUPPORT_;
  s->nowait = !!(type & 04000); s->used = 1; return s - socks;
}
static long shut(struct sock *s) {
  while (s->count) drop_first(s);
  if (s->raw) raw_remove(s->raw);
  if (s->udp) udp_remove(s->udp);
  if (s->tcp) { tcp_arg(s->tcp, 0); tcp_recv(s->tcp, 0); tcp_err(s->tcp, 0); if (tcp_close(s->tcp) != ERR_OK) tcp_abort(s->tcp); for (int i = 0; i < 4; i++) step(50); }      /* time for the end to be said */
  s->used = 0; return 0;
}
static void address(ip_addr_t *ip, const struct from *a) { IP4_ADDR(ip_2_ip4(ip), a->ip[0], a->ip[1], a->ip[2], a->ip[3]); }
static long do_connect(struct sock *s, const struct from *to) {
  if (s->udp) { ip_addr_t ip; address(&ip, to); return udp_connect(s->udp, &ip, lwip_ntohs(to->port)) == ERR_OK ? 0 : -EINVAL_; }
  if (!s->tcp) return s->error ? -s->error : -EINVAL_;
  if (s->connected) return -EISCONN_;
  if (s->connecting) return -EALREADY_;
  ip_addr_t ip; IP4_ADDR(ip_2_ip4(&ip), to->ip[0], to->ip[1], to->ip[2], to->ip[3]);
  if (tcp_connect(s->tcp, &ip, lwip_ntohs(to->port), tcp_done) != ERR_OK) return -ETIMEDOUT_;
  s->connecting = 1; if (s->nowait) return -EINPROGRESS_;
  while (!s->connected && !s->ended) { step(-1); if (interrupted) { interrupted = 0; return -EINTR; } }
  return s->error ? -s->error : 0;
}
static long do_send(struct sock *s, const unsigned char *b, long n, const struct from *to) {
  if (s->udp) {
    if (n < 0 || n > 1472) return -EINVAL_;
    struct pbuf *p = pbuf_alloc(PBUF_TRANSPORT, n, PBUF_RAM); assert(p); pbuf_take(p, b, n); err_t e; ip_addr_t ip; if (to) { address(&ip, to); e = udp_sendto(s->udp, p, &ip, lwip_ntohs(to->port)); } else e = udp_send(s->udp, p); pbuf_free(p); return e == ERR_OK ? n : -101;
  }
  if (s->raw) {
    assert(to); ip_addr_t ip; IP4_ADDR(ip_2_ip4(&ip), to->ip[0], to->ip[1], to->ip[2], to->ip[3]);
    if (n < 0 || n > 1480) return -EINVAL_;
    struct pbuf *p = pbuf_alloc(PBUF_IP, n, PBUF_RAM); assert(p); pbuf_take(p, b, n); err_t e = raw_sendto(s->raw, p, &ip); pbuf_free(p); return e == ERR_OK ? n : -101 /* ENETUNREACH */;
  }
  long done = 0;
  while (done < n) {
    if (!s->tcp || !s->connected) return done ? done : s->error ? -s->error : -EPIPE_;
    long k = n - done < tcp_sndbuf(s->tcp) ? n - done : tcp_sndbuf(s->tcp);
    if (k && tcp_write(s->tcp, b + done, k, TCP_WRITE_FLAG_COPY) == ERR_OK) { done += k; tcp_output(s->tcp); continue; }
    step(-1); if (interrupted) { interrupted = 0; return done ? done : -EINTR; }
  }
  return done;
}
static long do_receive(struct sock *s, unsigned char *to, long n, struct from *from, int nowait) {
  if (!s->raw && !s->udp && !s->connected) return s->error ? -s->error : -ENOTCONN_;
  if (nowait && !s->count && !s->ended) { step(0); if (!s->count && !s->ended) return -EAGAIN_; }
  while (!s->count && !s->ended) { step(-1); if (interrupted) { interrupted = 0; return -EINTR; } }
  if (!s->count) return s->error ? -s->error : 0;
  if (s->udp) {      /* one datagram; what does not fit is gone */
    struct pbuf *p = s->queue[s->first]; long k = p->tot_len < n ? p->tot_len : n; pbuf_copy_partial(p, to, k, 0);
    if (from) { memset(from, 0, sizeof *from); from->family = 2; from->port = lwip_htons(s->by[s->first].port); memcpy(from->ip, &ip_2_ip4(&s->by[s->first].ip)->addr, 4); }
    drop_first(s); return k;
  }
  if (s->raw) {
    struct pbuf *p = s->queue[s->first]; long k = p->tot_len < n ? p->tot_len : n; pbuf_copy_partial(p, to, k, 0);
    if (from) { memset(from, 0, sizeof *from); from->family = 2; pbuf_copy_partial(p, from->ip, 4, 12); }
    drop_first(s); return k;
  }
  long done = 0;
  while (done < n && s->count) {
    struct pbuf *p = s->queue[s->first]; long k = p->tot_len - s->offset < n - done ? p->tot_len - s->offset : n - done;
    pbuf_copy_partial(p, to + done, k, s->offset); done += k; s->offset += k; if (s->offset == p->tot_len) drop_first(s);
  }
  if (s->tcp) tcp_recved(s->tcp, done);
  return done;
}
static long ready(struct sock *s, long events) {
  long r = 0;
  if ((events & 1) && (s->count || s->ended)) r |= 1;
  if ((events & 4) && (s->raw || s->udp || (s->connected && s->tcp && tcp_sndbuf(s->tcp)) || (s->connecting && s->error))) r |= 4;
  if (s->error) r |= 8;
  return r;
}
static void put_time(long *t, long long ms, long parts) { t[0] = ms / 1000; t[1] = ms % 1000 * parts; }
static long call(long number, long a, long b, long c, long d, long e, long f) {
  (void)f;
  if (number == 41) return do_socket(a, b, c);
  if (number == 228) { put_time((long *)b, now, 1000000); return 0; }
  if (number == 38) {                                 /* setitimer, only of real time */
    if (a != 0) return -EINVAL_;
    const long *set = (const long *)b; long *old = (long *)c;
    if (old) { put_time(old, alarm_every, 1000); put_time(old + 2, alarm_at > now ? alarm_at - now : 0, 1000); }
    long first = set[2] * 1000 + (set[3] + 999) / 1000; alarm_every = set[0] * 1000 + (set[1] + 999) / 1000; alarm_at = first ? now + first : 0; return 0;
  }
  if (number == 13) {                                 /* rt_sigaction: no signal ever comes but the alarm */
    if (a != 14) return 0;
    if (c) memcpy((void *)c, &on_alarm, sizeof on_alarm);
    if (b) memcpy(&on_alarm, (const void *)b, sizeof on_alarm);
    return 0;
  }
  assert(a >= 0 && a < 8 && socks[a].used); struct sock *s = &socks[a];
  switch (number) {
  case 0: case 45: return do_receive(s, (void *)b, c, number == 45 ? (void *)e : 0, s->nowait || (number == 45 && (d & 0x40)));      /* MSG_DONTWAIT */
  case 1: return do_send(s, (const void *)b, c, 0);
  case 44: return do_send(s, (const void *)b, c, (const void *)e);
  case 3: return shut(s);
  case 42: return do_connect(s, (const void *)b);
  case 72: if (b == 3) return 2 | (s->nowait ? 04000 : 0); s->nowait = !!(c & 04000); return 0;      /* F_GETFL, F_SETFL */
  case 51: {                                          /* getsockname */
    struct from me = { 2, lwip_htons(s->tcp ? s->tcp->local_port : s->udp ? s->udp->local_port : 0), { 10, 0, 2, 15 }, { 0 } }; int *room = (int *)c; memcpy((void *)b, &me, *room < 16 ? *room : 16); *room = 16; return 0; }
  case 55: if (b != 1 || c != 4) return -ENOPROTOOPT_; *(int *)d = s->error; *(int *)e = 4; return 0;      /* SO_ERROR */
  case 49: {                                          /* bind */
    const struct from *a = (const void *)b; if (!s->udp) return -EINVAL_; return udp_bind(s->udp, IP4_ADDR_ANY, lwip_ntohs(a->port)) == ERR_OK ? 0 : -98 /* EADDRINUSE */; }
  case 47: {                                          /* recvmsg */
    struct { struct from *name; unsigned namelen; struct { void *base; long len; } *iov; long iovlen; void *control; long controllen; int flags; } *m = (void *)b;
    assert(s->udp && m->iovlen == 1); long r = do_receive(s, m->iov->base, m->iov->len, m->name, s->nowait || (c & 0x40)); if (r >= 0) { if (m->name) m->namelen = 16; m->controllen = 0; m->flags = 0; } return r; }
  case 54: return 0;                                  /* setsockopt: broadcast, buffers, times: nothing of it changes anything here */
  case 7: { if (c) for (long long end = now + c; !ready(s, b) && (c < 0 || now < end);) { step(c < 0 ? -1 : end - now); if (interrupted) break; } else step(0); return ready(s, b); }
  default: return -ENOPROTOOPT_;
  }
}
#define FILE_(name, text) { name, (const unsigned char *)text, sizeof text - 1 }
static const struct table_file files[] = { FILE_("etc/resolv.conf", "nameserver 10.0.2.2\n"), FILE_("etc/hosts", "127.0.0.1 localhost\n") };
void lb_net_setup(struct table_setup *t, const struct lb_wire *w) {
  wire = w; now = 0; alarm_at = alarm_every = 0; memset(&on_alarm, 0, sizeof on_alarm); interrupted = 0; memset(socks, 0, sizeof socks);
  lwip_init(); ip4_addr_t ip, mask, gate; IP4_ADDR(&ip, 10, 0, 2, 15); IP4_ADDR(&mask, 255, 255, 255, 0); IP4_ADDR(&gate, 10, 0, 2, 2);
  assert(netif_add(&card, &ip, &mask, &gate, 0, card_init, ethernet_input)); netif_set_default(&card); netif_set_up(&card);
  t->net = call; assert(!t->nfiles); t->files = files; t->nfiles = 2;
}
