// SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/* Sockets for the table, in the box: lwIP over a wire that only sends and receives a frame. Untrusted. */
#ifndef SOCK_H
#define SOCK_H
#include "table.h"
struct lb_wire {
  unsigned char mac[6];
  void (*send)(const void *frame, long n);
  long (*receive)(void *frame, long room, long ms);      /* the length of a frame; 0: `ms` have passed and none came. Never how long it took when one came */
};
void lb_net_setup(struct table_setup *s, const struct lb_wire *w);
#endif
