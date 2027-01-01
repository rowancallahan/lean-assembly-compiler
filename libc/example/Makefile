# SPDX-License-Identifier: GPL-2.0-only
CFLAGS = -O2 -g -Wall
COUNT: main.o count.o
	$(CC) $(LDFLAGS) -o $@ $^ $(LDLIBS)
main.o count.o: count.h
