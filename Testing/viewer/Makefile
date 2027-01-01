# `make` builds ./view; `make asan` builds ./view-asan with sanitizers.
CC      ?= cc
CFLAGS  ?= -O2 -std=gnu11 -Wall -Wextra -Wno-unused-parameter
SRC      = $(wildcard src/*.c)
HDR      = $(wildcard src/*.h)

view: $(SRC) $(HDR)
	$(CC) $(CFLAGS) $(SRC) -o $@ -lm

view-asan: $(SRC) $(HDR)
	$(CC) $(CFLAGS) -g -fsanitize=address,undefined -fno-sanitize-recover=all $(SRC) -o $@ -lm

asan: view-asan
clean:
	rm -f view view-asan
.PHONY: asan clean
