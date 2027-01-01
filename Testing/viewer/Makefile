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
	rm -f view view-asan paint_test term_demo font_fuzz
.PHONY: asan clean check

LIB = $(filter-out src/main.c,$(SRC))
paint_test: tests/paint_test.c $(LIB) $(HDR)
	$(CC) $(CFLAGS) tests/paint_test.c $(LIB) -o $@ -lm
check: paint_test term_demo font_fuzz
	./paint_test testdata/pages/*.pdf
	./term_demo pictures
term_demo: tests/term_demo.c src/text.c src/raster.c src/ttf.c src/io.c $(HDR)
	$(CC) $(CFLAGS) tests/term_demo.c src/text.c src/raster.c src/ttf.c src/io.c -o $@ -lm
font_fuzz: tests/font_fuzz.c src/cff.c src/ttf.c src/raster.c src/io.c $(HDR)
	$(CC) $(CFLAGS) -g -fsanitize=address,undefined -fno-sanitize-recover=all tests/font_fuzz.c src/cff.c src/ttf.c src/raster.c src/io.c -o $@ -lm
