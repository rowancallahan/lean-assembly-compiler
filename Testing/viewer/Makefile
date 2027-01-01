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
	rm -f view view-asan paint_test scroll_test term_demo font_fuzz
.PHONY: asan clean check

LIB = $(filter-out src/main.c,$(SRC))
paint_test: tests/paint_test.c $(LIB) $(HDR)
	$(CC) $(CFLAGS) tests/paint_test.c $(LIB) -o $@ -lm
check: paint_test scroll_test term_demo view
	./paint_test testdata/pages/*.pdf
	./scroll_test testdata/pages/*.pdf
	./term_demo pictures
	# both DVI pages open and nothing is left out
	for p in 1 2; do ./view testdata/dvi/plain.dvi $$p 850 1100 > dvi-check.txt || exit 1; \
	  if grep '^not drawn' dvi-check.txt; then exit 1; fi; done
	rm -f dvi-check.txt testdata/dvi/plain.dvi.p*
scroll_test: tests/scroll_test.c $(LIB) $(HDR)
	$(CC) $(CFLAGS) tests/scroll_test.c $(LIB) -o $@ -lm
term_demo: tests/term_demo.c src/text.c src/raster.c src/ttf.c src/io.c $(HDR)
	$(CC) $(CFLAGS) tests/term_demo.c src/text.c src/raster.c src/ttf.c src/io.c -o $@ -lm
FONTSRC = src/cff.c src/ttf.c src/type1.c src/font.c src/raster.c src/skiplog.c src/io.c
font_fuzz: tests/font_fuzz.c $(FONTSRC) $(HDR)
	$(CC) $(CFLAGS) -g -fsanitize=address,undefined -fno-sanitize-recover=all tests/font_fuzz.c $(FONTSRC) -o $@ -lm
