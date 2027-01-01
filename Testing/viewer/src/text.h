/* text.h -- one line of text in one TrueType font into a picture.
 * No system calls and no allocation: the caller gives the font bytes, the
 * memory and the picture.  Needs text.c, raster.c, ttf.c and libm.
 * Stack use of a draw is about 40 KB.
 */
#ifndef VIEWER_TEXT_H
#define VIEWER_TEXT_H

#include <stddef.h>
#include <stdint.h>

typedef struct { uint32_t *pix; int w, h, stride; } TextPic;  /* 0x00RRGGBB; stride in pixels */
typedef struct { int x, y, w, h; } TextRect;
typedef struct TextFont TextFont;

/* Enough for sizes up to 40 px: tables, scratch and a few hundred letters. */
#define TEXT_MEM (512u * 1024)

/* Sets the font up inside mem (aligned as for any type).  px is the em size.
 * NULL if the font cannot be read, px is not in 4..200 or mem is too small.
 * The font bytes and mem must stay as long as the TextFont is used. */
TextFont *text_font(void *mem, size_t mem_len, const void *ttf, size_t ttf_len, float px);

/* Pixels: line height, baseline below the top of the line, and the advance of
 * 'M' (the cell of a fixed-pitch font, where it is a whole number). */
int text_line_height(const TextFont *f);
int text_ascent(const TextFont *f);
int text_cell_width(const TextFont *f);

/* Width in pixels of n bytes of UTF-8. */
int text_measure(const TextFont *f, const char *utf8, size_t n);

/* Fills r (cut to the picture) with bg and draws the line into it in fg, the
 * pen starting at r.x + dx, the line's top at r.y.  Returns how many characters
 * the font does not have (each is drawn as the font's "missing" glyph). */
int text_draw(TextFont *f, const TextPic *pic, TextRect r, int dx,
              const char *utf8, size_t n, uint32_t fg, uint32_t bg);

#endif
