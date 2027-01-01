/* cff.c -- CFF (Type 2) fonts: outlines, names, character ids.
 *
 * The buffer helpers, the DICT and INDEX readers and the charstring
 * interpreter (names stbtt__*) are taken from stb_truetype.h 1.28,
 * github.com/nothings/stb commit 21866938dc8288aec83f31bb02e655a0d3847cd7,
 * by Sean Barrett and contributors, public domain or MIT (../third_party/stb_LICENSE).
 * Changed: asserts on font data replaced by an empty result; offsets checked
 * against overflow; a step budget;
 * draws into a Path with fractional coordinates instead of an integer vertex
 * list.  The rest (opening a bare CFF with its true length, FontMatrix,
 * charset, Encoding, standard strings) is ours.
 */
#include "cff.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t stbtt_uint8;
typedef uint16_t stbtt_uint16;
typedef uint32_t stbtt_uint32;
typedef int32_t stbtt_int32;
typedef int16_t stbtt_int16;
typedef CffBuf stbtt__buf;

#define stbtt__buf_get16(b)  stbtt__buf_get((b), 2)
#define stbtt__buf_get32(b)  stbtt__buf_get((b), 4)

static const char *const std_strings[391] = {
    ".notdef",
    "space",
    "exclam",
    "quotedbl",
    "numbersign",
    "dollar",
    "percent",
    "ampersand",
    "quoteright",
    "parenleft",
    "parenright",
    "asterisk",
    "plus",
    "comma",
    "hyphen",
    "period",
    "slash",
    "zero",
    "one",
    "two",
    "three",
    "four",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "colon",
    "semicolon",
    "less",
    "equal",
    "greater",
    "question",
    "at",
    "A",
    "B",
    "C",
    "D",
    "E",
    "F",
    "G",
    "H",
    "I",
    "J",
    "K",
    "L",
    "M",
    "N",
    "O",
    "P",
    "Q",
    "R",
    "S",
    "T",
    "U",
    "V",
    "W",
    "X",
    "Y",
    "Z",
    "bracketleft",
    "backslash",
    "bracketright",
    "asciicircum",
    "underscore",
    "quoteleft",
    "a",
    "b",
    "c",
    "d",
    "e",
    "f",
    "g",
    "h",
    "i",
    "j",
    "k",
    "l",
    "m",
    "n",
    "o",
    "p",
    "q",
    "r",
    "s",
    "t",
    "u",
    "v",
    "w",
    "x",
    "y",
    "z",
    "braceleft",
    "bar",
    "braceright",
    "asciitilde",
    "exclamdown",
    "cent",
    "sterling",
    "fraction",
    "yen",
    "florin",
    "section",
    "currency",
    "quotesingle",
    "quotedblleft",
    "guillemotleft",
    "guilsinglleft",
    "guilsinglright",
    "fi",
    "fl",
    "endash",
    "dagger",
    "daggerdbl",
    "periodcentered",
    "paragraph",
    "bullet",
    "quotesinglbase",
    "quotedblbase",
    "quotedblright",
    "guillemotright",
    "ellipsis",
    "perthousand",
    "questiondown",
    "grave",
    "acute",
    "circumflex",
    "tilde",
    "macron",
    "breve",
    "dotaccent",
    "dieresis",
    "ring",
    "cedilla",
    "hungarumlaut",
    "ogonek",
    "caron",
    "emdash",
    "AE",
    "ordfeminine",
    "Lslash",
    "Oslash",
    "OE",
    "ordmasculine",
    "ae",
    "dotlessi",
    "lslash",
    "oslash",
    "oe",
    "germandbls",
    "onesuperior",
    "logicalnot",
    "mu",
    "trademark",
    "Eth",
    "onehalf",
    "plusminus",
    "Thorn",
    "onequarter",
    "divide",
    "brokenbar",
    "degree",
    "thorn",
    "threequarters",
    "twosuperior",
    "registered",
    "minus",
    "eth",
    "multiply",
    "threesuperior",
    "copyright",
    "Aacute",
    "Acircumflex",
    "Adieresis",
    "Agrave",
    "Aring",
    "Atilde",
    "Ccedilla",
    "Eacute",
    "Ecircumflex",
    "Edieresis",
    "Egrave",
    "Iacute",
    "Icircumflex",
    "Idieresis",
    "Igrave",
    "Ntilde",
    "Oacute",
    "Ocircumflex",
    "Odieresis",
    "Ograve",
    "Otilde",
    "Scaron",
    "Uacute",
    "Ucircumflex",
    "Udieresis",
    "Ugrave",
    "Yacute",
    "Ydieresis",
    "Zcaron",
    "aacute",
    "acircumflex",
    "adieresis",
    "agrave",
    "aring",
    "atilde",
    "ccedilla",
    "eacute",
    "ecircumflex",
    "edieresis",
    "egrave",
    "iacute",
    "icircumflex",
    "idieresis",
    "igrave",
    "ntilde",
    "oacute",
    "ocircumflex",
    "odieresis",
    "ograve",
    "otilde",
    "scaron",
    "uacute",
    "ucircumflex",
    "udieresis",
    "ugrave",
    "yacute",
    "ydieresis",
    "zcaron",
    "exclamsmall",
    "Hungarumlautsmall",
    "dollaroldstyle",
    "dollarsuperior",
    "ampersandsmall",
    "Acutesmall",
    "parenleftsuperior",
    "parenrightsuperior",
    "twodotenleader",
    "onedotenleader",
    "zerooldstyle",
    "oneoldstyle",
    "twooldstyle",
    "threeoldstyle",
    "fouroldstyle",
    "fiveoldstyle",
    "sixoldstyle",
    "sevenoldstyle",
    "eightoldstyle",
    "nineoldstyle",
    "commasuperior",
    "threequartersemdash",
    "periodsuperior",
    "questionsmall",
    "asuperior",
    "bsuperior",
    "centsuperior",
    "dsuperior",
    "esuperior",
    "isuperior",
    "lsuperior",
    "msuperior",
    "nsuperior",
    "osuperior",
    "rsuperior",
    "ssuperior",
    "tsuperior",
    "ff",
    "ffi",
    "ffl",
    "parenleftinferior",
    "parenrightinferior",
    "Circumflexsmall",
    "hyphensuperior",
    "Gravesmall",
    "Asmall",
    "Bsmall",
    "Csmall",
    "Dsmall",
    "Esmall",
    "Fsmall",
    "Gsmall",
    "Hsmall",
    "Ismall",
    "Jsmall",
    "Ksmall",
    "Lsmall",
    "Msmall",
    "Nsmall",
    "Osmall",
    "Psmall",
    "Qsmall",
    "Rsmall",
    "Ssmall",
    "Tsmall",
    "Usmall",
    "Vsmall",
    "Wsmall",
    "Xsmall",
    "Ysmall",
    "Zsmall",
    "colonmonetary",
    "onefitted",
    "rupiah",
    "Tildesmall",
    "exclamdownsmall",
    "centoldstyle",
    "Lslashsmall",
    "Scaronsmall",
    "Zcaronsmall",
    "Dieresissmall",
    "Brevesmall",
    "Caronsmall",
    "Dotaccentsmall",
    "Macronsmall",
    "figuredash",
    "hypheninferior",
    "Ogoneksmall",
    "Ringsmall",
    "Cedillasmall",
    "questiondownsmall",
    "oneeighth",
    "threeeighths",
    "fiveeighths",
    "seveneighths",
    "onethird",
    "twothirds",
    "zerosuperior",
    "foursuperior",
    "fivesuperior",
    "sixsuperior",
    "sevensuperior",
    "eightsuperior",
    "ninesuperior",
    "zeroinferior",
    "oneinferior",
    "twoinferior",
    "threeinferior",
    "fourinferior",
    "fiveinferior",
    "sixinferior",
    "seveninferior",
    "eightinferior",
    "nineinferior",
    "centinferior",
    "dollarinferior",
    "periodinferior",
    "commainferior",
    "Agravesmall",
    "Aacutesmall",
    "Acircumflexsmall",
    "Atildesmall",
    "Adieresissmall",
    "Aringsmall",
    "AEsmall",
    "Ccedillasmall",
    "Egravesmall",
    "Eacutesmall",
    "Ecircumflexsmall",
    "Edieresissmall",
    "Igravesmall",
    "Iacutesmall",
    "Icircumflexsmall",
    "Idieresissmall",
    "Ethsmall",
    "Ntildesmall",
    "Ogravesmall",
    "Oacutesmall",
    "Ocircumflexsmall",
    "Otildesmall",
    "Odieresissmall",
    "OEsmall",
    "Oslashsmall",
    "Ugravesmall",
    "Uacutesmall",
    "Ucircumflexsmall",
    "Udieresissmall",
    "Yacutesmall",
    "Thornsmall",
    "Ydieresissmall",
    "001.000",
    "001.001",
    "001.002",
    "001.003",
    "Black",
    "Bold",
    "Book",
    "Light",
    "Medium",
    "Regular",
    "Roman",
    "Semibold",
};

static stbtt_uint8 stbtt__buf_get8(stbtt__buf *b)
{
   if (b->cursor >= b->size)
      return 0;
   return b->data[b->cursor++];
}

static stbtt_uint8 stbtt__buf_peek8(stbtt__buf *b)
{
   if (b->cursor >= b->size)
      return 0;
   return b->data[b->cursor];
}

static void stbtt__buf_seek(stbtt__buf *b, int o)
{
   b->cursor = (o > b->size || o < 0) ? b->size : o;
}

static void stbtt__buf_skip(stbtt__buf *b, int o)
{
   /* o may come from the file: no overflow */
   stbtt__buf_seek(b, o > b->size - b->cursor ? b->size : b->cursor + o);
}

static stbtt_uint32 stbtt__buf_get(stbtt__buf *b, int n)
{
   stbtt_uint32 v = 0;
   int i;
   for (i = 0; i < n; i++)
      v = (v << 8) | stbtt__buf_get8(b);
   return v;
}

static stbtt__buf stbtt__new_buf(const void *p, size_t size)
{
   stbtt__buf r;
   r.data = (stbtt_uint8*) p;
   r.size = (int) size;
   r.cursor = 0;
   return r;
}

static stbtt__buf stbtt__buf_range(const stbtt__buf *b, int o, int s)
{
   stbtt__buf r = stbtt__new_buf(NULL, 0);
   if (o < 0 || s < 0 || o > b->size || s > b->size - o) return r;
   r.data = b->data + o;
   r.size = s;
   return r;
}

static stbtt__buf stbtt__cff_get_index(stbtt__buf *b)
{
   int count, start, offsize;
   start = b->cursor;
   count = stbtt__buf_get16(b);
   if (count) {
      offsize = stbtt__buf_get8(b);
      if (offsize < 1 || offsize > 4) { b->cursor = b->size; return stbtt__new_buf(NULL, 0); }
      stbtt__buf_skip(b, offsize * count);
      stbtt__buf_skip(b, stbtt__buf_get(b, offsize) - 1);
   }
   return stbtt__buf_range(b, start, b->cursor - start);
}

static stbtt_uint32 stbtt__cff_int(stbtt__buf *b)
{
   int b0 = stbtt__buf_get8(b);
   if (b0 >= 32 && b0 <= 246)       return b0 - 139;
   else if (b0 >= 247 && b0 <= 250) return (b0 - 247)*256 + stbtt__buf_get8(b) + 108;
   else if (b0 >= 251 && b0 <= 254) return -(b0 - 251)*256 - stbtt__buf_get8(b) - 108;
   else if (b0 == 28)               return stbtt__buf_get16(b);
   else if (b0 == 29)               return stbtt__buf_get32(b);
   return 0;
}

static void stbtt__cff_skip_operand(stbtt__buf *b) {
   int v, b0 = stbtt__buf_peek8(b);
   if (b0 == 30) {
      stbtt__buf_skip(b, 1);
      while (b->cursor < b->size) {
         v = stbtt__buf_get8(b);
         if ((v & 0xF) == 0xF || (v >> 4) == 0xF)
            break;
      }
   } else {
      stbtt__cff_int(b);
   }
}

static stbtt__buf stbtt__dict_get(stbtt__buf *b, int key)
{
   stbtt__buf_seek(b, 0);
   while (b->cursor < b->size) {
      int start = b->cursor, end, op;
      while (stbtt__buf_peek8(b) >= 28)
         stbtt__cff_skip_operand(b);
      end = b->cursor;
      op = stbtt__buf_get8(b);
      if (op == 12)  op = stbtt__buf_get8(b) | 0x100;
      if (op == key) return stbtt__buf_range(b, start, end-start);
   }
   return stbtt__buf_range(b, 0, 0);
}

static void stbtt__dict_get_ints(stbtt__buf *b, int key, int outcount, stbtt_uint32 *out)
{
   int i;
   stbtt__buf operands = stbtt__dict_get(b, key);
   for (i = 0; i < outcount && operands.cursor < operands.size; i++)
      out[i] = stbtt__cff_int(&operands);
}

static int stbtt__cff_index_count(stbtt__buf *b)
{
   stbtt__buf_seek(b, 0);
   return stbtt__buf_get16(b);
}

static stbtt__buf stbtt__cff_index_get(stbtt__buf b, int i)
{
   int count, offsize, start, end;
   stbtt__buf_seek(&b, 0);
   count = stbtt__buf_get16(&b);
   offsize = stbtt__buf_get8(&b);
   if (i < 0 || i >= count || offsize < 1 || offsize > 4) return stbtt__new_buf(NULL, 0);
   stbtt__buf_skip(&b, i*offsize);
   stbtt_uint32 from = stbtt__buf_get(&b, offsize), to = stbtt__buf_get(&b, offsize);
   if (to < from || to > (stbtt_uint32)b.size) return stbtt__new_buf(NULL, 0);
   start = (int)from;
   end = (int)to;
   return stbtt__buf_range(&b, 2+(count+1)*offsize+start, end - start);
}

static stbtt__buf stbtt__get_subrs(stbtt__buf cff, stbtt__buf fontdict)
{
   stbtt_uint32 subrsoff = 0, private_loc[2] = { 0, 0 };
   stbtt__buf pdict;
   stbtt__dict_get_ints(&fontdict, 18, 2, private_loc);
   if (!private_loc[1] || !private_loc[0]) return stbtt__new_buf(NULL, 0);
   pdict = stbtt__buf_range(&cff, private_loc[1], private_loc[0]);
   stbtt__dict_get_ints(&pdict, 19, 1, &subrsoff);
   if (!subrsoff) return stbtt__new_buf(NULL, 0);
   stbtt__buf_seek(&cff, private_loc[1]+subrsoff);
   return stbtt__cff_get_index(&cff);
}

static stbtt__buf stbtt__get_subr(stbtt__buf idx, int n)
{
   int count = stbtt__cff_index_count(&idx);
   int bias = 107;
   if (count >= 33900)
      bias = 32768;
   else if (count >= 1240)
      bias = 1131;
   n += bias;
   if (n < 0 || n >= count)
      return stbtt__new_buf(NULL, 0);
   return stbtt__cff_index_get(idx, n);
}

typedef struct { Path *path; float x, y; int budget; } Pen;

static void pen_move(Pen *p, float dx, float dy) {
    path_close(p->path);
    p->x += dx; p->y += dy;
    path_move(p->path, p->x, p->y);
}
static void pen_line(Pen *p, float dx, float dy) {
    p->x += dx; p->y += dy;
    path_line(p->path, p->x, p->y);
}
static void pen_curve(Pen *p, float dx1, float dy1, float dx2, float dy2, float dx3, float dy3) {
    float ax = p->x + dx1, ay = p->y + dy1, bx = ax + dx2, by = ay + dy2;
    p->x = bx + dx3; p->y = by + dy3;
    path_cubic(p->path, ax, ay, bx, by, p->x, p->y);
}

static int fd_of(const Cff *info, int glyph_index)
{
   stbtt__buf fdselect = info->fdselect;
   int nranges, start, end, v, fmt, fdselector = -1, i;

   stbtt__buf_seek(&fdselect, 0);
   fmt = stbtt__buf_get8(&fdselect);
   if (fmt == 0) {
      // untested
      stbtt__buf_skip(&fdselect, glyph_index);
      fdselector = stbtt__buf_get8(&fdselect);
   } else if (fmt == 3) {
      nranges = stbtt__buf_get16(&fdselect);
      start = stbtt__buf_get16(&fdselect);
      for (i = 0; i < nranges; i++) {
         v = stbtt__buf_get8(&fdselect);
         end = stbtt__buf_get16(&fdselect);
         if (glyph_index >= start && glyph_index < end) {
            fdselector = v;
            break;
         }
         start = end;
      }
   }
   return fdselector;
}

static stbtt__buf cid_subrs(const Cff *info, int glyph_index) {
    int fd = fd_of(info, glyph_index);
    if (fd < 0) return stbtt__new_buf(NULL, 0);
    return stbtt__get_subrs(info->cff, stbtt__cff_index_get(info->fontdicts, fd));
}

static int stbtt__run_charstring(const Cff *info, int glyph_index, Pen *c)
{
   int in_header = 1, maskbits = 0, subr_stack_height = 0, sp = 0, v, i, b0;
   int has_subrs = 0, clear_stack;
   float s[48];
   stbtt__buf subr_stack[10], subrs = info->subrs, b;
   float f;

#define STBTT__CSERR(s) (0)

   // this currently ignores the initial width value, which isn't needed if we have hmtx
   b = stbtt__cff_index_get(info->charstrings, glyph_index);
   while (b.cursor < b.size) {
      if (--c->budget < 0) return STBTT__CSERR("too long");
      i = 0;
      clear_stack = 1;
      b0 = stbtt__buf_get8(&b);
      switch (b0) {
      // @TODO implement hinting
      case 0x13: // hintmask
      case 0x14: // cntrmask
         if (in_header)
            maskbits += (sp / 2); // implicit "vstem"
         in_header = 0;
         stbtt__buf_skip(&b, (maskbits + 7) / 8);
         break;

      case 0x01: // hstem
      case 0x03: // vstem
      case 0x12: // hstemhm
      case 0x17: // vstemhm
         maskbits += (sp / 2);
         break;

      case 0x15: // rmoveto
         in_header = 0;
         if (sp < 2) return STBTT__CSERR("rmoveto stack");
         pen_move(c, s[sp-2], s[sp-1]);
         break;
      case 0x04: // vmoveto
         in_header = 0;
         if (sp < 1) return STBTT__CSERR("vmoveto stack");
         pen_move(c, 0, s[sp-1]);
         break;
      case 0x16: // hmoveto
         in_header = 0;
         if (sp < 1) return STBTT__CSERR("hmoveto stack");
         pen_move(c, s[sp-1], 0);
         break;

      case 0x05: // rlineto
         if (sp < 2) return STBTT__CSERR("rlineto stack");
         for (; i + 1 < sp; i += 2)
            pen_line(c, s[i], s[i+1]);
         break;

      // hlineto/vlineto and vhcurveto/hvcurveto alternate horizontal and vertical
      // starting from a different place.

      case 0x07: // vlineto
         if (sp < 1) return STBTT__CSERR("vlineto stack");
         goto vlineto;
      case 0x06: // hlineto
         if (sp < 1) return STBTT__CSERR("hlineto stack");
         for (;;) {
            if (i >= sp) break;
            pen_line(c, s[i], 0);
            i++;
      vlineto:
            if (i >= sp) break;
            pen_line(c, 0, s[i]);
            i++;
         }
         break;

      case 0x1F: // hvcurveto
         if (sp < 4) return STBTT__CSERR("hvcurveto stack");
         goto hvcurveto;
      case 0x1E: // vhcurveto
         if (sp < 4) return STBTT__CSERR("vhcurveto stack");
         for (;;) {
            if (i + 3 >= sp) break;
            pen_curve(c, 0, s[i], s[i+1], s[i+2], s[i+3], (sp - i == 5) ? s[i + 4] : 0.0f);
            i += 4;
      hvcurveto:
            if (i + 3 >= sp) break;
            pen_curve(c, s[i], 0, s[i+1], s[i+2], (sp - i == 5) ? s[i+4] : 0.0f, s[i+3]);
            i += 4;
         }
         break;

      case 0x08: // rrcurveto
         if (sp < 6) return STBTT__CSERR("rcurveline stack");
         for (; i + 5 < sp; i += 6)
            pen_curve(c, s[i], s[i+1], s[i+2], s[i+3], s[i+4], s[i+5]);
         break;

      case 0x18: // rcurveline
         if (sp < 8) return STBTT__CSERR("rcurveline stack");
         for (; i + 5 < sp - 2; i += 6)
            pen_curve(c, s[i], s[i+1], s[i+2], s[i+3], s[i+4], s[i+5]);
         if (i + 1 >= sp) return STBTT__CSERR("rcurveline stack");
         pen_line(c, s[i], s[i+1]);
         break;

      case 0x19: // rlinecurve
         if (sp < 8) return STBTT__CSERR("rlinecurve stack");
         for (; i + 1 < sp - 6; i += 2)
            pen_line(c, s[i], s[i+1]);
         if (i + 5 >= sp) return STBTT__CSERR("rlinecurve stack");
         pen_curve(c, s[i], s[i+1], s[i+2], s[i+3], s[i+4], s[i+5]);
         break;

      case 0x1A: // vvcurveto
      case 0x1B: // hhcurveto
         if (sp < 4) return STBTT__CSERR("(vv|hh)curveto stack");
         f = 0.0;
         if (sp & 1) { f = s[i]; i++; }
         for (; i + 3 < sp; i += 4) {
            if (b0 == 0x1B)
               pen_curve(c, s[i], f, s[i+1], s[i+2], s[i+3], 0.0);
            else
               pen_curve(c, f, s[i], s[i+1], s[i+2], 0.0, s[i+3]);
            f = 0.0;
         }
         break;

      case 0x0A: // callsubr
         if (!has_subrs) {
            if (info->fdselect.size)
               subrs = cid_subrs(info, glyph_index);
            has_subrs = 1;
         }
         // FALLTHROUGH
      case 0x1D: // callgsubr
         if (sp < 1) return STBTT__CSERR("call(g|)subr stack");
         v = (int) s[--sp];
         if (subr_stack_height >= 10) return STBTT__CSERR("recursion limit");
         subr_stack[subr_stack_height++] = b;
         b = stbtt__get_subr(b0 == 0x0A ? subrs : info->gsubrs, v);
         if (b.size == 0) return STBTT__CSERR("subr not found");
         b.cursor = 0;
         clear_stack = 0;
         break;

      case 0x0B: // return
         if (subr_stack_height <= 0) return STBTT__CSERR("return outside subr");
         b = subr_stack[--subr_stack_height];
         clear_stack = 0;
         break;

      case 0x0E: // endchar
         path_close(c->path);
         return 1;

      case 0x0C: { // two-byte escape
         float dx1, dx2, dx3, dx4, dx5, dx6, dy1, dy2, dy3, dy4, dy5, dy6;
         float dx, dy;
         int b1 = stbtt__buf_get8(&b);
         switch (b1) {
         // @TODO These "flex" implementations ignore the flex-depth and resolution,
         // and always draw beziers.
         case 0x22: // hflex
            if (sp < 7) return STBTT__CSERR("hflex stack");
            dx1 = s[0];
            dx2 = s[1];
            dy2 = s[2];
            dx3 = s[3];
            dx4 = s[4];
            dx5 = s[5];
            dx6 = s[6];
            pen_curve(c, dx1, 0, dx2, dy2, dx3, 0);
            pen_curve(c, dx4, 0, dx5, -dy2, dx6, 0);
            break;

         case 0x23: // flex
            if (sp < 13) return STBTT__CSERR("flex stack");
            dx1 = s[0];
            dy1 = s[1];
            dx2 = s[2];
            dy2 = s[3];
            dx3 = s[4];
            dy3 = s[5];
            dx4 = s[6];
            dy4 = s[7];
            dx5 = s[8];
            dy5 = s[9];
            dx6 = s[10];
            dy6 = s[11];
            //fd is s[12]
            pen_curve(c, dx1, dy1, dx2, dy2, dx3, dy3);
            pen_curve(c, dx4, dy4, dx5, dy5, dx6, dy6);
            break;

         case 0x24: // hflex1
            if (sp < 9) return STBTT__CSERR("hflex1 stack");
            dx1 = s[0];
            dy1 = s[1];
            dx2 = s[2];
            dy2 = s[3];
            dx3 = s[4];
            dx4 = s[5];
            dx5 = s[6];
            dy5 = s[7];
            dx6 = s[8];
            pen_curve(c, dx1, dy1, dx2, dy2, dx3, 0);
            pen_curve(c, dx4, 0, dx5, dy5, dx6, -(dy1+dy2+dy5));
            break;

         case 0x25: // flex1
            if (sp < 11) return STBTT__CSERR("flex1 stack");
            dx1 = s[0];
            dy1 = s[1];
            dx2 = s[2];
            dy2 = s[3];
            dx3 = s[4];
            dy3 = s[5];
            dx4 = s[6];
            dy4 = s[7];
            dx5 = s[8];
            dy5 = s[9];
            dx6 = dy6 = s[10];
            dx = dx1+dx2+dx3+dx4+dx5;
            dy = dy1+dy2+dy3+dy4+dy5;
            if (fabsf(dx) > fabsf(dy))
               dy6 = -dy;
            else
               dx6 = -dx;
            pen_curve(c, dx1, dy1, dx2, dy2, dx3, dy3);
            pen_curve(c, dx4, dy4, dx5, dy5, dx6, dy6);
            break;

         default:
            return STBTT__CSERR("unimplemented");
         }
      } break;

      default:
         if (b0 != 255 && b0 != 28 && b0 < 32)
            return STBTT__CSERR("reserved operator");

         // push immediate
         if (b0 == 255) {
            f = (float)(stbtt_int32)stbtt__buf_get32(&b) / 0x10000;
         } else {
            stbtt__buf_skip(&b, -1);
            f = (float)(stbtt_int16)stbtt__cff_int(&b);
         }
         if (sp >= 48) return STBTT__CSERR("push stack overflow");
         s[sp++] = f;
         clear_stack = 0;
         break;
      }
      if (clear_stack) sp = 0;
   }
   return STBTT__CSERR("no endchar");

#undef STBTT__CSERR
}

/* A DICT real number: nibbles. */
static float real(stbtt__buf *b) {
    static const char *const nib = "0123456789.EE?-";
    char tmp[64];
    int n = 0, done = 0;
    while (!done && b->cursor < b->size) {
        int byte = stbtt__buf_get8(b);
        for (int k = 0; k < 2; k++) {
            int v = k ? byte & 15 : byte >> 4;
            if (v == 15) { done = 1; break; }
            if (n < 60) tmp[n++] = nib[v];
            if (v == 12 && n < 60) tmp[n++] = '-';
        }
    }
    tmp[n] = 0;
    return strtof(tmp, NULL);
}

static int font_matrix(stbtt__buf dict, float m[6]) {
    stbtt__buf ops = stbtt__dict_get(&dict, 0x100 | 7);
    int n = 0;
    while (n < 6 && ops.cursor < ops.size) {
        int b0 = stbtt__buf_peek8(&ops);
        if (b0 == 30) { stbtt__buf_skip(&ops, 1); m[n++] = real(&ops); }
        else m[n++] = (float)(int32_t)stbtt__cff_int(&ops);
    }
    return n == 6 && isfinite(m[0]) && isfinite(m[3]) && m[0] != 0 && m[3] != 0;
}

/* Finds the 'CFF ' table of an OpenType file. */
static int unwrap(const uint8_t **d, size_t *n) {
    const uint8_t *p = *d;
    size_t len = *n;
    if (len < 12 || (memcmp(p, "OTTO", 4) != 0 && memcmp(p, "\0\1\0\0", 4) != 0)) return 0;
    uint32_t tables = (uint32_t)p[4] << 8 | p[5];
    for (uint32_t i = 0; i < tables && 12 + 16 * (size_t)i + 16 <= len; i++) {
        const uint8_t *r = p + 12 + 16 * (size_t)i;
        if (memcmp(r, "CFF ", 4) != 0) continue;
        uint32_t off = (uint32_t)r[8] << 24 | (uint32_t)r[9] << 16 | (uint32_t)r[10] << 8 | r[11];
        uint32_t sz = (uint32_t)r[12] << 24 | (uint32_t)r[13] << 16 | (uint32_t)r[14] << 8 | r[15];
        if (off >= len || sz > len - off) return 1;
        *d = p + off;
        *n = sz;
        return 0;
    }
    return 1;
}

int cff_open(Cff *f, const uint8_t *data, size_t len) {
    memset(f, 0, sizeof(*f));
    if (unwrap(&data, &len) != 0 || len < 4 || len > 0x3fffffff) return 1;
    uint32_t cstype = 2, charstrings = 0, fdarrayoff = 0, fdselectoff = 0, charset = 0, encoding = 0;
    f->cff = stbtt__new_buf(data, len);
    stbtt__buf b = f->cff;
    stbtt__buf_skip(&b, 2);
    stbtt__buf_seek(&b, stbtt__buf_get8(&b));       /* header size */
    stbtt__cff_get_index(&b);                       /* names */
    stbtt__buf topidx = stbtt__cff_get_index(&b);
    stbtt__buf top = stbtt__cff_index_get(topidx, 0);
    f->strings = stbtt__cff_get_index(&b);
    f->gsubrs = stbtt__cff_get_index(&b);
    stbtt__dict_get_ints(&top, 17, 1, &charstrings);
    stbtt__dict_get_ints(&top, 0x100 | 6, 1, &cstype);
    stbtt__dict_get_ints(&top, 0x100 | 36, 1, &fdarrayoff);
    stbtt__dict_get_ints(&top, 0x100 | 37, 1, &fdselectoff);
    stbtt__dict_get_ints(&top, 15, 1, &charset);
    stbtt__dict_get_ints(&top, 16, 1, &encoding);
    f->is_cid = stbtt__dict_get(&top, 0x100 | 30).size > 0; /* ROS */
    f->subrs = stbtt__get_subrs(b, top);
    if (cstype != 2 || charstrings == 0 || charstrings >= len) return 1;
    int have = font_matrix(top, f->matrix);
    if (fdarrayoff) {
        if (!fdselectoff || fdarrayoff >= len || fdselectoff >= len) return 1;
        stbtt__buf_seek(&b, (int)fdarrayoff);
        f->fontdicts = stbtt__cff_get_index(&b);
        f->fdselect = stbtt__buf_range(&b, (int)fdselectoff, b.size - (int)fdselectoff);
        float m[6];
        if (font_matrix(stbtt__cff_index_get(f->fontdicts, 0), m)) {
            if (!have) memcpy(f->matrix, m, sizeof(m));
            else if (f->matrix[0] == 1.0f) memcpy(f->matrix, m, sizeof(m));
            have = 1;
        }
    }
    if (!have) {
        f->matrix[0] = f->matrix[3] = 0.001f;
        f->matrix[1] = f->matrix[2] = f->matrix[4] = f->matrix[5] = 0;
    }
    stbtt__buf_seek(&b, (int)charstrings);
    f->charstrings = stbtt__cff_get_index(&b);
    f->nglyphs = stbtt__cff_index_count(&f->charstrings);
    f->charset = charset < len ? charset : 0;
    f->encoding = encoding < len ? encoding : 0;
    return f->nglyphs > 0 ? 0 : 1;
}

void cff_outline(const Cff *f, int gid, Path *path) {
    if (gid < 0 || gid >= f->nglyphs) return;
    Pen pen = {path, 0, 0, 100000};
    stbtt__run_charstring(f, gid, &pen);
    path_close(path);
}

/* The charset gives each glyph a string id (or, in a CID font, a CID).
 * Calls nothing: returns the first glyph with this id, or -1. */
static int gid_of_sid(const Cff *f, uint32_t sid) {
    if (sid == 0) return 0;
    if (f->charset <= 2) {                 /* predefined */
        if (f->charset == 0) return sid < (uint32_t)f->nglyphs && sid <= 228 ? (int)sid : -1;
        return -1;                         /* Expert sets: not read */
    }
    stbtt__buf b = f->cff;
    stbtt__buf_seek(&b, (int)f->charset);
    int fmt = stbtt__buf_get8(&b), gid = 1;
    while (gid < f->nglyphs && b.cursor < b.size) {
        uint32_t first = stbtt__buf_get16(&b);
        uint32_t left = fmt == 1 ? stbtt__buf_get8(&b) : fmt == 2 ? stbtt__buf_get16(&b) : 0;
        if (sid >= first && sid <= first + left) {
            int g = gid + (int)(sid - first);
            return g < f->nglyphs ? g : -1;
        }
        gid += (int)left + 1;
    }
    return -1;
}

int cff_gid_for_cid(const Cff *f, int cid) {
    if (!f->is_cid) return cid >= 0 && cid < f->nglyphs ? cid : -1;
    return gid_of_sid(f, (uint32_t)cid);
}

int cff_gid_for_name(const Cff *f, const char *name) {
    if (f->is_cid) return -1;
    for (uint32_t i = 0; i < 391; i++)
        if (strcmp(std_strings[i], name) == 0) return gid_of_sid(f, i);
    stbtt__buf s = f->strings;
    int n = s.size ? stbtt__cff_index_count(&s) : 0;
    size_t len = strlen(name);
    for (int i = 0; i < n; i++) {
        stbtt__buf e = stbtt__cff_index_get(f->strings, i);
        if ((size_t)e.size == len && memcmp(e.data, name, len) == 0) return gid_of_sid(f, 391u + (uint32_t)i);
    }
    return -1;
}

int cff_gid_for_code(const Cff *f, int code) {
    if (f->is_cid || f->encoding == 1) return -1;       /* Expert: not read */
    if (f->encoding == 0) return -1;                    /* Standard: by name */
    stbtt__buf b = f->cff;
    stbtt__buf_seek(&b, (int)f->encoding);
    int fmt = stbtt__buf_get8(&b), n = stbtt__buf_get8(&b), gid = 1, found = -1;
    if ((fmt & 127) == 0) {
        for (int i = 0; i < n; i++, gid++)
            if (stbtt__buf_get8(&b) == code) found = gid;
    } else {
        for (int i = 0; i < n; i++) {
            int first = stbtt__buf_get8(&b), left = stbtt__buf_get8(&b);
            if (code >= first && code <= first + left) found = gid + code - first;
            gid += left + 1;
        }
    }
    if (fmt & 128) {                                    /* supplement: code, SID */
        int m = stbtt__buf_get8(&b);
        for (int i = 0; i < m; i++) {
            int c = stbtt__buf_get8(&b);
            uint32_t sid = stbtt__buf_get16(&b);
            if (c == code) found = gid_of_sid(f, sid);
        }
    }
    return found >= 0 && found < f->nglyphs ? found : -1;
}
