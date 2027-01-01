/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
#define WINDOW  0x80400000
#define WINSIZE 0x10000
#define WORK    0x81000000
#define WORKTOP 0x82000000
/* P, 400 bytes, 16-aligned: 8*i program xi (i = 0..30), then: */
#define P_PC     248
#define P_SP     256
#define P_FLAGS  264            /* SPSR_EL1 */
#define P_ESR    272
#define P_FAR    280
#define P_OURS   288            /* our x19..x30, then our sp */
#define P_OURSP  384
