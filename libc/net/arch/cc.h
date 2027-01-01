/* SPDX-License-Identifier: GPL-2.0-only
   lwIP's two settings for a compiler: a failed assertion ends the program, visibly. */
#include <stdio.h>
#include <stdlib.h>
#define LWIP_PLATFORM_DIAG(x) do { printf x; } while (0)
#define LWIP_PLATFORM_ASSERT(x) do { printf("lwIP: %s, %s:%d\n", x, __FILE__, __LINE__); abort(); } while (0)
