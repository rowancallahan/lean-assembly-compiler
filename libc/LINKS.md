# Links, a web browser: the library's part, on Linux (not in LeanBox yet)
Links 2.29 (GPL-2.0-or-later, taken as GPL-2.0), text mode, no TLS, C unchanged, over `net/sock.c`, lwIP and the files in memory: `links/build.sh DIR SOCKDIR`, tried with `links/test.py DIR`.
**Size: 879 KB** (test program for Linux with the network's library in it; the box's will be close): under 1 MiB. With the suffix list cut too: about 690 KB.
Tried: 18 screens (page with a table and a form, following a link, paging, back, typing an address, search, quit) equal to the same Links on plain Linux; a host name through DNS, and one that does not exist.
- **No fork:** built with `-DNO_ASYNC_LOOKUP`, its own switch. Ctrl-Z (suspend) would still fork: refused there, and said.
- **Its folder** `.links` is in memory: settings, bookmarks, history and cookies are gone at the end.
- **The library got** `select`, and `poll` that watches sockets and the keyboard together (in turns of 50 ms).
- **Missing for the box:** a network request, keys, and the screen (`term/`, as for vi); the terminal's escape sequences that Links sends are not yet checked against `term/term.c` in the box.
- **Not there:** https (needs the TLS of PING.md), pictures.
