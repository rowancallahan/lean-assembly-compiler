#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py DIR: after links/build.sh DIR SOCKDIR. Links over sock.c and the files in memory (DIR/links), against the same Links on plain Linux (DIR/b/links): a web server on this machine at the other end of a
tap device (made here, gone with this script; needs root and /dev/net/tun). The same keys, and the screens of 25 by 80 must be equal."""
import fcntl, functools, http.server, os, pty, select, signal, socket, struct, subprocess, sys, tempfile, termios, threading, time, tty
D = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); NAME = b"lbln%d" % (os.getpid() % 1000)
tap = os.open("/dev/net/tun", os.O_RDWR); fcntl.ioctl(tap, 0x400454ca, struct.pack("16sH22x", NAME, 0x1002))
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
def address(ip): return struct.pack("16sH2x4s8x", NAME, 2, socket.inet_aton(ip))
fcntl.ioctl(s, 0x8916, address("10.0.2.2")); fcntl.ioctl(s, 0x891c, address("255.255.255.0")); fcntl.ioctl(s, 0x8914, struct.pack("16sH22x", NAME, 0x41))
T = tempfile.mkdtemp()
PAGE = "<html><title>One</title><body><h1>First page</h1><p>Some words, <b>bold</b>, &lt;marks&gt; and an \u00e9.</p><table border=1><tr><th>name<th>size<tr><td>links<td>small</table><p><a href=two.html>the second page</a><form action=two.html><input name=q><input type=submit value=Go></form></body></html>"
open(T + "/one.html", "w").write(PAGE)
open(T + "/two.html", "w").write("<title>Two</title><h1>Second page</h1>" + "".join(f"<p>line {i}</p>" for i in range(60)))
class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(*a): pass
web = http.server.ThreadingHTTPServer(("10.0.2.2", 8080), functools.partial(Quiet, directory=T)); threading.Thread(target=web.serve_forever, daemon=True).start()
subprocess.run(["gcc", "-O2", "-o", T + "/dump", H + "/../term/term.c", H + "/../term/dump.c"], check=True)
URL = "http://10.0.2.2:8080/one.html"
def run(exe, keys, ours):
    """-> the screen after each key, how it ends"""
    pid, fd = pty.fork()
    if pid == 0:
        if ours: os.dup2(tap, 3); os.set_inheritable(3, True)
        tty.setraw(0); os.chdir(tempfile.mkdtemp()); time.sleep(.1); os.execve(exe, ["links", URL], {}) if ours else os.execve(exe, ["links", "-async-dns", "0", URL], {"HOME": os.getcwd()})
    fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("4H", 25, 80, 0, 0)); got = bytearray(); screens = []
    def drain(quiet):
        while select.select([fd], [], [], quiet)[0]:
            try: b = os.read(fd, 65536)
            except OSError: return False
            if not b: return False
            got.extend(b)
        return True
    for k in [b""] + keys:
        if k: os.write(fd, k)
        alive = drain(1.0); screens.append(subprocess.run([T + "/dump", "25", "80"], input=bytes(got), capture_output=True, check=True).stdout.decode(errors="replace"))
        if not alive: break
    if alive: os.kill(pid, signal.SIGKILL)
    status = os.waitpid(pid, 0)[1]; os.close(fd); return screens, status, bytes(got)
DOWN, ENTER, LEFT, ESC = b"\x1b[B", b"\r", b"\x1b[D", b"\x1b"
KEYS = [ENTER, DOWN, ENTER, b" ", b" ", LEFT, DOWN, b"x", b"y", b"g", b"10.0.2.2:8080/two.html", ENTER, b"/", b"line 42", ENTER, b"q", ENTER]
ours, linux = run(D + "/links", KEYS, True), run(D + "/b/links", KEYS, False)
bad = 0
for i, (a, b) in enumerate(zip(ours[0], linux[0])):
    if a != b: bad += 1; print("BAD  after key", i, (KEYS[i - 1] if i else b""), "\n--- ours\n" + a[:2000] + "\n--- linux\n" + b[:2000]); break
if len(ours[0]) != len(linux[0]) or ours[1] != linux[1]: bad += 1; print("BAD  ends differently", len(ours[0]), len(linux[0]), ours[1], linux[1], ours[2][-600:])
seen = "\n".join(linux[0])
if not all(w in seen for w in ("First page", "Second page", "links", "line 42")): bad += 1; print("BAD  the keys do not reach what they should", seen[-3000:])
def names():      # a name server: box.test is 10.0.2.2, nothing else is there
    d = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); d.bind(("10.0.2.2", 53))
    while True:
        q, who = d.recvfrom(512); i = 12; labels = []
        while q[i]: labels.append(q[i + 1:i + 1 + q[i]]); i += 1 + q[i]
        known = b".".join(labels) == b"box.test"
        answer = b"\xc0\x0c" + struct.pack("!HHIH", 1, 1, 60, 4) + socket.inet_aton("10.0.2.2") if known and q[i + 2] == 1 else b""
        d.sendto(q[:2] + struct.pack("!HHHHH", 0x8180 if known else 0x8183, 1, bool(answer), 0, 0) + q[12:i + 5] + answer, who)
threading.Thread(target=names, daemon=True).start()
for url, want, status in (("http://box.test:8080/one.html", b"First page", 0), ("http://no.such.name/", b"Host not found", 1)):
    r = subprocess.run([D + "/links", "-dump", url], capture_output=True, timeout=60, cwd=T, pass_fds=(tap,) if tap == 3 else (), preexec_fn=None if tap == 3 else lambda: os.dup2(tap, 3))
    got = r.stdout + r.stderr
    ok = want in got and b"table:" not in got and (r.returncode != 0) == bool(status)
    if not ok: bad += 1
    print("ok  " if ok else "BAD ", "a name:", url, r.returncode, got[-120:] if not ok else "")
print("ok  " if not bad else "BAD ", f"{len(ours[0])} screens of links: the same as on plain Linux" if not bad else "links/test.py"); sys.exit(bool(bad))
