#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""sock_test.py DIR: after sockets.sh DIR. ping and wget over sock.c against this Linux at the other end of a tap device, which is made here and goes with this script. Needs root and /dev/net/tun."""
import fcntl, http.server, os, re, socket, struct, subprocess, sys, tempfile, threading, functools
D = os.path.abspath(sys.argv[1]); NAME = b"lbtest%d" % (os.getpid() % 1000)
tap = os.open("/dev/net/tun", os.O_RDWR); fcntl.ioctl(tap, 0x400454ca, struct.pack("16sH22x", NAME, 0x1002))
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
def address(ip): return struct.pack("16sH2x4s8x", NAME, 2, socket.inet_aton(ip))
fcntl.ioctl(s, 0x8916, address("10.0.2.2")); fcntl.ioctl(s, 0x891c, address("255.255.255.0")); fcntl.ioctl(s, 0x8914, struct.pack("16sH22x", NAME, 0x41))
bad = total = 0
def run(words, want, status=0):
    global bad, total; total += 1
    r = subprocess.run([D + "/" + words[0], *words[1:]], capture_output=True, timeout=30, pass_fds=(3,), preexec_fn=lambda: os.dup2(tap, 3))
    got = r.stdout + r.stderr
    ok = re.fullmatch(want, got, re.S) and r.returncode == status
    if not ok: bad += 1; print("BAD ", words, r.returncode, got[-600:])
    else: print("ok  ", " ".join(words), "|", got[-70:])
line = rb"%d bytes from 10\.0\.2\.2: seq=%d ttl=64\n"
end = rb"\n--- %s ping statistics ---\n%d packets transmitted, %d packets received, %d%% packet loss\n(round-trip [^\n]*\n)?"
run(["ping", "-c", "3", "10.0.2.2"], rb"PING 10\.0\.2\.2 \(10\.0\.2\.2\): 0 data bytes\n" + b"".join(line % (8, i) for i in range(3)) + end % (rb"10\.0\.2\.2", 3, 3, 0))      # the second and third are sent by the alarm
run(["ping", "-c", "2", "-s", "0", "10.0.2.2"], rb"PING[^\n]*\n(8 bytes from 10\.0\.2\.2: seq=\d ttl=64\n){2}" + end % (rb"10\.0\.2\.2", 2, 2, 0))
run(["ping", "-c", "2", "-W", "1", "10.0.2.99"], rb"PING[^\n]*\n" + end % (rb"10\.0\.2\.99", 2, 0, 100), 1)      # nobody there: the clock of waits must end it
with tempfile.TemporaryDirectory() as t:
    body = os.urandom(300000); open(t + "/big", "wb").write(body); open(t + "/small", "w").write("one line\n")
    class Quiet(http.server.SimpleHTTPRequestHandler):
        def log_message(*a): pass
    web = http.server.ThreadingHTTPServer(("10.0.2.2", 8080), functools.partial(Quiet, directory=t)); threading.Thread(target=web.serve_forever, daemon=True).start()
    run(["wget", "-q", "-O", "-", "http://10.0.2.2:8080/small"], rb"one line\n")
    run(["wget", "-q", "-O", "-", "http://10.0.2.2:8080/big"], re.escape(body))
    run(["wget", "-q", "-O", "-", "http://10.0.2.2:8080/nothing"], rb"wget: server returned error: HTTP/1\.0 404 [^\n]*\n", 1)
    run(["wget", "-q", "-O", "-", "http://10.0.2.2:9/x"], rb"wget: can't connect to remote host \(10\.0\.2\.2\): Connection refused\n", 1)
    run(["curl", "-sS", "http://10.0.2.2:8080/small"], rb"one line\n")
    run(["curl", "-sS", "-o", "-", "http://10.0.2.2:8080/big"], re.escape(body))
    run(["curl", "-sS", "-f", "http://10.0.2.2:8080/nothing"], rb"curl: \(22\)[^\n]*404[^\n]*\n", 22)
    run(["curl", "-sS", "http://10.0.2.2:9/x"], rb"curl: \(7\)[^\n]*\n", 7)
    asked = []
    def names():      # a name server: box.test is 10.0.2.2, every other name is not there
        d = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); d.bind(("10.0.2.2", 53))
        while True:
            q, who = d.recvfrom(512); i = 12; labels = []
            while q[i]: labels.append(q[i + 1:i + 1 + q[i]]); i += 1 + q[i]
            name = b".".join(labels); kind = struct.unpack("!H", q[i + 1:i + 3])[0]; asked.append((name, kind)); known = name == b"box.test"
            answer = b"\xc0\x0c" + struct.pack("!HHIH", 1, 1, 60, 4) + socket.inet_aton("10.0.2.2") if known and kind == 1 else b""
            d.sendto(q[:2] + struct.pack("!HHHHH", 0x8180 if known else 0x8183, 1, bool(answer), 0, 0) + q[12:i + 5] + answer, who)
    threading.Thread(target=names, daemon=True).start()
    run(["wget", "-q", "-O", "-", "http://box.test:8080/small"], rb"one line\n")
    run(["curl", "-sS", "http://box.test:8080/small"], rb"one line\n")
    run(["wget", "-q", "-O", "-", "http://no.such.name/x"], rb"wget: bad address 'no\.such\.name'\n", 1)
    assert (b"box.test", 1) in asked, asked
    web.shutdown()
print("ok  " if not bad else "BAD ", total - bad, "of", total, "runs of ping, wget and curl over the tap"); sys.exit(bool(bad))
