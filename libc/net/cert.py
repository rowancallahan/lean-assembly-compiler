#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""cert.py DIR: a new certificate and key for test.local, for tls.c only, as DIR/cert.h. Needs the command openssl."""
import subprocess, sys, tempfile, time
with tempfile.TemporaryDirectory() as t:
    run = lambda *c: subprocess.run(c, check=True, capture_output=True).stdout
    run("openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-days", "3650", "-subj", "/CN=test.local", "-addext", "subjectAltName=DNS:test.local", "-keyout", t + "/k", "-out", t + "/c")
    parts = (("cert_der", run("openssl", "x509", "-in", t + "/c", "-outform", "DER")), ("key_der", run("openssl", "pkey", "-in", t + "/k", "-outform", "DER")))
    open(sys.argv[1] + "/cert.h", "w").write("".join(f"static const unsigned char {n}[] = {{{','.join(map(str, b))}}};\n" for n, b in parts) + f"#define CERT_TIME {int(time.time()) + 3600}L\n")
