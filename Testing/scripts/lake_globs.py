#!/usr/bin/env python3
"""lake_globs.py: every module that a module of bridge/lakefile.toml imports is listed there too (lake builds only modules that a lib claims; a missing one
shows up as "object file does not exist", and only in the step `bridge`).  Run from the repo root."""
import os, re
T = open('bridge/lakefile.toml').read()
roots = set(re.findall(r'"((?:Nano|Bridge)\.[\w.]+)"', T)); assert len(roots) > 100, len(roots)
path = lambda m: ('bridge/' if m.startswith('Bridge') else '') + m.replace('.', '/') + '.lean'
listed = lambda m: m in roots or m.startswith('Bridge.') and any(m.startswith(r + '.') for r in roots)   # BridgeReal has roots only: a root claims what lies below it
seen, todo = set(), sorted(roots)
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m); assert os.path.exists(path(m)), 'listed or imported, no such file: ' + m; assert listed(m), 'imported, not in bridge/lakefile.toml: ' + m
    todo += re.findall(r'^import ((?:Nano|Bridge)\.\S+)', open(path(m)).read(), re.M)
print('lake_globs.py: %d modules, all listed' % len(seen))
