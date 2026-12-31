import sys, os, tempfile
R="/tmp/claude-0/s/391400392889/scratchpad"
sys.path.insert(0, R+"/sbxrev5/sandbox")
import disk
from machine import Machine
EFI=R+"/review5/out/sandbox.efi"
H=R+"/sbxrev5/guest"
import subprocess
t=tempfile.mkdtemp()
hello=t+"/HELLO"
subprocess.run([H+"/build.sh", hello, H+"/hello.c"], check=True, env={**os.environ,"CC":"gcc"})
FILES={"HELLO":open(hello,"rb").read()}
img=t+"/d.img"
disk.make(img, EFI, FILES)
m=Machine(img)
m.until("\n$ ", 120)
print("BOOTED OK, got prompt")
print(repr(m.do("hello a bc")))
m.stop()
print("DONE")
