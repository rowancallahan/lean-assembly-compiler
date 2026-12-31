import sys, os, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine
t=tempfile.mkdtemp()
ar=lib.build_c(t+"/AFTER", os.path.dirname(os.path.abspath(__file__))+"/afterreq.c", "gcc", ("-mavx2",))
img=t+"/d.img"
lib.make_disk(img, {"AFTER":ar}, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
m=Machine(img); m.until("\n$ ",120)
print(m.do("r:2 w:2 AFTER", 120))
m.stop()
