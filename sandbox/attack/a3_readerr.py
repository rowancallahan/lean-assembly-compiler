import sys, os, tempfile
sys.path.insert(0,".")
import lib, disk
from machine import Machine
t=tempfile.mkdtemp()
prog=lib.build_c(t+"/RE", os.path.dirname(os.path.abspath(__file__))+"/readerr.c")
img=t+"/d.img"
# allow reading all; B1 seed block and B2 error block both in partition 2 (readable)
lib.make_disk(img, {"RE":prog}, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
B1=84000; B2=84008
# seed both blocks with recognizable secret patterns on disk
with open(img,"r+b") as f:
    f.seek(B1*512); f.write(b"\xB1"*512)
    f.seek(B2*512); f.write(b"SECRETDATA_B2___"*32)
# inject persistent read error on sector B2 (and its 4KiB-aligned neighbourhood for AHCI)
cfg=t+"/blk.cfg"
open(cfg,"w").write('[inject-error]\nevent = "read_aio"\nerrno = "5"\nsector = "%d"\nonce = "off"\n'%B2)
drive=("-drive",f"if=none,id=u,driver=raw,file.driver=blkdebug,file.config={cfg},file.image.driver=file,file.image.filename={img}",
       "-device","ahci,id=a","-device","ide-hd,drive=u,bus=a.0")
m=Machine(img, may_stop=True, drive=drive)
m.until("\n$ ",120)
print(m.do("r:2 RE %d %d"%(B1,B2), 30))
m.stop()
