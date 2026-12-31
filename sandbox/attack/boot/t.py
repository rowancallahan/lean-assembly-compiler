import sys, os, subprocess, time
R="/tmp/claude-0/s/391400392889/scratchpad"; sys.path.insert(0,R+"/sbxrev5/sandbox")
import disk; from machine import Machine
efi=R+"/review5/out/sandbox.efi"; mode=sys.argv[1]
disk.P[:]=[(2048,81920),(83968,2048),(86016,86016-83968+80000-2048),(90112+80000,8)] ; 
disk.P[2]=(86016,81920); disk.P[3]=(86016+81920,8); disk.BLOCKS=86016+81920+2048
lim=([(0,disk.BLOCKS)],[(83968,disk.BLOCKS-83968)])
img=f"{mode}.img"; disk.make(img,efi,{},lim)
a=disk.P[2][0]; at=f"{img}@@{a*512}"; sh=lambda *c,**k: subprocess.run(c,check=True,**k)
sh("mformat","-F","-c","1","-T",str(disk.P[2][1]),"-H",str(a),"-h","16","-s","63","-i",at,"::"); sh("mmd","-i",at,"::/EFI","::/EFI/BOOT"); sh("mcopy","-i",at,"evil.efi","::/EFI/BOOT/BOOTX64.EFI")
if mode in("ef","efusb"):
    f=open(img,"r+b"); f.seek(446+32+4); f.write(b"\xef"); f.close()
drive=None
if "usb" in mode: drive=("-drive",f"format=raw,file={img},if=none,id=u","-device","qemu-xhci","-device","usb-storage,drive=u")
if mode=="err":   # one read error in partition 1's boot file
    open("blk.cfg","w").write('[inject-error]\nevent = "read_aio"\nerrno = "5"\nsector = "%s"\nonce = "off"\n'%sys.argv[2])
    drive=("-drive",f"if=none,id=u,driver=raw,file.driver=blkdebug,file.config=blk.cfg,file.image.driver=file,file.image.filename={img}","-device","ahci,id=a","-device","ide-hd,drive=u,bus=a.0")
m=Machine(img,may_stop=True,drive=drive); 
try: m.read(40 if mode!="err" else 60)
except AssertionError as e: print(e)
print(mode, repr(m.text[-700:])); m.stop()
