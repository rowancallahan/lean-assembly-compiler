from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
for n,f in [("S","LiberationSerif-Regular"),("B","LiberationSerif-Bold"),("I","LiberationSerif-Italic"),("A","LiberationSans-Regular")]:
    pdfmetrics.registerFont(TTFont(n,f"/usr/share/fonts/truetype/liberation/{f}.ttf"))
c=canvas.Canvas("reportlab.pdf",pagesize=(612,792),invariant=1)
y=740
txt="Hamburgefonstiv: the quick brown fox jumps over the lazy dog, Avenue WAVE 0123456789 fi fl."
for size in (6,7,8,9,10,10.5,11,12,14,18,24):
    for f in "SBIA":
        c.setFont(f,size); c.drawString(54,y,f"{size}pt "+txt); y-=size*1.25
        if y<40: break
    if y<40: break
c.save()
