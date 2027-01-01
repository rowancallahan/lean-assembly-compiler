import random, sys
words = ("the quick brown fox jumps over the lazy dog while a small window manager draws "
 "every letter onto the screen and the office staff file their efficient reports about "
 "coverage, kerning, ligatures; minimum illumination; Avenue WAVE Tokyo 0123456789 "
 "difficult affluent waffle jiggly quartz vexing bright nymphs").split()
random.seed(7)
def para(n=70):
    s=" ".join(random.choice(words) for _ in range(n)); return s[0].upper()+s[1:]+"."
# LaTeX
def tex(size, cols):
    body=[]
    for i in range(1,5):
        body.append(r"\section{A heading number %d}"%i)
        body.append(para().replace("_",r"\_"))
        body.append(r"\textbf{Bold: "+para(25)+r"} \textit{Italic: "+para(25)+r"} \emph{fi ff ffl.} \texttt{typewriter(0);}")
        body.append(r"\[ E = mc^2, \qquad \sum_{k=1}^{n} k = \frac{n(n+1)}{2}, \qquad \int_0^\infty e^{-x^2}\,dx = \frac{\sqrt{\pi}}{2} \]")
        body.append(para())
    return (r"\documentclass[%dpt%s]{article}\usepackage[letterpaper,margin=0.9in]{geometry}"
            r"\begin{document}" % (size, ",twocolumn" if cols==2 else "")) + "\n\n".join(body) + r"\end{document}"
open("latex10two.tex","w").write(tex(10,2))
open("latex11one.tex","w").write(tex(11,1))
# LibreOffice: flat ODF
def fodt(size, cols):
    ns=('xmlns:office="urn:oasis:names:tc:opendocument:xmlns:office:1.0" xmlns:style="urn:oasis:names:tc:opendocument:xmlns:style:1.0" '
        'xmlns:text="urn:oasis:names:tc:opendocument:xmlns:text:1.0" xmlns:fo="urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0"')
    st=lambda n,extra,fam="Liberation Serif",sz=size: f'<style:style style:name="{n}" style:family="paragraph"><style:paragraph-properties fo:margin-bottom="0.08in" fo:text-align="justify"/><style:text-properties style:font-name="{fam}" fo:font-family="\'{fam}\'" fo:font-size="{sz}pt" {extra}/></style:style>'
    sp=lambda n,extra: f'<style:style style:name="{n}" style:family="text"><style:text-properties {extra}/></style:style>'
    body=[]
    for i in range(1,5):
        body.append(f'<text:p text:style-name="H">{i}. A heading in Liberation Sans</text:p>')
        body.append(f'<text:p text:style-name="P">{para()}</text:p>')
        body.append(f'<text:p text:style-name="P"><text:span text:style-name="B">Bold: {para(20)}</text:span> <text:span text:style-name="I">Italic: {para(20)}</text:span> <text:span text:style-name="R">Red underlined words.</text:span></text:p>')
        body.append('<text:p text:style-name="F">E = mc²,   ∑ k = n(n+1)/2,   ∫ e<text:span text:style-name="S">−x²</text:span> dx = √π / 2,  α β γ ≤ ≥ ≠ → — “quotes”</text:p>')
        body.append(f'<text:p text:style-name="M">for (i = 0; i &lt; n; i++) {{ sum += a[i]; }}  /* mono */</text:p>')
    colx = f'<style:columns fo:column-count="{cols}" fo:column-gap="0.25in"/>' if cols>1 else ''
    return (f'<?xml version="1.0" encoding="UTF-8"?><office:document {ns} office:version="1.2" office:mimetype="application/vnd.oasis.opendocument.text">'
      '<office:styles></office:styles><office:automatic-styles>'
      + st("P","") + st("H",'fo:font-weight="bold"',"Liberation Sans",size+3) + st("F",'fo:font-style="italic"') + st("M","","Liberation Mono",size-1)
      + sp("B",'fo:font-weight="bold"') + sp("I",'fo:font-style="italic"') + sp("R",'fo:color="#b00000" style:text-underline-style="solid"') + sp("S",'style:text-position="super 58%"')
      + f'<style:page-layout style:name="pm"><style:page-layout-properties fo:page-width="8.5in" fo:page-height="11in" fo:margin="0.9in">{colx}</style:page-layout-properties></style:page-layout>'
      + '</office:automatic-styles><office:master-styles><style:master-page style:name="Standard" style:page-layout-name="pm"/></office:master-styles>'
      + '<office:body><office:text>' + "".join(body) + '</office:text></office:body></office:document>')
open("office12one.fodt","w").write(fodt(12,1))
open("office10two.fodt","w").write(fodt(10,2))
