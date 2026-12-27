from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import json
import subprocess

fonts = {"Sans": "Liberation Sans:style=Regular", "Sans-Bold": "Liberation Sans:style=Bold",
         "Serif-Italic": "Liberation Serif:style=Italic"}
for alias, family in fonts.items():
    path = subprocess.check_output(["fc-match", "-f", "%{file}", family], text=True)
    pdfmetrics.registerFont(TTFont(alias, path))

c=canvas.Canvas('geometry.pdf',pagesize=(448,127),invariant=1,initialFontName="Sans")
c.setTitle("Correlation diagonals and the triangular target")
base,teal,orange,pale,muted=map(color,['#233444','#126557','#A84428','#DFEEEA','#657684'])
def label(x,y,s,sz=8,clr=base,f='Sans'):
 c.setFont(f,sz);c.setFillColor(clr);c.drawString(x,y,s)
def line(x1,y1,x2,y2,clr=muted,w=.5):
 c.setLineWidth(w);c.setStrokeColor(clr);c.line(x1,y1,x2,y2)
c.setLineCap(1)
for m in range(2):
 off=11+221*m
 sc=7.3
 n=13
 L=sc*n
 b=15
 x=lambda i:off+(i-.5)*sc
 y=lambda j:b+(j-.5)*sc
 line(off,b,off+L+2,b);line(off,b,off,b+L+2)
 label(off+L+6,b-2,"i",9,base,"Serif-Italic")
 label(off-3,b+L+6,"j",9,base,"Serif-Italic")
 label(x(1)-1.8,3,"1",7,muted); label(x(n)-4,3,"N",7,muted,"Serif-Italic")
 for i in range(1,n+1):
  for j in range(1,n+1):
   hot=(i+j<=n) if m else (j-i==3)
   c.setFillColor((teal if m else orange) if hot else color('#BFCACF'))
   c.circle(x(i),y(j),2.2 if hot else 1.1,stroke=0,fill=1)
 if m:
  line(x(.65),y(12.85),x(12.85),y(.65),teal,1)
  label(off+116,95,"TARGET",8.4,teal,"Sans-Bold")
  label(off+116,74,"i + j "+chr(0x3c)+" N + 1",12,base,"Serif-Italic")
  label(off+116,55,"Add all products",8.8)
  label(off+116,43,"below a cutoff in",8.8)
  label(off+116,31,"the sum of indices.",8.8)
 else:
  line(x(.8),y(3.8),x(10.2),y(13.2),orange,1)
  label(off+116,95,"OBSERVATION",8.4,orange,"Sans-Bold")
  label(off+116,74,"j - i = k",12,base,"Serif-Italic")
  label(off+116,55,"Take power moments",8.8)
  label(off+116,43,"along a diagonal",8.8)
  label(off+116,31,"of fixed lag.",8.8)
line(218,12,218,114,color('#D2DCDE'),.7)
c.showPage();c.save()

# Basic observations and a magnification of the first few lags.
c=canvas.Canvas("orders.pdf",pagesize=(448,144),invariant=1,initialFontName="Sans")
c.setTitle("Higher orders at the shortest lags")
c.setLineCap(1)
n,r=32,2
def fill_dot(x,y,s,k,step):
 if s+k<n or (k<r and n<=s+k<n+r):
  extra=s+k>=n
  c.setFillColor(orange if extra else teal)
  c.circle(x,y,step*(.41 if extra else .297),stroke=0,fill=1)
x0,y0,step=15,13,3.54
line(x0-3,y0-3,x0-3,y0+step*34,muted)
line(x0-3,y0-3,x0+step*32,y0-3,muted)
for k in range(n):
 for s in range(n+r):
  fill_dot(x0+k*step,y0+s*step,s,k,step)
label(1,129,'s',10,base,"Serif-Italic")
label(134,8,'k',10,base,"Serif-Italic")
label(13,1,'0',7,muted)
label(121,1,'31',7,muted)
c.setLineWidth(.6);c.setStrokeColor(orange)
c.rect(x0-2,y0+step*29-2,6*step,5*step,fill=0,stroke=1)
line(35,130,168,120,color('#D2DCDE'))
line(35,114,168,46,color('#D2DCDE'))
line(158,18,158,128,color('#D2DCDE'))
label(173,128,'DETAIL',8,orange,'Sans-Bold')
for k in range(6):
 label(190+15*k,31,str(k),8,muted)
 for s in range(29,34):
  x,y=192+k*15,51+(s-29)*15
  c.setFillColor(color("#DFE7EA"));c.circle(x,y,1,stroke=0,fill=1)
  fill_dot(x,y,s,k,14)
for s in range(29,34):
 label(171,48+(s-29)*15,str(s),8,muted)
label(214,13,'lag k',9,base,"Serif-Italic")
label(298,120,'N = 32,  r = 2',12,base,'Serif-Italic')
for y,clr,l1,l2 in [(95,teal,'528 basic entries','Orders 0 through 31 - k'),
                     (52,orange,'4 additional entries','Orders 32 - k and 33 - k')]:
 c.setFillColor(clr);c.circle(302,y+2.5,3.3,stroke=0,fill=1)
 label(313,y,l1,9.1,clr,'Sans-Bold');label(313,y-14,l2,8.6)
label(313,26,'at lags 0 and 1 only',8.6)
c.showPage();c.save()

# Actual 32-lag design. Use precisely the exponents checked by Table32.lean.
orders=json.loads((Path(__file__).resolve().parent.parent/"design32.json").read_text())
assert len(orders)==32 and all(len(set(a))==32-k for k,a in enumerate(orders))
changes=sum(s+k>=32 for k,a in enumerate(orders) for s in a)
assert changes==81
c=canvas.Canvas("replacement.pdf",pagesize=(448,202),invariant=1,initialFontName="Sans")
c.setTitle("The 81 replacements in the 32-point certificate")
c.setLineCap(1)
x0,y0,step=24,179,4.9
x=lambda s:x0+s*step
y=lambda k:y0-k*step
grey=color("#778A94")
for k in [0,8,16,24,31]:
 line(x(0)-3,y(k),x(63)+3,y(k),color('#E3E9EB'),.4)
 label(10 if k>9 else 14,y(k)-2.6,str(k),7.3,muted)
for s in [0,8,16,24,32,40,48,56,63]:
 line(x(s),y(0)+4,x(s),y(31)-3,color('#E3E9EB'),.4)
 label(x(s)-(2 if s==0 or s==8 else 4),y(31)-14,str(s),7.3,muted)
label(9,192,"lag k",8.5,base,"Serif-Italic")
label(164,1,"order s",8.5,base,"Serif-Italic")
def key(xc,yc,kind,scale=1):
 if kind=="keep":
  c.setFillColor(teal);c.circle(xc,yc,1.52*scale,stroke=0,fill=1)
 elif kind=="remove":
  c.setLineWidth(.85*scale);c.setStrokeColor(grey)
  c.rect(xc-1.43*scale,yc-1.43*scale,2.86*scale,2.86*scale,stroke=1,fill=0)
 elif kind=="insert":
  c.setFillColor(orange);c.circle(xc,yc,1.94*scale,stroke=0,fill=1)
for k,a in enumerate(orders):
 for s in set(a)|set(range(32-k)):
  key(x(s),y(k),'remove' if s not in a else ('insert' if s+k>=32 else 'keep'))
line(348,22,348,186,color('#D2DCDE'),.7)
label(360,166,"528 READINGS",8.6,base,"Sans-Bold")
for yy,kind,txt,clr in [(142,"keep","447 retained",teal),(121,"remove","81 removed",grey),(100,"insert","81 inserted",orange)]:
 key(364,yy+2.6,kind,1.8)
 label(375,yy,txt,9,clr,"Sans-Bold")
label(360,72,"Only lags 0 to 14",8.3)
label(360,60,"change. Each lag",8.3)
label(360,48,"keeps its original",8.3)
label(360,36,"sample count.",8.3)
c.showPage();c.save()
