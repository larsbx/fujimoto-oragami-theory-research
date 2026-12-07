#!/usr/bin/env python3
"""Make the fixed reference printer set from the same verified browser model.

Requires reportlab and PyMuPDF (optional tools, not runtime dependencies of the
browser). Eight vector pages: four uncut worksheets and four matched local star
pairs. Printing is at 100% / actual size, never "fit".
"""
from __future__ import annotations

import argparse
import math
from pathlib import Path
from fractions import Fraction

import fitz
from reportlab.pdfgen import canvas
from reportlab.lib.units import mm
from reportlab.lib.pagesizes import A4, letter

from mechanical_metamaterials_check import PIN, COUNTS, run_js, verify_source

MARGIN=12
DASHES={"M":[3.4*mm,1.3*mm,.7*mm,1.3*mm],"V":[1.25*mm,1.5*mm]}


def text(pdf,x,y,s,*,size=10,bold=False):
    pdf.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    pdf.drawString(x*mm,y*mm,str(s))


def line(pdf,a,b,kind=None):
    pdf.setStrokeColorRGB(0.12,0.12,0.12)
    pdf.setLineWidth((.32 if kind else .42)*mm)
    pdf.setDash(DASHES.get(kind,[]))
    pdf.line(a[0]*mm,a[1]*mm,b[0]*mm,b[1]*mm)
    pdf.setDash([])


def polygon(pdf,pts):
    pdf.setStrokeColorRGB(.12,.12,.12);pdf.setLineWidth(.42*mm)
    pdf.setDash([])
    p=pdf.beginPath();p.moveTo(pts[0][0]*mm,pts[0][1]*mm)
    for x,y in pts[1:]:p.lineTo(x*mm,y*mm)
    p.close();pdf.drawPath(p,stroke=1,fill=0)


def heading(pdf,w,h,title,subtitle):
    text(pdf,MARGIN,h-14,"FUJIMOTO  /  MECHANICAL METAMATERIALS  /  PAPER LAB 01",size=9,bold=True)
    text(pdf,MARGIN,h-24,title,size=17,bold=True)
    text(pdf,MARGIN,h-31,subtitle,size=9)
    line(pdf,(MARGIN,h-35),(w-MARGIN,h-35))


def legend(pdf,w,h):
    y=h-43
    for i,(kind,label) in enumerate(((None,"Cut outline"),("M","Mountain"),("V","Valley"))):
        x=MARGIN+53*i
        line(pdf,(x,y),(x+14,y),kind)
        text(pdf,x+17,y-1,label,size=9)
    text(pdf,MARGIN,y-7,"Marked face is the viewing face; do not cut crease lines.",size=9)


def rulers(pdf,w,h,*,yh,yv):
    x=MARGIN
    line(pdf,(x,yh),(x+50,yh))
    for i in range(0,51,10):line(pdf,(x+i,yh-2 if i in (0,50) else yh-1),(x+i,yh+2))
    text(pdf,x,yh-6,"50 mm horizontal",size=9)
    x=w-13
    line(pdf,(x,yv),(x,yv+50))
    for i in range(0,51,10):line(pdf,(x-2,yv+i),(x+2 if i in (0,50) else x+1,yv+i))
    pdf.saveState();pdf.translate((x-4.5)*mm,(yv+5)*mm);pdf.rotate(90)
    pdf.setFont("Helvetica",9);pdf.drawString(0,0,"50 mm vertical");pdf.restoreState()
    text(pdf,MARGIN+56,yh,"Actual size / 100%; no fit-to-page.",size=9)
    text(pdf,MARGIN+56,yh-5,"Reject if either bar differs by > 0.5 mm.",size=9)


def footer(pdf,w,pageno):
    line(pdf,(MARGIN,18),(w-MARGIN,18))
    text(pdf,MARGIN,13,"Source " + PIN,size=8)
    text(pdf,w-26,13,f"{pageno} / 8",size=8)
    text(pdf,MARGIN,8,"Zero-thickness local model only. No structural, motion or thickness certification.",size=8)
    pdf.showPage()


def print_pattern(pdf,w,h,c,i):
    r=Fraction(*c["r"]);b=Fraction(*c["betaPi"]);R=c["R"]
    heading(pdf,w,h,f"Uncut twist worksheet  |  {c['n']} sides",
            f"R = {R} mm   r = {r}   beta/pi = {b}   predicted pleat width = {c['widthMm']:.3f} mm   reference handedness")
    legend(pdf,w,h)
    text(pdf,MARGIN,h-55,"EXPLORATORY LAYOUT: not a certified whole-sheet folded state. Do not force flat.",size=9,bold=True)
    cx=w/2-5;cy=h-136
    def pos(p):return (cx-R*p[1],cy+R*p[0])
    g=c["geometry"];g0=c["gluing"]
    assert c["printOK"] and g0["check"]["ok"]
    polygon(pdf,[pos(p) for p in g["A"]])
    for crease in g["lines"]:
        mv=g0["cycle"][crease["vertex"]]["mv"]["bcda".index(crease["crease"])]
        line(pdf,pos(crease["a"]),pos(crease["b"]),mv)
    rulers(pdf,w,h,yh=52,yv=h-166)
    text(pdf,MARGIN,36,"Case ID: "+c["id"],size=8)
    text(pdf,MARGIN,29,"Stock / specimen: ______________________   Date / operator: ______________________",size=9)
    text(pdf,MARGIN,23,f"Local matched edges: {g0['check']['edges']}/{c['n']}; finite partition numerically screened.",size=9)
    footer(pdf,w,i)


def print_pair(pdf,w,h,n,radial,normal,i):
    heading(pdf,w,h,f"Isolated vertex pair  |  {n} sides","Scaled cut disks, each radius 28 mm. Same local sectors as B0; not pieces of the uncut motif at its original scale.")
    legend(pdf,w,h)
    r=28
    for cx,c,label in ((w/4,radial,"R: radial reference"),(3*w/4,normal,"N: normal to inner edge")):
        cy=h-103
        beta=Fraction(*c["betaPi"]);alpha=math.pi*float(Fraction(1,2)+Fraction(1,n)-beta)
        angles=(("a",alpha),("b",alpha+math.pi*float(beta)),("c",alpha+math.pi*float(beta)+math.pi-2*math.pi/n),("d",alpha-2*math.pi/n))
        l=c["gluing"]["cycle"][0]
        pdf.setDash([]);pdf.setLineWidth(.42*mm);pdf.circle(cx*mm,cy*mm,r*mm,stroke=1,fill=0)
        pdf.circle(cx*mm,cy*mm,.45*mm,stroke=1,fill=1)
        # Same page alignment as the browser: B0 radial is up.
        for key,ang in angles:
            dx,dy=-math.sin(ang),math.cos(ang);typ=l["mv"]["bcda".index(key)]
            line(pdf,(cx,cy),(cx+r*dx,cy+r*dy),typ)
            label_rad=r*{"a":.82,"b":.65,"c":.70,"d":.51}[key]
            pdf.setFillColorRGB(1,1,1);pdf.rect((cx+label_rad*dx-3.0)*mm,(cy+label_rad*dy-1.6)*mm,6*mm,3.2*mm,fill=1,stroke=0);pdf.setFillColorRGB(0,0,0)
            pdf.setFont("Helvetica",8);pdf.drawCentredString((cx+label_rad*dx)*mm,(cy+label_rad*dy-1)*mm,key+" "+typ)
        pdf.setFont("Helvetica-Bold",11);pdf.drawCentredString(cx*mm,(cy+r+7)*mm,label)
        pdf.setFont("Helvetica",9);pdf.drawCentredString(cx*mm,(cy-r-6)*mm,f"beta/pi = {beta}; local {l['name']}; {l['mv']} (b,c,d,a)")
    rulers(pdf,w,h,yh=h-160,yv=h-220)
    for y,s in [(h-178,"Print three independent copies of this pair. Match stock, grain, marked face and crease preparation."),
                (h-188,"Pair ID / lot: __________________________     Replicate: ______     Operator: ______________"),
                (h-200,"R  feasible local placement / interference / damage: _____________________________________"),
                (h-212,"N  feasible local placement / interference / damage: _____________________________________"),
                (h-224,"Thickness / uncertainty: ____________________   Photo ID: ______________________________"),
                (h-237,"No forced folds or load tests. Stop at tearing, binding or unexpected resistance.")]:
        text(pdf,MARGIN,y,s,size=9,bold=(y==h-237))
    footer(pdf,w,i)


def verify_pdf(path,paper):
    doc=fitz.open(path)
    assert len(doc)==8
    size=A4 if paper=="A4" else letter
    for i,page in enumerate(doc):
        assert abs(page.rect.width-size[0])<.1 and abs(page.rect.height-size[1])<.1
        contents=page.get_text()
        assert "50 mm horizontal" in contents and "50 mm vertical" in contents
        assert PIN in contents and "Zero-thickness local model only" in contents
        h=v=False;discs=0
        for path_obj in page.get_drawings():
            for item in path_obj["items"]:
                if item[0]=="l":
                    a,b=item[1:];dx,dy=abs(a.x-b.x),abs(a.y-b.y)
                    h|=abs(dx-50*mm)<.03 and dy<.03
                    v|=abs(dy-50*mm)<.03 and dx<.03
            rect=path_obj["rect"]
            if abs(rect.width-56*mm)<.05 and abs(rect.height-56*mm)<.05:discs+=1
        assert h and v,(i,h,v)
        if i>=4:assert discs>=2,(i,discs)
        # All text within page boundaries.
        for block in page.get_text("blocks"):
            assert block[0]>=0 and block[1]>=0 and block[2]<=page.rect.width+.1 and block[3]<=page.rect.height+.1,(i,block)
    doc.close()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--paper",choices=["Letter","A4"],default="Letter")
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    data=run_js()
    verify_source(data["source"])
    def lookup(n,mode):
        return next(c for c in data["cases"] if c["n"]==n and Fraction(*c["r"])==Fraction(1,3) and c["direction"]==mode and c["hand"]=="ccw")
    size=A4 if args.paper=="A4" else letter;w,h=[x/mm for x in size]
    args.output.parent.mkdir(parents=True,exist_ok=True)
    pdf=canvas.Canvas(str(args.output),pagesize=size,invariant=True)
    pdf.setTitle("Fujimoto paper-motif reference worksheets and matched isolated vertex pairs")
    pdf.setAuthor("Fujimoto research")
    for i,n in enumerate(COUNTS,1):print_pattern(pdf,w,h,lookup(n,"radial"),i)
    for i,n in enumerate(COUNTS,5):print_pair(pdf,w,h,n,lookup(n,"radial"),lookup(n,"normal"),i)
    pdf.save()
    verify_pdf(args.output,args.paper)
    print(f"PASS eight {args.paper} vector pages, both actual 50 mm calibration bars per page, 56 mm cut discs; {args.output}")


if __name__=="__main__":
    main()
