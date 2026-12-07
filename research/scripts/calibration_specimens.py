#!/usr/bin/env python3
"""Print-ready calibration packets; optional reportlab dependency.
Vector 150 mm squares, no internal target guide, blank physical observations.
"""
import argparse
import csv
import random
from pathlib import Path
from fractions import Fraction as Q
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4, letter
from reportlab.lib.units import mm
from reportlab.lib.utils import simpleSplit
from calibration_selector import Settings, select, fifths_comparison, SOURCE

INK=HexColor('#162629');ACCENT=HexColor('#22665E');MUTED=HexColor('#48575A');RULE=HexColor('#BAC6C5');PALE=HexColor('#E6EFED')
METHODS=('B12','M12','X5','R0','K1')

class Packet:
    def __init__(self,path,size):
        self.c=canvas.Canvas(str(path),pagesize=size,invariant=1,pageCompression=1);self.w,self.h=size
        self.m=15*mm;self.width=self.w-2*self.m;self.n=0
        self.c.setTitle('Fujimoto reference-mark calibration');self.c.setSubject('Conditional bounds; noncritical paper validation')
    def text(self,x,y,s,size=10,bold=False,color=INK):
        self.c.setFont('Helvetica-Bold' if bold else 'Helvetica',size);self.c.setFillColor(color);self.c.drawString(x,y,s)
    def right(self,x,y,s,size=9,color=MUTED):
        self.c.setFont('Helvetica',size);self.c.setFillColor(color);self.c.drawRightString(x,y,s)
    def para(self,x,y,s,width=None,size=10,leading=13,bold=False,color=INK):
        for line in simpleSplit(s,'Helvetica-Bold' if bold else 'Helvetica',size,width or self.width):
            self.text(x,y,line,size,bold,color);y-=leading
        return y
    def header(self,code,title,sub):
        self.n+=1;m,h=self.m,self.h
        self.text(m,h-15*mm,'FUJIMOTO / CALIBRATION',9,True,ACCENT);self.right(self.w-m,h-15*mm,code)
        self.text(m,h-25*mm,title,21,True);self.para(m,h-32*mm,sub,size=10,leading=12,color=MUTED)
        self.c.setStrokeColor(ACCENT);self.c.setLineWidth(.9);self.c.line(m,h-37*mm,self.w-m,h-37*mm)
    def footer(self):
        self.c.setStrokeColor(RULE);self.c.setLineWidth(.5);self.c.line(self.m,12*mm,self.w-self.m,12*mm)
        self.text(self.m,7.5*mm,'Paper research only | Base '+SOURCE[:8]+' | Model v1',8,color=MUTED)
        self.right(self.w-self.m,7.5*mm,f'{self.n} / 7',8);self.c.showPage()
    def section(self,y,s):self.text(self.m,y,s,12,True,ACCENT);return y-5*mm
    def cover(self,chosen,comparison):
        self.header('01 / PROTOCOL','Reference-mark validation','Matched paper coupons for a 4/5 mark and a one-fold midpoint control')
        m,h=self.m,self.h;y=self.para(m,h-44*mm,'Nominal 150 mm squares. All modeled allowances are hypotheses, not measurements. Compare equal 12-fold budgets; exact mixed, ruler and midpoint controls are separate arms.')-2*mm
        y=self.section(y,'Study arms and modeled allowances (mm)')
        d=lambda x:f'{float(Q(x)):.3f}'
        rows=[('B12','AABB, 3 rounds','12',d(comparison['binary']['ideal_error_mm']),d(comparison['binary']['total_bound_mm'])),('M12','Fifths midpoint, 4 rounds','12',d(comparison['midpoint']['ideal_error_mm']),d(comparison['midpoint']['total_bound_mm'])),('X5','Half, half, far division','5','0.000',d(chosen['total_bound_mm'])),('R0','Ruler, same target','-','-','Not modeled'),('K1','A onto B, half target','1','0.000','0.100')]
        widths=[22*mm,68*mm,21*mm,29*mm,self.width-140*mm]
        self.c.setFillColor(PALE);self.c.rect(m,y-3*mm,self.width,7.4*mm,stroke=0,fill=1)
        for i,r in enumerate([('Code','Method','Folds*','Ideal bias','Total bound')]+rows):
            x=m
            for j,(v,cw) in enumerate(zip(r,widths)):self.text(x+2*mm,y,v,9,i==0 or j==0);x+=cw
            self.c.setStrokeColor(RULE);self.c.setLineWidth(.35);self.c.line(m,y-2.8*mm,m+self.width,y-2.8*mm);y-=7.4*mm
        y=self.para(m,y-1*mm,'*Declared paper-fold model. Exact 150 mm edges; 0.10 mm per midpoint/half; 0.30 mm for a whole division. Not empirical precision.',size=9,leading=11,color=MUTED)-2*mm
        y=self.section(y,'Matched blocks and independent measurement')
        for text in ['Pilot: 3 blocks, then freeze allowances before 10 holdout blocks. All five arms in randomized order, same operator and stock within a block.',
          'Cut first; check actual length and width. Keep all failures. For X5 read from rotated bottom B; all others read from A. No printed target guide.',
          'Independent observer uses a separate calibrated ruler/caliper or scanner. Record both edge distances, actual dimensions, elapsed time, instrument and uncertainty.',
          'Primary target 4/5 of actual length (120 mm nominal); K1 uses 1/2. Proposed tolerance 0.50 mm. Ambiguous uncertainty intervals are inconclusive.']:
            y=self.para(m,y,'- '+text,size=9.3,leading=12)-1.5*mm
        assert y>79*mm
        self.text(m,69*mm,'PRINT CHECK | Actual size / 100%',11,True,ACCENT)
        self.para(m,63*mm,'Measure both bars independently. Reprint if either differs by more than 0.5 mm or the page was scaled; check coupon squareness after cutting.',self.width-18*mm,9,11,color=MUTED)
        c=self.c;c.setStrokeColor(INK);c.setLineWidth(.7);z=27*mm;c.line(m+2*mm,z,m+102*mm,z)
        for x in (m+2*mm,m+102*mm):c.line(x,z-2*mm,x,z+2*mm)
        self.text(m+35*mm,z+3.5*mm,'100 mm horizontal',9,True)
        x=self.w-m-4*mm;c.line(x,z,x,z+50*mm)
        for yy in (z,z+50*mm):c.line(x-2*mm,yy,x+2*mm,yy)
        c.saveState();c.translate(x-3*mm,z+6*mm);c.rotate(90);self.text(0,0,'50 mm vertical',9,True);c.restoreState();self.footer()
    def coupon(self,code,title,sub,steps,note):
        self.header(code+' / SPECIMEN',title,sub);c=self.c;side=150*mm;x=(self.w-side)/2;top=self.h-48*mm;y=top-side
        c.setStrokeColor(INK);c.setLineWidth(.65);c.rect(x,y,side,side,fill=0,stroke=1)
        self.text(x+1.6*mm,y+2.1*mm,'A / 0',8,True);self.text(x+1.6*mm,top-4*mm,'B / 1',8,True);self.right(x+side-1.6*mm,top-4*mm,'ID: ___________',8)
        self.text(x,top+2.2*mm,'CUT OUTLINE | 150 x 150 mm | no target guide inside',8,True,MUTED)
        c.saveState();c.translate(x+side+5*mm,y+side/2-11*mm);c.rotate(90);self.text(0,0,'150 mm',9,color=MUTED);c.restoreState()
        cur=y-5*mm
        for i,s in enumerate(steps,1):cur=self.para(self.m,cur,f'{i}. {s}',size=9.5,leading=12)-1*mm
        cur=self.para(self.m,cur-1*mm,note,size=9,leading=11,bold=True,color=ACCENT);assert cur>15*mm;self.footer()
    def records(self):
        self.header('07 / RECORD','Independent measurement log','Copy as needed; retain randomized method key separately when possible');m=self.m;y=self.h-45*mm
        for s in ['Block: ________ Phase: pilot / holdout   Observer: ____________________','Paper batch / mass / thickness: _______________________________________','Instrument / resolution: __________________ Scale check: _________________','Length uncertainty uL: ______ mm   Mark uncertainty ud: ______ mm']:
            self.text(m,y,s,10);y-=7*mm
        y=self.para(m,y-1*mm,'Measure from the prescribed end, not the nearest crease. Retain both edge intersections; predeclare their mean or another primary measurement.',size=9.5,leading=12)-2*mm
        widths=[i/154*self.width for i in (22,15,24,24,24,22,23)];x=m
        self.c.setFillColor(PALE);self.c.rect(m,y-3*mm,self.width,7*mm,fill=1,stroke=0)
        for s,w in zip(['Sample ID','End','Length mm','Left mm','Right mm','Time s','Status'],widths):self.text(x+1.3*mm,y,s,8.5,True);x+=w
        y-=3*mm;rh=8*mm;self.c.setStrokeColor(RULE);self.c.setLineWidth(.5)
        for _ in range(12):
            self.c.rect(m,y-rh,self.width,rh,fill=0,stroke=1);x=m
            for w in widths[:-1]:x+=w;self.c.line(x,y-rh,x,y)
            y-=rh
        y=self.section(y-5*mm,'Predeclared decision rule')
        for s in ['Signed error = mark distance - target fraction x actual length. Include u = ud + target fraction x uL, plus alignment/skew/scale uncertainty not already counted.',
          'Within if |error| + u <= tolerance; outside if |error| - u > tolerance; otherwise inconclusive. Retain failed/damaged folds.',
          'Notes: __________________________________________________________________']:
            y=self.para(m,y,s,size=9.3,leading=12)-1.5*mm
        assert y>15*mm;self.footer();self.c.save()

def make(out,size,label,chosen,b):
    p=Packet(out/f'fujimoto-calibration-{label}.pdf',size);p.cover(chosen,b)
    p.coupon('B12','Binary fifths / matched 12 folds','Target 4/5 from A. Start with G = B (full edge).',[
      'Lay A onto G, crease and unfold. Lay A onto that new crease, crease and unfold.',
      'Lay B onto the newest crease, crease and unfold. Lay B onto the result, crease and unfold. Use the result as the new G.',
      'Repeat the four-fold sequence A, A, B, B two more times. Identify only the final G.'],'Final reading: A to G; do not use a ruler while constructing.')
    p.coupon('M12','Midpoint fifths / matched 12 folds','Target 4/5 from A. Start with G = B; reuse the original G each round.',[
      'Lay A onto G; crease and unfold. Call this U. Retain the original G.',
      'Lay crease U onto the original G; crease the midpoint V and unfold.',
      'Lay B onto V; crease and unfold. Use the result as the new G. Repeat three more times (12 folds). Identify the final G.'],'Final reading: A to G. The second fold reuses G.')
    p.coupon('X5','Exact mixed reference / five folds','Target 4/5. Program half, half, far (one whole division).',[
      'Fold A onto B; unfold. Fold A onto that halfway crease; unfold. The last mark is at depth a from A.',
      'Rotate 180 degrees (A top, B bottom). Crease upper-left to lower-right diagonal by folding left edge onto top. Transfer the a-depth mark to top-edge E and unfold.',
      'Crease from current lower-left to E; unfold. Identify intersection P with the diagonal.',
      'Pinch horizontally through P with side edges aligned. Read height from current bottom B. Count diagonal transfer, line crease and pinch as three folds.'],'Final reading: B to mark. Record extra handling, folds and whole-division residual.')
    p.coupon('R0','Ruler baseline / same fraction','Target 4/5 from A; no fold count equivalence.',[
      'Measure actual A-to-B length with construction ruler. Calculate four fifths of that length.',
      'Make a fine mark that distance from A. Record ruler and construction time.',
      'Give the observer the coded sample and reading end.'],'Final reading: A to mark; use a separate calibrated instrument for validation.')
    p.coupon('K1','Known midpoint / one-fold control','Target 1/2 from A, not fifths.',[
      'Lay A onto B, match side edges, crease and unfold exactly once.',
      'Identify the crease; do not improve it with an additional fold.',
      'Record actual length, edge distances, elapsed time, skew and damage.'],'Final reading: A to crease; separate target 1/2 (nominal 75 mm).')
    p.records()

def logs(out):
    rng=random.Random(20261207)
    with (out/'fujimoto-calibration-measurements.csv').open('w',newline='') as f:
        fields=['sample_id','phase','block','order','method','read_end','target_fraction','operator','paper_batch','paper_gsm','thickness_mm','actual_length_mm','actual_width_mm','mark_left_mm','mark_right_mm','u_length_mm','u_mark_mm','elapsed_s','folds_actual','instrument','instrument_resolution_mm','status','signed_error_mm','decision','notes']
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
        for phase,n,prefix in [('pilot',3,'P'),('holdout',10,'H')]:
            for block in range(1,n+1):
                order=list(METHODS);rng.shuffle(order)
                for i,method in enumerate(order,1):w.writerow(dict(sample_id=f'{prefix}{block:02}-{i:02}',phase=phase,block=f'{prefix}{block:02}',order=i,method=method,read_end='B' if method=='X5' else 'A',target_fraction='1/2' if method=='K1' else '4/5'))
    (out/'fujimoto-calibration-residuals.csv').write_text('sample_id,operation_index,operation,read_end,input1_mm,input2_mm,output_mm,length_mm,width_mm,u_input1_mm,u_input2_mm,u_output_mm,u_length_mm,u_width_mm,residual_mm,residual_upper_mm,notes\n')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);a=p.parse_args();out=a.output_dir;out.mkdir(parents=True,exist_ok=True)
    chosen=select(Settings())['selected'];assert chosen['program']==['half','half','far']
    b=fifths_comparison(Q(150),Q(1,10));make(out,letter,'letter',chosen,b);make(out,A4,'a4',chosen,b);logs(out)
    print('PASS: generated 7-page Letter/A4 packets and blank matched-study records')
if __name__=='__main__':main()
