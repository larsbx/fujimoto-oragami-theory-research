#!/usr/bin/env python3
"""Print-ready six-arm profile study (Letter/A4) with a hash-bound draft plan."""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import random

from reportlab.lib.pagesizes import A4, letter
from reportlab.lib.units import mm
from calibration_specimens import Packet, INK, ACCENT, MUTED, RULE, PALE
from calibration_profiles import ProfileSettings, select, comparison, SOURCE

SEED=20261207
METHODS=("B12","M12","X5","X7","R0","K1")
BINARY=tuple(map(Q,(".10",".12",".08",".14")))*3
MIDPOINT=tuple(map(Q,(".09",".11",".08")))*4


def study_plan():
    s=ProfileSettings();cert=select(s)
    direct=next(r for r in cert["pareto"] if r["program"]==["half","half","far"])
    polished=cert["selected"]
    assert polished["program"]==["half","half","far","half","half","flip"]
    low=comparison(Q(1),s.length_lo_mm,BINARY,MIDPOINT)
    high=comparison(Q(1),s.length_hi_mm,BINARY,MIDPOINT)
    assert all(r["legal_all_prefixes"] for r in (*low.values(),*high.values()))
    arms={}
    for code,key,budget in (("B12","binary",BINARY),("M12","midpoint",MIDPOINT)):
        arms[code]=dict(target_fraction="4/5",read_end="A",declared_folds=12,predicted_bound_mm=high[key]["total_bound_mm"],
                        residual_profile_mm=list(map(str,budget)),profile_index="physical crease")
    for code,r,end in (("X5",direct,"B"),("X7",polished,"A")):
        arms[code]=dict(target_fraction="4/5",read_end=end,declared_folds=r["paper_cost"],predicted_bound_mm=r["total_bound_mm"],
                        program=r["program"],residual_profile_mm=[x["residual_mm"] for x in r["trace"][1:] if x["op"]!="flip"],
                        profile_index="paid operation (division is whole operation)")
    arms["R0"]=dict(target_fraction="4/5",read_end="A",declared_folds=0,predicted_bound_mm=None,profile_index="not modeled")
    arms["K1"]=dict(target_fraction="1/2",read_end="A",declared_folds=1,predicted_bound_mm="1/10",
                    residual_profile_mm=["1/10"],profile_index="physical crease")
    return dict(schema="fujimoto-calibration-study/v2",source_base=SOURCE,status="draft_unexecuted_hypotheses",seed=SEED,
                pilot_blocks=3,holdout_blocks=10,length_lo_mm=str(s.length_lo_mm),nominal_length_mm=str(s.nominal_length_mm),
                length_hi_mm=str(s.length_hi_mm),tolerance_mm=str(s.tolerance_mm),target_kind=s.target_kind,
                primary_measurement="mean of two edge distances",modeled_geometry="square with fixed unknown common side; exact reading-end change",
                arms=arms,selector_settings=s.data(),
                note="All allowances hypothetical. Freeze a revision after pilot and before holdout; no empirical precision claim.")


def dec(x,places=3,upper=False):
    v=Q(x)
    if upper:
        n=-((-v*10**places).__floor__())
        return f"{n//10**places}.{n%10**places:0{places}d}"
    return f"{float(v):.{places}f}"


class StudyPacket(Packet):
    def __init__(self,path,size,digest):
        super().__init__(path,size);self.digest=digest
        self.c.setTitle("Fujimoto calibration II - residual profiles")

    def footer(self):
        c=self.c;c.setStrokeColor(RULE);c.setLineWidth(.5);c.line(self.m,12*mm,self.w-self.m,12*mm)
        self.text(self.m,7.5*mm,"Paper research | DRAFT | Plan "+self.digest[:12],8,color=MUTED)
        self.right(self.w-self.m,7.5*mm,f"{self.n} / 10",8);c.showPage()

    def table(self,y,headers,rows,widths,rh=7.2*mm,size=9):
        c=self.c;m=self.m;c.setFillColor(PALE);c.rect(m,y-3*mm,sum(widths),rh,stroke=0,fill=1)
        for i,row in enumerate([headers]+rows):
            x=m
            for j,(v,w) in enumerate(zip(row,widths)):
                assert c.stringWidth(str(v),"Helvetica-Bold" if i==0 or j==0 else "Helvetica",size)<=w-3*mm,(v,w)
                self.text(x+1.5*mm,y,str(v),size,i==0 or j==0);x+=w
            c.setStrokeColor(RULE);c.setLineWidth(.35);c.line(m,y-2.8*mm,m+sum(widths),y-2.8*mm);y-=rh
        return y

    def bullets(self,y,lines):
        for line in lines:y=self.para(self.m,y,"- "+line,size=9.3,leading=11.5)-1.5*mm
        return y

    def cover_v2(self,plan):
        self.header("01 / STUDY","Width-aware calibration","Six-arm matched-block paper study | Hypothetical predictions, not measurements")
        m,h=self.m,self.h
        y=self.para(m,h-44*mm,"150 mm nominal squares; length band 149 to 151 mm. Primary tolerance 0.25 mm from the specified fraction of actual length. A fixed 120 mm target is different.",size=10,leading=13)-3*mm
        y=self.section(y,"Study arms")
        names=("Binary fifths","Midpoint fifths","Exact mixed mark","Mixed + two halves","Construction ruler","Known midpoint")
        rows=[]
        for code,name in zip(METHODS,names):
            a=plan["arms"][code];b=a["predicted_bound_mm"]
            rows.append((code,name,a["declared_folds"],a["target_fraction"],dec(b,upper=True) if b is not None else "Unmodeled"))
        y=self.table(y,("Arm","Construction","Folds*","Target","Bound mm"),rows,[19*mm,65*mm,23*mm,24*mm,self.width-131*mm])
        y=self.para(m,y-1*mm,"*Modeled cost; record actual handling. Only B12/M12 match 12 folds. X5/X7 compare construction and refinement. K1 targets half. Bounds rounded UP.",size=9,leading=11,color=MUTED)-2*mm
        y=self.section(y,"Before collecting data")
        y=self.bullets(y,["Pilot: 3 blocks. Estimate residuals and measurement uncertainty; freeze a new plan before 10 holdout blocks if assumptions change.",
                         "All six arms per randomized block; match operator and stock. Independent observer measures both edge distances and actual length and width.",
                         "Cut nominal outline; never print target guides inside. Record damage, extra folds and all failures. Sample ID and reading end must agree."])
        assert y>79*mm,y
        self.text(m,69*mm,"PRINT CHECK | actual size / 100%",11,True,ACCENT)
        self.para(m,63*mm,"Reprint if either bar differs by more than 0.5 mm or page is scaled. This is print QC only; measure the cut square independently.",self.width-18*mm,9,11,color=MUTED)
        c=self.c;c.setStrokeColor(INK);c.setLineWidth(.7);z=27*mm;c.line(m+2*mm,z,m+102*mm,z)
        for x in (m+2*mm,m+102*mm):c.line(x,z-2*mm,x,z+2*mm)
        self.text(m+35*mm,z+3.5*mm,"100 mm horizontal",9,True)
        x=self.w-m-4*mm;c.line(x,z,x,z+50*mm)
        for yy in (z,z+50*mm):c.line(x-2*mm,yy,x+2*mm,yy)
        c.saveState();c.translate(x-3*mm,z+6*mm);c.rotate(90);self.text(0,0,"50 mm vertical",9,True);c.restoreState();self.footer()

    def profiles(self,plan):
        self.header("02 / ASSUMPTIONS","Residual profiles","Chronological allowances in millimetres | All values are untested hypotheses")
        m,h=self.m,self.h
        y=self.para(m,h-44*mm,"One exact but unknown common side L between 149 and 151 mm. Actual fraction target is 4L/5 (or L/2 for K1). For sequential mixed programs normalize mm allowances at 149 mm and transfer the interval using 151 mm.",size=10,leading=13)-3*mm
        y=self.section(y,"Matched 12-fold profiles")
        y=self.table(y,("Step",*[str(i) for i in range(1,13)]),
                     [(k,*[dec(e,2) for e in plan["arms"][k]["residual_profile_mm"]]) for k in ("B12","M12")],
                     [19*mm]+[(self.width-19*mm)/12]*12,rh=7*mm,size=8)
        y=self.para(m,y,"B12 repeats A,A,B,B three times; M12 repeats the original-guess midpoint tree four times. Equal folds do not imply equal residual allowances.",size=9.3,leading=12)-3*mm
        y=self.section(y,"Sequential mixed-profile arms")
        y=self.table(y,("Paid step","1: Half","2: Half","3: Far","4: Half","5: Half"),
                     [("X5","0.10","0.10","0.30","-","-"),("X7","0.10","0.10","0.30","0.06","0.08")],
                     [20*mm]+[(self.width-20*mm)/5]*5,size=8.7)
        y=self.para(m,y,"Far is one paid operation (three modeled folds). Its allowance is for the whole division, not 3 times half. End reorientation is exact and consumes no profile entry.",size=9.3,leading=12)-3*mm
        y=self.section(y,"Pilot and interpretation")
        y=self.bullets(y,["Record each operation and read end. Midpoint residual = output minus (input 1 + input 2)/2. Far residual = output minus L squared/(L + input), with consistent reading coordinates.",
                         "Estimate conservative measurement uncertainty for inputs and output, including calibration and alignment. Division transfer and dimensional uncertainty need separate treatment.",
                         "The square/common-side hypothesis is not proved by calipers. Predeclare squareness and damage screening; retain out-of-band cases.",
                         "Model conflicts diagnose assumptions, not mathematical falsehood. Pilot maxima are not population bounds. Never tune allowances on holdout outcomes."])
        assert y>17*mm;self.footer()

    def record_table(self,y,headers,weights,count,rh):
        c=self.c;m=self.m;widths=[a/sum(weights)*self.width for a in weights]
        c.setFillColor(PALE);c.rect(m,y-3*mm,self.width,7*mm,fill=1,stroke=0);x=m
        for s,w in zip(headers,widths):self.text(x+1*mm,y,s,8.3,True);x+=w
        y-=3*mm;c.setStrokeColor(RULE);c.setLineWidth(.5)
        for _ in range(count):
            c.rect(m,y-rh,self.width,rh,fill=0,stroke=1);x=m
            for w in widths[:-1]:x+=w;c.line(x,y-rh,x,y)
            y-=rh
        return y

    def measurements(self):
        self.header("09 / RECORDS","Independent measurement","Complete one row per specimen; leave missing measurements blank")
        m,h=self.m,self.h;y=h-46*mm
        for s in ("Block: _________ Phase: pilot / holdout   Observer: _____________________",
                  "Stock / batch / mass / thickness: ________________________________________",
                  "Instrument / resolution: ____________________ calibration: __________________",
                  "Length uncertainty uL: ________ mm    Mark uncertainty ud: ________ mm"):
            self.text(m,y,s,9.5);y-=7*mm
        y=self.para(m,y,"Primary distance: mean of two edge readings from prescribed end. Record both edges, actual width, damage, actual folds and time in the CSV.",size=9.3,leading=12)-3*mm
        y=self.record_table(y,("ID","End","L mm","W mm","Left","Right","Folds","State"),(22,13,22,22,22,22,17,18),9,8*mm)
        y=self.section(y-6*mm,"Independent decision rule")
        y=self.bullets(y,["Signed error = d - tL. Uncertainty U = ud + |t|uL, including other uncounted measurement effects.",
                         "Within if |error| + U <= 0.25 mm; outside if |error| - U > 0.25 mm; otherwise inconclusive. Include failed, damaged and missing rows.",
                         "A model comparison needs the full measured length uncertainty interval inside 149 to 151 mm. Compatible readings do not establish a universal allowance."])
        assert y>16*mm;self.footer()

    def residuals(self):
        self.header("10 / RESIDUALS","Pilot residual log","Copy per specimen | Do not adjust assumptions after holdout starts")
        m,h=self.m,self.h;y=h-46*mm
        for s in ("Sample ID: __________________ Method: _________ End: _________",
                  "Actual side read length: ________ mm  Width: ________ mm",
                  "Observer / instrument: ______________________________________________"):
            self.text(m,y,s,10);y-=7*mm
        y=self.para(m,y,"Record inputs before each fold. Preserve G for M12's second crease. Use one whole-operation residual for division; record actual crease count separately.",size=9.5,leading=12)-3*mm
        y=self.record_table(y,("No.","Op","End","Input 1","Input 2","Output","Resid.","U"),(12,24,15,23,23,23,18,18),12,7.4*mm)
        y=self.section(y-5*mm,"Uncertainty and deviations")
        for s in ("Input/output uncertainty and alignment/transfer: ____________________________",
                  "Additional handling, invalid folds or damage: ______________________________",
                  "Proposed revised allowance and evidence (pilot only): ______________________"):
            self.text(m,y,s,9);y-=7*mm
        y=self.para(m,y,"Keep signed residuals, uncertainty and failures. Sample maxima are not universally verified bounds.",size=9,leading=11,color=ACCENT,bold=True)
        assert y>16*mm;self.footer();self.c.save()


def make(out,size,label,plan,digest):
    p=StudyPacket(out/f"fujimoto-calibration-profile-{label}.pdf",size,digest)
    p.cover_v2(plan);p.profiles(plan)
    p.coupon("B12","Binary fifths / 12 folds","Target 4/5 from A. Start G = B (full edge).",[
      "Lay A onto G, crease and unfold. Lay A onto that new crease, crease and unfold.",
      "Lay B onto the newest crease, crease and unfold. Lay B onto the result, crease and unfold. Use result as new G.",
      "Repeat A,A,B,B twice more (12 folds total). Identify only the final G."],"Final read: A to G. Do not use a ruler for construction.")
    p.coupon("M12","Midpoint fifths / 12 folds","Target 4/5 from A. Start G = B; retain original G each round.",[
      "Lay A onto G; crease and unfold. Call the new crease U. Retain original G.",
      "Lay U onto original G; crease midpoint V and unfold.",
      "Lay B onto V; use result as new G. Repeat three more times (12 folds total)."],"Final read: A to G. Second crease reuses original G.")
    p.coupon("X5","Mixed exact / five folds","Target 4/5. Half, half, then far division.",[
      "Fold A onto B, unfold; fold A onto halfway crease, unfold. Last crease at depth a from A.",
      "Rotate 180 degrees (A top, B bottom). Make upper-left to lower-right diagonal by folding left edge to top. Transfer a-depth to top E; unfold.",
      "Crease current lower-left B to E; unfold. Identify intersection P with diagonal.",
      "Pinch horizontally through P with side edges aligned. Identify mark G; read from B."],"Three modeled folds for far; record actual handling and whole-division residual.")
    p.coupon("X7","Mixed refined / seven folds","Target 4/5. Same X5 construction, then two halves and exact read-end change.",[
      "Make quarter-depth a from A with two A-end halves. Rotate 180 degrees (A top, B bottom).",
      "Make descending diagonal by folding left edge to top; transfer a-depth to top E. Crease lower-left B to E; pinch horizontal through intersection P (X5 mark).",
      "Fold B onto X5 mark and unfold. Fold B onto newest mark and unfold. Identify final G.",
      "Read from A, not B. Record two cleanup residuals separately."],"Seven modeled folds. Final flip only changes reading end.")
    p.coupon("R0","Ruler baseline / same fraction","Target 4/5 from A; no fold-count equivalence.",[
      "Measure actual A-to-B length with construction ruler. Calculate four fifths.",
      "Mark that distance from A; record construction time and instrument.",
      "Give coded sample and read end to independent observer."],"Final read: A to mark; separate calibrated instrument.")
    p.coupon("K1","Known midpoint / one fold","Target 1/2 from A; separate one-fold control.",[
      "Lay A onto B with side edges aligned; crease and unfold exactly once.",
      "Identify the only crease. Do not improve it with additional folds.",
      "Record independent dimensions, both edge distances, time and damage."],"Final read: A to crease, nominal 75 mm.")
    p.measurements();p.residuals()


def logs(out,plan,digest):
    rng=random.Random(SEED)
    fields=["plan_sha256","sample_id","phase","block","order","method","read_end","target_fraction","operator","paper_batch","paper_gsm","thickness_mm",
            "measured_length_mm","measured_width_mm","mark_left_mm","mark_right_mm","u_length_mm","u_width_mm","u_mark_mm","elapsed_s","folds_actual",
            "instrument","instrument_resolution_mm","status","notes"]
    with (out/"fujimoto-calibration-profile-measurements.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader()
        for phase,n,prefix in (("pilot",3,"P"),("holdout",10,"H")):
            for block in range(1,n+1):
                order=list(METHODS);rng.shuffle(order)
                for i,code in enumerate(order,1):
                    a=plan["arms"][code]
                    w.writerow(dict(plan_sha256=digest,sample_id=f"{prefix}{block:02}-{i:02}",phase=phase,block=f"{prefix}{block:02}",order=i,
                                    method=code,read_end=a["read_end"],target_fraction=a["target_fraction"]))
    (out/"fujimoto-calibration-profile-residuals.csv").write_text(
        "plan_sha256,sample_id,operation_index,paid_index,operation,read_end,input1_mm,input2_mm,output_mm,length_mm,width_mm,u_input1_mm,u_input2_mm,u_output_mm,u_length_mm,u_width_mm,residual_mm,residual_upper_mm,actual_folds,status,notes\n")


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--output-dir",type=Path,required=True)
    out=p.parse_args().output_dir;out.mkdir(parents=True,exist_ok=True);plan=study_plan()
    body=(json.dumps(plan,indent=2,sort_keys=True)+"\n").encode();digest=hashlib.sha256(body).hexdigest()
    (out/"fujimoto-calibration-profile-plan.json").write_bytes(body)
    make(out,letter,"letter",plan,digest);make(out,A4,"a4",plan,digest);logs(out,plan,digest)
    print("PASS: 10-page Letter/A4 packets, draft plan, 78 blank records and residual-log template")
    print("Plan SHA-256:",digest)
if __name__=="__main__":main()
