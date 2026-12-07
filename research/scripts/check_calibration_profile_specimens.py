#!/usr/bin/env python3
"""Independent PDF geometry and blank-log replay (optional PyMuPDF)."""
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import fitz

CODES=("B12","M12","X5","X7","R0","K1")
UNIT=72/25.4


def check_pdf(path,width_mm,height_mm):
    doc=fitz.open(path);assert len(doc)==10;side=150*UNIT
    for i,page in enumerate(doc):
        assert abs(page.rect.width/UNIT-width_mm)<.002 and abs(page.rect.height/UNIT-height_mm)<.002
        squares=[]
        for dr in page.get_drawings():
            if dr["type"]!="s":continue
            for it in dr["items"]:
                if it[0]=="re":
                    r=it[1]
                    if abs(r.width-side)<.002 and abs(r.height-side)<.002:squares.append(r)
        if 2<=i<=7:
            assert len(squares)==1 and page.rect.contains(squares[0]);r=squares[0]
            assert CODES[i-2]+" / SPECIMEN" in page.get_text()
            assert not any(d["type"]=="s" and r.contains(d["rect"]) and d["rect"]!=r for d in page.get_drawings()),"unexpected internal target guide"
        else:assert not squares
        for b in page.get_text("dict")["blocks"]:
            for line in b.get("lines",[]):
                for span in line["spans"]:assert page.rect.contains(fitz.Rect(span["bbox"])),(i,span["text"])
    lengths=[]
    for d in doc[0].get_drawings():
        for item in d["items"]:
            if item[0]=="l":
                a,b=item[1:3];lengths.append(math.hypot(a.x-b.x,a.y-b.y)/UNIT)
    assert all(any(abs(x-t)<.002 for x in lengths) for t in (50,100)),"missing scale bars"
    print(f"PASS: {path.name}: 10 pages, six nominal 150 mm squares, no internal target paths, 50/100 mm scales")


def check_logs(root):
    body=(root/"fujimoto-calibration-profile-plan.json").read_bytes();digest=hashlib.sha256(body).hexdigest();plan=json.loads(body)
    assert plan["status"]=="draft_unexecuted_hypotheses" and set(plan["arms"])==set(CODES)
    with (root/"fujimoto-calibration-profile-measurements.csv").open(newline="") as f:records=list(csv.DictReader(f))
    assert len(records)==78 and len({r["sample_id"] for r in records})==78
    blocks={}
    for r in records:
        assert r["plan_sha256"]==digest;a=plan["arms"][r["method"]]
        assert r["read_end"]==a["read_end"] and r["target_fraction"]==a["target_fraction"]
        assert all(not r[k] for k in ("measured_length_mm","measured_width_mm","mark_left_mm","mark_right_mm",
                                      "u_length_mm","u_mark_mm","folds_actual","elapsed_s","status"))
        blocks.setdefault((r["phase"],r["block"]),[]).append(r)
    assert len(blocks)==13 and sum(phase=="pilot" for phase,_ in blocks)==3 and sum(phase=="holdout" for phase,_ in blocks)==10
    for group in blocks.values():
        assert {r["method"] for r in group}==set(CODES) and sorted(int(r["order"]) for r in group)==list(range(1,7))
    with (root/"fujimoto-calibration-profile-residuals.csv").open(newline="") as f:assert not list(csv.DictReader(f))
    print("PASS: hash-bound draft plan, 78 blank rows in 13 complete randomized blocks, empty residual log")


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("directory",type=Path);root=p.parse_args().directory
    check_pdf(root/"fujimoto-calibration-profile-a4.pdf",210,297)
    check_pdf(root/"fujimoto-calibration-profile-letter.pdf",215.9,279.4)
    check_logs(root)
if __name__=="__main__":main()
