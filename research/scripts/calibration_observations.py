#!/usr/bin/env python3
"""Classify measurements separately from conditional model predictions.
The plan hash binds records to plan bytes; it is not a signature or a freeze
authorization. Missing and failed rows are never counted as successes.
"""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path


def classify(e,u,threshold):
    if u<0 or threshold<0:raise ValueError("negative uncertainty or tolerance")
    lo,hi=max(Q(0),abs(e)-u),abs(e)+u
    return lo,hi,"within" if hi<=threshold else "outside" if lo>threshold else "inconclusive"


def width_status(measured,u,lower,upper):
    if not 0<lower<=upper or u<0 or measured-u<=0:raise ValueError("invalid width measurement or band")
    if lower<=measured-u and measured+u<=upper:return "contained"
    if measured+u<lower or measured-u>upper:return "outside"
    return "inconclusive"


def measure(d,L,target,ud,uL,tol,kind="actual_fraction",nominal_length=None):
    if not (0<=target<=1 and L>0 and 0<=d<=L and ud>=0 and uL>=0):raise ValueError("invalid measurement")
    if kind=="actual_fraction":e,u=d-target*L,ud+abs(target)*uL
    elif kind=="nominal_distance" and nominal_length is not None and nominal_length>0:e,u=d-target*nominal_length,ud
    else:raise ValueError("invalid target kind")
    low,high,decision=classify(e,u,tol)
    return dict(signed_error_mm=str(e),error_uncertainty_mm=str(u),abs_error_lower_mm=str(low),
                abs_error_upper_mm=str(high),tolerance_decision=decision)


def evaluate(plan,digest,record):
    if record["plan_sha256"]!=digest:raise ValueError("study-plan substitution")
    arm=plan["arms"][record["method"]]
    if record["target_fraction"]!=arm["target_fraction"] or record["read_end"]!=arm["read_end"]:
        raise ValueError("arm/target/reading-end substitution")
    if record["status"] in ("","failed","damaged"):
        return dict(tolerance_decision="missing" if not record["status"] else "failed",model_comparison="not_evaluated")
    if record["status"]!="completed":raise ValueError("unknown completion status")
    L,W,dl,dr,uL,uD=map(lambda k:Q(record[k]),("measured_length_mm","measured_width_mm","mark_left_mm","mark_right_mm","u_length_mm","u_mark_mm"))
    if W<=0 or not (0<=dl<=L and 0<=dr<=L):raise ValueError("invalid measured endpoints or width")
    band=width_status(L,uL,Q(plan["length_lo_mm"]),Q(plan["length_hi_mm"]))
    out=measure((dl+dr)/2,L,Q(arm["target_fraction"]),uD,uL,Q(plan["tolerance_mm"]))
    out.update(width_band=band,edge_difference_mm=str(abs(dl-dr)))
    if arm["predicted_bound_mm"] is None:result="unmodeled_control"
    elif band!="contained":result="width_band_not_confirmed"
    else:
        low,high=Q(out["abs_error_lower_mm"]),Q(out["abs_error_upper_mm"]);bound=Q(arm["predicted_bound_mm"])
        result=("inconsistent_if_other_assumptions_hold" if low>bound else
                "compatible_not_validation" if high<=bound else "measurement_inconclusive")
    out["model_comparison"]=result
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plan",required=True,type=Path);p.add_argument("--observations",required=True,type=Path)
    p.add_argument("--output",required=True,type=Path);a=p.parse_args()
    body=a.plan.read_bytes();digest=hashlib.sha256(body).hexdigest();plan=json.loads(body)
    with a.observations.open(newline="") as f:
        reader=csv.DictReader(f);keys=list(reader.fieldnames or []);rows=list(reader)
    ids=[r["sample_id"] for r in rows]
    if len(set(ids))!=len(ids):raise SystemExit("duplicate sample IDs")
    extras=["signed_error_mm","error_uncertainty_mm","abs_error_lower_mm","abs_error_upper_mm",
            "tolerance_decision","width_band","edge_difference_mm","model_comparison"]
    result=[dict(row,**evaluate(plan,digest,row)) for row in rows]
    with a.output.open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=keys+[k for k in extras if k not in keys]);w.writeheader();w.writerows(result)
    print(f"PASS: {len(result)} registered rows; {sum(r['tolerance_decision']=='missing' for r in result)} missing; no missing row treated as a success")
if __name__=="__main__":main()
