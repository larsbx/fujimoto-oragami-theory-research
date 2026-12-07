#!/usr/bin/env python3
"""Independent integer-pair replay and complete bounded objective reconstruction.
No import of the producer or original optimizer. Witness soundness is also proved
in Lean; the finite search implementation's optimality is not a Lean theorem.
"""
from collections import deque
from fractions import Fraction as Q
import argparse
import json
from pathlib import Path

SCHEMA='fujimoto-reference-calibration/v1'
SOURCE='c9316a4bb7dc2941b71413ac5d5b50207bf2491b'
MODEL='Fujimoto.Calibration.ReferenceMarks/v1'
ORDER='paper, count, total_bound, ideal_error, model_error, witness'
OPS=('half','near','far','flip')
FRACTIONS={'target','length_mm','tolerance_mm','half_error_mm','division_error_mm'}
INTEGERS={'count_budget','paper_budget','division_cost','half_cost'}

def require(ok,why):
    if not ok: raise ValueError(why)

def load_json(path):
    def unique(pairs):
        result={}
        for k,v in pairs:
            require(k not in result,'duplicate JSON key');result[k]=v
        return result
    return json.loads(path.read_text(),object_pairs_hook=unique)

def settings(raw):
    require(type(raw) is dict and set(raw)==FRACTIONS|INTEGERS,'settings fields')
    s={}
    for k in FRACTIONS:
        require(type(raw[k]) is str,'rational string required');v=Q(raw[k]);require(str(v)==raw[k],'noncanonical rational');s[k]=v
    for k in INTEGERS:
        require(type(raw[k]) is int,'integer required');s[k]=raw[k]
    require(0<=s['target']<=1 and s['length_mm']>0,'domain')
    require(min(s[k] for k in FRACTIONS-{'target','length_mm'})>=0,'negative allowance')
    require(0<=s['count_budget']<=8 and 0<=s['paper_budget']<=24,'budget')
    require(1<=s['division_cost']<=24 and 1<=s['half_cost']<=24,'weights')
    return s

def f(op,x):
    require(0<=x<=1,'illegal input')
    a,b=x.numerator,x.denominator
    if op=='half':return Q(a,2*b)
    if op=='near':return Q(a,a+b)
    if op=='far':return Q(b,a+b)
    if op=='flip':return Q(b-a,b)
    raise ValueError('unknown operation')

def transition(state,op,s):
    v,lo,hi,p=state;require(0<=lo<=v<=hi<=1,'illegal prefix')
    p += 0 if op=='flip' else s['half_cost'] if op=='half' else s['division_cost']
    if p>s['paper_budget']:return None
    eps=(Q(0) if op=='flip' else s['half_error_mm'] if op=='half' else s['division_error_mm'])/s['length_mm']
    x,y=f(op,lo),f(op,hi);v=f(op,v);lo,hi=min(x,y)-eps,max(x,y)+eps
    return (v,lo,hi,p) if 0<=lo<=v<=hi<=1 else None

def objective(state,n,s):
    v,lo,hi,p=state;t=s['target'];return p,n,abs(v-t),max(abs(v-lo),abs(v-hi)),max(abs(lo-t),abs(hi-t))

def snapshot(x,n):
    v,lo,hi,p=x;return dict(ideal=str(v),interval=[str(lo),str(hi)],paid_count=n,paper_cost=p)

def replay_row(r,s):
    w=r['program'];require(type(w) is list and all(type(op) is str and op in OPS for op in w),'program')
    require(len(w)<=2*s['count_budget']+1,'witness length')
    x=(Q(1),Q(1),Q(1),0);n=0;trace=[snapshot(x,n)]
    for op in w:
        n+=int(op!='flip');require(n<=s['count_budget'],'paid budget');x=transition(x,op,s);require(x is not None,'prefix or paper budget');trace.append(snapshot(x,n))
    p,c,b,e,t=objective(x,n,s);L=s['length_mm']
    want=dict(program=w,**snapshot(x,n),ideal_error=str(b),model_error=str(e),total_bound=str(t),
        ideal_error_mm=str(b*L),model_error_mm=str(e*L),total_bound_mm=str(t*L),exact_ideal=b==0,accepted=t*L<=s['tolerance_mm'],trace=trace)
    require(json.dumps(want,sort_keys=True)==json.dumps(r,sort_keys=True),'trace or result mismatch')
    return p,c,b,e,t

def inverse_minimum(t):
    c=lambda x:min(x,1-x);queue=deque([(c(t),0)]);seen={c(t)}
    while queue:
        x,n=queue.popleft()
        if x==0:return n
        for p in (c(2*x),c(x/(1-x))):
            if p not in seen:seen.add(p);queue.append((p,n+1))
    raise ValueError('inverse unreachable')

def pareto_add(frontier,v):
    weak=lambda a,b:all(x<=y for x,y in zip(a,b))
    if any(weak(k,v) for k in frontier):return
    frontier.difference_update({k for k in frontier if weak(v,k)});frontier.add(v)

def full_frontier(s):
    layer={(Q(1),Q(1),Q(1),0),(Q(0),Q(0),Q(0),0)};counts=[];frontier=set()
    for n in range(s['count_budget']+1):
        counts.append(len(layer))
        for x in layer:pareto_add(frontier,objective(x,n,s))
        if n==s['count_budget']:break
        nxt=set()
        for x in layer:
            for op in ('near','far','half'):
                r=transition(x,op,s)
                if r is not None:
                    nxt.add(r);v,lo,hi,p=r;nxt.add((1-v,1-hi,1-lo,p))
        layer=nxt
    return counts,frontier

def check(c,full=True):
    require(set(c)=={'schema','source_base','model','settings','selection_order','states_by_paid_level','ideal_count_oracle','pareto','selected','status'},'fields')
    require((c['schema'],c['source_base'],c['model'],c['selection_order'])==(SCHEMA,SOURCE,MODEL,ORDER),'source/model/schema mismatch')
    s=settings(c['settings']);rows=c['pareto'];require(type(rows) is list and rows,'empty frontier')
    os=[replay_row(r,s) for r in rows];frontier=set()
    for o in os:pareto_add(frontier,o)
    require(len(frontier)==len(os),'duplicate/dominated witness')
    def rank(pair):
        (p,n,b,e,t),r=pair;return p,n,t,b,e,len(r['program']),tuple(r['program'])
    require(rows==[r for _,r in sorted(zip(os,rows),key=rank)],'rank')
    chosen=next((r for r in rows if r['accepted']),None)
    require(json.dumps(chosen,sort_keys=True)==json.dumps(c['selected'],sort_keys=True),'selection mismatch')
    require(c['status']==('within_model_tolerance' if chosen else 'no_witness_within_declared_budgets'),'status')
    o=c['ideal_count_oracle']
    if s['target'].denominator<=4096:
        require(type(o) is dict and set(o)=={'ideal_only_minimum_paid_count','program'},'oracle fields')
        v=Q(1);w=o['program'];require(type(w) is list and all(op in OPS for op in w),'oracle program')
        for op in w:v=f(op,v)
        n=inverse_minimum(s['target']);require(v==s['target'] and sum(op!='flip' for op in w)==n and o['ideal_only_minimum_paid_count']==n,'oracle mismatch')
    else:require(o is None,'out-of-scope oracle')
    counts=c['states_by_paid_level'];require(type(counts) is list and len(counts)==s['count_budget']+1 and all(type(n) is int and n>=0 for n in counts),'counts')
    if full:
        expected,objects=full_frontier(s);require(counts==expected,'state levels');require(frontier==objects,'incomplete frontier')
    return len(os),sum(counts)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path);p.add_argument('--witness-only',action='store_true');a=p.parse_args()
    try:n,states=check(load_json(a.file),not a.witness_only)
    except (ValueError,TypeError,KeyError,ZeroDivisionError) as e:p.exit(1,'REFUSED: '+str(e)+'\n')
    print(f'PASS: {n} interval witnesses; '+('witness-only' if a.witness_only else f'independent full reconstruction of {states} states'))
if __name__=='__main__':main()
