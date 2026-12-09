#!/usr/bin/env python3
"""Export all width state/edge/objective checks for ordinary kernel replay.

Producer and independent checker are not trusted as proof premises. The
composed main theorem requires every leaf, every tree seam and the literal
question. The old partitioning and fresh replay driver are reused unchanged
apart from their engine parameters.
"""
from calibration_search_certificate import (
    Leaf, make_tree, lean_list, lean_pointer, lean_settings, lean_w,
    module_files, replay_modules, shortlex,
)
from calibration_width_optimizer import State, OPS, digest, weak, rank
from check_calibration_profiles import require
from fractions import Fraction as Q

ENGINE="FujimotoOrigami.CalibrationWidthCatalogue"
TOL="FujimotoOrigami.CalibrationWidthTolerance"
NS="Fujimoto.Calibration.WidthSearch"
FAST="FujimotoOrigami.CalibrationWidthFastCheck"


def q(x):
    x=Q(x)
    return f"({x.numerator} : ℚ)" if x.denominator==1 else f"({x.numerator} / {x.denominator} : ℚ)"


def rf(f):
    return lean_list(f"({q(a)}, {q(b)})" for a,b in f)


def lean_state(x):
    b=x.base
    return f"⟨⟨{q(b.ideal)},⟨{q(b.lo)},{q(b.hi)}⟩,{b.count},{b.paper}⟩,{rf(x.low)},{rf(x.high)}⟩"


def lean_value(o):
    p,n,b,r,t=o
    return f"⟨{p},{n},{q(b)},{q(r)},{q(t)}⟩"


def lean_entry(x,vals):
    return f"⟨{lean_state(x)},{lean_w(x.word)},{lean_value(vals[x.key()][0])}⟩"


def covers(f,x,vals):
    o,p=vals[f.key()][0],vals[x.key()][0]
    return weak(o,p) and (o!=p or shortlex(f.word)<=shortlex(x.word))


def build_tree(states,block_size):
    require(1<=block_size<=64,"block size must be 1..64")
    by_depth={}
    for x in states:
        by_depth.setdefault(x.base.count,[]).append(x)
    leaves=[]
    for d,layer in sorted(by_depth.items()):
        layer.sort(key=State.key)
        leaves.extend(Leaf(d,tuple(layer[i:i+block_size])) for i in range(0,len(layer),block_size))
    root=make_tree(leaves)
    ptr={};nodes=[]
    def visit(node,path):
        if isinstance(node,Leaf):
            for i,x in enumerate(node.states):
                require(x.key() not in ptr,"duplicate width key")
                ptr[x.key()]=(path,i)
        else:
            visit(node.left,path+(False,));visit(node.right,path+(True,))
        node.name=f"b{len(nodes)}";nodes.append(node)
    visit(root,())
    return root,nodes,ptr


def source(s,report,states,vals,front,chosen,block_size):
    require(all(lo==hi for lo,hi in vals.values()),"not an exact catalogue")
    root,nodes,ptr=build_tree(states,block_size)
    by_key={x.key():x for x in states}
    def expr(x):
        return lean_entry(x,vals)
    def maybe(x):
        return "none" if x is None else "some "+expr(x)
    def ticket(x):
        parent="none"
        if x.word:
            prev=State()
            for a in x.word[:-1]:
                prev=prev.advance(a,s)
                require(prev is not None,"unreachable parent")
            require(by_key[prev.key()].word==prev.word,"noncanonical parent")
            parent=f"some ({lean_pointer(ptr[prev.key()])}, Op.{x.word[-1]})"
        edges=[]
        for op in OPS:
            y=x.advance(op,s)
            edges.append("none" if y is None else "some "+lean_pointer(ptr[y.key()]))
        cover=next((i for i,f in enumerate(front) if covers(f,x,vals)),None)
        require(cover is not None,"uncovered width state")
        return "⟨"+", ".join([expr(x),parent,*edges,str(cover)])+"⟩"
    lines=[f"import {TOL}","open Fujimoto.Calibration",f"open {NS}",
           "set_option maxRecDepth 12000","set_option maxHeartbeats 30000000",
           "","namespace CalibrationReplay",
           f"-- Canonical JSON SHA256: {digest(report)}",
           f"-- Base {report['source_base']}; catalogue {report['catalogue_sha256']}",
           f"def cfg : Settings := {lean_settings(s)}",
           "def front : List Witness := "+lean_list(expr(x) for x in front),
           "def chosen : Option Witness := "+maybe(chosen),""]
    for node in nodes:
        if isinstance(node,Leaf):
            lines.append(f"def {node.name} : Book := .leaf {node.depth} [\n  "+
                         ",\n  ".join(ticket(x) for x in node.states)+"]")
        else:
            lines.append(f"def {node.name} : Book := .fork {node.left.name} {node.right.name}")
    lines += [f"def book : Book := {root.name}",""]
    for node in nodes:
        proof=(f"checkPartFast_sound (by decide +kernel : checkPartFast cfg book front {node.name} = true)") if isinstance(node,Leaf) else (
            f"check_fork checked_{node.left.name} checked_{node.right.name} (by decide +kernel)")
        lines.append(f"private theorem checked_{node.name} : checkPart cfg book front {node.name} = true := {proof}")
    lines += [
        "",
        "theorem certificate : Certificate cfg book front chosen where",
        "  config := by decide +kernel",
        "  root := ⟨"+lean_pointer(ptr[State().key()])+", by decide +kernel⟩",
        f"  closed := checked_{root.name}",
        "  frontier := by decide +kernel",
        "  selection := by decide +kernel",
        "",
        "theorem exact_states (x : State) :",
        "    (∃ r ∈ book.rows, r.entry.state = x) ↔ ∃ w, run cfg State.initial w = some x :=",
        "  certificate_exact certificate x",
        "theorem all_objectives_exact (w : List Op) (x : State) (hw : run cfg State.initial w = some x) :",
        "    Exact cfg x := every_word_exact certificate hw",
        "theorem exact_frontier (o : Objective) :",
        "    (∃ a ∈ front, a.value = o) ↔",
        "      ∃ w : Witness, Admitted cfg w ∧ w.value = o ∧",
        "        ∀ v : Witness, Admitted cfg v → ¬ v.value.Strict o :=",
        "  frontier_exact certificate o",
        "theorem canonical_states (r : Ticket) (hr : r ∈ book.rows) (w : List Op)",
        "    (hw : run cfg State.initial w = some r.entry.state) : Search.wordKey r.entry.word ≤ Search.wordKey w :=",
        "  certificate_canonical certificate hr hw",
        "theorem canonical_front (a : Witness) (ha : a ∈ front) (w : Witness)",
        "    (hw : Admitted cfg w) (he : w.value = a.value) :",
        "    Search.wordKey a.word ≤ Search.wordKey w.word := frontier_canonical certificate ha hw he",
        "theorem exact_paid_zero (x : State) : InLayer book 0 x ↔ x = State.initial ∨ x = State.initial.mirror :=",
        "  layer_zero certificate x",
        "theorem exact_paid_successor (n : ℕ) (x : State) :",
        "    InLayer book (n+1) x ↔ ∃ y, InLayer book n y ∧ ∃ op, op ≠ .flip ∧",
        "      ∃ z, advance cfg y op = some z ∧ (x = z ∨ x = z.mirror) :=",
        "  layer_succ certificate n x",
        "theorem source_coverage (w : List Op) (J : Interval ℚ)",
        "    (hc : Profile.checked (Profile.normalize cfg.lengthLo (cfg.steps 0 w)) ⟨1,1⟩ = some J)",
        "    (hn : programCharge 1 1 w ≤ cfg.countBudget)",
        "    (hp : programCharge cfg.divisionCost cfg.halfCost w ≤ cfg.paperBudget) :",
        "    ∃ r ∈ book.rows, run cfg State.initial w = some r.entry.state ∧ r.entry.state.base.box = J ∧",
        "      Search.wordKey r.entry.word ≤ Search.wordKey w := original_program_covered certificate w J hc hn hp",
        "theorem distinct_states : (book.rows.map Ticket.key).Nodup := certificate_unique certificate",
        "theorem distinct_objectives : (front.map Witness.value).Nodup := frontier_distinct certificate",
        "theorem counts_are_exact (n : ℕ) :",
        "    book.countAt n = (book.rows.filter fun r => decide (r.entry.state.base.paid = n)).length :=",
        "  certificate_paid_count certificate n",
        "theorem reported_levels : (List.range (cfg.countBudget + 1)).map (fun n => book.countAt n) = "+
        lean_list(map(str,report["states_by_paid_level"]))+" := by decide +kernel",
        "theorem reported_vectors : front.map Witness.value = "+
        lean_list(lean_value(vals[x.key()][0]) for x in front)+" := by decide +kernel",
        f"theorem reported_frontier_size : front.length = {len(front)} := by decide +kernel",
        "theorem reported_acceptances : front.map (fun w => decide (Accepted cfg w)) = "+
        lean_list(str(vals[x.key()][0][-1]<=s.tolerance_mm).lower() for x in front)+" := by decide +kernel",
    ]
    audited=["certificate","exact_states","all_objectives_exact","exact_frontier","canonical_states",
             "canonical_front","exact_paid_zero","exact_paid_successor","source_coverage","distinct_states",
             "distinct_objectives","counts_are_exact","reported_levels","reported_vectors",
             "reported_frontier_size","reported_acceptances"]
    def selection(prefix,cert,cfg,x):
        name=f"{prefix}_result"
        if x is None:
            lines.extend([f"theorem {name} (w : List Op) (x : State) (hw : run {cfg} State.initial w = some x) :",
                          f"    ¬ Robust {cfg} w := nothing_robust {cert} w x hw"])
        else:
            w=f"{prefix}_witness"
            lines.extend([f"def {w} : Witness := {expr(x)}",
                          f"theorem {name} : Admitted {cfg} {w} ∧ Robust {cfg} {w}.word ∧",
                          f"    ∀ v : Witness, Admitted {cfg} v → Robust {cfg} v.word → rank {w} ≤ rank v :=",
                          f"  selected_robust_optimal {cert}",
                          f"theorem {prefix}_attainment :",
                          f"    ∃ L d : ℝ, ({cfg}.lengthLo:ℝ) ≤ L ∧ L ≤ ({cfg}.lengthHi:ℝ) ∧",
                          f"      Profile.PhysicalRuns L (({cfg}.steps 0 {w}.word).map Profile.Step.toReal) L d ∧",
                          f"      |d-Search.physicalTarget {cfg} L| = ({w}.value.total:ℝ) := by",
                          f"  have ha := {name}.1",
                          f"  have h := (exact_attainment {cert}.config ha.1 (every_word_exact {cert} ha.1)).2",
                          f"  rw [ha.2]",
                          f"  exact h"])
            audited.append(f"{prefix}_attainment")
        audited.append(name)
    selection("selected","certificate","cfg",chosen)
    for i,comparison in enumerate(report["tolerance_comparison"]):
        tol=Q(comparison["tolerance_mm"])
        if tol==s.tolerance_mm:
            continue
        x=next((x for x in front if vals[x.key()][0][-1]<=tol),None)
        tag=f"threshold{i}"
        lines += [f"def {tag}Cfg : Settings := cfg.withTolerance {q(tol)}",
                  f"def {tag}Chosen : Option Witness := {maybe(x)}",
                  f"theorem {tag}Cert : Certificate {tag}Cfg book front {tag}Chosen :=",
                  f"  certificate_tolerance certificate {q(tol)} {tag}Chosen (by decide +kernel) (by decide +kernel)"]
        audited.append(f"{tag}Cert")
        selection(tag,f"{tag}Cert",f"{tag}Cfg",x)
    lines += ["","end CalibrationReplay",""]
    lines += ["#print axioms CalibrationReplay."+t for t in audited]
    return "\n".join(lines)+"\n"


def export(s,report,states,vals,front,chosen,directory,block_size=16,group_size=24):
    return module_files(source(s,report,states,vals,front,chosen,block_size),directory,group_size,
                        engine_module=ENGINE,engine_namespace=NS,check_imports=(FAST,))
