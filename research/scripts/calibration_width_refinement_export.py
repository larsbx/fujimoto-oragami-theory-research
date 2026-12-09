#!/usr/bin/env python3
"""Ordinary-kernel replay of interval covers and actual-real objectives.

Only retained upper vectors and closure/canonicality/lower checks on every
literal row are required by the catalogue theorem. Additional checks bind
the reported unresolved enclosures and the literal decision to that theorem.
"""
from calibration_search_certificate import (
    Leaf, lean_list, lean_pointer, lean_settings, lean_w, module_files, replay_modules,
)
from calibration_width_export import build_tree, lean_state, lean_value, NS
from calibration_width_optimizer import State, OPS, digest
from check_calibration_profiles import require

ENGINE = "FujimotoOrigami.CalibrationWidthIntervalCatalogue"
HEADER = "theorem certificate : IntervalCatalogue.Certificate cfg depth book front where"


def source(s,report,states,vals,front,covers,chosen,block_size):
    root,nodes,ptr=build_tree(states,block_size)
    by_key={x.key():x for x in states}
    def entry(x,which):
        return f"⟨{lean_state(x)},{lean_w(x.word)},{lean_value(vals[x.key()][which])}⟩"
    def ticket(x):
        parent="none"
        if x.word:
            prev=State()
            for op in x.word[:-1]:
                prev=prev.advance(op,s)
                require(prev is not None,"parent unreachable")
            require(by_key[prev.key()].word==prev.word,"noncanonical parent")
            parent=f"some ({lean_pointer(ptr[prev.key()])}, Op.{x.word[-1]})"
        edges=[]
        for op in OPS:
            y=x.advance(op,s)
            edges.append("none" if y is None else "some "+lean_pointer(ptr[y.key()]))
        return "⟨"+", ".join([entry(x,0),parent,*edges,str(covers[x.key()])])+"⟩"

    # All settings and refinement fuel are literal, externally bound query data.
    lines=[f"import {ENGINE}","open Fujimoto.Calibration",f"open {NS}",
           "set_option maxRecDepth 12000","set_option maxHeartbeats 30000000",
           "","namespace CalibrationReplay",
           f"-- Canonical JSON SHA256: {digest(report)}",
           f"-- Base {report['source_base']}, checkpoint {report['checkpoint_tree']}",
           f"-- Catalogue {report['catalogue_sha256']}",
           f"def cfg : Settings := {lean_settings(s)}",
           f"def depth : ℕ := {report['depth']}",
           "def front : List Witness := "+lean_list(entry(x,2) for x in front)]
    if chosen is not None:
        require(report["decision"]=="chosen","inconsistent selected witness")
        lines += ["def chosenWitness : Witness := "+entry(chosen,2),
                  "def outcome : IntervalCatalogue.Decision := .chosen chosenWitness"]
    else:
        require(report["decision"] in ("refused","unresolved"),"inconsistent outcome")
        lines += ["def outcome : IntervalCatalogue.Decision := ."+report["decision"]]
    lines += [""]
    for node in nodes:
        if isinstance(node,Leaf):
            lines.append(f"def {node.name} : Book := .leaf {node.depth} [\n  "+
                         ",\n  ".join(ticket(x) for x in node.states)+"]")
        else:
            lines.append(f"def {node.name} : Book := .fork {node.left.name} {node.right.name}")
    lines += [f"def book : Book := {root.name}",""]
    for node in nodes:
        proof=("by decide +kernel" if isinstance(node,Leaf) else
               f"IntervalCatalogue.check_fork checked_{node.left.name} checked_{node.right.name} (by decide +kernel)")
        lines.append(f"private theorem checked_{node.name} : IntervalCatalogue.checkPart cfg depth book front {node.name} = true := {proof}")
    lines += ["",HEADER,
              "  config := by decide +kernel",
              "  root := ⟨"+lean_pointer(ptr[State().key()])+", by decide +kernel⟩",
              f"  closed := checked_{root.name}",
              "  frontier := by decide +kernel",
              "",
              "theorem exact_states (x : State) :",
              "    (∃ r ∈ book.rows, r.entry.state = x) ↔ ∃ w, run cfg State.initial w = some x :=",
              "  IntervalCatalogue.certificate_exact certificate x",
              "theorem canonical_states (r : Ticket) (hr : r ∈ book.rows) (w : List Op)",
              "    (hw : run cfg State.initial w = some r.entry.state) : Search.wordKey r.entry.word ≤ Search.wordKey w :=",
              "  IntervalCatalogue.certificate_canonical certificate hr hw",
              "theorem source_coverage (w : List Op) (J : Interval ℚ)",
              "    (hc : Profile.checked (Profile.normalize cfg.lengthLo (cfg.steps 0 w)) ⟨1,1⟩ = some J)",
              "    (hn : programCharge 1 1 w ≤ cfg.countBudget)",
              "    (hp : programCharge cfg.divisionCost cfg.halfCost w ≤ cfg.paperBudget) :",
              "    ∃ r ∈ book.rows, run cfg State.initial w = some r.entry.state ∧ r.entry.state.base.box = J ∧",
              "      Search.wordKey r.entry.word ≤ Search.wordKey w := IntervalCatalogue.original_program_covered certificate w J hc hn hp",
              "theorem distinct_states : (book.rows.map Ticket.key).Nodup := IntervalCatalogue.certificate_unique certificate",
              "theorem counts_are_exact (n : ℕ) :",
              "    book.countAt n = (book.rows.filter fun r => decide (r.entry.state.base.paid = n)).length :=",
              "  IntervalCatalogue.certificate_paid_count certificate n",
              "theorem reported_levels : (List.range (cfg.countBudget + 1)).map (fun n => book.countAt n) = "+
              lean_list(map(str,report["states_by_paid_level"]))+" := by decide +kernel",
              "theorem reported_upper : front.map Witness.value = "+
              lean_list(lean_value(vals[x.key()][2]) for x in front)+" := by decide +kernel",
              "theorem reported_lower : front.map (fun a => refinedLower cfg a.state depth) = "+
              lean_list(lean_value(vals[x.key()][1]) for x in front)+" := by decide +kernel",
              "theorem reported_sampled : front.map (fun a => sampledLower cfg a.state depth) = "+
              lean_list(lean_value(vals[x.key()][0]) for x in front)+" := by decide +kernel",
              f"theorem reported_frontier_size : front.length = {len(front)} := by decide +kernel",
              "theorem outer_coverage (w : List Op) (x : State) (v : RealObjective)",
              "    (hw : run cfg State.initial w = some x) (hv : Actual cfg x v) :",
              "    ∃ a ∈ front, ∃ av, Actual cfg a.state av ∧ av.Weak v ∧",
              "      (av=v → Search.wordKey a.word ≤ Search.wordKey w) :=",
              "  IntervalCatalogue.outer_cover certificate hw hv",
              "theorem reported_gate : IntervalCatalogue.exactFrontCheck cfg depth front = "+
              str(report["exact_frontier"]).lower()+" := by decide +kernel",
              "theorem checked_decision : IntervalCatalogue.decisionCheck cfg depth front outcome = true := by decide +kernel"]
    audited=["certificate","exact_states","canonical_states","source_coverage","distinct_states","counts_are_exact",
             "reported_levels","reported_upper","reported_lower","reported_sampled","reported_frontier_size",
             "outer_coverage","reported_gate","checked_decision"]
    if report["exact_frontier"]:
        lines += [
             "theorem exact_frontier (v : RealObjective) :",
             "    (∃ a ∈ front, RealObjective.ofRat a.value=v) ↔",
             "      (∃ w x, run cfg State.initial w=some x ∧ Actual cfg x v) ∧ IntervalCatalogue.Nondominated cfg v :=",
             "  IntervalCatalogue.exact_frontier certificate reported_gate v",
             "theorem canonical_front (a : Witness) (ha : a ∈ front) (w : List Op) (x : State)",
             "    (hw : run cfg State.initial w=some x) (hv : Actual cfg x (RealObjective.ofRat a.value)) :",
             "    Search.wordKey a.word ≤ Search.wordKey w :=",
             "  IntervalCatalogue.exact_front_canonical certificate reported_gate ha hw hv"]
        audited += ["exact_frontier","canonical_front"]
    if chosen is not None:
        lines += [
             "theorem selected_result : run cfg State.initial chosenWitness.word=some chosenWitness.state ∧",
             "    Robust cfg chosenWitness.word ∧ ∃ cv, Actual cfg chosenWitness.state cv ∧",
             "      ∀ w x v, run cfg State.initial w=some x → Actual cfg x v → Robust cfg w →",
             "        IntervalCatalogue.RealRankLE cv chosenWitness.word v w :=",
             "  IntervalCatalogue.selected_robust_optimal (c := chosenWitness) certificate checked_decision"]
        audited += ["selected_result"]
    elif report["decision"]=="refused":
        lines += [
             "theorem refused_result (w : List Op) (x : State) (hw : run cfg State.initial w=some x) :",
             "    ¬ Robust cfg w := IntervalCatalogue.refused_all certificate checked_decision hw"]
        audited += ["refused_result"]
    elif report["safe_candidate_not_optimal"] is not None:
        safe=next(x for x in front if list(x.word)==report["safe_candidate_not_optimal"]["program"])
        lines += [
             "def safeWitness : Witness := "+entry(safe,2),
             "theorem safe_only : Robust cfg safeWitness.word :=",
             "  IntervalCatalogue.retained_robust certificate (by decide +kernel) (by decide +kernel)"]
        audited += ["safe_only"]
    # Bind every unresolved report row to a literal rigorous enclosure, even
    # when it is irrelevant to the exact frontier. No false exact theorem.
    for i,x in enumerate(x for x in states if vals[x.key()][1]!=vals[x.key()][2]):
        tag=f"uncertain{i}"
        lines += [
            f"def {tag} : State := {lean_state(x)}",
            f"def {tag}Word : List Op := {lean_w(x.word)}",
            f"def {tag}Lower : Objective := {lean_value(vals[x.key()][1])}",
            f"def {tag}Upper : Objective := {lean_value(vals[x.key()][2])}",
            f"theorem {tag}_literal : run cfg State.initial {tag}Word = some {tag} ∧",
            f"    refinedLower cfg {tag} depth = {tag}Lower ∧ refinedUpper cfg {tag} depth = {tag}Upper ∧",
            f"    {tag}Lower ≠ {tag}Upper := by decide +kernel",
            f"theorem {tag}_enclosure : ∃ v, Actual cfg {tag} v ∧",
            f"    (RealObjective.ofRat {tag}Lower).Weak v ∧ v.Weak (RealObjective.ofRat {tag}Upper) := by",
            f"  obtain ⟨v,hv⟩ := actual_exists certificate.config {tag}_literal.1",
            f"  have h := actual_refined certificate.config {tag}_literal.1 hv depth",
            f"  rw [{tag}_literal.2.1,{tag}_literal.2.2.1] at h",
            "  exact ⟨v,hv,h⟩"]
        audited += [f"{tag}_literal",f"{tag}_enclosure"]
    lines += ["","end CalibrationReplay",""]
    lines += ["#print axioms CalibrationReplay."+t for t in audited]
    return "\n".join(lines)+"\n"


def export(s,report,states,vals,front,covers,chosen,directory,block_size=16,group_size=24):
    return module_files(source(s,report,states,vals,front,covers,chosen,block_size),directory,group_size,
                        engine_module=ENGINE,engine_namespace=NS,certificate_header=HEADER)
