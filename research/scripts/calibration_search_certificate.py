#!/usr/bin/env python3
"""Export v2 finite-search evidence for ordinary Lean kernel replay.

The full Python checker remains a separate gate. This exporter is untrusted:
Lean checks exact word replay, all four successor decisions and references,
distinct state keys, canonical shortlex comparisons, Pareto coverage, the
frontier objective vectors, and selection. A separate expected settings input
binds the question to be certified (a coherent other question is not an answer).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from calibration_profiles import ProfileSettings, objective, lean_q, lean_w
from calibration_selector import reachable, replay, State
from check_calibration_profiles import check, load_json, parse_settings, reconstruct_layers, require

OPS = ("half", "near", "far", "flip")
CASES = {
    "fraction": ProfileSettings(),
    "nominal": replace(ProfileSettings(), target_kind="nominal_distance", tolerance_mm=Q("1.02")),
    "nominal-refused": replace(ProfileSettings(), target_kind="nominal_distance"),
}


def bind_settings(cert, expected):
    """Strict field/domain validation and explicit question identity."""
    actual = parse_settings(cert["settings"])
    want = parse_settings(expected)
    require(actual == want, "settings substitution: certificate is for a different question")
    # parse_settings checks canonical rationals, types and every profile entry.
    return ProfileSettings(**{
        k: tuple(v) if isinstance(v, list) else v for k, v in want.items()
    })


def shortlex(word):
    return len(word), tuple(word)


def state_order(x):
    return x.count, x.paper, x.ideal, x.lo, x.hi


def state_from_row(row):
    return State(Q(row["ideal"]), *map(Q, row["interval"]), row["paid_count"],
                 row["paper_cost"], tuple(row["program"]))


def covers(a, x, settings):
    o, p = objective(a, settings), objective(x, settings)
    return all(i <= j for i, j in zip(o, p)) and (o != p or shortlex(a.program) <= shortlex(x.program))


@dataclass
class Leaf:
    depth: int
    states: tuple[State, ...]
    name: str = ""


@dataclass
class Fork:
    left: Leaf | Fork
    right: Leaf | Fork
    name: str = ""


def make_tree(leaves):
    if len(leaves) == 1:
        return leaves[0]
    mid = len(leaves) // 2
    return Fork(make_tree(leaves[:mid]), make_tree(leaves[mid:]))


def catalogue(settings, block_size=16):
    """Deterministic exact state order; retain both endpoint coordinates."""
    if not 1 <= block_size <= 64:
        raise ValueError("block size must be 1..64")
    leaves = []
    independent = reconstruct_layers(parse_settings(settings.data()))
    for depth, layer in enumerate(reachable(settings)):
        n, other = next(independent)
        require(depth == n and {(x.ideal, x.lo, x.hi, x.paper): x.program for x in layer} == other,
                "producer/independent full state map disagreement")
        states = sorted(layer, key=state_order)
        # Omit empty blocks; counts are checked by depth, not by block number.
        for k in range(0, len(states), block_size):
            leaves.append(Leaf(depth, tuple(states[k:k + block_size])))
    require(next(independent, None) is None, "independent paid layer omitted")
    root = make_tree(leaves)
    pointers = {}
    postorder = []

    def visit(node, path):
        if isinstance(node, Leaf):
            for index, x in enumerate(node.states):
                require(x.key() not in pointers, "duplicate key in producer catalogue")
                pointers[x.key()] = (path, index)
        else:
            visit(node.left, path + (False,))
            visit(node.right, path + (True,))
        node.name = f"b{len(postorder)}"
        postorder.append(node)

    visit(root, ())
    return root, postorder, pointers


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def lean_pointer(ref):
    path, index = ref
    return f"⟨{lean_list(str(x).lower() for x in path)}, {index}⟩"


def lean_state(x):
    return f"⟨{lean_q(x.ideal)}, ⟨{lean_q(x.lo)}, {lean_q(x.hi)}⟩, {x.count}, {x.paper}⟩"


def lean_entry(x):
    return f"⟨{lean_state(x)}, {lean_w(x.program)}⟩"


def lean_obj(row):
    return f"⟨{row['paper_cost']}, {row['paid_count']}, {lean_q(row['ideal_bound_mm'])}, {lean_q(row['model_bound_mm'])}, {lean_q(row['total_bound_mm'])}⟩"


def lean_settings(s):
    kind = ".actualFraction" if s.target_kind == "actual_fraction" else ".nominalDistance"
    return (
        "{ target := " + lean_q(s.target) + ", kind := " + kind +
        ", nominalLength := " + lean_q(s.nominal_length_mm) +
        ", lengthLo := " + lean_q(s.length_lo_mm) + ", lengthHi := " + lean_q(s.length_hi_mm) +
        ", tolerance := " + lean_q(s.tolerance_mm) +
        ", halfProfile := " + lean_list(map(lean_q, s.half_profile_mm)) +
        ", divisionProfile := " + lean_list(map(lean_q, s.division_profile_mm)) +
        f", countBudget := {s.count_budget}, paperBudget := {s.paper_budget}, "
        f"divisionCost := {s.division_cost}, halfCost := {s.half_cost} }}"
    )


def certificate_source(cert, expected, block_size=24, alternate=None, alternate_expected=None):
    s = bind_settings(cert, expected)
    check(cert)  # retained independent full reconstruction (not a proof premise)
    alt = None
    if alternate is not None:
        require(alternate_expected is not None, "alternate expected question required")
        alt = bind_settings(alternate, alternate_expected)
        check(alternate)
        require(replace(alt, tolerance_mm=s.tolerance_mm) == s, "alternate may change only tolerance")
        strip = lambda c: [{k: v for k, v in r.items() if k != "accepted"} for r in c["pareto"]]
        require(strip(alternate) == strip(cert) and alternate["states_by_paid_level"] == cert["states_by_paid_level"],
                "alternate frontier or state substitution")
    front = tuple(map(state_from_row, cert["pareto"]))
    root, nodes, pointers = catalogue(s, block_size)
    digest = sha256(json.dumps(cert, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    src = [
        "import FujimotoOrigami.CalibrationSearchTolerance" if alt is not None else
        "import FujimotoOrigami.CalibrationSearchCertificate",
        "open Fujimoto.Calibration",
        "open Fujimoto.Calibration.Search",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 30000000",
        "",
        "namespace CalibrationReplay",
        f"-- Canonical JSON SHA256: {digest}",
        f"-- v2 source base: {cert['source_base']}; exact expected settings bound below.",
        f"def cfg : Settings := {lean_settings(s)}",
        "def front : List Witness := " + lean_list(map(lean_entry, front)),
        "def chosen : Option Witness := " + (
            "some " + lean_entry(state_from_row(cert["selected"])) if cert["selected"] else "none"),
        "",
    ]

    by_key = {x.key(): x for n in nodes if isinstance(n, Leaf) for x in n.states}

    def ticket(x):
        parent = "none"
        if x.program:
            prev = replay(x.program[:-1], s)[-1]
            # The stored canonical word must have a canonical prefix; the
            # kernel checks this parent relation and its exact transition.
            require(by_key[prev.key()].program == prev.program, "noncanonical parent prefix")
            parent = f"some ({lean_pointer(pointers[prev.key()])}, Op.{x.program[-1]})"
        links = []
        for op in OPS:
            y = x.advance(op, s)
            links.append("none" if y is None else "some " + lean_pointer(pointers[y.key()]))
        covering = next((i for i, f in enumerate(front) if covers(f, x, s)), None)
        require(covering is not None, "uncovered producer state")
        return "⟨" + ", ".join([lean_entry(x), parent, *links, str(covering)]) + "⟩"

    for node in nodes:
        if isinstance(node, Leaf):
            lines = ",\n  ".join(ticket(x) for x in node.states)
            src.append(f"def {node.name} : Book := .leaf {node.depth} [\n  {lines}]")
        else:
            src.append(f"def {node.name} : Book := .fork {node.left.name} {node.right.name}")
    src += [f"def book : Book := {root.name}", ""]

    # Compile bounded chunks separately. Each leaf sees the *same* complete book;
    # an omitted/altered row or wrong pointer fails an exact check at its source.
    for node in nodes:
        expr = "by decide +kernel" if isinstance(node, Leaf) else (
            f"check_fork checked_{node.left.name} checked_{node.right.name} (by decide +kernel)")
        src.append(f"private theorem checked_{node.name} : checkPart cfg book front {node.name} = true := {expr}")
    src += [
        "",
        "theorem certificate : Certificate cfg book front chosen where",
        "  config := by decide +kernel",
        "  root := ⟨" + lean_pointer(pointers[State().key()]) + ", by decide +kernel⟩",
        f"  closed := checked_{root.name}",
        "  frontier := by decide +kernel",
        "  selection := by decide +kernel",
        "",
        "theorem exact_states (x : State) :",
        "    (∃ r ∈ book.rows, r.entry.state = x) ↔ ∃ w, run cfg State.initial w = some x :=",
        "  certificate_exact certificate x",
        "theorem exact_frontier (o : Objective) :",
        "    (∃ a ∈ front, objective cfg a.state = o) ↔",
        "      ∃ w : Witness, run cfg State.initial w.word = some w.state ∧",
        "        objective cfg w.state = o ∧",
        "        ∀ v : Witness, run cfg State.initial v.word = some v.state → ¬ (objective cfg v.state).Strict o :=",
        "  frontier_exact certificate o",
        "theorem canonical_states (r : Ticket) (hr : r ∈ book.rows) (w : List Op)",
        "    (hw : run cfg State.initial w = some r.entry.state) : wordKey r.entry.word ≤ wordKey w :=",
        "  certificate_canonical certificate hr hw",
        "theorem canonical_front (a : Witness) (ha : a ∈ front) (w : Witness)",
        "    (hw : run cfg State.initial w.word = some w.state) (he : objective cfg w.state = objective cfg a.state) :",
        "    wordKey a.word ≤ wordKey w.word := frontier_canonical certificate ha hw he",
        "theorem exact_paid_zero (x : State) : InLayer book 0 x ↔ x = State.initial ∨ x = State.initial.mirror :=",
        "  layer_zero certificate x",
        "theorem exact_paid_successor (n : ℕ) (x : State) :",
        "    InLayer book (n+1) x ↔ ∃ y, InLayer book n y ∧ ∃ op, op ≠ .flip ∧",
        "      ∃ z, advance cfg y op = some z ∧ (x = z ∨ x = z.mirror) :=",
        "  layer_succ certificate n x",
        "theorem source_program_coverage (w : List Op) (J : Interval ℚ)",
        "    (hc : Profile.checked (Profile.normalize cfg.lengthLo (cfg.steps 0 w)) ⟨1,1⟩ = some J)",
        "    (hn : programCharge 1 1 w ≤ cfg.countBudget)",
        "    (hp : programCharge cfg.divisionCost cfg.halfCost w ≤ cfg.paperBudget) :",
        "    ∃ r ∈ book.rows, r.entry.state.box = J ∧ r.entry.state.ideal = evalProgram w (1 : ℚ) ∧",
        "      r.entry.state.paid = programCharge 1 1 w ∧",
        "      r.entry.state.paper = programCharge cfg.divisionCost cfg.halfCost w ∧ wordKey r.entry.word ≤ wordKey w :=",
        "  original_program_covered certificate w J hc hn hp",
        "theorem distinct_states : (book.rows.map Ticket.key).Nodup := certificate_unique certificate",
        "theorem distinct_objectives : (front.map (fun w => objective cfg w.state)).Nodup := frontier_distinct certificate",
        "theorem counts_are_exact (n : ℕ) :",
        "    book.countAt n = (book.rows.filter fun r => decide (r.entry.state.paid = n)).length :=",
        "  certificate_paid_count certificate n",
        "theorem reported_levels : (List.range (cfg.countBudget + 1)).map (fun n => book.countAt n) = " +
        lean_list(map(str, cert["states_by_paid_level"])) + " := by decide +kernel",
        "theorem reported_vectors : front.map (fun w => objective cfg w.state) = " +
        lean_list(map(lean_obj, cert["pareto"])) + " := by decide +kernel",
        f"theorem reported_frontier_size : front.length = {len(front)} := by decide +kernel",
        "theorem reported_acceptances : front.map (fun w => decide (Accepted cfg w)) = " +
        lean_list(str(r["accepted"]).lower() for r in cert["pareto"]) + " := by decide +kernel",
    ]
    if cert["selected"]:
        src += [
            "def selectedWitness : Witness := " + lean_entry(state_from_row(cert["selected"])),
            "theorem selected_is_optimal : run cfg State.initial selectedWitness.word = some selectedWitness.state ∧",
            "    Accepted cfg selectedWitness ∧ ∀ w : Witness, run cfg State.initial w.word = some w.state →",
            "      Accepted cfg w → rank cfg selectedWitness ≤ rank cfg w := selected_optimal certificate",
        ]
        src += [
            "theorem selected_physical (L d : ℝ) (hl : (cfg.lengthLo : ℝ) ≤ L) (hu : L ≤ (cfg.lengthHi : ℝ))",
            "    (hr : Profile.PhysicalRuns L ((cfg.steps 0 selectedWitness.word).map Profile.Step.toReal) L d) :",
            "    |d - physicalTarget cfg L| ≤ (cfg.tolerance : ℝ) :=",
            "  accepted_physical certificate.config (selected_optimal certificate).1",
            "    (selected_optimal certificate).2.1 hl hu hr",
        ]
        selection = ("selected_is_optimal", "selected_physical")
    else:
        src += [
            "theorem refused_is_complete : ∀ w : Witness, run cfg State.initial w.word = some w.state → ¬ Accepted cfg w :=",
            "  nothing_accepted certificate",
        ]
        selection = ("refused_is_complete",)
    extra = ()
    if alt is not None:
        alt_digest = sha256(json.dumps(alternate, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        src += [
            f"-- Alternate canonical JSON SHA256: {alt_digest}",
            f"def altCfg : Settings := cfg.withTolerance {lean_q(alt.tolerance_mm)}",
            "def altChosen : Option Witness := " + (
                "some " + lean_entry(state_from_row(alternate["selected"])) if alternate["selected"] else "none"),
            "theorem alternate_certificate : Certificate altCfg book front altChosen :=",
            f"  certificate_tolerance certificate {lean_q(alt.tolerance_mm)} altChosen (by decide +kernel) (by decide +kernel)",
            "theorem alternate_acceptances : front.map (fun w => decide (Accepted altCfg w)) = " +
            lean_list(str(r["accepted"]).lower() for r in alternate["pareto"]) + " := by decide +kernel",
        ]
        extra = ("alternate_certificate", "alternate_acceptances")
        if alternate["selected"]:
            src += [
                "def altWitness : Witness := " + lean_entry(state_from_row(alternate["selected"])),
                "theorem alternate_optimal : run altCfg State.initial altWitness.word = some altWitness.state ∧",
                "    Accepted altCfg altWitness ∧ ∀ w : Witness, run altCfg State.initial w.word = some w.state →",
                "      Accepted altCfg w → rank altCfg altWitness ≤ rank altCfg w := selected_optimal alternate_certificate",
            ]
            extra += ("alternate_optimal",)
        else:
            src += [
                "theorem alternate_refused : ∀ w : Witness, run altCfg State.initial w.word = some w.state → ¬ Accepted altCfg w :=",
                "  nothing_accepted alternate_certificate",
            ]
            extra += ("alternate_refused",)
    src += ["", "end CalibrationReplay", ""]
    for theorem in (
        "certificate", "exact_states", "exact_frontier", "canonical_states", "canonical_front",
        "exact_paid_zero", "exact_paid_successor", "source_program_coverage",
        "distinct_states", "distinct_objectives", "counts_are_exact", "reported_levels",
        "reported_vectors", "reported_frontier_size", "reported_acceptances", *selection, *extra,
    ):
        src.append("#print axioms CalibrationReplay." + theorem)
    return "\n".join(src) + "\n"


def module_files(source, output_dir, group_size=16, *,
                 engine_module="FujimotoOrigami.CalibrationSearchCertificate",
                 engine_namespace="Fujimoto.Calibration.Search", check_imports=(),
                 certificate_header="theorem certificate : Certificate cfg book front chosen where"):
    """Split data and leaf proofs to bound Lean's elaboration memory.

    The final theorem imports every checked leaf proof and checks every seam.
    All files are generated from one exact book; no check is sampled or skipped.
    """
    if not 1 <= group_size <= 64:
        raise ValueError("group size must be 1..64")
    root = output_dir.resolve()
    require(not root.exists() or not any(root.iterdir()), "replay directory must be empty")
    root.mkdir(parents=True, exist_ok=True)
    package = root / "CalibrationReplay"
    package.mkdir()
    lines = source.splitlines()
    ns = lines.index("namespace CalibrationReplay")
    first = next(i for i, line in enumerate(lines) if line.startswith("def b0 : Book"))
    book_line = next(i for i, line in enumerate(lines) if line.startswith("def book : Book"))
    final_start = lines.index(certificate_header)
    intro = [line for line in lines[ns + 1:first] if not line.startswith("--")]
    definitions = []
    for line in lines[first:book_line]:
        if re.match(r"def b[0-9]+ : Book", line):
            definitions.append([line])
        else:
            definitions[-1].append(line)
    leaves = {d[0].split()[1] for d in definitions if " := .leaf " in d[0]}
    leaf_defs = [d for d in definitions if d[0].split()[1] in leaves]
    fork_defs = [d for d in definitions if d[0].split()[1] not in leaves]
    leaf_checks, fork_checks = [], []
    for line in lines[book_line + 1:final_start]:
        if not line.strip():
            continue
        require(line.startswith("private theorem checked_"), "unexpected replay check declaration")
        dest = leaf_checks if line.split()[2].removeprefix("checked_") in leaves else fork_checks
        dest.append(line)
    require(len(leaf_checks) == len(leaf_defs) and len(fork_checks) == len(fork_defs), "replay partition mismatch")

    files = []

    def write(name, imports, declarations, final=False):
        filename = package / f"{name}.lean"
        head = ([] if final else ["module"]) + [
            ("import " if final else "public import ") + i for i in imports
        ] + [
            "open Fujimoto.Calibration", "open " + engine_namespace,
            "set_option maxRecDepth 12000", "set_option maxHeartbeats 30000000",
        ]
        if not final:
            head.append("@[expose] public section")
        head.append("namespace CalibrationReplay")
        body = head + declarations
        if not final:
            body += ["end CalibrationReplay", "end"]
        filename.write_text("\n".join(body) + "\n")
        files.append(filename)
        return "CalibrationReplay." + name

    data_parts = []
    for i in range(0, len(leaf_defs), group_size):
        data_parts.append(write(
            f"Data{i // group_size:03}", [engine_module],
            [line for d in leaf_defs[i:i + group_size] for line in d],
        ))
    data = write("Data", [engine_module, *data_parts],
                 intro + [line for d in fork_defs for line in d] + [lines[book_line]])
    check_parts = []
    for i in range(0, len(leaf_checks), group_size):
        check_parts.append(write(f"Check{i // group_size:03}", [data, *check_imports],
                                 [line.removeprefix("private ") for line in leaf_checks[i:i + group_size]]))
    write("Main", [lines[0].removeprefix("import "), data, *check_parts],
          fork_checks + [""] + lines[final_start:], final=True)
    manifest = {
        "source_sha256": sha256(source.encode()).hexdigest(),
        "input_sha256": re.search(r"^-- Canonical JSON SHA256: ([a-f0-9]+)$", source, re.M).group(1),
        "alternate_input_sha256": next(iter(re.findall(r"^-- Alternate canonical JSON SHA256: ([a-f0-9]+)$", source, re.M)), None),
        "modules": [{"path": str(p.relative_to(root)), "sha256": sha256(p.read_bytes()).hexdigest()} for p in files],
    }
    (root / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return files


def compile_module(path):
    root = path.parent.parent
    env = dict(os.environ)
    env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
    output = path.with_suffix(".olean")
    require(not output.exists(), "refusing a stale module output")
    log = path.with_suffix(".log")
    with log.open("w") as stream:
        result = subprocess.run(
            ["lake", "env", "lean", "-j", "1", "--root=" + str(root), "-o", str(output), str(path)],
            env=env, stdout=stream, stderr=subprocess.STDOUT,
        )
    if result.returncode:
        sys.stderr.write(log.read_text())
        raise ValueError(f"Lean replay failed at {path.name}: exit {result.returncode}")
    print(f"Checked module: {path.name}", flush=True)


def replay_wave(files, jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = [pool.submit(compile_module, path) for path in files]
        for r in as_completed(results):
            r.result()


def audit_main(main):
    with main.with_suffix(".log").open() as stream:
        subprocess.run([sys.executable, str(Path(__file__).with_name("check_spectre_axioms.py")),
                        str(main)], stdin=stream, check=True)


def replay_modules(files, jobs=1):
    """Fresh ordinary Lean compilation; independent modules may check in parallel."""
    require(1 <= jobs <= 4, "replay jobs must be 1..4")
    data = [p for p in files if p.stem.startswith("Data") and p.stem != "Data"]
    checks = [p for p in files if p.stem.startswith("Check")]
    replay_wave(data, jobs)
    compile_module(next(p for p in files if p.stem == "Data"))
    replay_wave(checks, jobs)
    main = files[-1]
    compile_module(main)
    audit_main(main)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path)
    expected = p.add_mutually_exclusive_group(required=True)
    expected.add_argument("--case", choices=CASES)
    expected.add_argument("--expected-settings", type=Path, help="independent expected v2 settings object")
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--output", type=Path, help="single source; useful for small controls")
    dest.add_argument("--output-dir", type=Path, help="memory-bounded module directory")
    p.add_argument("--replay", action="store_true", help="compile and audit fresh modules")
    p.add_argument("--block-size", type=int, default=24)
    p.add_argument("--group-size", type=int, default=32)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--alternate-file", type=Path)
    p.add_argument("--alternate-case", choices=CASES)
    a = p.parse_args()
    try:
        cert = load_json(a.file)
        want = CASES[a.case].data() if a.case else load_json(a.expected_settings)
        require(bool(a.alternate_file) == bool(a.alternate_case), "alternate file and expected case must be paired")
        alternate = load_json(a.alternate_file) if a.alternate_file else None
        alternate_expected = CASES[a.alternate_case].data() if a.alternate_case else None
        source = certificate_source(cert, want, a.block_size, alternate, alternate_expected)
        if a.output:
            require(not a.replay, "--replay requires --output-dir")
            a.output.write_text(source)
        else:
            files = module_files(source, a.output_dir, a.group_size)
        print(f"Exported {sum(cert['states_by_paid_level'])} state rows and {len(cert['pareto'])} frontier witnesses.", flush=True)
        if a.replay:
            replay_modules(files, a.jobs)
            print("PASS: exact catalogue, canonical witnesses, frontier and selection (Lean kernel).")
        else:
            print("Lean replay required.")
    except (ValueError, TypeError, KeyError, ZeroDivisionError, IndexError, subprocess.CalledProcessError) as e:
        p.exit(1, "REFUSED: " + str(e) + "\n")


if __name__ == "__main__":
    main()
