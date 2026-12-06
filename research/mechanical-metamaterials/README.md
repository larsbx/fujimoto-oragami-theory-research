# Mechanical metamaterials: paper-motif parameter sweep 01

**Date:** 2026-12-06. **Status:** source-bound local-model and numerical-geometry prototype; proposed experiment, not a new structural theorem or material result.

- [Offline interactive lab](../../lab/mechanical-metamaterials.html) — download the HTML and open it locally in a modern browser. No server, packages, external assets, telemetry, or deployment.
- [Research charter](../directions/mechanical-metamaterials.md) and [twist theory](../finite-regime.md#d-the-twist-folds-themselves-twistlean).
- [Reference sweep](reference-sweep.csv) (96 rows; no empirical measurements).
- [Independent replay](../scripts/mechanical_metamaterials_check.py), [UI wiring replay](../scripts/mechanical_metamaterials_ui_check.js), [actual-browser replay](../scripts/mechanical_metamaterials_browser.py), and [vector reference print generator](../scripts/mechanical_metamaterials_templates.py).

## 1. Source and exact parameter contract

Pinned source base: [2f47524761690734dd79b6ef772ffda0ec871128](https://github.com/larsbx/fujimoto-oragami-theory-research/commit/2f47524761690734dd79b6ef772ffda0ec871128), the main-branch charter integration. The source identity in the HTML, case records, CSV and replay uses this commit, the specific Git blob hashes, and the actual Lean names:

| Source | Blob SHA-1 |
| --- | --- |
| [Twist.lean](https://github.com/larsbx/fujimoto-oragami-theory-research/blob/2f47524761690734dd79b6ef772ffda0ec871128/FujimotoOrigami/Twist.lean) | `0589249b54d894f3e5a5bda58bee57572aa86459` |
| [TwistFolding.lean](https://github.com/larsbx/fujimoto-oragami-theory-research/blob/2f47524761690734dd79b6ef772ffda0ec871128/FujimotoOrigami/TwistFolding.lean) | `355dc0c4c81083f383a0aa12b36a97d85631408b` |
| [TwistGluing.lean](https://github.com/larsbx/fujimoto-oragami-theory-research/blob/2f47524761690734dd79b6ef772ffda0ec871128/FujimotoOrigami/TwistGluing.lean) | `e92ccfae621b69472ac89b75e38df903d1a1615d` |
| [twist_layer_orders.py](https://github.com/larsbx/fujimoto-oragami-theory-research/blob/2f47524761690734dd79b6ef772ffda0ec871128/research/scripts/twist_layer_orders.py) | `06b187ec04893503f05bbfa2d211d911741158d0` |

The exact parameters are an integer n, positive outer circumradius R in mm (25 to 85 in the lab), rational radius ratio r with 0 < r < 1, and rational b = β/π with 0 < b < 1. Use θ = π/n and ω = exp(2πi/n). The source's `twistA`, `twistB`, `twistD`, `twist_parallelogram` and `twist_directions_scale` give the radial geometry at normalized R = 1:

    A_k = ω^k,  B_k = rω^k,
    D_k = A_k + r(A_{k+1} − A_k).
    b_k = B_k → B_{k+1},
    a_k = B_k → A_k,
    d_{k+1} = B_{k+1} → D_k.

The width across the two parallel crease lines is, by `Fujimoto.pleat_width_gen`, for unit direction δ = exp(iα),

    α = π/2 + θ − β
    w / (rR) = Im(conj(δ)(ω − 1)) = 2 sin(θ) sin(β).

For the basic radial case δ = 1 and β = π/2 + θ, `Fujimoto.pleat_width` gives w/(rR) = sin(2π/n). The width divided by the **outer** radius is r times this factor, not this factor itself.

### Four matched reference specimens

R = 75 mm, r = 1/3, hence inner circumradius rR = 25 mm. Normal-to-inner-edge means β = π/2 (not a claim about a crease being perpendicular to the outer boundary).

| n | θ | Radial β/π | Radial w/(rR) | Radial w (mm) | Normal-to-inner-edge w (mm) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 25.714286° | 9/14 | 0.781831482468 | 19.545787 | 21.694187 |
| 9 | 20° | 11/18 | 0.642787609687 | 16.069690 | 17.101007 |
| 12 | 15° | 7/12 | 0.500000000000 | 12.500000 | 12.940952 |
| 30 | 6° | 8/15 | 0.207911690818 | 5.197792 | 5.226423 |

The 96 reference cases are the Cartesian product of n in {7,9,12,30}, r in {1/4,1/3,1/2}, β in {π/2+θ, π/2, 2θ, π−2θ}, and the two planar handednesses. The exact boundary presets are deliberate equality controls, not rounded angles. Custom ratios and sector angles (tenths of a degree) are rational; angles are only converted to floating point for coordinates and displayed numbers. Reflection of the planar diagram changes handedness and preserves the witnessed M/V type under relabelling on the same marked face; reversing all local rank tuples is a separate paper-side operation.

## 2. Local static witness — the theorem boundary

The arbitrary-direction vertex result `Fujimoto.twist_vertex_flat_gen` is the local reflection closure. The four positive sector angles in `Fujimoto.sector_angles` are β, π−2θ, π−β, 2θ. Thus no ratio occurs in their local vertex condition. The layer tuples are ordered as (pleat k, centre polygon, pleat k−1, wedge), with 1 bottom and 4 top.

| Order | Tuple | Allowed iff | b,c,d,a |
| --- | --- | --- | --- |
| A | (4,1,2,3) | β ≥ 2θ | M M V M |
| B | (2,1,4,3) | β ≤ π−2θ | M M M V |
| C | (1,2,3,4) | β ≥ π−2θ | V M V V |
| D | (3,2,1,4) | β ≤ 2θ | M V V V |

All reversals replace each rank l by 5−l, swapping all M/V types. The exact inequalities and tuples are those of `Fujimoto.ValidOrder`, `Fujimoto.flat_classification`, and `Fujimoto.creaseMV_T`. The browser checks each selected tuple, including reversal and equality, and all n cyclic edge obligations:

    edgeC(L_{k+1 mod n}) = edgeB(L_k).

It derives the existence condition `not (π−2θ < β < 2θ and n odd)` from `Fujimoto.twist_gluable_iff`. Since every requested n ≥ 4, θ ≤ π/4 and `Fujimoto.twist_gluable_of_le` applies for every positive β < π. The automatic witness is exactly the proof's uniform A if β ≥ 2θ, otherwise uniform B if β ≤ π−2θ. The alternate C/C' witness is used in the remaining even-cycle case (available in the more general abstract theorem). The UI also permits specifically selected uniform A/B or alternating C/C' or D/D'; it refuses these when the chosen tuple or wraparound shared edge fails, without denying an available different witness.

The local angular intervals are [0,β], [β−π+2θ,β], [β−π+2θ,2θ], [0,2θ]. Their common interval has positive length min(β,2θ)−max(0,β−π+2θ), so the single-vertex model exhibits four concurrent zero-thickness layers. This is **not a four-layer bound for the whole folded sheet**. Source-bound here means checked hypotheses, exact source tuples and cyclic witness replay against pinned sources, not a new browser Lean kernel or automatically generated proof term.

Negative controls: n=3 at β=π/2 is refused by the triangle theorem; n=4 at β=π/2 uses inclusive boundaries; β=0,π and r=0,1 are outside the nondegenerate coupon domain; flipping one A vertex (locally valid) violates cyclic edges; selecting alternate C on an odd cycle fails the selected witness even if A exists.

## 3. Finite layout, reflected projection, and what is **not** certified

The radial layout is exactly the source construction. For a nonradial direction we specify a new finite clipped layout rather than asserting that all source variants have this outer boundary: keep the same concentric regular outer polygon and clip two parallel rays

    C_k = first exit of B_k + t ω^k δ,
    E_k = first exit of B_{k+1} + t ω^k δ,    t > 0

against its boundary. In the radial case C_k=A_k and E_k=D_k. The intended 2n+1 faces are the centre, a clipped strip with inner edge B_kB_{k+1}, and a clipped wedge between successive strips. The general clipped outer strip polygons need not be parallelograms. The symbolic local directions and exact rational sector conditions are separate from the floating-point finite-boundary screen.

Printing an **uncut layout worksheet** requires positive r and β, a valid selected cyclic witness, and a numerical finite partition screen: positive ray exits, ordered boundary traversal with winding one, positive convex faces, no non-shared crease crossings, no area overlaps above tolerance in the unfolded layout, area conservation, and the parallel-line width identity. In normalized R=1 coordinates the linear tolerance is 1e-10, positive-area diagnostic threshold 1e-9, residual acceptance 1e-8. Refuse instead of extrapolating across a degeneracy or numerical screen failure. A PASS is only evidence for these computations, not an exact finite embedding certificate.

The candidate reflected projection fixes the centre and reflects each strip across its inner edge. Each wedge map is composed through one strip and the shared ray; the browser compares the maps through both adjacent strips, checks shared edge images and face area preservation. It screens pairwise projected positive-area intersections for faces sharing no inner vertex; it neither constructs a global layer order nor excludes boundary-vertex or other contact constraints. The table and CSV give the canonical x/y bounding rectangle (before display rotation/reflection), not a globally realizable footprint. For the basic reference cases:

| n | Candidate x × y, mm (approx.) | Nonincident face pairs above area tolerance |
| ---: | ---: | ---: |
| 7 | 76.22 × 76.99 | 70 |
| 9 | 68.45 × 67.92 | 126 |
| 12 | 61.60 × 61.60 | 216 |
| 30 | 52.14 × 51.90 | 1620 |

These are positive-area intersections in an abstract reflected projection, not the number of physical collisions, failed layers, or overlapping pairs of creases. A zero count would also not certify global layer consistency. A nonzero count motivates the open D1‴ problem.

All records explicitly retain **unresolved global overlap-dependent layer order, continuous motion, and thickness**. No static whole-sheet certificate, rigid/flexible motion, force-displacement relation, stiffness, bistability, durability, load-bearing capacity, or building suitability is asserted. Cut/open scaled four-ray vertex disks are selected for the first desk experiment because only their single-vertex zero-thickness model is certified; the uncut motifs are layout worksheets for geometric measurement. They are not certified fold demonstrations or structural yurt parts. A periodic/aperiodic metamaterial array needs a separately proven geometry/topology and matched tests. The charter's cited prior origami-metamaterials work already establishes that tunability is not itself novel.

## 4. Matched paper-coupon experiment (proposed, no observations yet)

**Purpose:** compare local handling/crease preparation and separately check the predicted width law. No loads, weights, structural tests, mechanized actuation, or forced folding. Work at a desk, use paper and ordinary scissors/ruler and stop at unexpected resistance, binding or tearing. The experiment is descriptive, not a performance certification.

### A. Primary matched local coupons

Use the lab's **Print matched vertex pairs** (four pages, two 28 mm radius disks per page), or the reproducible vector reference PDF below. Each pair contains a reference radial local vertex and a normal-to-inner-edge local vertex with the same n; use automatic order A, reference handedness and marked face. Both have exactly four incident creases with source-consistent M/V types. These scaled isolated disks do not reproduce the finite motif's inter-vertex spacing or ratio.

| Block | Count of independent pairs | Coupons |
| --- | ---: | ---: |
| n = 7: radial vs normal | 3 | 6 |
| n = 9: radial vs normal | 3 | 6 |
| n = 12: radial vs normal | 3 | 6 |
| n = 30: radial vs normal | 3 | 6 |
| Total | 12 | 24 |

1. Use one stock lot (e.g. ordinary uncoated printer paper), same marked face and grain orientation; record stock, stated grammage, actual thickness, ambient conditions and paper orientation. Measure a stack of at least ten sheets without excessive compression, record count and raw thickness and divide. Record ruler/caliper resolutions and compression/stock limitations.
2. Print at actual size/100%, disable fit-to-page and headers/footers. Measure horizontal and vertical 50 mm scale bars in both directions. Reject and reprint if either differs by more than 0.5 mm; retain the exclusion record. Verify the 56 mm cut-disk diameter. Cut only the solid boundary; use identical gentle crease preparation for each paired coupon.
3. Give each independent pair and specimen a unique ID. Randomize which member of each pair is prepared/attempted first (record assignment), and mix polygon blocks. A repeat on the same coupon is not an independent specimen.
4. Take a plan photograph with scale and specimen ID. Attempt only gentle local placement in the marked crease sense without forcing a flat state. Record success/partial/refusal, observed gap if measurable without applied load, interference, whitening, tear, damage, time/repeats, and photograph. Stop at binding, damage or unexpected resistance; do not escalate force. Up to three gentle attempts per coupon predeclared, with attempt numbers and reason for stopping. No inference of continuous motion from this procedure.
5. Summarize paired differences for each polygon separately: raw counts, discordant pairs, observed gap ranges and exclusions. Record differences in order assignment explicitly if a future direction changes it. No claim of strength or statistical significance from three pairs.

### B. Geometry-only uncut layout series

For the radius-ratio/width experiment, print all four layout worksheets for each ratio r=1/4, 1/3, 1/2 and each direction radial vs normal, initially R=75 mm with the same handedness (24 parameter cells). Each radial sheet is the matched reference for its direction variant at the same n and r. Use three independent print/cut replicates per cell (72 worksheets if completing all cells); start with the r=1/3 block (24 worksheets) before expanding. Match paper lot, grain, printing scale and layout preparation. Record the exact case ID. A mirror block is optional after the primary comparison; do not silently pool it with the reference block.

Measure the separation of the two parallel crease lines perpendicular to their direction for three indexed strips (e.g. k=0, floor(n/3), floor(2n/3)). Use a location where both finite marked segments support the perpendicular measurement; if unavailable record missing rather than extrapolating. Repeat each reading on the same strip only as a measurement repeat (not independent material replication). Record raw measured widths and predicted w in mm. Report signed residual, median and range across strips and independent coupons. A conservative uncertainty record can include half ruler resolution + maximum scale-bar relative deviation × measured width + crease-line placement uncertainty; list components rather than imply a calibrated confidence interval. If replicate deviations exceed this stated bound, investigate print scaling and crease mark placement before attributing them to material behavior.

The radius-ratio changes the finite layout and width, **not the isolated vertex angle model**; the vertex experiment cannot measure a ratio effect. Do not forcibly flatten uncut layouts: global overlap-dependent layering remains open. Optional observations of layout handling are separate from the width measurements.

Export the blank CSV log from the lab. Retain raw images, rejected sheets, actual measurements, pair order, attempted repetitions and missing reasons. Treat the numerical equality/triangle controls as software controls, not physical coupons. Reserve matched periodic/aperiodic arrays until there is a certified multi-cell topology and an appropriately matched local motif.

## 5. Replay and dated obligation ledger

From the repository root:

```sh
python3 research/scripts/mechanical_metamaterials_check.py
node research/scripts/mechanical_metamaterials_ui_check.js
# Optional: regenerate the reference CSV after reviewed model changes.
python3 research/scripts/mechanical_metamaterials_check.py --write-reference

# Optional local browser/PDF dependencies; no server is used.
python3 -m pip install playwright==1.56.0 PyMuPDF==1.26.6 reportlab==4.4.5
python3 -m playwright install chromium
python3 research/scripts/mechanical_metamaterials_browser.py
python3 research/scripts/mechanical_metamaterials_templates.py --paper Letter --output coupons-letter.pdf
python3 research/scripts/mechanical_metamaterials_templates.py --paper A4 --output coupons-a4.pdf
```

The normal Lean workflow, Spectre replays and axiom audit are unchanged. A separate path-filtered mechanical-metamaterials workflow runs the independent numerical/source replay, the embedded script's UI wiring/export/refusal replay, and the actual Chromium print/interaction replay. No new Lean statements are introduced.

| Date | Obligation/evidence | Status |
| --- | --- | --- |
| 2026-12-06 | Source gluing theorem, order tuples and width law | Existing pinned Lean results; exact hypothesis/witness replay |
| 2026-12-06 | 1,617 rational-angle classifications (all 24 stack permutations checked by an exact interval oracle), 240 selected/reversed cycles, 7 negative/equality controls | Passed locally |
| 2026-12-06 | 96 reference cases; 48 distinct canonical projected/flat layouts independently rechecked by convex-hull intersection; both hand modes recorded | Passed locally |
| 2026-12-06 | 80 extreme/custom cases over four n, positive sectors and ratios near the boundaries | 80 accepted by numerical screen and independently rechecked; endpoints refused |
| 2026-12-06 | Node UI wiring, refusal, exact-size markup, four export payloads | Passed with document double; not a browser rendering test |
| 2026-12-06 | Reference vector PDF generated for A4 and Letter; eight pages each; both 50 mm calibration marks and 56 mm disks verified; visual review | Passed locally (independent vector generation) |
| 2026-12-06 | Actual browser render/print test | Local Chromium binary unavailable; reproducible test included in hosted workflow |
| 2026-12-06 | D1‴ boundary/nonlocal layer consistency; global physically reachable path; material thickness | Unresolved; candidate projection only |
| 2026-12-06 | Matched paper specimens and observations | Proposed protocol; no fabricated measurements |
| 2026-12-06 | Inverse design, periodic/aperiodic comparison, or yurt-specific extrapolation | Not undertaken |

The numerical residual maxima on the 96 grid cases (normalized coordinates) were 2.66e-15 for area partition, 2.91e-16 for width and 2.68e-15 for wedge-map seam agreement. These are numerical residuals, not proof of positive distance from degeneracy or estimates of real material error. The independent interval oracle uses exact rational fractions; the trigonometric oracle uses a high-precision Decimal Taylor recurrence; polygon intersection uses independently assembled candidates and a quantized convex hull rather than the browser's sequential half-plane clipping. The source replacement guard checks the actual three Lean blobs and pinned upstream enumeration script against the embedded identities. No changes to those sources or to the Lean audit are made.
