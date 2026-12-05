# Spectre–Fujimoto boundary interface (D3)

Status: proposed extension, based on main at
`27e4bdce9fab32fe37eede626849b5afbbdc8964` (merged PR #7).
**This is a boundary/constraint theory, not a globally flat-foldable Spectre
origami construction.** D1‴ (folded images and non-local layering) remains
a separate obligation.

## 1. Source contract

- D. Smith, J. S. Myers, C. S. Kaplan and C. Goodman-Strauss,
  [A chiral aperiodic monotile](https://arxiv.org/abs/2305.17743),
  Combinatorial Theory 4(2), 2024, Fig. 4.2 and Theorem 5.1
  (journal-version PDF pp. 14, 16–18). The nine marked hexagons are
  combinatorially equivalent to the marked clusters, not isometric Spectre
  polygons. Theorem 5.1 supplies unique hierarchy, aperiodicity and existence.
- M. Baake, F. Gähler, J. Mazáč and L. Sadun,
  [On the Long-Range Order of the Spectre Tilings](https://doi.org/10.1007/s00454-025-00756-z),
  Fig. 3, equations (1)–(2), journal pp. 746–747; also
  [arXiv:2411.15503](https://arxiv.org/abs/2411.15503).
  This specifies 54 oriented faces, 45 edge classes and 10 vertex classes.
  The [October 2026 correction](https://doi.org/10.1007/s00454-026-00885-z)
  concerns Fig. 4, not the numerical transcription below.

The precise direction convention is sides 0,…,5 counterclockwise from the
upper-left side, and absolute exponents in units of the sixth root rotation
(from the upward direction). The first seven edge kinds are directed and η is
not. The Lean data in `SpectreHexagon.lean` are from Fig. 3, and the replay
independently transcribes the signed words from Smith et al., Fig. 4.2.
They agree at every slot. Rotations of the nine fixed-handed metatiles are
allowed, not reflections. Reflections at alternating *substitution levels*
are a separate matter: no substitution dynamics are modeled here.

### Source consistency finding: the δ endpoint

The printed δ column of Eq. (1) of Baake et al. is r²s − r⁴s (confirmed in
both downloaded PDFs). With exactly the signed words in Fig. 4.2 and
the oriented words in Fig. 3, this fails corner closure at Γ and Σ.
The lower-right γ edge of Γ ends at r⁵s, so the reference δ edge must
start at r⁵s and end at r²s. The independent union-find of 324 corner
occurrences using *only* opposite-side edge matching yields ten classes,
bijective with our corrected endpoint labels.

With the printed tail, the residual ∂₁∂₂ on Γ is r⁵s − r⁴s and on Σ is
r³s − r⁴s; the other seven standard faces close. With tail r⁵s, all 54
oriented face boundaries close. This is an apparent local typographical
inconsistency, not a claim about the validity of the paper's other results.
`gamma_delta_tail_forced`, `gamma_printed_delta_tail_fails`,
`corner_consistent` and the independent Python control expose the
difference rather than silently relying on Eq. (1).

Reference-copy SHA-256 (retrieved for this work, not distributed here):

| Reference copy | SHA-256 |
|---|---|
| arXiv:2305.17743 PDF | 1a1c2123c63f7fe25efb0107ef5a3d1a8ad9d32b1e67a7d597b4723456c01be0 |
| Baake et al. Fig. 3 PNG | 515294a71c3feba67a21988bfdd89373b71be51010009bff0a15d8bfd93012d9 |
| arXiv:2411.15503 PDF | 053e1918ea3067ee8ddcdb460b1acbc77f44867f91d21f3e35361703797c2af9 |
| Baake et al. journal PDF | b249ac1277666490d7de1522f4fbb461a37c48600d971062a51d8e903df454be |

## 2. Exact single-port matching and obstruction

On a nondegenerate edge a→b, the affine mark D(a,b,r)=a+r(b−a)
coincides with D(b,a,s) exactly if r+s=1
(`reversed_edgeMark_iff`). `twistD_eq_edgeMark` binds this to the
literal basic Fujimoto geometry. Every site of a regular hexagonal
carrier lies in a triangular triple of mutually adjacent cells.
The three complement equations imply r=s=t=1/2. Thus all directly
matched basic cells have the uniform half ratio
(`HexCarrier.all_complements_iff_half`).

For the nine marked hexagons an abstract *different* code is possible.
For a directed kind j=0,…,6, put its mark at (j+1)/16 along its arrow
relative to traversal, and at 1−(j+1)/16 against traversal. For η put
the mark at 1/2. There are 15 interior positions. The two opposed
marks coincide on the actual common edge exactly when the source
edge labels match (`coordinate_port_match_iff`).
All 54 ordered words have unique decodes; each reflected word is
rejected. Correct edge matching identifies the two endpoint corner
labels, including η (`matched_endpoints`).

This is a signature of boundary positions; it is not a realization by
creases. Even a single marked word is nonconstant
(`no_constant_port_word`), whereas the original concentric
parallelograms require the same side offset everywhere
(`parallelogram_edgeMark_iff`).

## 3. Stronger no-go theorem: arbitrary inner polygon

It is not enough merely to make the inner hexagon irregular. Keep the
basic topology of one exit D_k and one parallelogram pleat per outer
edge a_k→a_(k+1), but permit arbitrary inner vertices b_k. Then

    D_k - b_(k+1) = a_k - b_k
    ⟹ b_(k+1) - b_k = p_k (a_(k+1) - a_k).

The six inner steps must sum to zero. Up to an invertible rotation and
scaling, use the six unit edge directions in the algebraic basis (1,ω),
ω²=ω−1, with coefficients (1,0), (0,1), (−1,1), (−1,0), (0,−1),
(1,−1). The constant half contribution sums to zero.

Let a,b,c,d,e,z,t denote the seven arbitrary signed offsets from 1/2
for α,β,γ,δ,ε,ζ,θ. All tile types use the same alphabet; reverse
traversal uses the opposite offset, and η uses 0. Closure produces
18 exact linear equations. Seven rows from only five tiles suffice:

| Row | Equation |
|---|---|
| Ψ first | b = 0 |
| Ψ second | a = 0 |
| Θ second | −c = 0 |
| Θ first | 2b + t = 0 |
| Γ second | b − d = 0 |
| Φ first | 2b − e = 0 |
| Δ first | z + b + c − e = 0 |

Hence all seven offsets vanish. The notation is mnemonic; the Lean
theorems compute these rows directly from `standardEdge` rather than
assuming them. `parallelogram_cell_closed` derives them from the
actual two-coordinate parallelogram equations.
`parallelogram_alphabet_collapses` and
`parallelogram_alphabet_all_midpoints` prove the general theorem in
any characteristic-zero field. The independent rational replay checks
rank 7, including the seven-row submatrix. For the particular
sixteenth-valued code, **all nine** standard cells fail the closure
test individually (`concrete_ports_no_cell`).

Scope: this excludes a common complementary single-port alphabet
with the original parallelogram topology. It does not exclude
arbitrary shifted, branched, non-parallelogram or multi-crease cells.

## 4. Basic seam foldability obstruction

At a matched exit of two basic hexagons, their half-turn positioning
gives opposed pleat rays on one line (`paired_basic_exit_geometry`).
Simply making carrier edges into creases does not repair the topology:

- If exactly one of the two additional seam rays is active, degree
  three fails Maekawa's necessary count.
- If both are active, the four alternating supporting lines are the
  radial line and the outer-edge line. Their reflection product
  multiplies by ω²≠1. This fails Kawasaki's necessary identity.
- Therefore at an aligned exit neither optional seam ray can be
  active in this unchanged local topology
  (`aligned_exit_forbids_seam_rays`).

At a carrier vertex the unmodified basic cells contribute three radial
creases, one from each incident hexagon: they cannot satisfy the
degree-three Maekawa count (`three_active_crease_obstruction`).
These checks concern nondegenerate interior vertices, all the given
pleat creases active, optional seam subsegments, and no additional
junction gadget. They give necessary local obstructions, not a
general theorem classifying possible tessellation foldings.

## 5. Next constructive interface: balanced multi-port marks

Retain a literal midpoint exit. For kind j=0,…,6 set a=(j+1)/64.
On a forward edge use the sorted positions

    1/2−2a, 1/2−a, 1/2, 1/2+3a

and on a reverse edge use the sorted reflected positions. For η use
the midpoint alone. Every list consists of distinct interior marks
and has exact mean 1/2. The full ordered lists, not their averages,
distinguish all directed types and orientations; replacing each
position p by 1−p and reversing order is precisely the matching rule.
`SpectreBalancedPorts.lean` certifies all of this and verifies the
54 unique decodes and the rejection of all reflected balanced words.

The three extra marks are the smallest nontrivial *zero-sum offset*
choice around a retained midpoint capable of distinguishing
handedness: one extra zero-sum offset is zero, and two are opposite
so the unordered reflected set is the same. This is a concrete
interface specification for a new junction/pleat topology. Mean
balance is not a physical foldability criterion; the extra crease
rays and layer orders have not been constructed.

## 6. Conditional aperiodicity at the abstract carrier

`MarkedLegal` is the edge-matching relation on the regular axial
carrier. `PortLegal` requires that each six-port word decodes to a
marked pose and that adjoining ports coincide.
`port_legal_iff` proves the exact correspondence. The pointwise
decoder is computable and translation-equivariant
(`decode_config_shift`). `encode_period_iff` proves equality of
the axial period sets; `balanced_period_iff` proves the analogous
statement for balanced words.

`port_aperiodic_of_marked` explicitly receives the published
marked-hexagon aperiodicity as a hypothesis. It adds no assertion as
a Lean axiom; the finite table itself does not reprove Theorem 5.1.
`port_nonempty_iff` treats existence at the same abstract level.
Recovering the intrinsic carrier and port sets from an actual continuous
crease pattern is another obligation before transferring all Euclidean
translation symmetries. The folded image could also erase distinctions
present in the crease pattern.

## 7. Obligation ledger

| Obligation | Result / remaining requirement |
|---|---|
| D3.1 Marked hexagons | Finite source table, endpoint quotient, exact matched-edge interface, orientation and mirror controls. Published hierarchy not kernel-reproved. |
| D3.2 Direct gluing | Uniform half necessary and sufficient for *exit-position complement equations*; not sufficient for folding. |
| D3.3 Geometric encoding | Single-port alphabet formally excluded for original parallelogram topology, even with arbitrary inner polygons. Balanced directional multi-port signature proved at the abstract level. Construct a crease gadget realizing it. |
| D3.4 M/V and layers | Explicit degree-three and crossed-seam obstructions. Need new junction topology, affine face images and overlap-dependent layer certification (D1‴ plus intercell constraints). |
| D3.5 Decoding | Exact abstract correspondence and conditional period transfer. Need intrinsic geometric decoding and (if desired) independent formalization of the published hierarchy. |
| D3.6 Large patches | Independent solver gives nine radius-four finite legal marked patches (61 cells each), every internal edge and vertex checked. No implication of global extension or actual flat foldability. |

**Next experiment (D3.3b).** Design a finite edge/vertex junction alphabet
around the balanced port interface; first prove local reflection closure
and M/V feasibility, including the triple-cell corners. Compare with the
shrink–rotate/primal-dual twist constructions in Robert Lang,
[Twists, Tilings, and Tessellations](https://langorigami.com/publication/twists-tilings-and-tessellations-mathematical-methods-for-geometric-origami/).
Require exact affine isometries and overlap-dependent layer relations
for every legal neighboring pair and triple before escalating to
hierarchy patches. No assumption of global total face order.

**D3.3b update.** The subsequent [junction development](spectre-junctions.md)
excludes this particular four-port alphabet for orthogonal ribbons and
six-ray stars via affine frame holonomy. It preserves the table as a
negative control and introduces a transport-neutral seven-port alphabet.
The next physical layer obstruction is the legal-pair unsplit-vertex-block
tripod, not a failure of local Kawasaki or source matching.

## 8. Reproduction

```sh
lake exe cache get
lake build
lake env lean research/scripts/spectre_axioms.lean | python3 research/scripts/check_spectre_axioms.py
python3 research/scripts/spectre_ports_check.py --radius 4 --out /tmp/spectre-controls.json
```

The Python replay uses only the standard library. It checks 17,496
oriented neighbor combinations (1,584 accepted, 15,912 rejected),
the independent ten-vertex quotient, the intentionally erroneous printed
δ endpoint, exact rank and rational closure residuals, the 54 reflected
words for each alphabet, and exact seam-reflection arithmetic in Q(ω).
All nine finite patches have 156 internal interfaces each. These witnesses
are combinatorial; they are not physical origami samples.
