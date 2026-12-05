# D3.3b / D3.4: exact neutral-port junctions and intercell tripod obstruction

**Scope.** This advances the preceding [Spectre–Fujimoto boundary
interface](spectre-fujimoto.md) on the same source base
`27e4bdce9fab32fe37eede626849b5afbbdc8964` (PR #7), without claiming
that the interior holes of a cell have a flat fold or that an entire
Spectre tiling has a common global stack.

The three distinct levels of evidence are important:

1. Lean checks exact local face maps, reflection identities, finite
   layer certificates, the transport obstruction, the new alphabet,
   and the intercell tripod theorem.
2. Independent rational polygon/segment clipping checks literal
   three-arm, two-ended and closed-cell **collar** specimens under
   a specified static layer-state model.
3. Neither of these is a collision-free folding motion, a theorem of
   whole-sheet flat-foldability, or a proof of the external published
   Spectre hierarchy.

## 1. Orthogonal zipper along a seam

Let the seam be y=0, and let its increasing port coordinates be
p₁,…,p_N. Reflect each vertical fold line by R_p(x)=2p−x.
In band i (after i ports), the two face maps in the ordinary orthogonal
edge frame are

    F_(i,+)(x,y) = (R_p1 … R_pi (x), y)
    F_(i,−)(x,y) = (R_p1 … R_pi (x), −y).

These are literal affine isometries, not just a matching condition.
They agree on the original shared crease lines; their x derivative is
(−1)^i. `SpectreSeam.lean` proves the composition, inverse,
distance and shared-point identities. The four-ray port is now
orthogonal: its alternating reflection product is the identity, in
contrast to the nonorthogonal basic pleat/seam crossing.

Give band i a consecutive two-face rank block, with the up face
below the down face. The two physical sides exchange order at each
successive band. Consequently the coincident vertical folds are nested,
not interleaving. The seam is uniformly valley, opposite vertical rays
have opposite M/V types, and each degree-four crossing has Maekawa −2.
A different global ordering may reverse all the band blocks along an
edge while keeping each up/down pair order; its local M/V signs are
computed afresh in the independent checker.

The finite rectangle certificate examines every vertical fold against
every folded interval interior, every coincident vertical pair
(including non-adjacent folded positions), and the horizontal seam arcs.
It does not just test neighboring port words. All 15 different signed
label profiles of the old and the new alphabet pass.

## 2. Six-ray star at a carrier corner

The three outward seams are at alternate sixth-root rays. Add the
intervening three radial rays. In the exact (1,w) basis
(w²=w−1), the six unit rays have coordinates
(1,0), (0,1), (−1,1), (−1,0), (0,−1), (1,−1).
The six fan maps are, respectively,

    (x,y), (-x,x+y), (y,-x-y),
    (-y,-x), (-x-y,x), (x+y,-y).

Their metric is x²+xy+y². Each is checked to be an isometry, and
each adjacent pair differs by the reflection in its shared ray.
Each triangular sector maps onto the same literal wedge with vertices
(0,0), (R,0), (0,R). Thus the three seam rays fold onto an identical
outward direction.

Of the 720 normalized six-sector layer permutations, 48 pass the
two noncrossing matchings at the two folded wedge rays; all have
Maekawa ±2. The independent replay enumerates 30 distinct M/V words.
Every one of the eight specified seam sign triples has an explicit
witness. In particular, the all-valley star can use sector ranks
(0,5,4,3,2,1). Its three seam pairs occupy consecutive rank blocks.

The exact normal frame at the ray w^k is w^k(2w−1) (perpendicular,
squared length 3). `fan_seam_terminal_upper` and
`fan_seam_terminal_lower` identify both adjacent fan maps with
the zipper's first band on entire two-dimensional faces.

## 3. Transport exposes another no-go theorem

The full reflection word F_N has the affine formula

    F_N(x)=(-1)^N x + 2 Σ_(j=1..N) (-1)^(j−1) p_j.

Around a ribbon, outgoing folded endpoint tangents are related by
s=(−1)^(N+1), and the endpoint displacement from the initial
vertex is d=F_N(1) in units of the original edge. As all three
outgoing seam tangents at a star have the same image, such a
local edge transports the frame (P,U) to (P+dU,sU).
For consecutive transport pairs, composition is

    (s,d) ⋅ (t,e) = (s t, d+s e).

Closing a cell with nonzero tangent requires (1,0). This follows
symbolically, independently of any layer ranks or global choices.

The old balanced four-port directional signatures have even N,
whereas eta has odd N. The actual nine standard holonomies are:

| Metatile | Tangent sign | Displacement in 64ths |
|---|---:|---:|
| Γ | 1 | −8 |
| Δ | 1 | 16 |
| Θ | −1 | 96 |
| Λ | 1 | 80 |
| Ξ | −1 | 56 |
| Π | 1 | 40 |
| Σ | 1 | 56 |
| Φ | −1 | 56 |
| Ψ | −1 | 16 |

The Lean theorem `legacy_every_pose_obstructed` checks all 54 oriented
poses, not only these nine base states. `legacy_no_closed_frame`
excludes any nonzero folded frame satisfying these transports.
This is a new obstruction to the particular orthogonal-zipper/star
topology, not to all possible implementations of the four-port alphabet.

## 4. Holonomy-neutral seven-port replacement

For a directional kind j=0,…,6, set a=(j+1)/128 and use the marks

    1/2 + a·(-5,-3,-1,0,2,3,4)

in forward traversal, and the sorted reversal 1−p in reverse traversal.
Eta still uses the single midpoint. Every profile preserves the literal
midpoint and the mean 1/2, and has odd cardinality. The sum of the
odd-indexed offsets and the sum of the even-indexed offsets both vanish.
Consequently F_N(1)=0 and, more strongly, F_N(x)=1−x as a map.
The transport is therefore **(1,0) on every edge**.

The seven-port profiles decode all 54 states injectively, match
exactly under the source marked-edge rules, and reject every reflected
word. The previous conditional translation-period transfer therefore
remains valid for the neutral *abstract signatures*. The actual carrier
must still be recoverable intrinsically from any complete crease pattern.

Seven is minimal among odd-cardinality directional profiles with a
literal midpoint, distinct sorted interior marks, balance and
zero alternating displacement: for three marks balance and alternating
balance force reflection symmetry; for five marks the two sums force
b+d=0 in sorted midpoint-centred coordinates. The zero mark must be
the middle one (the other possible zero positions contradict strict
ordering). Hence a+e=0 too. These are Lean theorems, not finite
numerical guesses.

`neutral_reverse_band` uses literal affine composition and inverse
reflection words to show the complete band maps agree when an edge is
read from the other end. `neutral_unit_end_glue`,
`neutral_end_star_upper` and `neutral_end_star_lower` bind full
two-dimensional terminal bands to the incident fan sectors, rather than
only checking the endpoints.

## 5. Physical local collar specimens: exact assembly and static layers

Use a radius R=1/16 six-triangle fan at each carrier vertex. Around a
unit seam put a ribbon from x=1/32 to x=31/32, with scaled normal
coordinate −1/256≤y≤1/256. Its actual normal half-width is √3/256.
These are literal polygons in Q(w) and all ports are strictly inside
the ribbon (numerators 29…99 in 128ths).

A **three-arm junction** has one six-ray star and a ribbon on each of
its three outgoing seam rays (without the other endpoint stars).
Its physical faces overlap in the unfolded collar only at the
intended two terminal face sectors per arm. There is a simultaneous
static stack: allocate sixteen ranks per arm in the order rays 0,4,2.
The corresponding six fan ranks are (0,33,32,17,16,1). This preserves
the star certificate. Other arm blocks cannot insert any layer
between a crease pair of an arm. In the folded scaled orthogonal frame
the radial ray has x=y, whereas all trimmed ribbon images satisfy
x≥1/32 and y≤1/256, so no ribbon can pierce that radial ray.
The lower bounds apply to whole affine bands, not just sampled points.

The independent script `spectre_junction_check.py` constructs the
literal polygons, checks all intended closed contacts and positive-area
intersections, identifies shared physical faces by equal affine maps,
and verifies the resulting folded polygons. It then checks
crease/face penetration against actual strict folded interiors,
overlapping collinear fold-arc interleaving with four distinct faces,
proper crossing of folded crease interiors, and derives M/V at each
vertex from the *assembled* ranks.

It passes all 37 distinct outgoing-label triples from the 2,934
pairwise-legal oriented corner instances (a superset of corners in
infinite tilings). It also passes a complete ribbon between two
endpoint stars for every one of the 15 profiles.

### Closed single-cell collars

For a six-edge cell with all endpoint stars, affine maps now agree
everywhere on the collar; all vertex images coincide. A lexicographic
vertex-block order is a useful negative control: every one of the nine
standard types has a nonlocal piercing in that particular stack.

An exact order search was then used to find different layer orders.
The witness data in `spectre-collar-stacks.json` describe the order of
whole six-face vertex blocks and two-face inner ribbon blocks, together
with the internal vertex ranks. Four templates cover the nine
metatile types. The independent checker accepts every witness only
after reconstructing the physical polygons and all shared-face
identifications, deriving every local M/V from the actual ranks, and
rechecking all the static layer constraints. The rotated specimens
are rebuilt and replayed after transporting polygon and face ranks.
The optional `spectre_collar_search.py` supplies a bounded exact
witness search; certificates do not depend on trusting the search or
on a numerical optimizer.

The collar does not include the remaining region in the interior of
the hexagon; its boundary can have holes or cut edges. Thus even a
complete collar stack is not a filled hexagon paper folding.

## 6. Intercell obstruction: whole vertex blocks do not compose

A larger assembly cannot simply treat each vertex as an indivisible
layer block. For a terminal band at vertex Z let its *reach* be its
outward first port (in folded x coordinates). If it is strictly greater
than every folded port position (the peak) of a nonincident ribbon
from X to Y, then that terminal face covers the strict interior of
every vertical fold of that ribbon. The relative order of that face
against the chain of upper band faces cannot change from one end to
the other without a piercing.

This is not a monotone-chain assumption. The abstract Lean theorem
`chain_same_side` applies to arbitrary distinct face ranks along the
path. If all six faces belonging to each carrier vertex are grouped
into a separated block of the total stack, it yields the necessary
induced vertex comparison

    reach(Z) > peak(XY)  ⟹  Z is not strictly between X and Y.

Now take the literal source-legal Γ at axial (0,0) and Θ rotated by
one at axial (1,0). There are ten carrier vertices. The following
seven form a tripod (numbers are their indices in lexicographic
(1,w) integer coordinates):

| Node | Vertex index | Reach in 128ths |
|---|---:|---:|
| A | 1 | 60 |
| B | 3 | 59 |
| C | 4 | 56 |
| D | 6 | 54 |
| E | 7 | 64 |
| F | 8 | 56 |
| G | 9 | 64 |

The three paths use these peaks:

- A–B–C–E: 60,52,56. Every edge is strictly below reach(G)=64.
- A–B–D–F–G: 60,56,36,56. Every edge is strictly below reach(E)=64.
- E–C–B–D–F–G: 56,52,56,36,56. Every edge is strictly below reach(A)=60.

In any order of three distinct leaf blocks A,E,G there is a middle
one. Its opposite path starts and ends on opposite sides of it.
At least one edge along that path must straddle the middle leaf,
contradicting the reach condition. The Lean theorem
`legal_pair_unsplit_blocks_impossible` binds the symbolic
`tripod_core_impossible` to the literal source port tables, verifying
all twelve needed strict inequalities. The independent geometry replay
finds 84 exact covering port-segment points and rejects all 5,040
rank permutations of the seven-vertex core. Removing any one relation
permits an order, as an additional control.

**Consequences and scope.** In this neutral collar geometry the
Gamma–Theta(1) pair cannot have a static total layer order with all
six faces of each vertex forming separated blocks. This is stronger
than failure of the lexicographic order or of monotone internal bands.
It neither classifies arbitrary total layer orders of *individual*
faces nor rules out overlap-dependent comparisons or another geometry.

A 7-cell legal patch (24 vertices, 30 seams, 60 intended star/ribbon
joins) has an exact consistent affine collar map. Its initial
vertex-block stack fails; no global layer witness is claimed.

## 7. Status and next proof target

| Obligation | This increment |
|---|---|
| D3.3b branched junction | Orthogonal seam and six-ray corner maps/certificates, exact neutral alphabet, direct local polygon realizations. All nine closed collars have static layer witnesses in the stated model. |
| D3.4 intercell layers | Literal two-ended and three-arm stacks pass; symbolic tripod obstruction to unsplit vertex-block assembly on a legal neighboring pair. |
| D3.5 intrinsic decoding | Neutral signature equivalence and conditional carrier period transfer preserved; intrinsic extraction from a complete uncut crease sheet still needed. |
| D3.6 large physical patches | Consistent affine collar geometry on seven cells; common interleaved stack, singular-contact analysis, and physical filling of interior holes remain open. |
| D1‴ | Separate full-sheet non-local overlap obligation remains open. |

The next layer-search model must split vertex blocks into sector
ranks and constrain them by actual folded intersection components.
In particular, do not assume that a global total order of all
faces is necessary merely because several local stacks exist.
The tripod gives an explicit negative test that every proposed
intercell model should reproduce under its unsplit-block restriction.

## 8. Reproduce

```sh
lake exe cache get
lake build
set -o pipefail
lake env lean research/scripts/spectre_axioms.lean | python3 research/scripts/check_spectre_axioms.py
python3 research/scripts/spectre_ports_check.py --radius 4
python3 research/scripts/spectre_junction_check.py --patch-radius 1
# Optional bounded witness search, not part of the acceptance gate
python3 research/scripts/spectre_collar_search.py --tile 0
python3 research/scripts/spectre_collar_search.py --pair
```

No new external theorem is used as an axiom. The paper references
and independent source transcription are in the preceding D3 note.
