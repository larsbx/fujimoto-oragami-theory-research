module

public import FujimotoOrigami.TwistTessellation
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Marked hexagons for the Spectre tessellation interface

Source: Smith, Myers, Kaplan and Goodman-Strauss, "A chiral aperiodic
monotile", Combinatorial Theory 4(2) (2024), Fig. 4.2 and Theorem 5.1;
arXiv:2305.17743. The orientation exponents and corner incidences use
"On the Long-Range Order of the Spectre Tilings",
DOI 10.1007/s00454-025-00756-z, Fig. 3 and equation (1).

All nine metatiles have the same regular hexagonal carrier. This is their
combinatorial representation, not an isometry between a regular hexagon
and a Spectre. We admit rotations, never replace a state by a mirror image.
The substitution reverses handedness between hierarchical levels; that
hierarchy is deliberately NOT implemented or claimed proved here.

Boundary ports are abstract rational marks. They do not assert that a
crease pattern realizing these marks exists.
-/

@[expose] public section

namespace Fujimoto.Spectre

-- Kernel reduction of the finite tables; no native_decide.
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open HexCarrier

/-- In source order Γ Δ Θ Λ Ξ Π Σ Φ Ψ. -/
abbrev TileKind := Fin 9
/-- In source order α β γ δ ε ζ θ η. The last edge is unoriented. -/
abbrev EdgeKind := Fin 8
/-- Edge type and absolute direction, measured counterclockwise from up. -/
abbrev Mark := EdgeKind × Side
/-- Tile type and counterclockwise rotation. -/
abbrev Pose := TileKind × Side
/-- Vertex types p, q, s; p and q have two phases, s has six. -/
abbrev Vertex := Fin 3 × Side

/-- Sides start at the top vertex and proceed counterclockwise:
upper-left, left, lower-left, lower-right, right, upper-right.
Entries are (edge kind, absolute direction exponent) in Fig. 3. -/
def standardEdge : TileKind → Side → Mark :=
  ![![(1,2),(0,3),(0,1),(2,5),(3,0),(1,4)],  -- Γ
    ![(5,2),(2,0),(1,1),(4,5),(0,3),(2,1)],  -- Δ
    ![(1,2),(2,0),(1,1),(6,2),(1,3),(7,1)],  -- Θ
    ![(1,2),(2,0),(1,1),(4,5),(0,3),(6,1)],  -- Λ
    ![(1,2),(0,3),(4,1),(6,2),(1,3),(7,1)],  -- Ξ
    ![(1,2),(0,3),(4,1),(4,5),(0,3),(6,1)],  -- Π
    ![(3,5),(5,0),(1,1),(4,5),(0,3),(2,1)],  -- Σ
    ![(1,2),(2,0),(1,1),(4,5),(4,3),(7,1)],  -- Φ
    ![(1,2),(0,3),(4,1),(4,5),(4,3),(7,1)]]  -- Ψ

/-- Direction in which a cell's own boundary traverses side k. -/
def traversal (k : Side) : Side := k + 2

def rotateMark (m : Mark) (r : Side) : Mark := (m.1, m.2 + r)

/-- Rotate both local side slot and absolute direction; do not reflect. -/
def markAt (p : Pose) (k : Side) : Mark :=
  rotateMark (standardEdge p.1 (k - p.2)) p.2

/-- An unoriented physical edge key: η identifies the two directions differing
by 3, whereas the seven other kinds retain their direction. -/
def edgeKey (m : Mark) : Mark :=
  (m.1, if m.1 = 7 then ⟨m.2.val % 3, by omega⟩ else m.2)

def Matches (m n : Mark) : Prop := edgeKey m = edgeKey n

instance (m n : Mark) : Decidable (Matches m n) := by
  unfold Matches
  infer_instance

/-- A marked edge must run parallel to its assigned carrier side. -/
def Aligned (k : Side) (m : Mark) : Prop :=
  m.2 = traversal k ∨ m.2 = traversal (opposite k)

instance (k : Side) (m : Mark) : Decidable (Aligned k m) := by
  unfold Aligned
  infer_instance

theorem marks_aligned : ∀ (p : Pose) (k : Side), Aligned k (markAt p k) := by
  decide

/-- The canonical phase of a vertex. p and q have period two; s period six. -/
def vertex (kind : Fin 3) (r : Side) : Vertex :=
  (kind, if kind = 2 then r else ⟨r.val % 2, by omega⟩)

def rotateVertex (v : Vertex) (r : Side) : Vertex := vertex v.1 (v.2 + r)

/-- Source and target of the reference (upward) oriented edge. This is the
incidence data in equation (1) of the long-range-order paper, before rotation,
except that the δ tail is forced by Fig. 3 corner closure (see research note). -/
def referenceEnds : EdgeKind → Vertex × Vertex :=
  ![(vertex 2 3, vertex 0 0), -- α: p - r³s
    (vertex 1 1, vertex 2 4), -- β: r⁴s - rq
    (vertex 2 5, vertex 2 0), -- γ: s - r⁵s
    (vertex 2 5, vertex 2 2), -- δ: r²s - r⁵s (Fig. 3 corner closure)
    (vertex 1 1, vertex 0 0), -- ε: p - rq
    (vertex 2 5, vertex 2 4), -- ζ: r⁴s - r⁵s
    (vertex 2 5, vertex 1 0), -- θ: q - r⁵s
    (vertex 1 1, vertex 1 0)] -- η: q - rq

def directedEnds (m : Mark) : Vertex × Vertex :=
  (rotateVertex (referenceEnds m.1).1 m.2,
   rotateVertex (referenceEnds m.1).2 m.2)

def boundaryEnds (k : Side) (m : Mark) : Vertex × Vertex :=
  let e := directedEnds m
  if m.2 = traversal k then e else (e.2, e.1)

def cornerAt (p : Pose) (k : Side) : Vertex :=
  (boundaryEnds k (markAt p k)).1

/-- The two descriptions of each corner of each oriented hexagon are equal. -/
theorem corner_consistent : ∀ (p : Pose) (k : Side),
    (boundaryEnds k (markAt p k)).2 = cornerAt p (k + 1) := by
  decide

/-- Independent corner-closure control: Γ's lower-right γ edge ends at r⁵s.
The next (δ) edge must therefore start there, not at the printed r⁴s of
equation (1). This verifies the local discrepancy, not other results of that paper. -/
theorem gamma_delta_tail_forced :
    (boundaryEnds 3 (standardEdge 0 3)).2 = vertex 2 5 := by decide

theorem gamma_printed_delta_tail_fails :
    (boundaryEnds 3 (standardEdge 0 3)).2 ≠ vertex 2 4 := by decide

/-- Matching reverses the boundary order, including the special η edge. -/
theorem matched_endpoints : ∀ (k : Side) (m n : Mark),
    Aligned k m → Aligned (opposite k) n → Matches m n →
    boundaryEnds k m =
      ((boundaryEnds (opposite k) n).2, (boundaryEnds (opposite k) n).1) := by
  decide

/-- The 54 states of the fixed-handed marked hexagonal model. -/
def allPoses : List Pose :=
  (List.finRange 9).flatMap fun t => (List.finRange 6).map fun r => (t, r)

def allEdgeKeys : List Mark :=
  allPoses.flatMap fun p => (List.finRange 6).map fun k => edgeKey (markAt p k)

def allCorners : List Vertex :=
  allPoses.flatMap fun p => (List.finRange 6).map fun k => cornerAt p k

/-- The incidence inventories agree with the published AP complex. -/
theorem pose_count : allPoses.length = 54 := by decide
theorem edge_key_count : allEdgeKeys.eraseDups.length = 45 := by decide
theorem corner_count : allCorners.eraseDups.length = 10 := by decide

/-- One abstract exit mark at numerator 1,...,15 over denominator 16.
The seven oriented types get complementary offsets; η gets the midpoint.
An actual fold realization must supply these (or equivalent) ports. -/
def portNumerator (k : Side) (m : Mark) : ℕ :=
  if m.1 = 7 then 8
  else if m.2 = traversal k then m.1.val + 1
  else 15 - m.1.val

def portAt (p : Pose) (k : Side) : ℕ := portNumerator k (markAt p k)

theorem ports_interior : ∀ (k : Side) (m : Mark),
    0 < portNumerator k m ∧ portNumerator k m < 16 := by decide

/-- Full finite equivalence: positional complement matching is exactly the
Spectre matching rule on aligned marks (not just a necessary condition). -/
theorem port_complement_iff : ∀ (k : Side) (m n : Mark),
    Aligned k m → Aligned (opposite k) n →
    (portNumerator k m + portNumerator (opposite k) n = 16 ↔ Matches m n) := by
  decide

theorem pose_port_match_iff (p q : Pose) (k : Side) :
    portAt p k + portAt q (opposite k) = 16 ↔
      Matches (markAt p k) (markAt q (opposite k)) :=
  port_complement_iff k _ _ (marks_aligned p k) (marks_aligned q (opposite k))

/-- Binding abstract ports to literal affine boundary coordinates in any
characteristic-zero field (in particular the exact hexagonal number field). -/
theorem coordinate_port_match_iff {K : Type*} [Field K] [CharZero K]
    (p q : Pose) (k : Side) {a b : K} (hab : a ≠ b) :
    edgeMark a b ((portAt p k : K) / 16) =
      edgeMark b a ((portAt q (opposite k) : K) / 16) ↔
        Matches (markAt p k) (markAt q (opposite k)) := by
  rw [reversed_edgeMark_iff hab, ← pose_port_match_iff p q k]
  constructor
  · intro h
    have h' : (portAt p k : K) + (portAt q (opposite k) : K) = 16 := by
      linear_combination 16 * h
    exact_mod_cast h'
  · intro h
    have h' : (portAt p k : K) + (portAt q (opposite k) : K) = 16 := by
      exact_mod_cast h
    linear_combination h' / 16

/-- Ordered, rotation-sensitive port words. No external decoration is needed to
decode a pose at the abstract boundary-signature level. -/
def portWord (p : Pose) : List ℕ := List.ofFn (portAt p)

def decodePorts (w : List ℕ) : Option Pose :=
  allPoses.find? fun p => portWord p == w

/-- A kernel-reduced complete finite round trip, for every oriented state. -/
theorem decode_encode_ports : ∀ p : Pose, decodePorts (portWord p) = some p := by
  decide

theorem portWord_injective : Function.Injective portWord := by
  intro p q h
  have h' := congrArg decodePorts h
  rw [decode_encode_ports, decode_encode_ports] at h'
  exact Option.some.inj h'

theorem port_vector_injective {p q : Pose} (h : ∀ k, portAt p k = portAt q k) : p = q := by
  apply portWord_injective
  unfold portWord
  rw [show portAt p = portAt q from funext h]

/-- Reflection across the top-bottom axis reverses the cyclic slots and
complements the oriented edge fractions. -/
def reflectedPortWord (p : Pose) : List ℕ :=
  List.ofFn fun k : Side => 16 - portAt p (5 - k)

/-- No reflected abstract port signature is one of the 54 admitted states.
This is intrinsic handedness of the port alphabet, not of an actual folded
paper tile; rotations of reflections are included through all input poses. -/
theorem reflected_ports_rejected : ∀ p : Pose, decodePorts (reflectedPortWord p) = none := by
  decide

/-- Even a single marked pose cannot be represented by uniform side offsets. -/
theorem no_constant_port_word : ∀ p : Pose, ∃ k : Side, portAt p k ≠ portAt p 0 := by
  decide

/-- Carrier-level matching, independent of folding geometry. -/
def MarkedLegal (h : Site → Pose) : Prop :=
  ∀ x k, Matches (markAt (h x) k) (markAt (h (neighbor x k)) (opposite k))

/-- The shared-edge identification also identifies each endpoint, not merely
the edge names. Applying this at the three edges incident to a carrier
vertex gives agreement of all three corner labels. -/
theorem legal_shared_corner (h : Site → Pose) (hl : MarkedLegal h) (x : Site) (k : Side) :
    cornerAt (h x) k = cornerAt (h (neighbor x k)) (opposite k + 1) := by
  have he := matched_endpoints k (markAt (h x) k)
    (markAt (h (neighbor x k)) (opposite k)) (marks_aligned (h x) k)
    (marks_aligned (h (neighbor x k)) (opposite k)) (hl x k)
  exact (congrArg Prod.fst he).trans (corner_consistent _ _)

abbrev PortConfig := Site → Side → ℕ

def encode (h : Site → Pose) : PortConfig := fun x => portAt (h x)

/-- A computable partial decoder on every site. Valid local signatures
are decoded successfully by the certified finite round trip. -/
def decodeConfig (c : PortConfig) (x : Site) : Option Pose :=
  decodePorts (List.ofFn (c x))

theorem decode_config_encode (h : Site → Pose) (x : Site) :
    decodeConfig (encode h) x = some (h x) := decode_encode_ports (h x)

/-- The decoder does not depend on absolute site addresses. -/
theorem decode_config_shift (c : PortConfig) (d x : Site) :
    decodeConfig (fun y => c (shift y d)) x = decodeConfig c (shift x d) := rfl

def PortMatched (c : PortConfig) : Prop :=
  ∀ x k, c x k + c (neighbor x k) (opposite k) = 16

def PortLegal (c : PortConfig) : Prop :=
  (∀ x, ∃ p : Pose, ∀ k, c x k = portAt p k) ∧ PortMatched c

theorem encode_matched_iff (h : Site → Pose) :
    PortMatched (encode h) ↔ MarkedLegal h := by
  constructor
  · intro hm x k
    exact (pose_port_match_iff (h x) (h (neighbor x k)) k).mp (hm x k)
  · intro hm x k
    exact (pose_port_match_iff (h x) (h (neighbor x k)) k).mpr (hm x k)

theorem encode_period_iff (h : Site → Pose) (d : Site) :
    IsPeriod (encode h) d ↔ IsPeriod h d := by
  constructor
  · intro hp x
    apply port_vector_injective
    intro k
    exact congrFun (hp x) k
  · intro hp x
    exact congrArg portAt (hp x)

/-- Exact abstraction and reconstruction at the carrier level.
This states no geometric embedding or fold-layer theorem. -/
theorem port_legal_iff (c : PortConfig) :
    PortLegal c ↔ ∃ h : Site → Pose, MarkedLegal h ∧ c = encode h := by
  classical
  constructor
  · rintro ⟨hd, hm⟩
    let h : Site → Pose := fun x => Classical.choose (hd x)
    have he : c = encode h := by
      funext x k
      exact Classical.choose_spec (hd x) k
    refine ⟨h, (encode_matched_iff h).mp ?_, he⟩
    rw [← he]
    exact hm
  · rintro ⟨h, hl, rfl⟩
    exact ⟨fun x => ⟨h x, fun _ => rfl⟩, (encode_matched_iff h).mpr hl⟩

/-- Existence is transferred only at the abstract port level. -/
theorem port_nonempty_iff :
    (∃ c : PortConfig, PortLegal c) ↔ ∃ h : Site → Pose, MarkedLegal h := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h, hl, _⟩ := (port_legal_iff c).mp hc
    exact ⟨h, hl⟩
  · rintro ⟨h, hl⟩
    exact ⟨encode h, (port_legal_iff (encode h)).mpr ⟨h, hl, rfl⟩⟩

/-- Conditional aperiodicity transfer. The published Spectre hierarchy
(Theorem 5.1, Smith et al.) is an explicit hypothesis, not a Lean axiom.
The claim concerns axial translations of the abstract carrier, not visible
folded images or a continuous paper realization. -/
theorem port_aperiodic_of_marked
    (haper : ∀ h : Site → Pose, MarkedLegal h → ∀ d, IsPeriod h d → d = (0, 0))
    (c : PortConfig) (hc : PortLegal c) (d : Site) (hp : IsPeriod c d) : d = (0, 0) := by
  obtain ⟨h, hl, he⟩ := (port_legal_iff c).mp hc
  rw [he] at hp
  exact haper h hl d ((encode_period_iff h d).mp hp)

end Fujimoto.Spectre
