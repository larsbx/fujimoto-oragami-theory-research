module

public import FujimotoOrigami.SpectreHexagon

/-!
# Closure obstruction beyond concentric twists

Allow an arbitrary inner polygon, but keep one exit mark and one original
parallelogram pleat per outer side. Let each of the seven directional marked
edge kinds have its own fixed signed offset from 1/2, with the opposite
direction complemented and η at 1/2.

The parallelogram identities prescribe the six inner-edge displacements.
Their sum must vanish. In the exact basis (1, ω), ω² = ω - 1, each marked
hexagon supplies two linear equations. Seven equations from five tiles
already force all seven offsets to vanish. Thus changing the inner polygon
alone cannot realize the nine-type port alphabet with this topology.
-/

@[expose] public section

namespace Fujimoto.Spectre

open HexCarrier

variable {K : Type*} [Field K]

/-- Unit edge directions in the (1, ω) basis, rotated by successive powers of
ω with ω² = ω - 1. A change of orientation and scaling of the carrier does
not affect the closure test. -/
def rootX (k : Side) : K := (![1,0,-1,-1,0,1] : Side → K) k
def rootY (k : Side) : K := (![0,1,1,0,-1,-1] : Side → K) k

/-- Regular hexagon, starting at (0,0) in this translated/rotated basis. -/
def outerX (k : Side) : K := (![0,1,1,0,-1,-1] : Side → K) k
def outerY (k : Side) : K := (![0,0,1,2,2,1] : Side → K) k

theorem outer_step_x (k : Side) :
    (outerX (k + 1) : K) - outerX k = rootX k := by
  fin_cases k <;> norm_num [outerX, rootX, Fin.add_def]

theorem outer_step_y (k : Side) :
    (outerY (k + 1) : K) - outerY k = rootY k := by
  fin_cases k <;> norm_num [outerY, rootY, Fin.add_def]

/-- Arbitrary per-kind directional alphabet; do not assume the particular
sixteenth-valued port table. η is ignored, since an unoriented single port
must be at the midpoint. -/
def signedOffset (x : EdgeKind → K) (t : TileKind) (k : Side) : K :=
  let m := standardEdge t k
  if m.1 = 7 then 0
  else if m.2 = traversal k then x m.1 else -x m.1

def sideFraction (x : EdgeKind → K) (t : TileKind) (k : Side) : K :=
  1 / 2 + signedOffset x t k

def sum6 (f : Side → K) : K := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def residualX (x : EdgeKind → K) (t : TileKind) : K :=
  sum6 fun k => signedOffset x t k * rootX k

def residualY (x : EdgeKind → K) (t : TileKind) : K :=
  sum6 fun k => signedOffset x t k * rootY k

def ClosedOffsets (x : EdgeKind → K) (t : TileKind) : Prop :=
  residualX x t = 0 ∧ residualY x t = 0

/-- Six consecutive inner edges of any closed polygon sum to zero. -/
theorem closed_steps_sum_zero (b v : Side → K)
    (h : ∀ k, b (k + 1) - b k = v k) : sum6 v = 0 := by
  have h0 : b 1 - b 0 = v 0 := h 0
  have h1 : b 2 - b 1 = v 1 := h 1
  have h2 : b 3 - b 2 = v 2 := h 2
  have h3 : b 4 - b 3 = v 3 := h 3
  have h4 : b 5 - b 4 = v 4 := h 4
  have h5 : b 0 - b 5 = v 5 := h 5
  unfold sum6
  linear_combination -h0 - h1 - h2 - h3 - h4 - h5

/-- Literal parallelogram equations in each coordinate, allowing any six
inner vertices; no assumptions of concentricity, regularity, or convexity
of the inner polygon. This is a necessary geometry interface, not sufficient
for folding. -/
def HasParallelogramCell (x : EdgeKind → K) (t : TileKind) : Prop :=
  ∃ bX bY : Side → K, ∀ k,
    edgeMark (outerX k) (outerX (k + 1)) (sideFraction x t k) - bX (k + 1) =
      outerX k - bX k ∧
    edgeMark (outerY k) (outerY (k + 1)) (sideFraction x t k) - bY (k + 1) =
      outerY k - bY k

/-- The parallelogram identity forces the prescribed inner-edge displacement;
closing those displacements gives the linear constraints used below. -/
theorem parallelogram_cell_closed [CharZero K] {x : EdgeKind → K} {t : TileKind}
    (h : HasParallelogramCell x t) : ClosedOffsets x t := by
  obtain ⟨bX, bY, hb⟩ := h
  have hx (k : Side) : bX (k + 1) - bX k = sideFraction x t k * rootX k := by
    have he := (hb k).1
    unfold edgeMark at he
    rw [outer_step_x] at he
    linear_combination -he
  have hy (k : Side) : bY (k + 1) - bY k = sideFraction x t k * rootY k := by
    have he := (hb k).2
    unfold edgeMark at he
    rw [outer_step_y] at he
    linear_combination -he
  have sx := closed_steps_sum_zero bX (fun k => sideFraction x t k * rootX k) hx
  have sy := closed_steps_sum_zero bY (fun k => sideFraction x t k * rootY k) hy
  constructor
  · unfold residualX sum6
    norm_num [sum6, sideFraction, rootX] at sx ⊢
    linear_combination sx
  · unfold residualY sum6
    norm_num [sum6, sideFraction, rootY] at sy ⊢
    linear_combination sy

/-- The following seven constraints are actual rows of the marked-word
closure matrix (not separately assumed equations). -/
theorem psi_x (x : EdgeKind → K) : residualX x 8 = x 1 := by
  change x 1 * 1 + x 0 * 0 + (-x 4) * (-1) + x 4 * (-1) +
    (-x 4) * 0 + 0 * 1 = x 1
  ring

theorem psi_y (x : EdgeKind → K) : residualY x 8 = x 0 := by
  change x 1 * 0 + x 0 * 1 + (-x 4) * 1 + x 4 * 0 +
    (-x 4) * (-1) + 0 * (-1) = x 0
  ring

theorem theta_x (x : EdgeKind → K) : residualX x 2 = 2 * x 1 + x 6 := by
  change x 1 * 1 + (-x 2) * 0 + (-x 1) * (-1) + (-x 6) * (-1) +
    (-x 1) * 0 + 0 * 1 = 2 * x 1 + x 6
  ring

theorem theta_y (x : EdgeKind → K) : residualY x 2 = -x 2 := by
  change x 1 * 0 + (-x 2) * 1 + (-x 1) * 1 + (-x 6) * 0 +
    (-x 1) * (-1) + 0 * (-1) = -x 2
  ring

theorem gamma_y (x : EdgeKind → K) : residualY x 0 = x 1 - x 3 := by
  change x 1 * 0 + x 0 * 1 + (-x 0) * 1 + x 2 * 0 +
    x 3 * (-1) + (-x 1) * (-1) = x 1 - x 3
  ring

theorem phi_x (x : EdgeKind → K) : residualX x 7 = 2 * x 1 - x 4 := by
  change x 1 * 1 + (-x 2) * 0 + (-x 1) * (-1) + x 4 * (-1) +
    (-x 4) * 0 + 0 * 1 = 2 * x 1 - x 4
  ring

theorem delta_x (x : EdgeKind → K) : residualX x 1 = x 5 + x 1 + x 2 - x 4 := by
  change x 5 * 1 + (-x 2) * 0 + (-x 1) * (-1) + x 4 * (-1) +
    (-x 0) * 0 + x 2 * 1 = x 5 + x 1 + x 2 - x 4
  ring

/-- In fact Γ, Δ, Θ, Φ, Ψ alone suffice to annihilate the whole alphabet. -/
theorem five_closures_force_zero (x : EdgeKind → K)
    (hΓ : ClosedOffsets x 0) (hΔ : ClosedOffsets x 1)
    (hΘ : ClosedOffsets x 2) (hΦ : ClosedOffsets x 7)
    (hΨ : ClosedOffsets x 8) :
    ∀ j : EdgeKind, j ≠ 7 → x j = 0 := by
  have hb := (psi_x x).symm.trans hΨ.1
  have ha := (psi_y x).symm.trans hΨ.2
  have hcy := (theta_y x).symm.trans hΘ.2
  have hc : x 2 = 0 := by linear_combination -hcy
  have htx := (theta_x x).symm.trans hΘ.1
  have ht : x 6 = 0 := by linear_combination htx - 2 * hb
  have hdy := (gamma_y x).symm.trans hΓ.2
  have hd : x 3 = 0 := by linear_combination hb - hdy
  have hex := (phi_x x).symm.trans hΦ.1
  have he : x 4 = 0 := by linear_combination 2 * hb - hex
  have hzx := (delta_x x).symm.trans hΔ.1
  have hz : x 5 = 0 := by linear_combination hzx - hb - hc + he
  intro j hj
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hz
  · exact ht
  · exact False.elim (hj rfl)

/-- Stronger than the uniform-radius obstruction. Even arbitrary inner
polygons cannot realize a nontrivial common one-port alphabet under the
original parallelogram equations. -/
theorem parallelogram_alphabet_collapses [CharZero K] (x : EdgeKind → K)
    (h : ∀ t : TileKind, HasParallelogramCell x t) :
    ∀ j : EdgeKind, j ≠ 7 → x j = 0 :=
  five_closures_force_zero x
    (parallelogram_cell_closed (h 0)) (parallelogram_cell_closed (h 1))
    (parallelogram_cell_closed (h 2)) (parallelogram_cell_closed (h 7))
    (parallelogram_cell_closed (h 8))

theorem parallelogram_alphabet_all_midpoints [CharZero K] (x : EdgeKind → K)
    (h : ∀ t : TileKind, HasParallelogramCell x t) :
    ∀ t k, sideFraction x t k = 1 / 2 := by
  intro t k
  by_cases hj : (standardEdge t k).1 = 7
  · simp [sideFraction, signedOffset, hj]
  · have hz := parallelogram_alphabet_collapses x h (standardEdge t k).1 hj
    simp [sideFraction, signedOffset, hj, hz]

/-- The first proposed single-port code supplies these signed offsets. -/
def concreteOffsets (j : EdgeKind) : ℚ := ((j.val : ℚ) + 1) / 16 - 1 / 2

theorem concrete_port_fraction : ∀ (t : TileKind) (k : Side),
    sideFraction concreteOffsets t k = (portAt (t, 0) k : ℚ) / 16 := by
  intro t k
  fin_cases t <;> fin_cases k <;>
    norm_num [sideFraction, signedOffset, concreteOffsets, portAt, portNumerator,
      markAt, rotateMark, standardEdge, traversal, Fin.add_def, Fin.sub_def]

/-- Every one of the nine concrete single-port words fails the inner-edge
closure test, not just the family as a whole. -/
theorem concrete_ports_fail_closure :
    ∀ t : TileKind, ¬ (residualX concreteOffsets t = 0 ∧ residualY concreteOffsets t = 0) := by
  intro t h
  fin_cases t <;>
    norm_num [residualX, residualY, sum6, signedOffset, concreteOffsets, standardEdge,
      traversal, rootX, rootY, Fin.add_def] at h

theorem concrete_ports_no_cell (t : TileKind) :
    ¬ HasParallelogramCell concreteOffsets t := by
  intro h
  exact concrete_ports_fail_closure t (parallelogram_cell_closed h)

end Fujimoto.Spectre
