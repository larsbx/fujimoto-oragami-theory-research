module

public import FujimotoOrigami.Twist

/-!
# Boundary obstructions for tessellating basic Fujimoto twists

An edge of a basic twist has one interior exit mark. With coherent cyclic
orientation the two cells incident to an edge traverse it in opposite directions.
Matching those marks alone forces complementary ratios. The regular hexagonal
carrier has a triangle through every site, forcing the ratio to be one half
everywhere. This is a necessary condition, not a folding construction.

Two further local controls distinguish matching positions from foldability:
a degree-three junction cannot pass the Maekawa count, and adding both seam
rays at an aligned basic hexagon exit fails Kawasaki's reflection identity.
-/

@[expose] public section

namespace Fujimoto

variable {K : Type*} [Field K]

/-- Affine mark on an oriented edge. -/
def edgeMark (a b r : K) : K := a + r * (b - a)

/-- The affine mark is literally the one in the basic twist. -/
theorem twistD_eq_edgeMark (ω r : ℂ) (k : ℕ) :
    twistD ω r k = edgeMark (twistA ω k) (twistA ω (k + 1)) r := rfl

/-- Two nondegenerate endpoints read in reverse have matching marks exactly at
complementary ratios. -/
theorem reversed_edgeMark_iff {a b r s : K} (hab : a ≠ b) :
    edgeMark a b r = edgeMark b a s ↔ r + s = 1 := by
  unfold edgeMark
  constructor
  · intro h
    have hz : (r + s - 1) * (b - a) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hab.symm))
  · intro h
    linear_combination (b - a) * h

/-- Keeping the regular concentric inner polygon and the original pleat
parallelogram is incompatible with independently chosen side ratios. -/
theorem parallelogram_edgeMark_iff {a b r p : K} (hab : a ≠ b) :
    edgeMark a b p - r * b = a - r * a ↔ p = r := by
  unfold edgeMark
  constructor
  · intro h
    have hz : (p - r) * (b - a) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hab.symm))
  · rintro rfl
    ring

/-- The exact odd-cycle obstruction on one triangular triple. -/
theorem triangle_complements_half [CharZero K] {r s t : K}
    (hrs : r + s = 1) (hrt : r + t = 1) (hst : s + t = 1) :
    r = 1 / 2 := by
  linear_combination (hrs + hrt - hst) / 2

namespace HexCarrier

/-- Axial coordinates for a regular hexagonal carrier, with six cyclic sides. -/
abbrev Site := ℤ × ℤ
abbrev Side := Fin 6

def opposite (k : Side) : Side := k + 3

def neighbor (x : Site) (k : Side) : Site :=
  match k.val with
  | 0 => (x.1 + 1, x.2)
  | 1 => (x.1, x.2 + 1)
  | 2 => (x.1 - 1, x.2 + 1)
  | 3 => (x.1 - 1, x.2)
  | 4 => (x.1, x.2 - 1)
  | _ => (x.1 + 1, x.2 - 1)

theorem neighbor_triangle (x : Site) :
    neighbor (neighbor x 0) 2 = neighbor x 1 := by
  rcases x with ⟨a, b⟩
  simp [neighbor]

theorem neighbor_opposite (x : Site) (k : Side) :
    neighbor (neighbor x k) (opposite k) = x := by
  rcases x with ⟨a, b⟩
  fin_cases k <;> simp [neighbor, opposite]

/-- Direct complement matching on every edge is equivalent to the uniform
half-pattern; no graph connectedness premise is needed. -/
theorem all_complements_iff_half [CharZero K] (r : Site → K) :
    (∀ x k, r x + r (neighbor x k) = 1) ↔ (∀ x, r x = 1 / 2) := by
  constructor
  · intro h x
    have hst := h (neighbor x 0) 2
    rw [neighbor_triangle] at hst
    exact triangle_complements_half (h x 0) (h x 1) hst
  · intro h x k
    rw [h, h]
    ring

/-- Translation of axial carrier sites. -/
def shift (x d : Site) : Site := (x.1 + d.1, x.2 + d.2)

def IsPeriod {α : Type*} (f : Site → α) (d : Site) : Prop :=
  ∀ x, f (shift x d) = f x

/-- Rotationally aligned adjacency is translation invariant. -/
theorem neighbor_shift (x d : Site) (k : Side) :
    neighbor (shift x d) k = shift (neighbor x k) d := by
  rcases x with ⟨a, b⟩
  rcases d with ⟨c, e⟩
  fin_cases k <;> simp [neighbor, shift] <;> omega

end HexCarrier

/-- Arithmetic consequence of Maekawa's necessary condition at a nondegenerate
interior vertex: the three active radial creases at an unmodified hexagonal
carrier vertex cannot receive mountain/valley counts satisfying it. -/
theorem three_active_crease_obstruction (m v : ℕ) (h : m + v = 3) :
    ¬ ((m : ℤ) - (v : ℤ) = 2 ∨ (m : ℤ) - (v : ℤ) = -2) := by
  omega

open ComplexConjugate

/-- Opposite rays have the same supporting-line reflection. -/
theorem refl_neg_direction (u z : ℂ) : refl (-u) z = refl u z := by
  simp [refl, map_neg]

/-- The four alternating supporting lines at a basic seam intersection (one
radial pleat line and the outer edge line) have monodromy ω², not generally 1. -/
theorem basic_seam_cross_multiplier {ω : ℂ} (hω : conj ω = ω⁻¹)
    (h0 : ω ≠ 0) (h1 : ω ≠ 1) (z : ℂ) :
    refl (ω - 1) (refl 1 (refl (ω - 1) (refl 1 z))) = ω ^ 2 * z := by
  have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hsub' : ω⁻¹ - 1 ≠ 0 := by
    intro h
    apply h1
    simpa using congrArg (·⁻¹) (sub_eq_zero.mp h)
  have hr : (ω - 1) / conj (ω - 1) = -ω := by
    rw [map_sub, map_one, hω]
    field_simp
    ring
  rw [refl_refl, refl_refl, hr]
  simp
  ring

/-- In the regular hexagon this alternating crossing cannot satisfy the
Kawasaki reflection identity, even at the single test point z=1. -/
theorem hexagon_basic_seam_cross_not_flat :
    let ω : ℂ := ⟨1 / 2, √3 / 2⟩
    refl (ω - 1) (refl 1 (refl (ω - 1) (refl 1 1))) ≠ 1 := by
  intro ω
  obtain ⟨hunit, h0, h1, _⟩ := hexagon_root
  change conj ω = ω⁻¹ at hunit
  change ω ≠ 0 at h0
  change ω ≠ 1 at h1
  have hneg : ω ≠ -1 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [ω] at he
  have h2 : ω ^ 2 ≠ 1 := by
    intro h
    have hz : (ω - 1) * (ω + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with he | he
    · exact h1 (sub_eq_zero.mp he)
    · apply hneg
      linear_combination he
  rw [basic_seam_cross_multiplier hunit h0 h1, mul_one]
  exact h2

/-- Version with the literal four opposite rays. -/
theorem hexagon_basic_seam_ray_cross_not_flat :
    let ω : ℂ := ⟨1 / 2, √3 / 2⟩
    refl (-(ω - 1)) (refl (-1) (refl (ω - 1) (refl 1 1))) ≠ 1 := by
  intro ω
  rw [refl_neg_direction, refl_neg_direction]
  exact hexagon_basic_seam_cross_not_flat

/-- Two congruent neighboring carrier hexagons at the shared edge 1→ω
are related by a half-turn around its midpoint. At complementary exit ratios,
the two pleat rays therefore have the same supporting radial line. -/
theorem paired_basic_exit_geometry (ω r s : ℂ) (h : r + s = 1) :
    edgeMark 1 ω r = (1 + ω) - edgeMark 1 ω s ∧
    r * ω - edgeMark 1 ω r = r - 1 ∧
    ((1 + ω) - s * ω) - ((1 + ω) - edgeMark 1 ω s) = 1 - s := by
  unfold edgeMark
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (ω - 1) * h
  · ring
  · ring

/-- In the unmodified matched basic-cell topology, allowing either or both
half-seam rays to be active does not fix the aligned exit. One additional
ray would give an odd interior degree, and two give the forbidden crossing.
Maekawa and Kawasaki here are explicit *necessary local* conditions. -/
theorem aligned_exit_forbids_seam_rays (a b : Bool)
    (hM : ∃ m v : ℕ,
      m + v = 2 + (if a then 1 else 0) + (if b then 1 else 0) ∧
        ((m : ℤ) - (v : ℤ) = 2 ∨ (m : ℤ) - (v : ℤ) = -2))
    (hK : a = true → b = true →
      let ω : ℂ := ⟨1 / 2, √3 / 2⟩
      refl (-(ω - 1)) (refl (-1) (refl (ω - 1) (refl 1 1))) = 1) :
    a = false ∧ b = false := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · obtain ⟨m, v, hn, hm⟩ := hM
    have h3 : m + v = 3 := by simpa using hn
    exact False.elim (three_active_crease_obstruction m v h3 hm)
  · obtain ⟨m, v, hn, hm⟩ := hM
    have h3 : m + v = 3 := by simpa using hn
    exact False.elim (three_active_crease_obstruction m v h3 hm)
  · exact False.elim (hexagon_basic_seam_ray_cross_not_flat (hK rfl rfl))

end Fujimoto
