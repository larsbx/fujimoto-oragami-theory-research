module

public import FujimotoOrigami.Twist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The twist folded flat: layer order, Maekawa, and the shift law

`Twist` proves Kawasaki's condition at the inner vertices of Fujimoto's twist pattern.
Here we give the **folded state** itself and read off the mountain/valley assignment.

## The model (folded cross-section)
Around an inner vertex `B_k` the four creases cut four sectors (θ = π/n):

| sector | region of the pattern | angle |
|--------|-----------------------|-------|
| `S₁` | pleat `k` (parallelogram), from `B_kA_k` to `B_kB_{k+1}` | `π/2 + θ` |
| `S₂` | the inner polygon | `π − 2θ` |
| `S₃` | pleat `k−1`, from `B_kB_{k−1}` to `B_kD_{k−1}` | `π/2 − θ` |
| `S₄` | the triangle `D_{k−1}B_kA_k` | `2θ` |

Folding flat lays the sectors alternately face up and face down along a line of
directions. Each becomes an interval `[lo, hi]` of folded angle, with the creases at the
shared endpoints. A **layer order** is valid when no crease has to pass through a layer
that covers its folded position. The mountain/valley type of each crease is then read
off from the order (`mountain`).

## Results
* `twist_folded_state` — for every `n ≥ 3` (`0 < θ ≤ π/3`), stacking the sectors
  `S₂, S₃, S₄, S₁` (bottom to top) is a valid layer order. The sector intervals have the
  right lengths and glue at the creases.
* `twist_mv` — the assignment it forces: the radial pleat and both inner-polygon edges
  are mountains, the other pleat is a valley. So `#M − #V = 2` (**Maekawa**).
* `pleat_width` — **shift law.** The pleats are parallel strips of width `r · sin(2π/n)`.
  The folded state above does not involve `r`. So the ratio `OB : OA = r` only scales the
  centre polygon (radius `r`) and the pleat width; the twist's folded geometry is the same
  for ½, ⅓, ¼ and every other ratio.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- A sector in the folded cross-section: its folded interval, its orientation, and its
place in the layer order (higher is on top). -/
structure Sheet where
  lo : ℝ
  hi : ℝ
  up : Bool
  layer : ℕ

/-- `b` lies strictly between `a` and `c`. -/
def Between (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- A crease at folded position `x` joining `p` and `q` does not pierce `s`. -/
def Clear (p q s : Sheet) (x : ℝ) : Prop :=
  s.lo < x → x < s.hi → ¬ Between p.layer s.layer q.layer

/-- The crease from `p` to `q` is a mountain fold (seen from the first sheet's front):
`q` folds behind `p`'s face. -/
def mountain (p q : Sheet) : Bool := if p.up then q.layer < p.layer else p.layer < q.layer

section Vertex
variable (θ : ℝ)

/-- Pleat `k`: face up, folded onto `[0, π/2 + θ]`, top layer. -/
noncomputable def S₁ : Sheet := ⟨0, π / 2 + θ, true, 4⟩
/-- The inner polygon: face down, onto `[3θ − π/2, π/2 + θ]`, bottom layer. -/
noncomputable def S₂ : Sheet := ⟨3 * θ - π / 2, π / 2 + θ, false, 1⟩
/-- Pleat `k − 1`: face up, onto `[3θ − π/2, 2θ]`. -/
noncomputable def S₃ : Sheet := ⟨3 * θ - π / 2, 2 * θ, true, 2⟩
/-- The triangle: face down, onto `[0, 2θ]`. -/
noncomputable def S₄ : Sheet := ⟨0, 2 * θ, false, 3⟩

/-- **The twist folds flat at every inner vertex, for every `n ≥ 3`.** The folded
intervals have the sector angles as lengths and glue at the four creases (`b` at
`π/2 + θ`, `c` at `3θ − π/2`, `d` at `2θ`, `a` at `0`), and no crease pierces a layer. -/
theorem twist_folded_state (h0 : 0 < θ) (h1 : θ ≤ π / 3) :
    -- lengths are the sector angles
    ((S₁ θ).hi - (S₁ θ).lo = π / 2 + θ ∧ (S₂ θ).hi - (S₂ θ).lo = π - 2 * θ ∧
      (S₃ θ).hi - (S₃ θ).lo = π / 2 - θ ∧ (S₄ θ).hi - (S₄ θ).lo = 2 * θ) ∧
    -- consecutive sectors share the crease between them, and alternate face up/down
    ((S₁ θ).hi = (S₂ θ).hi ∧ (S₂ θ).lo = (S₃ θ).lo ∧ (S₃ θ).hi = (S₄ θ).hi ∧
      (S₄ θ).lo = (S₁ θ).lo) ∧
    ((S₁ θ).up ≠ (S₂ θ).up ∧ (S₂ θ).up ≠ (S₃ θ).up ∧ (S₃ θ).up ≠ (S₄ θ).up ∧
      (S₄ θ).up ≠ (S₁ θ).up) ∧
    -- no crease pierces a layer covering its folded position
    (Clear (S₁ θ) (S₂ θ) (S₃ θ) (π / 2 + θ) ∧ Clear (S₁ θ) (S₂ θ) (S₄ θ) (π / 2 + θ) ∧
      Clear (S₂ θ) (S₃ θ) (S₁ θ) (3 * θ - π / 2) ∧ Clear (S₂ θ) (S₃ θ) (S₄ θ) (3 * θ - π / 2) ∧
      Clear (S₃ θ) (S₄ θ) (S₁ θ) (2 * θ) ∧ Clear (S₃ θ) (S₄ θ) (S₂ θ) (2 * θ) ∧
      Clear (S₄ θ) (S₁ θ) (S₂ θ) 0 ∧ Clear (S₄ θ) (S₁ θ) (S₃ θ) 0) := by
  have hπ := pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [S₁, S₂, S₃, S₄]
  any_goals ring1
  any_goals decide
  -- each piercing check: either the layer is not strictly between, or the position is
  -- outside the sheet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hlo hhi <;>
    simp only [Between] at * <;> first | omega | (exfalso; linarith)

/-- **Mountain/valley assignment and Maekawa.** The radial pleat `a` and the inner edges
`b`, `c` are mountains; the pleat `d` is a valley; `#M − #V = 3 − 1 = 2`. -/
theorem twist_mv :
    mountain (S₁ θ) (S₂ θ) = true ∧ mountain (S₂ θ) (S₃ θ) = true ∧
      mountain (S₃ θ) (S₄ θ) = false ∧ mountain (S₄ θ) (S₁ θ) = true ∧
      ([mountain (S₁ θ) (S₂ θ), mountain (S₂ θ) (S₃ θ), mountain (S₃ θ) (S₄ θ),
        mountain (S₄ θ) (S₁ θ)].count true : ℤ) -
      ([mountain (S₁ θ) (S₂ θ), mountain (S₂ θ) (S₃ θ), mountain (S₃ θ) (S₄ θ),
        mountain (S₄ θ) (S₁ θ)].count false : ℤ) = 2 := by
  simp [mountain, S₁, S₂, S₃, S₄]

/-- For the hexagon (`θ = π/6`) the creases `c` and `a` land at the same folded position
`0`. Their layer pairs `{S₂, S₃}` and `{S₄, S₁}` must not interleave, and they don't: they
occupy layers `{1, 2}` and `{3, 4}`. -/
theorem twist_no_interleave :
    3 * (π / 6) - π / 2 = 0 ∧
      ¬ Between (S₂ θ).layer (S₄ θ).layer (S₃ θ).layer ∧
      ¬ Between (S₂ θ).layer (S₁ θ).layer (S₃ θ).layer ∧
      ¬ Between (S₄ θ).layer (S₂ θ).layer (S₁ θ).layer ∧
      ¬ Between (S₄ θ).layer (S₃ θ).layer (S₁ θ).layer := by
  refine ⟨by ring, ?_⟩
  simp only [S₁, S₂, S₃, S₄, Between]
  omega

end Vertex

/-- The hexagon: `θ = π/6`, sectors `120°, 120°, 60°, 60°`. -/
theorem hexagon_folded_state : 0 < π / 6 ∧ π / 6 ≤ π / 3 := by
  constructor <;> linarith [pi_pos]

open ComplexConjugate in
/-- **Shift law: pleat width.** The pleat between `B_kA_k` and `B_{k+1}D_k` is a strip
whose width (the component of `B_{k+1} − B_k` across the direction `ωᵏ`) is `r · Im ω`,
i.e. `r · sin(2π/n)`: proportional to the ratio. -/
theorem pleat_width {ω : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (r : ℝ) (k : ℕ) :
    (conj (ω ^ k) * (twistB ω r (k + 1) - twistB ω r k)).im = r * ω.im := by
  have hk : conj (ω ^ k) * ω ^ k = 1 := by
    rw [map_pow, hω, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h0)]
  have : conj (ω ^ k) * (twistB ω r (k + 1) - twistB ω r k) = (r : ℂ) * (ω - 1) := by
    simp only [twistB]
    linear_combination (r : ℂ) * (ω - 1) * hk
  rw [this]
  simp

end Fujimoto

end
