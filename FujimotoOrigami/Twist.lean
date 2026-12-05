module

public import FujimotoOrigami.LineMethod
public import Mathlib.Analysis.Complex.Basic

/-!
# The basic twist pattern (ねじり折りの基本パターン, pp. 6–9)

Fujimoto's twists start from two concentric regular polygons (p. 6, Fig. 1). The inner one
has radius `r` times the outer (`OB : OA = r`; his "½", "⅓", "¼" patterns). We place the
pattern in the complex plane with `ω` a primitive `n`-th root of unity:

* outer vertices `A_k = ωᵏ`, inner vertices `B_k = r ωᵏ`;
* `D_k = A_k + r (A_{k+1} − A_k)` on the outer edge, at the same fraction `r`;
* creases: the inner polygon's edges, the radial pleats `B_k A_k`, and the pleats
  `B_k D_{k−1}`.

## Results
* `twist_parallelogram` — `B_k D_{k−1}` is a translate of `B_{k−1} A_{k−1}`, so every pleat
  is a parallelogram, for every ratio `r`. The shift `OB : OA` is the fraction `AD : AE`
  marked on the outer edge.
* `twist_vertex_flat` — **local flat-foldability.** At each inner vertex the four creases
  have directions `1, ω − 1, ω̄ − 1, ω̄` (up to rotation and positive scaling) in cyclic
  order. Composing the reflections in them returns every point to itself, which is
  Kawasaki's condition. It holds for **every** `n ≥ 3` and **every** ratio `r`; the only
  input is `|ω| = 1`.
* `twist_vertex_flat_gen` — the same for **every pleat direction** `δ`: creases `δ, ω − 1,
  ω̄ − 1, ω̄δ`. This covers the ずれ (shifted) variants, where the pleats leave the inner
  polygon at an angle other than the basic one (`TwistFolding` gives their folded states).
* `twist_directions_scale` — the crease directions at `B_k` really are those, rotated by
  `ωᵏ`, with positive scalars `r` and `1 − r`.
* `third_pattern` — Fujimoto's exact construction of the "⅓" pattern (p. 9):
  `IE : Iア = 1 : 3`.

For the hexagon (`ω = e^{iπ/3}`) the four directions are 0°, 120°, 240° and 300°. The
sector angles are 120°, 120°, 60° and 60°; the alternating sums are 180°.
-/

@[expose] public section

namespace Fujimoto

open ComplexConjugate

/-- Reflection of `z` in the line through `0` with direction `u ≠ 0`: `z ↦ (u/ū) z̄`. -/
noncomputable def refl (u z : ℂ) : ℂ := u / conj u * conj z

/-- Two reflections compose to a rotation: `refl u ∘ refl v = (u/ū)(v̄/v) ·`. -/
theorem refl_refl (u v z : ℂ) : refl u (refl v z) = u / conj u * (conj v / v) * z := by
  simp only [refl, map_mul, map_div₀, Complex.conj_conj]; ring

/-- **Kawasaki for the twist with an arbitrary pleat direction.** At an inner vertex the
creases point along `δ` (the pleat leaving `B_k`), `ω − 1`, `ω̄ − 1` (the inner edges) and
`ω̄ δ` (the pleat leaving `B_k` parallel to the one leaving `B_{k−1}`). For every `δ ≠ 0`
the four reflections compose to the identity: the rotations `(ω̄δ)/(ωδ̄) · δ̄/δ = ω̄²` and
`(ω − 1)/(ω̄ − 1) · (ω − 1)/(ω̄ − 1) = ω²` cancel. -/
theorem twist_vertex_flat_gen {ω δ : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (h1 : ω ≠ 1)
    (hδ : δ ≠ 0) (z : ℂ) :
    refl (conj ω * δ) (refl (conj ω - 1) (refl (ω - 1) (refl δ z))) = z := by
  have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hinv : ω⁻¹ - 1 ≠ 0 := by
    intro h
    apply h1
    simpa using congrArg (·⁻¹) (sub_eq_zero.mp h)
  have hδ' : conj δ ≠ 0 := (map_ne_zero _).mpr hδ
  rw [refl_refl, refl_refl (ω - 1)]
  simp only [map_mul, map_sub, map_one, map_inv₀, hω, inv_inv]
  field_simp
  ring

/-- **Local flat-foldability of the twist (Kawasaki).** The basic pattern, `δ = 1`: with
`ω̄ = ω⁻¹` and `ω ≠ 1`, the reflections in the four creases at an inner vertex, taken in
cyclic order, compose to the identity. -/
theorem twist_vertex_flat {ω : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (h1 : ω ≠ 1) (z : ℂ) :
    refl (conj ω) (refl (conj ω - 1) (refl (ω - 1) (refl 1 z))) = z := by
  simpa using twist_vertex_flat_gen hω h0 h1 one_ne_zero z

/-- The hexagon's rotation `ω = ½ + (√3/2) i`: on the unit circle, not `1`, and `ω³ = −1`
(so `ω⁶ = 1`). -/
theorem hexagon_root :
    let ω : ℂ := ⟨1 / 2, √3 / 2⟩
    conj ω = ω⁻¹ ∧ ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = -1 := by
  intro ω
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul : conj ω * ω = 1 := by
    apply Complex.ext <;> simp [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have h0 : ω ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [ω] at this
  refine ⟨eq_inv_of_mul_eq_one_left hmul, h0, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp [ω] at this
  · apply Complex.ext <;> simp [ω, pow_succ, Complex.mul_re, Complex.mul_im] <;>
      first | linear_combination (-3 / 8 : ℝ) * h3 | linear_combination (-√3 / 8) * h3

/-- **Fujimoto's hexagonal twists fold flat at every inner vertex**, whatever the ratio
`OB : OA` (½, ⅓, ¼, …). -/
theorem hexagon_twist_flat (z : ℂ) :
    let ω : ℂ := ⟨1 / 2, √3 / 2⟩
    refl (conj ω) (refl (conj ω - 1) (refl (ω - 1) (refl 1 z))) = z := by
  intro ω
  obtain ⟨hω, h0, h1, -⟩ := hexagon_root
  exact twist_vertex_flat hω h0 h1 z

section Pattern
variable (ω : ℂ) (r : ℂ)

/-- Outer vertices. -/
def twistA (k : ℕ) : ℂ := ω ^ k
/-- Inner vertices. -/
def twistB (k : ℕ) : ℂ := r * ω ^ k
/-- The mark on the outer edge `A_k A_{k+1}` at fraction `r`. -/
def twistD (k : ℕ) : ℂ := ω ^ k + r * (ω ^ (k + 1) - ω ^ k)

/-- **Every pleat is a parallelogram.** `D_k − B_{k+1} = A_k − B_k`, for every ratio. -/
theorem twist_parallelogram (k : ℕ) :
    twistD ω r k - twistB ω r (k + 1) = twistA ω k - twistB ω r k := by
  simp only [twistA, twistB, twistD]; ring

/-- **The crease directions at `B_k`.** Rotated back by `ωᵏ`, the creases from `B_k` point
along `1` (to `A_k`, length `1 − r`), `ω − 1` and `ω⁻¹ − 1` (the inner edges, length
proportional to `r`), and `ω⁻¹` (to `D_{k−1}`, length `1 − r`). -/
theorem twist_directions_scale (hω : ω ≠ 0) (k : ℕ) :
    twistA ω (k + 1) - twistB ω r (k + 1) = ω ^ (k + 1) * ((1 - r) * 1) ∧
      twistB ω r (k + 2) - twistB ω r (k + 1) = ω ^ (k + 1) * (r * (ω - 1)) ∧
      twistB ω r k - twistB ω r (k + 1) = ω ^ (k + 1) * (r * (ω⁻¹ - 1)) ∧
      twistD ω r k - twistB ω r (k + 1) = ω ^ (k + 1) * ((1 - r) * ω⁻¹) := by
  simp only [twistA, twistB, twistD]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> field_simp <;> ring

end Pattern

/-! ### The "⅓" pattern (p. 9)

Quarter-folded sheet, centre `イ = (0,0)`, `ア = (0,1)`. Folding `ア` onto the centre line
about `イ` creases to `A = (e, 1)`, `3e² = 1`, and moves `ア` to `ア' = (√3/2, ½)`. Laying
`Aア'` onto `Aイ` bisects the 60° angle at `A`, giving the vertical line through `A`, which
meets `イア'` at `B = (e, ⅓)`. Folding `イ` onto `B` creases `CD` through the midpoint
`E = (e/2, 1/6)` of `イB`, at distance `⅓` from `イ`: the inner hexagon at a third. -/

/-- **The ⅓ construction is exact:** `B` lies on `イア'`, `|イB| = ⅔`, and `IE : Iア = 1 : 3`. -/
theorem third_pattern {e : ℝ} (he : 3 * e ^ 2 = 1) :
    OnLine ((0 : ℝ), 0) (3 * e / 2, 1 / 2) (e, 1 / 3) ∧
      d2 ((0 : ℝ), 0) (e, 1 / 3) = (2 / 3) ^ 2 ∧
      d2 ((0 : ℝ), 0) (e / 2, 1 / 6) = (1 / 3) ^ 2 ∧
      OnCrease ((0 : ℝ), 0) (e, 1 / 3) (e / 2, 1 / 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [OnLine, OnCrease, d2]
  · ring
  · linear_combination (1 / 3 : ℝ) * he
  · linear_combination (1 / 12 : ℝ) * he
  · ring

end Fujimoto

end
