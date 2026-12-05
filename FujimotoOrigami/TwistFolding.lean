module

public import FujimotoOrigami.Twist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# The twist folded flat: layer orders, Maekawa, and the shift law

`Twist` proves Kawasaki's condition at the inner vertices of Fujimoto's twists, for every
pleat direction `δ`. Here we give the **folded states** themselves and read off the
mountain/valley assignments.

## The model (folded cross-section)
Around an inner vertex the four creases `δ, ω − 1, ω̄ − 1, ω̄δ` cut four sectors
(`θ = π/n`; `β` = the angle from the pleat crease `δ` to the inner edge `ω − 1`):

| sector | region of the pattern | angle |
|--------|-----------------------|-------|
| `T₁` | pleat `k` | `β` |
| `T₂` | the inner polygon | `π − 2θ` |
| `T₃` | pleat `k − 1` | `π − β` |
| `T₄` | the wedge between the two pleats | `2θ` |

The basic pattern (p. 6) is `β = π/2 + θ`. Pleats perpendicular to the inner edges give
`β = π/2`, and turning the inner polygon against the pleats gives every other
`β ∈ (0, π)` (`perpendicular_pleat`).

Folding flat lays the sectors alternately face up and face down along a line of
directions. Each becomes an interval `[lo, hi]` of folded angle, with the creases at the
shared endpoints. A **layer order** is valid (`Flat`) when no crease passes through a layer
covering its folded position, and creases at the same position do not cross. The
mountain/valley type of each crease is then read off from the order (`mountain`).

## Results
* `flat_A_iff`, `flat_B_iff`, `flat_C_iff` — three layer orders, each valid **exactly** on
  a range of pleat angles: `2θ ≤ β`, `β ≤ π − 2θ`, `π − 2θ ≤ β`.
* `twist_flat_every_pleat` — so **every** pleat angle folds flat, for every `n ≥ 3`.
* `twist_maekawa` — their assignments are `MMVM`, `MMMV` and `VMVV`; `#M − #V = ±2`.
  In each, the odd crease bounds the smallest sector, as Hull's theorem for degree-4
  vertices requires.
* `flat_D_iff`, `flat_classification` — **classification**: the vertex folds flat iff the
  layer order is A, B, C or D (`β ≤ 2θ`) or a reversal, on that order's range.
* `flat_maekawa` — hence **Maekawa for every folded state**: `#M − #V = ±2`.
* `zure_radial` — Fujimoto's ずれ hexagon (p. 14) turns the outer polygon by `π/n`; its
  perpendicular pleats are radial at the inner vertex, so the vertex is the basic one.
* `twist_folded_state`, `twist_mv` — the basic pattern (`β = π/2 + θ`), order `A`.
* `pleat_parallel`, `pleat_width_gen` — **shift law.** For every `δ` the pleats are
  parallel strips of width `r · Im(δ̄(ω − 1)) / |δ|`. The folded state depends on `θ` and
  `β` only, never on `r`: the ratio `OB : OA` scales the centre polygon and the pleat
  widths, nothing else.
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

instance (a b c : ℕ) : Decidable (Between a b c) := by unfold Between; infer_instance

/-- A crease at folded position `x` joining `p` and `q` does not pierce `s`. -/
def Clear (p q s : Sheet) (x : ℝ) : Prop :=
  s.lo < x → x < s.hi → ¬ Between p.layer s.layer q.layer

/-- The crease from `p` to `q` is a mountain fold (seen from the first sheet's front):
`q` folds behind `p`'s face. -/
def mountain (p q : Sheet) : Bool := if p.up then q.layer < p.layer else p.layer < q.layer

/-- **A valid flat folding of a degree-4 vertex.** The sectors `s₁ | s₂ | s₃ | s₄ | s₁` are
glued at the creases `b = s₁.hi`, `c = s₂.lo`, `d = s₃.hi`, `a = s₄.lo`, alternate face
up/down, occupy distinct layers, no crease pierces a layer covering its position, and
creases at a common position (`b, d` or `c, a`) do not cross. -/
def Flat (s₁ s₂ s₃ s₄ : Sheet) : Prop :=
  (s₁.hi = s₂.hi ∧ s₂.lo = s₃.lo ∧ s₃.hi = s₄.hi ∧ s₄.lo = s₁.lo) ∧
  (s₁.up ≠ s₂.up ∧ s₂.up ≠ s₃.up ∧ s₃.up ≠ s₄.up ∧ s₄.up ≠ s₁.up) ∧
  [s₁.layer, s₂.layer, s₃.layer, s₄.layer].Nodup ∧
  (Clear s₁ s₂ s₃ s₁.hi ∧ Clear s₁ s₂ s₄ s₁.hi ∧ Clear s₂ s₃ s₄ s₂.lo ∧ Clear s₂ s₃ s₁ s₂.lo ∧
    Clear s₃ s₄ s₁ s₃.hi ∧ Clear s₃ s₄ s₂ s₃.hi ∧ Clear s₄ s₁ s₂ s₄.lo ∧ Clear s₄ s₁ s₃ s₄.lo) ∧
  (s₁.hi = s₃.hi → (Between s₁.layer s₃.layer s₂.layer ↔ Between s₁.layer s₄.layer s₂.layer)) ∧
  (s₂.lo = s₄.lo → (Between s₂.layer s₄.layer s₃.layer ↔ Between s₂.layer s₁.layer s₃.layer))

/-- The assignment of the creases `b, c, d, a` (`true` = mountain). -/
def creaseMV (s₁ s₂ s₃ s₄ : Sheet) : List Bool :=
  [mountain s₁ s₂, mountain s₂ s₃, mountain s₃ s₄, mountain s₄ s₁]

/-- `#M − #V`. -/
def maekawa (l : List Bool) : ℤ := l.count true - l.count false

section Vertex
variable (θ β : ℝ)

/-- Pleat `k`: face up, folded onto `[0, β]`. -/
noncomputable def T₁ (l : ℕ) : Sheet := ⟨0, β, true, l⟩
/-- The inner polygon: face down, onto `[β − π + 2θ, β]`. -/
noncomputable def T₂ (l : ℕ) : Sheet := ⟨β - π + 2 * θ, β, false, l⟩
/-- Pleat `k − 1`: face up, onto `[β − π + 2θ, 2θ]`. -/
noncomputable def T₃ (l : ℕ) : Sheet := ⟨β - π + 2 * θ, 2 * θ, true, l⟩
/-- The wedge between the pleats: face down, onto `[0, 2θ]`. -/
noncomputable def T₄ (l : ℕ) : Sheet := ⟨0, 2 * θ, false, l⟩

/-- The folded intervals have the sector angles as lengths, whatever the layers. -/
theorem sector_angles (l₁ l₂ l₃ l₄ : ℕ) :
    (T₁ β l₁).hi - (T₁ β l₁).lo = β ∧ (T₂ θ β l₂).hi - (T₂ θ β l₂).lo = π - 2 * θ ∧
      (T₃ θ β l₃).hi - (T₃ θ β l₃).lo = π - β ∧ (T₄ θ l₄).hi - (T₄ θ l₄).lo = 2 * θ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [T₁, T₂, T₃, T₄] <;> ring

/-- Discharges `Flat` for concrete layers: gluing is definitional, orientation, layers and
crossings are decidable, and each piercing check is either layer-trivial or excluded by
the position hypothesis. -/
local macro "flat_tac" : tactic => `(tactic|
  (refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [T₁, T₂, T₃, T₄, Clear] <;> intros <;> first | decide | (exfalso; linarith)))

/-- The assignment depends on the layers only: crease `b` is a mountain iff `T₂` lies below
`T₁`, and so on around the vertex. -/
theorem creaseMV_T (l₁ l₂ l₃ l₄ : ℕ) :
    creaseMV (T₁ β l₁) (T₂ θ β l₂) (T₃ θ β l₃) (T₄ θ l₄) =
      [decide (l₂ < l₁), decide (l₂ < l₃), decide (l₄ < l₃), decide (l₄ < l₁)] := rfl

/-- **Order A** (bottom to top `T₂, T₃, T₄, T₁`) is valid when `2θ ≤ β`. -/
theorem flat_A (h : 2 * θ ≤ β) : Flat (T₁ β 4) (T₂ θ β 1) (T₃ θ β 2) (T₄ θ 3) := by flat_tac

/-- **Order B** (`T₂, T₁, T₄, T₃`) is valid when `β ≤ π − 2θ`. -/
theorem flat_B (h : β ≤ π - 2 * θ) : Flat (T₁ β 2) (T₂ θ β 1) (T₃ θ β 4) (T₄ θ 3) := by
  flat_tac

/-- **Order C** (`T₁, T₂, T₃, T₄`) is valid when `π − 2θ ≤ β`. -/
theorem flat_C (h : π - 2 * θ ≤ β) : Flat (T₁ β 1) (T₂ θ β 2) (T₃ θ β 3) (T₄ θ 4) := by
  flat_tac

/-- Order A is valid **exactly** when `2θ ≤ β`: otherwise crease `b` pierces the wedge. -/
theorem flat_A_iff (hβ : 0 < β) : Flat (T₁ β 4) (T₂ θ β 1) (T₃ θ β 2) (T₄ θ 3) ↔ 2 * θ ≤ β := by
  refine ⟨fun hf => ?_, flat_A θ β⟩
  obtain ⟨-, -, -, ⟨-, h, -⟩, -⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  exact h (by simp only [T₁, T₄]; linarith) (by simp only [T₁, T₄]; linarith) (by simp only [T₁, T₂, T₄]; decide)

/-- Order B is valid **exactly** when `β ≤ π − 2θ`: otherwise crease `c` pierces pleat `k`. -/
theorem flat_B_iff (hθ : 2 * θ < π) :
    Flat (T₁ β 2) (T₂ θ β 1) (T₃ θ β 4) (T₄ θ 3) ↔ β ≤ π - 2 * θ := by
  refine ⟨fun hf => ?_, flat_B θ β⟩
  obtain ⟨-, -, -, ⟨-, -, -, h, -⟩, -⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  exact h (by simp only [T₁, T₂]; linarith) (by simp only [T₁, T₂]; linarith) (by simp only [T₁, T₂, T₃]; decide)

/-- Order C is valid **exactly** when `π − 2θ ≤ β`: otherwise crease `a` pierces pleat
`k − 1`. -/
theorem flat_C_iff (hθ : 0 < θ) :
    Flat (T₁ β 1) (T₂ θ β 2) (T₃ θ β 3) (T₄ θ 4) ↔ π - 2 * θ ≤ β := by
  refine ⟨fun hf => ?_, flat_C θ β⟩
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, h⟩, -⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  exact h (by simp only [T₃, T₄]; linarith) (by simp only [T₃, T₄]; linarith) (by simp only [T₁, T₃, T₄]; decide)

/-- **Every twist vertex folds flat**, for every `n` and every pleat angle `β`: order B
or order C applies. -/
theorem twist_flat_every_pleat :
    Flat (T₁ β 2) (T₂ θ β 1) (T₃ θ β 4) (T₄ θ 3) ∨ Flat (T₁ β 1) (T₂ θ β 2) (T₃ θ β 3) (T₄ θ 4) :=
  (le_total β (π - 2 * θ)).imp (flat_B θ β) (flat_C θ β)

/-- **Mountain/valley assignments** (creases `b, c, d, a`). In each the odd crease bounds
the smallest sector: `d` (wedge or pleat `k − 1`), `a` (wedge or pleat `k`), `c` (inner
polygon or pleat `k − 1`). -/
theorem twist_mv_orders :
    creaseMV (T₁ β 4) (T₂ θ β 1) (T₃ θ β 2) (T₄ θ 3) = [true, true, false, true] ∧
      creaseMV (T₁ β 2) (T₂ θ β 1) (T₃ θ β 4) (T₄ θ 3) = [true, true, true, false] ∧
      creaseMV (T₁ β 1) (T₂ θ β 2) (T₃ θ β 3) (T₄ θ 4) = [false, true, false, false] := by
  simp only [creaseMV_T]; decide

/-- **Maekawa** for all three folded states: `#M − #V = ±2` (flipping the paper swaps the
sign). -/
theorem twist_maekawa :
    maekawa (creaseMV (T₁ β 4) (T₂ θ β 1) (T₃ θ β 2) (T₄ θ 3)) = 2 ∧
      maekawa (creaseMV (T₁ β 2) (T₂ θ β 1) (T₃ θ β 4) (T₄ θ 3)) = 2 ∧
      maekawa (creaseMV (T₁ β 1) (T₂ θ β 2) (T₃ θ β 3) (T₄ θ 4)) = -2 := by
  obtain ⟨hA, hB, hC⟩ := twist_mv_orders θ β
  rw [hA, hB, hC]
  decide

/-- **Order D** (`T₃, T₂, T₁, T₄`) is valid when `β ≤ 2θ`. -/
theorem flat_D (h : β ≤ 2 * θ) : Flat (T₁ β 3) (T₂ θ β 2) (T₃ θ β 1) (T₄ θ 4) := by flat_tac

/-- Order D is valid **exactly** when `β ≤ 2θ`: otherwise crease `d` pierces pleat `k`. -/
theorem flat_D_iff (hθ : 0 < θ) :
    Flat (T₁ β 3) (T₂ θ β 2) (T₃ θ β 1) (T₄ θ 4) ↔ β ≤ 2 * θ := by
  refine ⟨fun hf => ?_, flat_D θ β⟩
  obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩, -⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  exact h (by simp only [T₁, T₃]; linarith) (by simp only [T₁, T₃]; linarith)
    (by simp only [T₁, T₃, T₄]; decide)

/-- The valid layer orders `(l₁, l₂, l₃, l₄)` of the sectors `T₁, …, T₄`: orders A, B, C, D,
each with its reversal `l ↦ 5 − l` (the paper turned over), on their ranges of `β`. -/
def ValidOrder (l : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ((l = (4, 1, 2, 3) ∨ l = (1, 4, 3, 2)) ∧ 2 * θ ≤ β) ∨
    ((l = (2, 1, 4, 3) ∨ l = (3, 4, 1, 2)) ∧ β ≤ π - 2 * θ) ∨
    ((l = (1, 2, 3, 4) ∨ l = (4, 3, 2, 1)) ∧ π - 2 * θ ≤ β) ∨
    ((l = (3, 2, 1, 4) ∨ l = (2, 3, 4, 1)) ∧ β ≤ 2 * θ)

set_option maxHeartbeats 4000000 in
/-- **Classification of the folded states of a twist vertex.** For positive sector angles
and layers a permutation of `1, …, 4`, the vertex folds flat **iff** the order is one of
A, B, C, D or a reversal, on that order's range of `β`. The proof checks all 24 orders in
each of the nine regions cut out by `β ≶ 2θ` and `β ≶ π − 2θ`: either the order's range
contains the region, or some crease pierces a layer, or two coincident creases cross. -/
theorem flat_classification (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    {l₁ l₂ l₃ l₄ : ℕ} (h₁ : l₁ ∈ Finset.Icc 1 4) (h₂ : l₂ ∈ Finset.Icc 1 4)
    (h₃ : l₃ ∈ Finset.Icc 1 4) (h₄ : l₄ ∈ Finset.Icc 1 4) :
    Flat (T₁ β l₁) (T₂ θ β l₂) (T₃ θ β l₃) (T₄ θ l₄) ↔ ValidOrder θ β (l₁, l₂, l₃, l₄) := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [Finset.mem_Icc] at h₁ h₂ h₃ h₄
    obtain ⟨-, -, hnd, ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩, x₁, x₂⟩ := h
    simp only [T₁, T₂, T₃, T₄, Clear] at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ x₁ x₂ hnd
    obtain ⟨h₁, h₁'⟩ := h₁; obtain ⟨h₂, h₂'⟩ := h₂; obtain ⟨h₃, h₃'⟩ := h₃
    obtain ⟨h₄, h₄'⟩ := h₄
    interval_cases l₁ <;> interval_cases l₂ <;> interval_cases l₃ <;> interval_cases l₄ <;>
      norm_num only [ValidOrder, Prod.mk.injEq, true_and, and_true, false_and, and_false,
        true_or, or_true, or_false, false_or] <;>
      first
      | exact absurd hnd (by decide)
      | (rcases lt_trichotomy β (2 * θ) with r | r | r <;>
          rcases lt_trichotomy β (π - 2 * θ) with s | s | s <;>
          first
          | linarith
          | exact absurd (c₁ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₂ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₃ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₄ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₅ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₆ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₇ (by linarith) (by linarith)) (by decide)
          | exact absurd (c₈ (by linarith) (by linarith)) (by decide)
          | exact absurd (x₁ (by linarith)) (by decide)
          | exact absurd (x₂ (by linarith)) (by decide))
  · rintro (⟨h | h, hc⟩ | ⟨h | h, hc⟩ | ⟨h | h, hc⟩ | ⟨h | h, hc⟩) <;>
      (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; flat_tac)

/-- **Maekawa for every folded state.** Whatever layer order folds the vertex flat,
`#M − #V = ±2`: read off the eight orders of `flat_classification`. -/
theorem flat_maekawa (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    {l₁ l₂ l₃ l₄ : ℕ} (h₁ : l₁ ∈ Finset.Icc 1 4) (h₂ : l₂ ∈ Finset.Icc 1 4)
    (h₃ : l₃ ∈ Finset.Icc 1 4) (h₄ : l₄ ∈ Finset.Icc 1 4)
    (h : Flat (T₁ β l₁) (T₂ θ β l₂) (T₃ θ β l₃) (T₄ θ l₄)) :
    maekawa (creaseMV (T₁ β l₁) (T₂ θ β l₂) (T₃ θ β l₃) (T₄ θ l₄)) = 2 ∨
      maekawa (creaseMV (T₁ β l₁) (T₂ θ β l₂) (T₃ θ β l₃) (T₄ θ l₄)) = -2 := by
  rcases (flat_classification θ β hθ hθ' hβ hβ' h₁ h₂ h₃ h₄).mp h with
      ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩ <;>
    (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rw [creaseMV_T]; decide)

/-! ### The basic pattern: `β = π/2 + θ` -/

/-- Pleat `k`, `[0, π/2 + θ]`, top layer. -/
noncomputable def S₁ : Sheet := T₁ (π / 2 + θ) 4
/-- The inner polygon, `[3θ − π/2, π/2 + θ]`, bottom layer. -/
noncomputable def S₂ : Sheet := T₂ θ (π / 2 + θ) 1
/-- Pleat `k − 1`, `[3θ − π/2, 2θ]`. -/
noncomputable def S₃ : Sheet := T₃ θ (π / 2 + θ) 2
/-- The triangle `D_{k−1}B_kA_k`, `[0, 2θ]`. -/
noncomputable def S₄ : Sheet := T₄ θ 3

/-- **The basic twist folds flat at every inner vertex, for every `n ≥ 3`** (indeed for
every `θ ≤ π/2`): stacking inner polygon, pleat `k − 1`, triangle, pleat `k` is valid. -/
theorem twist_folded_state (h : θ ≤ π / 2) : Flat (S₁ θ) (S₂ θ) (S₃ θ) (S₄ θ) :=
  flat_A θ _ (by linarith)

/-- **Mountain/valley assignment and Maekawa** for the basic twist. The radial pleat `a`
and the inner edges `b`, `c` are mountains; the pleat `d` is a valley; `#M − #V = 2`. -/
theorem twist_mv :
    creaseMV (S₁ θ) (S₂ θ) (S₃ θ) (S₄ θ) = [true, true, false, true] ∧
      maekawa (creaseMV (S₁ θ) (S₂ θ) (S₃ θ) (S₄ θ)) = 2 :=
  ⟨(twist_mv_orders θ _).1, (twist_maekawa θ _).1⟩

end Vertex

/-! ### The shift law -/

open ComplexConjugate

/-- **Pleats are strips.** The crease leaving `B_{k+1}` for pleat `k` (direction
`ω^{k+1} · ω̄δ`) is parallel to the one leaving `B_k` (direction `ωᵏ δ`). -/
theorem pleat_parallel {ω : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (δ : ℂ) (k : ℕ) :
    ω ^ (k + 1) * (conj ω * δ) = ω ^ k * δ := by
  rw [hω, pow_succ]; field_simp

/-- **Shift law: pleat width, every pleat direction.** The component of `B_{k+1} − B_k`
across the pleat direction `ωᵏδ`, scaled by `|δ|`, is `r · Im(δ̄(ω − 1))`: proportional to
the ratio `r` and independent of `k`. -/
theorem pleat_width_gen {ω : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (δ : ℂ) (r : ℝ) (k : ℕ) :
    (conj (ω ^ k * δ) * (twistB ω r (k + 1) - twistB ω r k)).im =
      r * (conj δ * (ω - 1)).im := by
  have hk : conj (ω ^ k) * ω ^ k = 1 := by
    rw [map_pow, hω, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h0)]
  have : conj (ω ^ k * δ) * (twistB ω r (k + 1) - twistB ω r k) =
      (r : ℂ) * (conj δ * (ω - 1)) := by
    simp only [twistB, map_mul]
    linear_combination (r : ℂ) * conj δ * (ω - 1) * hk
  rw [this, Complex.im_ofReal_mul]

/-- The basic pattern (`δ = 1`): pleats of width `r · Im ω = r · sin(2π/n)`. -/
theorem pleat_width {ω : ℂ} (hω : conj ω = ω⁻¹) (h0 : ω ≠ 0) (r : ℝ) (k : ℕ) :
    (conj (ω ^ k) * (twistB ω r (k + 1) - twistB ω r k)).im = r * ω.im := by
  simpa using pleat_width_gen hω h0 1 r k

/-- **Pleats perpendicular to the outer edges (the ずれ variants).** With the inner polygon
turned by a unit `u = e^{iφ}` against the outer one, a pleat perpendicular to the outer edge
`ω − 1` leaves the inner polygon in direction `δ = −i(ω − 1)ū`. Then `δ̄(ω − 1) =
i u |ω − 1|²`, so the sector angle is `β = π/2 + φ`; and the pleat width is
`r |ω − 1| cos φ` (`|δ| = |ω − 1|`). For `u = 1` the pleats are the inner edges pushed
straight out. -/
theorem perpendicular_pleat (ω u : ℂ) :
    conj (-Complex.I * (ω - 1) * conj u) * (ω - 1) =
        Complex.I * u * (Complex.normSq (ω - 1) : ℂ) ∧
      (conj (-Complex.I * (ω - 1) * conj u) * (ω - 1)).im = Complex.normSq (ω - 1) * u.re := by
  have h : conj (-Complex.I * (ω - 1) * conj u) * (ω - 1) =
      Complex.I * u * (Complex.normSq (ω - 1) : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_conj, map_sub, map_one]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  simp [Complex.mul_im, mul_comm]

/-- **Fujimoto's ずれ hexagon (p. 14) has the basic vertex.** There the inner polygon is
turned by half the central angle, `u² = ω` (`u = e^{iπ/n}`): its vertices face the midpoints
of the outer edges. A pleat perpendicular to the outer edge then leaves the inner vertex
radially, with direction `δ = −i(ω − 1)ū = 2 Im u`, a positive real. So the vertex is the
basic one (`δ = 1`, `β = π/2 + θ`), and turning the outer polygon moves only where the
pleats meet the boundary (at edge midpoints instead of corners). -/
theorem zure_radial {u : ℂ} (hu : conj u = u⁻¹) (hu0 : u ≠ 0) :
    -Complex.I * (u ^ 2 - 1) * conj u = ((2 * u.im : ℝ) : ℂ) := by
  have h1 : u * conj u = 1 := by rw [hu, mul_inv_cancel₀ hu0]
  have h2 : -Complex.I * (u ^ 2 - 1) * conj u = -Complex.I * (u - conj u) := by
    linear_combination (-Complex.I * u) * h1
  rw [h2, Complex.sub_conj]
  push_cast
  linear_combination (-2 * (u.im : ℂ)) * Complex.I_sq

end Fujimoto

end
