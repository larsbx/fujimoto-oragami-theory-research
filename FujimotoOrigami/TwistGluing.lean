module

public import FujimotoOrigami.TwistFolding

/-!
# Gluing the vertices of a twist: which twists fold flat around the centre

`TwistFolding` classifies the folded states at one inner vertex (`flat_classification`).
Neighbouring inner vertices `B_k`, `B_{k+1}` share a crease, the inner-polygon edge
`B_kB_{k+1}`. At `B_k` it is crease `b` (between pleat `k` and the polygon), and at
`B_{k+1}` it is crease `c` (between the polygon and pleat `k`). A global folded state must
give it one mountain/valley type, so the local states have to **glue**:
`c(B_{k+1}) = b(B_k)` around the cycle.

The classification fixes the pair `(b, c)` at a vertex:
* orders A, B and their reversals have `b = c`;
* orders C, D and their reversals have `b ≠ c`.

## Results (θ = π/n in the pattern; here `θ` and the cycle length `n` are free)
* `edges_agree`, `edges_alternate` — for `2θ < β < π − 2θ` only A, B are available, so
  `b = c`; for `π − 2θ < β < 2θ` only C, D are, so `b ≠ c`.
* `edges_uniform` — in the first range every inner-polygon edge has the same type.
* `twist_gluable_iff` — the vertices glue around an `n`-cycle **iff not**
  (`π − 2θ < β < 2θ` and `n` odd). Uniform A, uniform B, or alternating C/C′ glue
  otherwise; an odd cycle cannot alternate.
* `triangle_twist_obstruction` — so a **triangle twist** (`n = 3`, `θ = π/3`) whose pleat
  angle lies in `(π/3, 2π/3)` cannot fold flat: the inner triangle is the smallest sector at
  each vertex, its two edges there must differ, and a triangle has an odd number of edges.
  Pleats perpendicular to the inner edges (`β = π/2`) are such a case.
* `twist_gluable_of_le` — for `n ≥ 4` (`θ ≤ π/4`) every pleat angle glues.

Gluing is the vertex-local part of a global layer order (necessary for flat-foldability);
overlaps between faces far apart in the pattern are not modelled here.
-/

@[expose] public section

namespace Fujimoto

open Real

/-- Layers `(l₁, l₂, l₃, l₄)` of the sectors `T₁, …, T₄` at one vertex. -/
abbrev Layers := ℕ × ℕ × ℕ × ℕ

/-- Crease `b` (inner edge `B_kB_{k+1}` seen from `B_k`) is a mountain: the polygon lies
below pleat `k` (`creaseMV_T`). -/
def edgeB (l : Layers) : Bool := decide (l.2.1 < l.1)

/-- Crease `c` (inner edge `B_{k−1}B_k` seen from `B_k`) is a mountain: the polygon lies
below pleat `k − 1`. -/
def edgeC (l : Layers) : Bool := decide (l.2.1 < l.2.2.1)

section Gluing
variable (θ β : ℝ)

/-- A valid flat folding at one vertex, with layers a permutation of `1, …, 4`. -/
def VertexFlat (l : Layers) : Prop :=
  (l.1 ∈ Finset.Icc 1 4 ∧ l.2.1 ∈ Finset.Icc 1 4 ∧ l.2.2.1 ∈ Finset.Icc 1 4 ∧
      l.2.2.2 ∈ Finset.Icc 1 4) ∧
    Flat (T₁ β l.1) (T₂ θ β l.2.1) (T₃ θ β l.2.2.1) (T₄ θ l.2.2.2)

/-- `flat_classification`, restated on layer tuples. -/
theorem vertexFlat_iff (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    (l : Layers) : VertexFlat θ β l ↔ ValidOrder θ β l := by
  obtain ⟨l₁, l₂, l₃, l₄⟩ := l
  refine ⟨fun ⟨⟨h₁, h₂, h₃, h₄⟩, h⟩ =>
    (flat_classification θ β hθ hθ' hβ hβ' h₁ h₂ h₃ h₄).mp h, fun h => ?_⟩
  have hm : l₁ ∈ Finset.Icc 1 4 ∧ l₂ ∈ Finset.Icc 1 4 ∧ l₃ ∈ Finset.Icc 1 4 ∧
      l₄ ∈ Finset.Icc 1 4 := by
    rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩ <;>
      (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp)
  exact ⟨hm, (flat_classification θ β hθ hθ' hβ hβ' hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).mpr h⟩

/-- For `2θ < β < π − 2θ` the two inner-polygon creases at a vertex have the same type. -/
theorem edges_agree {l : Layers} (hv : ValidOrder θ β l) (h₁ : 2 * θ < β)
    (h₂ : β < π - 2 * θ) : edgeB l = edgeC l := by
  rcases hv with ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ <;>
    first | decide | (exfalso; linarith)

/-- For `π − 2θ < β < 2θ` the two inner-polygon creases at a vertex have opposite types:
the polygon is the smallest sector, and the odd crease bounds it. -/
theorem edges_alternate {l : Layers} (hv : ValidOrder θ β l) (h₁ : π - 2 * θ < β)
    (h₂ : β < 2 * θ) : edgeB l ≠ edgeC l := by
  rcases hv with ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ | ⟨rfl | rfl, hc⟩ <;>
    first | decide | (exfalso; linarith)

/-- **Local gluing around an `n`-cycle.** Vertices `0, …, n − 1` (vertex `n` is vertex `0`)
each fold flat, and the shared inner edge `B_kB_{k+1}` gets one type from both ends. -/
def Gluable (n : ℕ) : Prop :=
  ∃ L : ℕ → Layers, L n = L 0 ∧ (∀ k < n, VertexFlat θ β (L k)) ∧
    ∀ k < n, edgeC (L (k + 1)) = edgeB (L k)

variable {θ β}

/-- The gluing data, extended to vertex `n` and read as an edge sequence `e k = b(B_k)`:
each step relates `e (k + 1)` to `c(B_{k+1}) = e k`. -/
private theorem glue_step (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    {n : ℕ} (hn : 0 < n) {L : ℕ → Layers} (hper : L n = L 0)
    (hv : ∀ k < n, VertexFlat θ β (L k)) {k : ℕ} (hk : k < n) :
    ValidOrder θ β (L (k + 1)) := by
  rw [← vertexFlat_iff θ β hθ hθ' hβ hβ']
  rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
  · exact hv _ h
  · rw [show k + 1 = n from h, hper]; exact hv 0 hn

/-- **Rigidity.** For `2θ < β < π − 2θ` all inner-polygon edges of a glued twist have the
same type. -/
theorem edges_uniform (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    (h₁ : 2 * θ < β) (h₂ : β < π - 2 * θ) {n : ℕ} (hn : 0 < n) {L : ℕ → Layers}
    (hper : L n = L 0) (hv : ∀ k < n, VertexFlat θ β (L k))
    (hg : ∀ k < n, edgeC (L (k + 1)) = edgeB (L k)) :
    ∀ k ≤ n, edgeB (L k) = edgeB (L 0) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edges_agree θ β (glue_step hθ hθ' hβ hβ' hn hper hv (k := k) (by omega)) h₁ h₂, hg k (by omega)]
    exact ih (by omega)

/-- In the alternating range the edge types alternate along the cycle. -/
private theorem edges_parity (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    (h₁ : π - 2 * θ < β) (h₂ : β < 2 * θ) {n : ℕ} (hn : 0 < n) {L : ℕ → Layers}
    (hper : L n = L 0) (hv : ∀ k < n, VertexFlat θ β (L k))
    (hg : ∀ k < n, edgeC (L (k + 1)) = edgeB (L k)) :
    ∀ k ≤ n, edgeB (L k) = if Even k then edgeB (L 0) else !edgeB (L 0) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hne := edges_alternate θ β (glue_step hθ hθ' hβ hβ' hn hper hv (k := k) (by omega)) h₁ h₂
    rw [hg k (by omega), ih (by omega)] at hne
    by_cases he : Even k <;> simp only [he, Nat.even_add_one, ↓reduceIte,
      not_true, not_false_eq_true] at hne ⊢ <;> cases h : edgeB (L (k + 1)) <;>
      cases h0 : edgeB (L 0) <;> simp_all

/-- **Which twists glue around the centre.** With positive sector angles, the vertices of an
`n`-cycle glue **iff not** (`π − 2θ < β < 2θ` and `n` odd). -/
theorem twist_gluable_iff (hθ : 0 < θ) (hθ' : 2 * θ < π) (hβ : 0 < β) (hβ' : β < π)
    {n : ℕ} (hn : 0 < n) :
    Gluable θ β n ↔ ¬ (π - 2 * θ < β ∧ β < 2 * θ ∧ Odd n) := by
  have flat := fun l h => (vertexFlat_iff θ β hθ hθ' hβ hβ' l).mpr h
  constructor
  · rintro ⟨L, hper, hv, hg⟩ ⟨h₁, h₂, hodd⟩
    have := edges_parity hθ hθ' hβ hβ' h₁ h₂ hn hper hv hg n le_rfl
    simp [hper, Nat.not_even_iff_odd.mpr hodd] at this
  · intro h
    by_cases hA : 2 * θ ≤ β
    · exact ⟨fun _ => (4, 1, 2, 3), rfl,
        fun _ _ => flat _ (Or.inl ⟨Or.inl rfl, hA⟩), fun _ _ => rfl⟩
    by_cases hB : β ≤ π - 2 * θ
    · exact ⟨fun _ => (2, 1, 4, 3), rfl,
        fun _ _ => flat _ (Or.inr (Or.inl ⟨Or.inl rfl, hB⟩)), fun _ _ => rfl⟩
    rw [not_le] at hA hB
    have he : Even n := Nat.not_odd_iff_even.mp fun ho => h ⟨hB, hA, ho⟩
    refine ⟨fun k => if Even k then (1, 2, 3, 4) else (4, 3, 2, 1), by simp [he], ?_, ?_⟩
    · intro k _
      apply flat
      by_cases hk : Even k <;> simp only [hk, ↓reduceIte]
      · exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hB.le⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hB.le⟩))
    · intro k _
      by_cases hk : Even k <;> simp [hk, Nat.even_add_one, edgeB, edgeC]

/-- **The triangle-twist obstruction.** A triangle twist (`θ = π/3`) with pleat angle in
`(π/3, 2π/3)` cannot fold flat around its centre. -/
theorem triangle_twist_obstruction (hβ : π / 3 < β) (hβ' : β < 2 * π / 3) :
    ¬ Gluable (π / 3) β 3 := by
  have hπ := pi_pos
  rw [twist_gluable_iff (by positivity) (by linarith) (by linarith) (by linarith) (by norm_num)]
  exact fun h => h ⟨by linarith, by linarith, by decide⟩

/-- **For `n ≥ 4` every pleat angle glues** (`θ ≤ π/4` empties the alternating range). -/
theorem twist_gluable_of_le (hθ : 0 < θ) (hθ4 : θ ≤ π / 4) (hβ : 0 < β) (hβ' : β < π)
    {n : ℕ} (hn : 0 < n) : Gluable θ β n :=
  (twist_gluable_iff hθ (by linarith [pi_pos]) hβ hβ' hn).mpr
    fun ⟨h₁, h₂, _⟩ => by linarith

end Gluing

end Fujimoto

end
