module

public import FujimotoOrigami.SpectreHexagon

/-!
# Balanced multi-port alphabet after the single-port obstruction

This is a candidate *boundary signature*, not a crease or folding gadget.
Retain the central half-pleat exit at 1/2. For a directional edge of kind j,
add three off-centre marks with displacements (-2a,-a,3a), where a=(j+1)/64.
For reversed traversal use the reflected set. For η use only the midpoint.

All signatures have mean position 1/2. Their complete lists retain the
directional information lost by the average. The additional creases,
their junctions, face images and layer rules still have to be constructed.
-/

@[expose] public section

namespace Fujimoto.Spectre

open HexCarrier

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- Increasing numerators over 64; the midpoint is always one literal mark. -/
def balancedNumerators (k : Side) (m : Mark) : List ℕ :=
  if m.1 = 7 then [32]
  else
    let a := m.1.val + 1
    if m.2 = traversal k then [32 - 2*a, 32 - a, 32, 32 + 3*a]
    else [32 - 3*a, 32, 32 + a, 32 + 2*a]

def reverse64 (w : List ℕ) : List ℕ := w.reverse.map fun n => 64 - n

theorem balanced_midpoint : ∀ (k : Side) (m : Mark), 32 ∈ balancedNumerators k m := by
  decide

theorem balanced_interior : ∀ (k : Side) (m : Mark),
    (balancedNumerators k m).all (fun n => decide (0 < n ∧ n < 64)) = true := by
  decide

theorem balanced_distinct : ∀ (k : Side) (m : Mark), (balancedNumerators k m).Nodup := by
  decide

/-- Exact first moment: mean 32/64, including the special singleton η. -/
theorem balanced_mean : ∀ (k : Side) (m : Mark),
    (balancedNumerators k m).sum = 32 * (balancedNumerators k m).length := by
  decide

/-- Match the entire ordered port list, not merely its average. -/
theorem balanced_match_iff : ∀ (k : Side) (m n : Mark),
    Aligned k m → Aligned (opposite k) n →
    (balancedNumerators k m = reverse64 (balancedNumerators (opposite k) n) ↔
      Matches m n) := by
  decide

def balancedAt (p : Pose) (k : Side) : List ℕ := balancedNumerators k (markAt p k)

theorem balanced_pose_match_iff (p q : Pose) (k : Side) :
    balancedAt p k = reverse64 (balancedAt q (opposite k)) ↔
      Matches (markAt p k) (markAt q (opposite k)) :=
  balanced_match_iff k _ _ (marks_aligned p k) (marks_aligned q (opposite k))

def balancedWord (p : Pose) : List (List ℕ) := List.ofFn (balancedAt p)

def decodeBalanced (w : List (List ℕ)) : Option Pose :=
  allPoses.find? fun p => balancedWord p == w

theorem balanced_roundtrip : ∀ p : Pose, decodeBalanced (balancedWord p) = some p := by
  decide

theorem balanced_word_injective : Function.Injective balancedWord := by
  intro p q h
  have h' := congrArg decodeBalanced h
  rw [balanced_roundtrip, balanced_roundtrip] at h'
  exact Option.some.inj h'

theorem balanced_period_iff (h : Site → Pose) (d : Site) :
    IsPeriod (fun x => balancedWord (h x)) d ↔ IsPeriod h d := by
  constructor
  · intro hp x
    exact balanced_word_injective (hp x)
  · intro hp x
    exact congrArg balancedWord (hp x)

def reflectedBalancedWord (p : Pose) : List (List ℕ) :=
  List.ofFn fun k : Side => reverse64 (balancedAt p (5 - k))

theorem balanced_reflections_rejected : ∀ p : Pose,
    decodeBalanced (reflectedBalancedWord p) = none := by
  decide

end Fujimoto.Spectre
