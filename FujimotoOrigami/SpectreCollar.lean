module

public import FujimotoOrigami.SpectreTransport

/-!
# Gluing three neutral zipper arms to the six-ray star

A local three-arm junction uses a radius-1/16 equiangular star and
strips of scaled normal half-width 1/256, trimmed to start/end at
1/32 and 31/32 in unit seam coordinates. The first-band faces overlap
the star sectors adjacent to their seam ray. The exact affine maps
and orientations agree there.

The all-valley star has three disjoint consecutive seam pairs. Reserving
sixteen ranks for each arm preserves its ribbon certificate and the star
order. Different arms then cannot pierce each other's creases or have
interleaving arcs. The radial fold rays lie on x=y in the folded
orthogonal frame, whereas every trimmed ribbon lies in x ≥ 1/32 and
0 ≤ y ≤ 1/256. No ribbon can pierce a radial ray.

The Python replay binds these facts to literal finite polygons and
checks all pairwise-legal source corner types. Joining *both* ends of
every ribbon in a full carrier removes the freedom to assign independent
arm blocks; a separate global layer problem remains.
-/

@[expose] public section

namespace Fujimoto.Spectre.Junction

open HexCarrier

/-- Sixteen ranks accommodate the eight bands of a seven-port arm. -/
def armRank (a : Fin 3) (i : ℕ) (top : Bool) : ℕ :=
  16*a.val + ribbonRank i top

theorem arm_rank_bounds (a : Fin 3) (i : ℕ) (b : Bool) (hi : i < 8) :
    16*a.val ≤ armRank a i b ∧ armRank a i b < 16*a.val+16 := by
  have he := ribbon_rank_bounds i b
  unfold armRank
  omega

/-- Distinct arm blocks never insert a layer between a fold pair of
another arm, even where their two-dimensional folded images overlap. -/
theorem arm_no_between (a b : Fin 3) (hab : a ≠ b)
    (i j k : ℕ) (p q r : Bool) (hi : i<8) (hj : j<8) (hk : k<8) :
    ¬ Between (armRank a i p) (armRank b k r) (armRank a j q) := by
  have h1 := arm_rank_bounds a i p hi
  have h2 := arm_rank_bounds a j q hj
  have h3 := arm_rank_bounds b k r hk
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  unfold Between
  omega

theorem arm_arcs_noncross (a b : Fin 3) (hab : a ≠ b)
    (i j k l : ℕ) (p q r s : Bool)
    (hi:i<8) (hj:j<8) (hk:k<8) (hl:l<8) :
    arcNoncross (armRank a i p,armRank a j q) (armRank b k r,armRank b l s) := by
  unfold arcNoncross
  exact ⟨fun h => False.elim (arm_no_between a b hab i j k p q r hi hj hk h),
    fun h => False.elim (arm_no_between a b hab i j l p q s hi hj hl h)⟩

/-- The arm order 0,4,2 realizes the all-valley star witness.
The two first-band faces are shared with the corresponding sectors,
not independently counted paper faces. -/
def yFanRanks : Side → ℕ := ![0,33,32,17,16,1]

def armOfSeam (k : Side) : Fin 3 :=
  if k = 0 then 0 else if k = 4 then 1 else 2

theorem y_fan_certificate :
    fanLayerCertificate yFanRanks = true ∧
    fanMVList yFanRanks = [false,false,false,true,false,true] := by
  decide

theorem y_fan_arm_binding : ∀ k : Side, k.val % 2 = 0 →
    yFanRanks k = armRank (armOfSeam k) 0 true ∧
    yFanRanks (k-1) = armRank (armOfSeam k) 0 false := by
  decide

/-- Folded interval endpoints after trimming away the two endpoint
neighborhoods: start at 4/128 and stop at 124/128. -/
def trimmedBandEnds (ps : List ℕ) (i : ℕ) : ℤ × ℤ :=
  let cuts := (4 :: ps) ++ [124]
  let pre := (ps.take i).map Int.ofNat
  (foldX pre (Int.ofNat (cuts[i]?.getD 0)),
   foldX pre (Int.ofNat (cuts[i+1]?.getD 0)))

/-- Every actual trimmed band remains in the positive folded seam
direction. The first and last bands reach the same x=4/128. -/
theorem neutral_trimmed_bounds : ∀ (e : EdgeKind) (b : Bool),
    (List.range ((neutralPorts e b).length+1)).all (fun i =>
      let t := trimmedBandEnds (neutralPorts e b) i
      decide (4 ≤ t.1 ∧ t.1 ≤ 64 ∧ 4 ≤ t.2 ∧ t.2 ≤ 64)) = true := by
  decide

/-- The folded vertical crease positions stay strictly outside the
radius-1/16 fan's extent in its seam direction. -/
theorem neutral_folded_port_clearance : ∀ (e : EdgeKind) (b : Bool),
    (List.range (neutralPorts e b).length).all (fun i =>
      decide (15 ≤ portImage (neutralPorts e b) i)) = true := by
  decide

/-- Affine interpolation binds the endpoint checks to the entire band
image, not just sampled points. -/
theorem foldX_barycentric {K : Type*} [CommRing K] (ps : List K) (a b t : K) :
    foldX ps ((1-t)*a+t*b) = (1-t)*foldX ps a+t*foldX ps b := by
  have ha := foldX_delta ps ((1-t)*a+t*b) a
  have hb := foldX_delta ps b a
  linear_combination ha-t*hb

theorem foldX_interval_lower (ps : List ℝ) (a b t q : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : q ≤ foldX ps a) (hb : q ≤ foldX ps b) :
    q ≤ foldX ps ((1-t)*a+t*b) := by
  rw [foldX_barycentric]
  calc
    q = (1-t)*q+t*q := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
      (mul_le_mul_of_nonneg_left hb ht₀)

/-- In the scaled folded edge frame each radial crease of the star lies
on x=y. All trimmed ribbon images have x≥1/32, y≤1/256. -/
theorem radial_ribbon_disjoint {x y : ℝ} (hx : 1/32 ≤ x) (hy : y ≤ 1/256) :
    x ≠ y := by
  intro h
  linarith

/-- Any point in the radius-1/16 triangular image of the fan with
nonnegative barycentric coordinates has orthogonal tangential
coordinate at most 1/16. -/
theorem fan_extent (a b : ℝ) (_ha : 0≤a) (hb : 0≤b) (h : a+b≤1/16) :
    a+b/2 ≤ 1/16 := by
  linarith

/-- Full two-dimensional endpoint gluing with either incident sector.
At the far end of a seam the outward frame reverses both axes. -/
theorem neutral_end_star_upper {K : Type*} [Field K] [CharZero K]
    (e : EdgeKind) (b : Bool) (k : Side) (hk : k.val%2=0) (s y : K) :
    foldFrame (ribbonMap ((neutralPorts e b).map fun n : ℕ => (n:K)/128) false (1-s,y)) =
      fanMap k (edgeFrame k s (-y)) := by
  rw [neutral_unit_end_glue]
  exact (fan_seam_terminal_upper k hk s (-y)).symm

theorem neutral_end_star_lower {K : Type*} [Field K] [CharZero K]
    (e : EdgeKind) (b : Bool) (k : Side) (hk : k.val%2=0) (s y : K) :
    foldFrame (ribbonMap ((neutralPorts e b).map fun n : ℕ => (n:K)/128) true (1-s,y)) =
      fanMap (k-1) (edgeFrame k s (-y)) := by
  rw [neutral_unit_end_glue]
  exact (fan_seam_terminal_lower k hk s (-y)).symm

end Fujimoto.Spectre.Junction
