module

public import FujimotoOrigami.SpectreBalancedPorts
public import FujimotoOrigami.TwistFolding

/-!
# Exact orthogonal zipper ribbons

An active horizontal seam intersects an ordered family of orthogonal port
creases. In local coordinates the folded maps are products of affine line
reflections and the two halves of the horizontal fold. A vertical strip is
one layer block; its two faces are consecutive, with their order reversed
in every successive block.

This module gives literal affine face maps and finite static layer
certificates for rectangles covering the seam on both sides. It does not
claim a folding motion or an embedding of one of these rectangles into a
complete uncut hexagonal cell.
-/

@[expose] public section

namespace Fujimoto.Spectre.Junction

open HexCarrier

section Affine
variable {K : Type*} [CommRing K]

/-- Reflect in each original crease, in composition order. For a band after
i ports use the pre of length i. -/
def foldX : List K → K → K
  | [], x => x
  | p :: ps, x => 2 * p - foldX ps x

theorem foldX_append (a b : List K) (x : K) :
    foldX (a ++ b) x = foldX a (foldX b x) := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [foldX, ih]

/-- Adjacent face maps coincide exactly on the shared crease. -/
theorem foldX_glue (a : List K) (p : K) :
    foldX (a ++ [p]) p = foldX a p := by
  rw [foldX_append]
  simp [foldX, two_mul]

theorem foldX_delta (ps : List K) (x y : K) :
    foldX ps x - foldX ps y = (-1 : K) ^ ps.length * (x - y) := by
  induction ps with
  | nil => simp [foldX]
  | cons p ps ih =>
    simp only [foldX, List.length_cons, pow_succ]
    calc
      _ = -(foldX ps x - foldX ps y) := by ring
      _ = _ := by rw [ih]; ring

theorem foldX_distance_sq (ps : List K) (x y : K) :
    (foldX ps x - foldX ps y)^2 = (x-y)^2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [foldX]
    calc
      _ = (foldX ps x - foldX ps y)^2 := by ring
      _ = _ := ih

/-- Reversing a reflection word gives its inverse. -/
theorem foldX_reverse_left (ps : List K) (x : K) :
    foldX ps.reverse (foldX ps x) = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, foldX_append]
    simp only [foldX]
    have he : 2*p - (2*p - foldX ps x) = foldX ps x := by ring
    rw [he]
    exact ih

theorem foldX_reverse_right (ps : List K) (x : K) :
    foldX ps (foldX ps.reverse x) = x := by
  simpa using foldX_reverse_left ps.reverse x

/-- Reading an edge in the opposite direction conjugates every reflection. -/
theorem foldX_conjugate (ps : List K) (d x : K) :
    foldX (ps.map (fun p => d-p)) (d-x) = d - foldX ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, foldX, ih]
    ring

/-- At the far endpoint the outward tangent (toward the original start)
has sign (-1)^(number of ports + 1). -/
theorem foldX_outward (ps : List K) (d t : K) :
    foldX ps (d-t) - foldX ps d = (-1 : K) ^ (ps.length+1) * t := by
  rw [foldX_delta, pow_succ]
  ring

/-- Neutral endpoint transport means the full reflection word is exactly
the endpoint reversal, not merely an equality at a single point. -/
theorem foldX_neutral (ps : List K) (d : K)
    (hEnd : foldX ps d = 0) (hFlip : (-1 : K)^ps.length = -1) (x : K) :
    foldX ps x = d-x := by
  have h := foldX_delta ps x d
  rw [hEnd, hFlip] at h
  linear_combination h

/-- For a neutral word, reversing the edge gives the same folded band map.
The split a ++ b describes the band after pre a from the original end. -/
theorem neutral_reverse_band (a b : List K) (d x : K)
    (h : ∀ y, foldX (a ++ b) y = d-y) :
    foldX (b.reverse.map (fun p => d-p)) (d-x) = foldX a x := by
  rw [foldX_conjugate]
  have he := h (foldX b.reverse x)
  rw [foldX_append, foldX_reverse_right] at he
  exact he.symm

/-- The two halves of the active seam, folded onto the positive normal side. -/
def foldY (top : Bool) (y : K) : K := if top then y else -y

def ribbonMap (pre : List K) (top : Bool) (p : K × K) : K × K :=
  (foldX pre p.1, foldY top p.2)

def squareDistance (p q : K × K) : K := (p.1-q.1)^2 + (p.2-q.2)^2

/-- Each rectangular face map is an isometry in the orthonormal edge frame. -/
theorem ribbon_isometry (pre : List K) (top : Bool) (p q : K × K) :
    squareDistance (ribbonMap pre top p) (ribbonMap pre top q) =
      squareDistance p q := by
  unfold squareDistance ribbonMap
  simp only [foldX_distance_sq]
  cases top
  · simp [foldY]
    ring
  · simp [foldY]

theorem ribbon_seam_glue (pre : List K) (x : K) :
    ribbonMap pre true (x,0) = ribbonMap pre false (x,0) := by
  simp [ribbonMap, foldY]

theorem ribbon_port_glue (pre : List K) (p y : K) (top : Bool) :
    ribbonMap (pre ++ [p]) top (p,y) = ribbonMap pre top (p,y) := by
  simp [ribbonMap, foldX_glue]

theorem ribbon_end_frame (ps : List K) (top : Bool) (d t y : K) :
    ribbonMap ps top (d-t,y) =
      (foldX ps d + (-1 : K)^(ps.length+1)*t, foldY top y) := by
  have he := foldX_outward ps d t
  unfold ribbonMap
  apply Prod.ext
  · linear_combination he
  · rfl

/-- The right terminal band of a neutral ribbon agrees with the initial
band in the right vertex's outward coordinate frame (both axes reversed). -/
theorem neutral_ribbon_end (ps : List K) (top : Bool) (d t y : K)
    (h : ∀ x, foldX ps x = d-x) :
    ribbonMap ps top (d-t,y) = ribbonMap [] (!top) (t,-y) := by
  unfold ribbonMap
  rw [h]
  cases top <;> simp [foldX, foldY]

/-- Reversing an entire neutral band's port frame also agrees on both faces,
not just on the seam or on its endpoints. -/
theorem neutral_ribbon_reverse (a b : List K) (top : Bool) (d x y : K)
    (h : ∀ z, foldX (a++b) z = d-z) :
    ribbonMap (b.reverse.map (fun p => d-p)) (!top) (d-x,-y) =
      ribbonMap a top (x,y) := by
  unfold ribbonMap
  rw [neutral_reverse_band a b d x h]
  cases top <;> simp [foldY]

end Affine

/-! ## Static layer certificate in integer edge units -/

/-- Reflection reverses face orientation. The upper and lower faces of a
band have opposite orientation, and successive bands alternate. -/
def ribbonUp (i : ℕ) (top : Bool) : Bool :=
  if i % 2 = 0 then top else !top

/-- Put each pair of half-ribbon faces into its own consecutive rank block.
The alternating within-block permutation is essential at the four-ray
intersections. -/
def ribbonRank (i : ℕ) (top : Bool) : ℕ :=
  2*i + if ribbonUp i top then 0 else 1

def ribbonMV (up : Bool) (r s : ℕ) : Bool :=
  if up then decide (s < r) else decide (r < s)

/-- This is literally the M/V convention of TwistFolding's Sheet model. -/
theorem ribbonMV_eq_mountain (up : Bool) (r s : ℕ) :
    ribbonMV up r s = mountain ⟨0,1,up,r⟩ ⟨0,1,!up,s⟩ := rfl

def seamMV (i : ℕ) : Bool :=
  ribbonMV (ribbonUp i true) (ribbonRank i true) (ribbonRank i false)

def verticalMV (i : ℕ) (top : Bool) : Bool :=
  ribbonMV (ribbonUp i top) (ribbonRank i top) (ribbonRank (i+1) top)

theorem ribbon_rank_bounds (i : ℕ) (b : Bool) :
    2*i ≤ ribbonRank i b ∧ ribbonRank i b < 2*i+2 := by
  unfold ribbonRank
  split <;> omega

theorem ribbon_up_opposite (i : ℕ) (b : Bool) :
    ribbonUp i (!b) = !ribbonUp i b := by
  cases b <;> by_cases h : i % 2 = 0 <;> simp [ribbonUp, h]

theorem ribbon_up_next (i : ℕ) (b : Bool) :
    ribbonUp (i+1) b = !ribbonUp i b := by
  by_cases h : i % 2 = 0
  · have h' : (i+1)%2 ≠ 0 := by omega
    simp [ribbonUp, h, h']
  · have h' : (i+1)%2 = 0 := by omega
    cases b <;> simp [ribbonUp, h, h']

theorem ribbon_seam_constant_valley (i : ℕ) : seamMV i = false := by
  by_cases h : i%2=0 <;> simp [seamMV,ribbonMV,ribbonRank,ribbonUp,h]

theorem vertical_mv_opposite (i : ℕ) (b : Bool) :
    verticalMV i (!b) = !verticalMV i b := by
  have h₁ := ribbon_rank_bounds i b
  have h₂ := ribbon_rank_bounds (i+1) b
  have h₃ := ribbon_rank_bounds i (!b)
  have h₄ := ribbon_rank_bounds (i+1) (!b)
  have hlt : ribbonRank i b < ribbonRank (i+1) b := by omega
  have hlt' : ribbonRank i (!b) < ribbonRank (i+1) (!b) := by omega
  unfold verticalMV ribbonMV
  rw [ribbon_up_opposite]
  cases ribbonUp i b <;> simp [hlt, hlt', not_lt_of_ge (Nat.le_of_lt hlt),
    not_lt_of_ge (Nat.le_of_lt hlt')]

/-- Opposed vertical rays at each port have opposite M/V and the two seam
segments are valleys. Thus Maekawa holds with two fewer mountains. -/
theorem ribbon_cross_maekawa (i : ℕ) :
    maekawa [seamMV i, verticalMV i true, seamMV (i+1), verticalMV i false] = -2 := by
  rw [ribbon_seam_constant_valley, ribbon_seam_constant_valley]
  have h := vertical_mv_opposite i true
  change verticalMV i false = !verticalMV i true at h
  rw [h]
  cases verticalMV i true <;> decide

abbrev Face := ℕ × Bool
abbrev Arc := ℕ × ℕ

def faceRank (f : Face) : ℕ := ribbonRank f.1 f.2

def seamArc (i : ℕ) : Arc := (ribbonRank i true, ribbonRank i false)

def verticalArc (f : Face) : Arc := (faceRank f, ribbonRank (f.1+1) f.2)

def arcNoncross (a b : Arc) : Prop :=
  Between a.1 b.1 a.2 ↔ Between a.1 b.2 a.2

instance (a b : Arc) : Decidable (arcNoncross a b) := by
  unfold arcNoncross
  infer_instance

def ribbonFaces (n : ℕ) : List Face :=
  (List.range n).flatMap fun i => [(i,true),(i,false)]

/-- Left and right folded x coordinates of a strip, in integer edge units. -/
def bandEnds (d : ℕ) (ps : List ℕ) (i : ℕ) : ℤ × ℤ :=
  let cuts := (0 :: ps) ++ [d]
  let pre := (ps.take i).map Int.ofNat
  (foldX pre (Int.ofNat (cuts[i]?.getD 0)),
   foldX pre (Int.ofNat (cuts[i+1]?.getD 0)))

/-- Folded x coordinate of the vertical crease between bands i and i+1. -/
def portImage (ps : List ℕ) (i : ℕ) : ℤ :=
  foldX ((ps.take i).map Int.ofNat) (Int.ofNat (ps[i]?.getD 0))

def insideBand (d : ℕ) (ps : List ℕ) (i : ℕ) (x : ℤ) : Prop :=
  let e := bandEnds d ps i
  min e.1 e.2 < x ∧ x < max e.1 e.2

instance (d : ℕ) (ps : List ℕ) (i : ℕ) (x : ℤ) :
    Decidable (insideBand d ps i x) := by
  unfold insideBand
  infer_instance

/-- Exact finite certificate for the entire two-sided folded rectangle.
All vertical creases share a positive normal span; interior piercing
depends exactly on strict folded x inclusion. Horizontal folds all lie
on the y=0 boundary of every folded face, and their pairs are tested for
non-crossing and consecutiveness. A separate check treats all coincident
vertical crease positions, including non-adjacent bands, and unrelated
seam pairs. This is a static layer model, not a rigid folding motion. -/
def ribbonCertificate (d : ℕ) (ps : List ℕ) : Bool :=
  let bands := List.range (ps.length+1)
  let ports := List.range ps.length
  let faces := ribbonFaces (ps.length+1)
  let va := ribbonFaces ps.length
  decide (((0 :: ps) ++ [d]).Pairwise (· < ·)) &&
  decide ((faces.map faceRank).Nodup) &&
  bands.all (fun i => decide ((bandEnds d ps i).1 ≠ (bandEnds d ps i).2)) &&
  ports.all (fun i => decide ((bandEnds d ps i).2 = portImage ps i ∧
      (bandEnds d ps (i+1)).1 = portImage ps i)) &&
  bands.all (fun i => decide (seamMV i = false) &&
    faces.all (fun f => decide (¬ Between (seamArc i).1 (faceRank f) (seamArc i).2))) &&
  ports.all (fun i => decide (maekawa
        [seamMV i, verticalMV i true, seamMV (i+1), verticalMV i false] = -2)) &&
  bands.all (fun i => bands.all fun j => i == j ||
      decide (arcNoncross (seamArc i) (seamArc j))) &&
  va.all (fun a => faces.all fun f =>
    decide (insideBand d ps f.1 (portImage ps a.1) →
      ¬ Between (verticalArc a).1 (faceRank f) (verticalArc a).2)) &&
  va.all (fun a => va.all fun b => a == b ||
    portImage ps a.1 != portImage ps b.1 ||
    decide (arcNoncross (verticalArc a) (verticalArc b))) &&
  va.all (fun a => bands.all fun i =>
    i == a.1 || i == a.1+1 || decide (arcNoncross (verticalArc a) (seamArc i)))

/-- Representative of each signed label; actual carrier rotations only
change which of these lists is used. -/
def legacyPorts (e : EdgeKind) (forward : Bool) : List ℕ :=
  balancedNumerators 0 (e, if forward then traversal 0 else traversal (opposite 0))

theorem legacy_ports_binding : ∀ (k : Side) (m : Mark),
    balancedNumerators k m = legacyPorts m.1 (decide (m.2 = traversal k)) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem legacy_ribbons_certified : ∀ (e : EdgeKind) (b : Bool),
    ribbonCertificate 64 (legacyPorts e b) = true := by
  decide

theorem marked_legacy_ribbon_certified (p : Pose) (k : Side) :
    ribbonCertificate 64 (balancedAt p k) = true := by
  unfold balancedAt
  rw [legacy_ports_binding]
  exact legacy_ribbons_certified _ _

end Fujimoto.Spectre.Junction
