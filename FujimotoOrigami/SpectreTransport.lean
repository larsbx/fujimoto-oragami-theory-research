module

public import FujimotoOrigami.SpectreCorner

/-!
# Transport holonomy and a neutral seven-port alphabet

The corner star sends all three outward seam tangents to the same
direction. A zipper with N ports transports the endpoint position by
its alternating fold displacement and the outward tangent by (-1)^(N+1).
Composing these transports around a hexagon is a necessary condition
on a single geometric collar map, independent of any layer assignment.

The previous four-port alphabet fails this test on EVERY marked pose.
A new seven-port directional alphabet keeps midpoint, mean, asymmetry
and the exact marked-edge decoding, but has zero displacement and
positive outward transport. The unoriented eta edge still uses one port.
The affine endpoint/reversal maps now agree, without claiming whole-cell
fillability or a global stack.
-/

@[expose] public section

namespace Fujimoto.Spectre.Junction

open HexCarrier

/-! ## Affine transport of folded position and nonzero outgoing direction -/

/-- (sign, displacement) in common integer edge units. -/
abbrev Transport := ℤ × ℤ

def seamTransport (d : ℕ) (ps : List ℕ) : Transport :=
  ((-1 : ℤ)^(ps.length+1), foldX (ps.map Int.ofNat) (Int.ofNat d))

/-- First take a, then b. -/
def composeTransport (a b : Transport) : Transport :=
  (a.1*b.1,a.2+a.1*b.2)

def chainTransport : List Transport → Transport
  | [] => (1,0)
  | a::as => composeTransport a (chainTransport as)

section TransportAction
variable {K : Type*} [Field K]

/-- Position and tangent can be complex. In an edge of length d units the
tangent is the image of one unit; for a unit edge divide it by d. -/
def applyTransport (a : Transport) (p : K × K) : K × K :=
  (p.1+(a.2:K)*p.2,(a.1:K)*p.2)

theorem transport_composition (a b : Transport) (p : K × K) :
    applyTransport (composeTransport a b) p = applyTransport b (applyTransport a p) := by
  unfold applyTransport composeTransport
  apply Prod.ext <;> simp <;> ring

def followTransport : List Transport → K × K → K × K
  | [], p => p
  | a::as, p => followTransport as (applyTransport a p)

theorem transport_follow (as : List Transport) (p : K × K) :
    followTransport as p = applyTransport (chainTransport as) p := by
  induction as generalizing p with
  | nil => simp [followTransport,chainTransport,applyTransport]
  | cons a as ih =>
    simp only [followTransport,chainTransport,ih,transport_composition]

/-- A closed position with a nonzero tangent requires identity holonomy. -/
theorem fixed_transport_iff [CharZero K] (a : Transport) (p : K × K) (hp : p.2 ≠ 0) :
    applyTransport a p = p ↔ a = ((1,0) : Transport) := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change p.1 + (a.2:K)*p.2 = p.1 at hx
    change (a.1:K)*p.2 = p.2 at hy
    have hx' : (a.2:K)*p.2 = 0 := by linear_combination hx
    have hy' : ((a.1:K)-1)*p.2 = 0 := by linear_combination hy
    have hz : (a.2:K)=0 := (mul_eq_zero.mp hx').resolve_right hp
    have hs : (a.1:K)=1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_right hp)
    apply Prod.ext
    · exact_mod_cast hs
    · exact_mod_cast hz
  · rintro rfl
    simp [applyTransport]

theorem closed_transport_iff [CharZero K] (as : List Transport) (p : K × K) (hp : p.2 ≠ 0) :
    followTransport as p = p ↔ chainTransport as = (1,0) := by
  rw [transport_follow, fixed_transport_iff _ _ hp]

/-- Casting the exact integer certificate into an arbitrary field gives
the very same affine reflection word. -/
theorem foldX_cast_ports (ps : List ℕ) (x : ℤ) :
    foldX (ps.map fun n : ℕ => (n:K)) (x:K) =
      (↑(foldX (K:=ℤ) (ps.map Int.ofNat) x):K) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [foldX,ih]

/-- The zip's far-end formula determines the transport on any nonzero
tangent, in the same scaled units; this links the finite word to the
actual affine face maps, not merely to a sign label. -/
theorem seamTransport_geometric (d : ℕ) (ps : List ℕ) (p : K × K) :
    applyTransport (seamTransport d ps) p =
      (p.1 + foldX (ps.map fun n : ℕ => (n:K)) (d:K)*p.2,
       (-1:K)^(ps.length+1)*p.2) := by
  unfold applyTransport seamTransport
  rw [show (d:K) = ((Int.ofNat d:ℤ):K) by simp, foldX_cast_ports]
  simp

end TransportAction

/-! ## Failure of the former four-port interface around every cell -/

def legacyBoundary (p : Pose) : List Transport :=
  List.ofFn fun k : Side => seamTransport 64 (balancedAt p k)

def legacyHolonomy (p : Pose) : Transport :=
  chainTransport (legacyBoundary p)

/-- Actual signed displacements of the nine source poses, in 64ths.
Odd sign failures alone exclude the four poses containing eta. -/
theorem legacy_holonomy_table :
    List.ofFn (fun t : TileKind => legacyHolonomy (t,0)) =
    [(1,-8),(1,16),(-1,96),(1,80),(-1,56),(1,40),(1,56),(-1,56),(-1,16)] := by
  decide

theorem legacy_every_pose_obstructed : ∀ p : Pose, legacyHolonomy p ≠ (1,0) := by
  decide

/-- Necessary transport at a closed hexagon is impossible for the old
orthogonal ribbons and six-ray stars, even with arbitrary origin and
nonzero folded direction. This does not exclude other seam topologies. -/
theorem legacy_no_closed_frame {K : Type*} [Field K] [CharZero K]
    (p : Pose) (f : K × K) (hf : f.2 ≠ 0) :
    followTransport (legacyBoundary p) f ≠ f := by
  intro h
  exact legacy_every_pose_obstructed p ((closed_transport_iff _ _ hf).mp h)

/-! ## New holonomy-neutral port signatures -/

def neutralPorts (e : EdgeKind) (forward : Bool) : List ℕ :=
  if e = 7 then [64]
  else
    let a := e.val+1
    if forward then [64-5*a,64-3*a,64-a,64,64+2*a,64+3*a,64+4*a]
    else [64-4*a,64-3*a,64-2*a,64,64+a,64+3*a,64+5*a]

def reverse128 (w : List ℕ) : List ℕ := w.reverse.map fun n => 128-n

def neutralNumerators (k : Side) (m : Mark) : List ℕ :=
  neutralPorts m.1 (decide (m.2 = traversal k))

def neutralAt (p : Pose) (k : Side) : List ℕ :=
  neutralNumerators k (markAt p k)

theorem neutral_length (e : EdgeKind) (b : Bool) :
    (neutralPorts e b).length = if e=7 then 1 else 7 := by
  by_cases h : e=7 <;> cases b <;> simp [neutralPorts,h]

theorem neutral_midpoint_mean : ∀ (e : EdgeKind) (b : Bool),
    64 ∈ neutralPorts e b ∧
    (neutralPorts e b).sum = 64*(neutralPorts e b).length := by
  decide

/-- All ports clear the radius-1/8 corner neighborhoods at both ends. -/
theorem neutral_clearance : ∀ (e : EdgeKind) (b : Bool),
    (neutralPorts e b).all (fun n => decide (29 ≤ n ∧ n ≤ 99)) = true := by
  decide

theorem neutral_end_data : ∀ (e : EdgeKind) (b : Bool),
    foldX ((neutralPorts e b).map Int.ofNat) 128 = 0 ∧
    (-1:ℤ)^(neutralPorts e b).length = -1 := by
  decide

theorem neutral_transport : ∀ (e : EdgeKind) (b : Bool),
    seamTransport 128 (neutralPorts e b) = (1,0) := by
  decide

theorem neutral_full_reflection {K : Type*} [Field K] [CharZero K]
    (e : EdgeKind) (b : Bool) (x : K) :
    foldX ((neutralPorts e b).map fun n : ℕ => (n:K)) x = (128:K)-x := by
  apply foldX_neutral
  · rw [show (128:K) = ((128:ℤ):K) by norm_num, foldX_cast_ports,
        (neutral_end_data e b).1]
    simp
  · rw [List.length_map,neutral_length]
    by_cases h : e=7
    · simp [h]
    · simp [h]; ring

/-- Uniform rescaling of BOTH coordinates preserves the affine line-word
construction. This lets integer-unit certificates realize unit-edge ports
without a numerical approximation. -/
theorem foldX_scale {K : Type*} [CommRing K] (s : K) (ps : List K) (x : K) :
    foldX (ps.map fun p => s*p) (s*x) = s*foldX ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,foldX,ih]
    ring

theorem neutral_unit_reflection {K : Type*} [Field K] [CharZero K]
    (e : EdgeKind) (b : Bool) (x : K) :
    foldX ((neutralPorts e b).map fun n : ℕ => (n:K)/128) x = 1-x := by
  have he := foldX_scale ((1:K)/128) ((neutralPorts e b).map fun n : ℕ => (n:K)) (128*x)
  rw [neutral_full_reflection e b] at he
  have hmap : (((neutralPorts e b).map fun n : ℕ => (n:K)).map fun p => (1:K)/128*p) =
      (neutralPorts e b).map fun n : ℕ => (n:K)/128 := by
    rw [List.map_map]
    congr 1
    funext n
    change (1:K)/128*(n:K) = (n:K)/128
    ring
  rw [hmap, show (1:K)/128*(128*x)=x by ring] at he
  linear_combination he

/-- The neutral full word is a reversal in the actual edge coordinates.
Combined with the star's seam-terminal maps this makes both terminal
interfaces agree on full two-dimensional faces in outward frames. -/
theorem neutral_unit_end_glue {K : Type*} [Field K] [CharZero K]
    (e : EdgeKind) (b top : Bool) (s y : K) :
    ribbonMap ((neutralPorts e b).map fun n : ℕ => (n:K)/128) top (1-s,y) =
      ribbonMap [] (!top) (s,-y) :=
  neutral_ribbon_end _ _ _ _ _ (neutral_unit_reflection e b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem neutral_ribbons_certified : ∀ (e : EdgeKind) (b : Bool),
    ribbonCertificate 128 (neutralPorts e b) = true := by
  decide

theorem neutral_marked_ribbon_certified (p : Pose) (k : Side) :
    ribbonCertificate 128 (neutralAt p k) = true :=
  neutral_ribbons_certified _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem neutral_match_iff : ∀ (k : Side) (m n : Mark),
    Aligned k m → Aligned (opposite k) n →
    (neutralNumerators k m = reverse128 (neutralNumerators (opposite k) n) ↔
      Matches m n) := by
  decide

theorem neutral_pose_match_iff (p q : Pose) (k : Side) :
    neutralAt p k = reverse128 (neutralAt q (opposite k)) ↔
      Matches (markAt p k) (markAt q (opposite k)) :=
  neutral_match_iff k _ _ (marks_aligned p k) (marks_aligned q (opposite k))

def neutralWord (p : Pose) : List (List ℕ) := List.ofFn (neutralAt p)

def decodeNeutral (w : List (List ℕ)) : Option Pose :=
  allPoses.find? fun p => neutralWord p == w

theorem neutral_roundtrip : ∀ p : Pose, decodeNeutral (neutralWord p) = some p := by
  decide

theorem neutral_word_injective : Function.Injective neutralWord := by
  intro p q h
  have he := congrArg decodeNeutral h
  rw [neutral_roundtrip,neutral_roundtrip] at he
  exact Option.some.inj he

def reflectedNeutralWord (p : Pose) : List (List ℕ) :=
  List.ofFn fun k : Side => reverse128 (neutralAt p (5-k))

theorem neutral_mirrors_rejected : ∀ p : Pose, decodeNeutral (reflectedNeutralWord p) = none := by
  decide

theorem neutral_cell_holonomy : ∀ p : Pose,
    chainTransport (List.ofFn fun k : Side => seamTransport 128 (neutralAt p k)) = (1,0) := by
  decide

theorem neutral_period_iff (h : Site → Pose) (d : Site) :
    IsPeriod (fun x => neutralWord (h x)) d ↔ IsPeriod h d := by
  constructor
  · intro hp x
    exact neutral_word_injective (hp x)
  · intro hp x
    exact congrArg neutralWord (hp x)

/-! ## Minimality within odd, balanced, zero-transport midpoint alphabets -/

/-- Shift the midpoint to 0. For three ports the two sums already force
reflection symmetry. -/
theorem three_neutral_symmetric {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hs : a+b+c=0) (ht : a-b+c=0) :
    b=0 ∧ a = -c := by
  constructor <;> linarith

/-- Five distinct sorted ports containing the midpoint cannot be both
balanced and transport-neutral *and* directional. This justifies seven
ports in this particular odd-port construction class. -/
theorem five_neutral_symmetric {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d e : K) (hab:a<b) (hbc:b<c) (hcd:c<d) (hde:d<e)
    (hm:a=0 ∨ b=0 ∨ c=0 ∨ d=0 ∨ e=0)
    (hs:a+b+c+d+e=0) (ht:a-b+c-d+e=0) :
    a = -e ∧ b = -d ∧ c = 0 := by
  have hbd : b+d=0 := by linarith
  have hc : c=0 := by
    rcases hm with ha | hb | hc | hd | he
    · exfalso
      linarith
    · exfalso
      linarith
    · exact hc
    · exfalso
      linarith
    · exfalso
      linarith
  exact ⟨by linarith,by linarith,hc⟩

end Fujimoto.Spectre.Junction
