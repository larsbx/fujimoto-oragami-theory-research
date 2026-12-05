module

public import FujimotoOrigami.SpectreSeam

/-!
# Six-ray corner star

At each regular hexagonal carrier vertex the three seam rays are separated
by two sixth-roots of unity. Add the three intervening radial rays. Every
sector has equal size and folds isometrically onto the same triangular
wedge. The exact coordinate basis is (1, ω), with ω² = ω - 1 and
squared norm x² + xy + y².

Static local layer orders are checked at the two folded boundary rays.
All eight assignments on the three seams have explicit valid witnesses.
Those local choices do not by themselves establish a global layer order.
-/

@[expose] public section

namespace Fujimoto.Spectre.Junction

open HexCarrier

section HexGeometry
variable {K : Type*} [CommRing K]

abbrev HexPoint (K : Type*) := K × K

/-- Unit sixth-root directions in the (1,ω) coordinate basis. -/
def hexRay (k : Side) : HexPoint K :=
  (![ (1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1) ] : Side → HexPoint K) k

def hexScale (t : K) (p : HexPoint K) : HexPoint K := (t*p.1,t*p.2)

def hexDistSq (p q : HexPoint K) : K :=
  let x := p.1-q.1
  let y := p.2-q.2
  x^2+x*y+y^2

/-- Reflect in the line of ray k; opposite rays have the same line. -/
def hexReflect (k : Side) (p : HexPoint K) : HexPoint K :=
  match k.val % 3 with
  | 0 => (p.1+p.2,-p.2)
  | 1 => (-p.1,p.1+p.2)
  | _ => (-p.2,-p.1)

/-- Sector k runs from ray k to ray k+1, counterclockwise.
Even sectors preserve orientation; odd sectors reverse it. -/
def fanMap (k : Side) (p : HexPoint K) : HexPoint K :=
  match k.val with
  | 0 => p
  | 1 => (-p.1,p.1+p.2)
  | 2 => (p.2,-p.1-p.2)
  | 3 => (-p.2,-p.1)
  | 4 => (-p.1-p.2,p.1)
  | _ => (p.1+p.2,-p.2)

theorem fan_metric (k : Side) (p q : HexPoint K) :
    hexDistSq (fanMap k p) (fanMap k q) = hexDistSq p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases k <;> simp [hexDistSq,fanMap] <;> ring

/-- Literal reflection recurrence across every ray, including the last one. -/
theorem fan_adjacent_reflection (k : Side) (p : HexPoint K) :
    fanMap k p = fanMap (k-1) (hexReflect k p) := by
  rcases p with ⟨a,b⟩
  fin_cases k <;> simp [fanMap,hexReflect,Fin.sub_def] <;> ring

theorem fan_glue_ray (k : Side) (t : K) :
    fanMap (k-1) (hexScale t (hexRay k)) = fanMap k (hexScale t (hexRay k)) := by
  fin_cases k <;> simp [fanMap,hexRay,hexScale,Fin.sub_def]

/-- Full reflection closure at the equiangular six-ray interior vertex. -/
theorem fan_reflection_closed (p : HexPoint K) :
    hexReflect 5 (hexReflect 4 (hexReflect 3
      (hexReflect 2 (hexReflect 1 (hexReflect 0 p))))) = p := by
  rcases p with ⟨a,b⟩
  simp [hexReflect]

/-- Kawasaki at a zipper crossing: two perpendicular lines, each used
on both opposite rays. This is the exact orthogonal-frame calculation. -/
theorem orthogonal_cross_closed (p : K × K) :
    let reflV := fun q : K × K => (-q.1,q.2)
    let reflH := fun q : K × K => (q.1,-q.2)
    reflH (reflV (reflH (reflV p))) = p := by
  simp

/-- Barycentric sector points. For a,b ≥ 0, a+b ≤ radius these describe
the actual closed triangular fan faces. -/
def fanSectorPoint (k : Side) (a b : K) : HexPoint K :=
  (a*(hexRay k).1+b*(hexRay (k+1)).1,
   a*(hexRay k).2+b*(hexRay (k+1)).2)

theorem fan_triangle_image (k : Side) (a b : K) :
    fanMap k (fanSectorPoint k a b) =
      if k.val % 2 = 0 then (a,b) else (b,a) := by
  fin_cases k <;> simp [fanMap,fanSectorPoint,hexRay,Fin.add_def]

/-- The seam directions are even-indexed. Every outward seam tangent
has the SAME image direction, regardless of the local layer choice. -/
theorem fan_seam_ray_image (k : Side) (hk : k.val % 2 = 0) (t : K) :
    fanMap k (hexScale t (hexRay k)) = (t,0) := by
  fin_cases k <;> simp_all [fanMap,hexRay,hexScale]

/-- Local orthogonal coordinates of a point adjacent to the ray: the
second basis vector is ω^k(2ω-1), perpendicular to ω^k and of squared
length 3. This scaled normal avoids introducing irrational coordinates. -/
def edgeFrame (k : Side) (x y : K) : HexPoint K :=
  let r := hexRay (K:=K) k
  (x*r.1-y*(r.1+2*r.2),x*r.2+y*(2*r.1+r.2))

/-- The corresponding folded local frame. -/
def foldFrame (p : K × K) : HexPoint K := (p.1-p.2,2*p.2)

theorem edgeFrame_metric (k : Side) (x y u v : K) :
    hexDistSq (edgeFrame k x y) (edgeFrame k u v) =
      (x-u)^2+3*(y-v)^2 := by
  fin_cases k <;> simp [edgeFrame,hexRay,hexDistSq] <;> ring

/-- Both sector maps adjacent to each seam ray coincide with the terminal
band of an orthogonal zipper, expressed in that ray's outward frame. -/
theorem fan_seam_terminal_upper (k : Side) (hk : k.val % 2=0) (x y : K) :
    fanMap k (edgeFrame k x y) = foldFrame (ribbonMap [] true (x,y)) := by
  apply Prod.ext <;> fin_cases k <;> simp_all [fanMap,edgeFrame,hexRay,foldFrame,ribbonMap,foldX,foldY] <;> ring

theorem fan_seam_terminal_lower (k : Side) (hk : k.val % 2=0) (x y : K) :
    fanMap (k-1) (edgeFrame k x y) = foldFrame (ribbonMap [] false (x,y)) := by
  apply Prod.ext <;> fin_cases k <;> simp_all [fanMap,edgeFrame,hexRay,Fin.sub_def,foldFrame,ribbonMap,foldX,foldY] <;> ring

/-- Weighted metric for the scaled normal frame actually used in the collar. -/
theorem ribbon_hex_metric (ps : List K) (b : Bool) (x y u v : K) :
    hexDistSq (foldFrame (ribbonMap ps b (x,y))) (foldFrame (ribbonMap ps b (u,v))) =
      (x-u)^2+3*(y-v)^2 := by
  unfold hexDistSq foldFrame ribbonMap
  have he := foldX_distance_sq ps x u
  cases b <;> simp [foldY] <;> linear_combination he

end HexGeometry

/-! ## Exact local layer states -/

def fanUp (k : Side) : Bool := decide (k.val%2=0)

def fanArc (l : Side → ℕ) (k : Side) : Arc := (l (k-1),l k)

def fanMV (l : Side → ℕ) (k : Side) : Bool :=
  ribbonMV (fanUp (k-1)) (l (k-1)) (l k)

def fanMVList (l : Side → ℕ) : List Bool :=
  List.ofFn (fanMV l)

/-- Every face has the same wedge image. The even rays meet on one folded
edge and the odd rays meet on the other. Hence all coincident crease
pairs on each edge must be non-interleaving. Interior penetration by
a third face at a ray is excluded by the common wedge boundary. -/
def fanNoncross (l : Side → ℕ) : Bool :=
  decide ((List.ofFn l).Nodup) &&
  (List.finRange 6).all (fun k => (List.finRange 6).all fun j =>
    k == j || k.val%2 != j.val%2 || decide (arcNoncross (fanArc l k) (fanArc l j)))

def fanLayerCertificate (l : Side → ℕ) : Bool :=
  fanNoncross l && decide (maekawa (fanMVList l) = 2 ∨ maekawa (fanMVList l) = -2)

/-- Explicit layer-order witnesses for each assignment on seam rays 0,2,4.
The numbers are ranks indexed by physical sector (not a list of sectors
in stack order). -/
def cornerRanks (a b c : Bool) : Side → ℕ :=
  match a,b,c with
  | false,false,false => ![0,5,4,3,2,1]
  | false,false,true  => ![0,3,2,1,4,5]
  | false,true,false  => ![0,1,2,5,4,3]
  | false,true,true   => ![0,1,2,3,4,5]
  | true,false,false  => ![2,3,0,5,4,1]
  | true,false,true   => ![1,4,3,2,5,0]
  | true,true,false   => ![1,2,5,4,3,0]
  | true,true,true    => ![1,2,3,4,5,0]

theorem all_corner_seam_types : ∀ a b c : Bool,
    fanLayerCertificate (cornerRanks a b c) = true ∧
    fanMV (cornerRanks a b c) 0 = a ∧
    fanMV (cornerRanks a b c) 2 = b ∧
    fanMV (cornerRanks a b c) 4 = c := by
  decide

/-- For example every seam can be a valley, as in the canonical zipper. -/
theorem all_valley_corner :
    fanLayerCertificate (cornerRanks false false false) = true ∧
    fanMVList (cornerRanks false false false) = [false,false,false,true,false,true] := by
  decide

/-- Kernel-reducible insertion enumeration: insert the head at every
position of each permutation of its tail. -/
def insertAtAll (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b::bs => (a::b::bs) :: (insertAtAll a bs).map (fun l => b::l)

def enumerateOrders : List ℕ → List (List ℕ)
  | [] => [[]]
  | a::as => (enumerateOrders as).flatMap (insertAtAll a)

def normalizedFanOrders : List (List ℕ) := enumerateOrders (List.range 6)

def rankOfList (l : List ℕ) (k : Side) : ℕ := l[k.val]?.getD 0

def validFanOrders : List (List ℕ) :=
  normalizedFanOrders.filter (fun l => fanNoncross (rankOfList l))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem normalized_fan_count : normalizedFanOrders.length = 720 ∧
    validFanOrders.length = 48 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem all_valid_fan_orders_maekawa :
    validFanOrders.all (fun l => decide (maekawa (fanMVList (rankOfList l)) = 2 ∨
      maekawa (fanMVList (rankOfList l)) = -2)) = true := by
  decide

end Fujimoto.Spectre.Junction
