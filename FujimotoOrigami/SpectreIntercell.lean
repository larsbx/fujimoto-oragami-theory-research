module

public import FujimotoOrigami.SpectreCollar

/-!
# Intercell tripod obstruction for unsplit vertex blocks

One terminal face at a carrier vertex has folded x extent equal to its
first outgoing port position. If this exceeds EVERY folded port position
of a nonincident ribbon, the face covers the interior of every vertical
fold of that ribbon. Such a face cannot occur between either consecutive
face pair of the ribbon's upper half.

It follows (even without monotonicity of the intermediate ribbon
layers) that the two ribbon endpoints have to be on the same side of
this third face. If all six sectors of each carrier vertex are kept in
a separated vertex block, the induced vertex order must avoid these
betweenness relations.

For a source-legal Gamma--Theta(1) pair there is a tripod of three paths,
each entirely blocked by the third terminal vertex. This excludes ALL
such unsplit-vertex-block total stack orders for this particular
neutral collar geometry. It does not exclude vertex-sector interleaving,
overlap-component-dependent ordering, or a different seam geometry.
-/

@[expose] public section

namespace Fujimoto.Spectre.Junction

open HexCarrier

theorem between_swap (a b c : ℕ) : Between a b c ↔ Between c b a := by
  unfold Between
  exact or_comm

theorem same_side_of_avoid {a b w : ℕ} (ha : a ≠ w) (hb : b ≠ w)
    (h : ¬ Between a w b) : (a < w ↔ b < w) := by
  unfold Between at h
  omega

/-- A continuous chain of vertical fold pairs cannot cross a third
covering layer without at least one piercing. No monotone-order
hypothesis is imposed on the ribbon's intermediate faces. -/
theorem chain_same_side (f : ℕ → ℕ) (n w : ℕ)
    (hne : ∀ i ≤ n, f i ≠ w)
    (h : ∀ i < n, ¬ Between (f i) w (f (i+1))) :
    (f 0 < w ↔ f n < w) := by
  have go (i : ℕ) (hi : i ≤ n) : (f 0 < w ↔ f i < w) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (ih (by omega)).trans
        (same_side_of_avoid (hne i (by omega)) (hne (i+1) hi) (h i (by omega)))
  exact go n (le_refl n)

/-- Endpoint binding to separated vertex blocks. The ranks of the
particular endpoint faces need not equal the block ranks. A third
terminal face with rank w covers each of the vertical creases.
The two endpoint-vs-third comparisons then induce a forbidden
betweenness relation on the vertex block order. -/
theorem covering_chain_forces_avoid (f : ℕ → ℕ) (n w a b z : ℕ)
    (hne : ∀ i ≤ n, f i ≠ w)
    (h : ∀ i < n, ¬ Between (f i) w (f (i+1)))
    (ha : (f 0 < w ↔ a < z)) (hb : (f n < w ↔ b < z)) :
    ¬ Between a z b := by
  have hs := ha.symm.trans ((chain_same_side f n w hne h).trans hb)
  unfold Between
  omega

/-- Seven vertices A,B,C,D,E,F,G. Each entry is (endpoint, endpoint,
avoiding leaf). Paths A-B-C-E, A-B-D-F-G, and E-C-B-D-F-G
are respectively blocked by G,E,A. -/
abbrev CoreTriple := Fin 7 × Fin 7 × Fin 7

def tripodCore : List CoreTriple :=
  [(0,1,4),(0,1,6),(1,2,0),(1,2,6),(1,3,0),(1,3,4),
   (2,4,0),(2,4,6),(3,5,0),(3,5,4),(5,6,0),(5,6,4)]

def CoreAvoid (r : Fin 7 → ℕ) : Prop :=
  ∀ t ∈ tripodCore, ¬ Between (r t.1) (r t.2.2) (r t.2.1)

/-- A symbolic proof: one of three distinct leaf ranks is middle; its
opposite path cannot lie on both sides of it. -/
theorem tripod_core_impossible (r : Fin 7 → ℕ) (hi : Function.Injective r)
    (hc : CoreAvoid r) : False := by
  have diff (u v : Fin 7) (h : u ≠ v) : r u ≠ r v := fun he => h (hi he)
  have side (u v z : Fin 7) (hmem : (u,v,z) ∈ tripodCore)
      (hu : u≠z) (hv : v≠z) : (r u < r z ↔ r v < r z) :=
    same_side_of_avoid (diff _ _ hu) (diff _ _ hv) (hc _ hmem)
  have ha : (r 4 < r 0 ↔ r 6 < r 0) :=
    (side 2 4 0 (by decide) (by decide) (by decide)).symm.trans
      ((side 1 2 0 (by decide) (by decide) (by decide)).symm.trans
       ((side 1 3 0 (by decide) (by decide) (by decide)).trans
        ((side 3 5 0 (by decide) (by decide) (by decide)).trans
         (side 5 6 0 (by decide) (by decide) (by decide)))))
  have he : (r 0 < r 4 ↔ r 6 < r 4) :=
    (side 0 1 4 (by decide) (by decide) (by decide)).trans
      ((side 1 3 4 (by decide) (by decide) (by decide)).trans
       ((side 3 5 4 (by decide) (by decide) (by decide)).trans
        (side 5 6 4 (by decide) (by decide) (by decide))))
  have hg : (r 0 < r 6 ↔ r 4 < r 6) :=
    (side 0 1 6 (by decide) (by decide) (by decide)).trans
      ((side 1 2 6 (by decide) (by decide) (by decide)).trans
       (side 2 4 6 (by decide) (by decide) (by decide)))
  have h04 := diff 0 4 (by decide)
  have h06 := diff 0 6 (by decide)
  have h46 := diff 4 6 (by decide)
  omega

/-! ## Binding to the literal legal pair, not a hypothetical graph -/

/-- Lexicographic integer coordinates (1,w) of the ten carrier vertices
for Gamma at (0,0) and Theta(1) centred at (1,1). -/
def pairCoord : Fin 10 → ℤ × ℤ :=
  ![(-1,0),(-1,1),(0,-1),(0,1),(0,2),(1,-1),(1,0),(1,2),(2,0),(2,1)]

def pairVertex (right : Bool) : Side → Fin 10 :=
  if right then ![9,7,4,3,6,8] else ![6,3,1,0,2,5]

def pairPose (right : Bool) : Pose := if right then (2,1) else (0,0)

theorem pair_literal_vertices : ∀ (b : Bool) (k : Side),
    pairCoord (pairVertex b k) =
      (if b then ((hexRay (K:=ℤ) k).1+1,(hexRay (K:=ℤ) k).2+1)
       else hexRay (K:=ℤ) k) := by
  decide

theorem pair_legal_shared_edge :
    Matches (markAt (pairPose false) 0) (markAt (pairPose true) 3) := by
  decide

def pairSignature (b : Bool) (k : Side) : List ℕ := neutralAt (pairPose b) k

/-- Maximal first/last terminal reach at a vertex, in edge units 1/128.
The shared seam may appear twice; maxima and physical ports agree. -/
def pairReach (v : Fin 10) : ℕ :=
  (([false,true].flatMap fun b => (List.finRange 6).flatMap fun k =>
      let w := pairSignature b k
      (if pairVertex b k = v then [w[0]?.getD 0] else []) ++
      (if pairVertex b (k+1) = v then [128-w[w.length-1]?.getD 0] else []))).foldl max 0

/-- The farthest folded vertical crease of a neutral ribbon. -/
def pairPeak (b : Bool) (k : Side) : ℕ :=
  let w := pairSignature b k
  (List.range w.length).foldl (fun m i => max m (portImage w i).toNat) 0

theorem pair_reach_table :
    List.ofFn pairReach = [59,60,52,59,56,56,54,64,56,64] := by
  decide

theorem pair_peak_table :
    List.ofFn (pairPeak false) = [56,60,60,52,48,56] ∧
    List.ofFn (pairPeak true) = [64,56,52,56,36,56] := by
  decide

def coreEmbed : Fin 7 → Fin 10 := ![1,3,4,6,7,8,9]

theorem coreEmbed_injective : Function.Injective coreEmbed := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit physical ribbon selected for each edge of the tripod. -/
def coreRibbon (u v : Fin 7) : Bool × Side :=
  match u.val,v.val with
  | 0,1 => (false,1)
  | 1,2 => (true,2)
  | 1,3 => (false,0)
  | 2,4 => (true,1)
  | 3,5 => (true,4)
  | _,_ => (true,5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem pair_tripod_explicit : ∀ (u v z : Fin 7), (u,v,z) ∈ tripodCore →
    let b := (coreRibbon u v).1
    let k := (coreRibbon u v).2
    ((pairVertex b k = coreEmbed u ∧ pairVertex b (k+1) = coreEmbed v) ∨
     (pairVertex b k = coreEmbed v ∧ pairVertex b (k+1) = coreEmbed u)) ∧
    coreEmbed z ≠ pairVertex b k ∧ coreEmbed z ≠ pairVertex b (k+1) ∧
    pairPeak b k < pairReach (coreEmbed z) := by
  decide

/-- Every one of the twelve abstract tripod relations follows from a
literal ribbon whose folded ports are all strictly inside the reach
of the named third vertex. No inequality is supplied as an axiom. -/
theorem pair_tripod_bound (u v z : Fin 7) (h : (u,v,z) ∈ tripodCore) :
    ∃ (b : Bool) (k : Side),
      ((pairVertex b k = coreEmbed u ∧ pairVertex b (k+1) = coreEmbed v) ∨
       (pairVertex b k = coreEmbed v ∧ pairVertex b (k+1) = coreEmbed u)) ∧
      coreEmbed z ≠ pairVertex b k ∧ coreEmbed z ≠ pairVertex b (k+1) ∧
      pairPeak b k < pairReach (coreEmbed z) :=
  ⟨(coreRibbon u v).1,(coreRibbon u v).2,pair_tripod_explicit u v z h⟩

/-- This is a necessary induced-order interface for any static total
stack with separated whole vertex blocks, by covering_chain_forces_avoid.
A block order need not specify or constrain the intermediate band ranks. -/
def PairBlockAvoid (r : Fin 10 → ℕ) : Prop :=
  ∀ (b : Bool) (k : Side) (z : Fin 10),
    z ≠ pairVertex b k → z ≠ pairVertex b (k+1) →
    pairPeak b k < pairReach z →
    ¬ Between (r (pairVertex b k)) (r z) (r (pairVertex b (k+1)))

theorem legal_pair_unsplit_blocks_impossible (r : Fin 10 → ℕ)
    (hi : Function.Injective r) (h : PairBlockAvoid r) : False := by
  let rr : Fin 7 → ℕ := fun i => r (coreEmbed i)
  apply tripod_core_impossible rr (hi.comp coreEmbed_injective)
  intro t ht
  rcases t with ⟨u,v,z⟩
  obtain ⟨b,k,he,hz₁,hz₂,hreach⟩ := pair_tripod_bound u v z ht
  have hn := h b k (coreEmbed z) hz₁ hz₂ hreach
  rcases he with hforward | hback
  · simpa [rr,hforward.1,hforward.2] using hn
  · intro hb
    apply hn
    rw [hback.1,hback.2]
    exact (between_swap _ _ _).mp hb

end Fujimoto.Spectre.Junction
