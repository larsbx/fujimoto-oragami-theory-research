module

public import FujimotoOrigami.ExactCost
public import FujimotoOrigami.BinaryFolds

/-! Chronological witnesses for the source MixReach and CostReach grammars. Exact
endpoints; additive output residual for a half or a whole division; a flip is an
exact free reading-end change. Refuse all illegal prefix intervals, with no clipping. -/
@[expose] public section
namespace Fujimoto.Calibration

inductive Op
  | half | near | far | flip
  deriving DecidableEq, Repr
namespace Op
def eval {K : Type*} [Field K] (s : Op) (x : K) : K :=
  match s with
  | .half => x / 2
  | .near => x / (1 + x)
  | .far => 1 / (1 + x)
  | .flip => 1 - x

def charge (d h : ℕ) : Op → ℕ
  | .half => h
  | .near | .far => d
  | .flip => 0

def allowance {K : Type*} [Zero K] (εh εd : K) : Op → K
  | .half => εh
  | .near | .far => εd
  | .flip => 0

theorem costReach_step {d h n : ℕ} {x : ℚ} (hx : CostReach d h x n) (s : Op) :
    CostReach d h (s.eval x) (n + s.charge d h) := by
  cases s with
  | half => exact hx.half
  | near => exact hx.near
  | far => exact hx.far
  | flip => simpa [eval, charge] using hx.flip

theorem mixReach_step {x : ℚ} {n : ℕ} (hx : MixReach x n) (s : Op) :
    MixReach (s.eval x) (n + s.charge 1 1) := by
  cases s with
  | half => exact hx.half
  | near => exact hx.near
  | far => exact hx.far
  | flip => simpa [eval, charge] using hx.flip
end Op

def evalProgram {K : Type*} [Field K] : List Op → K → K
  | [], x => x
  | s :: w, x => evalProgram w (s.eval x)

def programCharge (d h : ℕ) : List Op → ℕ
  | [] => 0
  | s :: w => s.charge d h + programCharge d h w

theorem program_costReach_from {d h n : ℕ} {x : ℚ} (hx : CostReach d h x n) (w : List Op) :
    CostReach d h (evalProgram w x) (n + programCharge d h w) := by
  induction w generalizing x n with
  | nil => simpa [evalProgram, programCharge] using hx
  | cons s w ih => simpa [evalProgram, programCharge, Nat.add_assoc] using ih (Op.costReach_step hx s)

theorem program_costReach (d h : ℕ) (w : List Op) : CostReach d h (evalProgram w (1 : ℚ)) (programCharge d h w) := by
  simpa using program_costReach_from (CostReach.edge (d := d) (h := h)) w

theorem program_mixReach_from {x : ℚ} {n : ℕ} (hx : MixReach x n) (w : List Op) :
    MixReach (evalProgram w x) (n + programCharge 1 1 w) := by
  induction w generalizing x n with
  | nil => simpa [evalProgram, programCharge] using hx
  | cons s w ih => simpa [evalProgram, programCharge, Nat.add_assoc] using ih (Op.mixReach_step hx s)

theorem program_mixReach (w : List Op) : MixReach (evalProgram w (1 : ℚ)) (programCharge 1 1 w) := by
  simpa using program_mixReach_from MixReach.edge w

theorem evalProgram_append {K : Type*} [Field K] (u v : List Op) (x : K) :
    evalProgram (u ++ v) x = evalProgram v (evalProgram u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih => simpa [evalProgram] using ih (s.eval x)

theorem programCharge_append (d h : ℕ) (u v : List Op) :
    programCharge d h (u ++ v) = programCharge d h u + programCharge d h v := by
  induction u with
  | nil => simp [programCharge]
  | cons s u ih => simp [programCharge, ih, Nat.add_assoc]

theorem costReach_program {d h n : ℕ} {x : ℚ} (hr : CostReach d h x n) :
    ∃ w : List Op, evalProgram w (1 : ℚ) = x ∧ programCharge d h w = n := by
  induction hr with
  | edge => exact ⟨[], rfl, rfl⟩
  | near _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.near], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | far _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.far], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | half _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.half], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | flip _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.flip], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩

theorem costReach_iff_program (d h n : ℕ) (x : ℚ) :
    CostReach d h x n ↔ ∃ w : List Op, evalProgram w (1 : ℚ) = x ∧ programCharge d h w = n := by
  constructor
  · exact costReach_program
  · rintro ⟨w, rfl, rfl⟩
    exact program_costReach d h w

theorem mixReach_program {x : ℚ} {n : ℕ} (hr : MixReach x n) :
    ∃ w : List Op, evalProgram w (1 : ℚ) = x ∧ programCharge 1 1 w = n := by
  induction hr with
  | edge => exact ⟨[], rfl, rfl⟩
  | near _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.near], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | far _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.far], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | half _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.half], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩
  | flip _ ih =>
    obtain ⟨w, hw, hc⟩ := ih
    exact ⟨w ++ [.flip], by simp [evalProgram_append, evalProgram, Op.eval, hw],
      by simp [programCharge_append, programCharge, Op.charge, hc]⟩

theorem mixReach_iff_program (x : ℚ) (n : ℕ) :
    MixReach x n ↔ ∃ w : List Op, evalProgram w (1 : ℚ) = x ∧ programCharge 1 1 w = n := by
  constructor
  · exact mixReach_program
  · rintro ⟨w, rfl, rfl⟩
    exact program_mixReach w

theorem program_phiReach_from {x : ℚ} {n : ℕ} (hx : PhiReach x n) (w : List Op)
    (hw : ∀ s ∈ w, s = Op.near ∨ s = Op.far) : PhiReach (evalProgram w x) (n + w.length) := by
  induction w generalizing x n with
  | nil => simpa [evalProgram] using hx
  | cons s w ih =>
    have htail : ∀ s ∈ w, s = Op.near ∨ s = Op.far := fun s hs => hw s (List.mem_cons_of_mem _ hs)
    rcases hw s (List.mem_cons_self ..) with rfl | rfl
    · simpa [evalProgram, Op.eval, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih hx.near htail
    · simpa [evalProgram, Op.eval, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih hx.far htail

theorem program_phiReach (w : List Op) (hw : ∀ s ∈ w, s = Op.near ∨ s = Op.far) :
    PhiReach (evalProgram w (1 : ℚ)) w.length := by
  simpa using program_phiReach_from PhiReach.edge w hw

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem flip_flip (x : K) : Op.flip.eval (Op.flip.eval x) = x := by simp [Op.eval]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem binary_A_eq_half (x : K) : Fold.A.step x = Op.half.eval x := by simp [Fold.step_A, Op.eval]

theorem binary_B_eq_flip_half_flip (x : K) : Fold.B.step x = evalProgram [.flip, .half, .flip] x := by
  simp only [Fold.step_B, evalProgram, Op.eval]; ring

/-- Two halves and an exact reorientation fix 4/5. This is not a fixed-orientation binary cycle. -/
theorem fifths_polish_eval (x : K) : evalProgram [.half, .half, .flip] x = 1 - x / 4 := by
  simp only [evalProgram, Op.eval]; ring

theorem fifths_polish_bound (y η₁ η₂ ε : K) (h₁ : |η₁| ≤ ε) (h₂ : |η₂| ≤ ε) :
    |(1 - ((y / 2 + η₁) / 2 + η₂)) - 4 / 5| ≤ |y - 4 / 5| / 4 + (3 / 2) * ε := by
  have ha := abs_add_le ((y - 4 / 5) / 4) (η₁ / 2)
  rw [abs_div, abs_of_pos (show (4 : K) > 0 by norm_num), abs_div, abs_of_pos (show (2 : K) > 0 by norm_num)] at ha
  have hb := abs_add_le ((y - 4 / 5) / 4 + η₁ / 2) η₂
  calc
    |(1 - ((y / 2 + η₁) / 2 + η₂)) - 4 / 5| = |-((y - 4 / 5) / 4 + η₁ / 2 + η₂)| := by congr 1; ring
    _ = |(y - 4 / 5) / 4 + η₁ / 2 + η₂| := abs_neg _
    _ ≤ _ := by linarith

theorem fifths_polish_improves {E ε : K} (h : 2 * ε < E) : E / 4 + (3 / 2) * ε < E := by linarith

theorem division_source (x : K) (hx : 0 ≤ x) :
    OnLine ((0 : K), 1) (1, 0) (Op.far.eval x, Op.near.eval x) ∧
    OnLine (1 - x, (0 : K)) (1, 1) (Op.far.eval x, Op.near.eval x) := by
  have h : (1 : K) + x ≠ 0 := by positivity
  simpa [Op.eval] using innerPoint (1 : K) 1 x h

theorem near_mono {x y : K} (h₀ : 0 ≤ x) (hxy : x ≤ y) : Op.near.eval x ≤ Op.near.eval y := by
  have hy : 0 ≤ y := h₀.trans hxy
  change x / (1 + x) ≤ y / (1 + y)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith

theorem far_anti {x y : K} (h₀ : 0 ≤ x) (hxy : x ≤ y) : Op.far.eval y ≤ Op.far.eval x := by
  have hy : 0 ≤ y := h₀.trans hxy
  change 1 / (1 + y) ≤ 1 / (1 + x)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith

theorem near_abs_diff {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Op.near.eval x - Op.near.eval y| = |x - y| / ((1 + x) * (1 + y)) := by
  have h1 : (0 : K) < 1 + x := by positivity
  have h2 : (0 : K) < 1 + y := by positivity
  have e : Op.near.eval x - Op.near.eval y = (x - y) / ((1 + x) * (1 + y)) := by simp only [Op.eval]; field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos h1 h2)]

theorem far_abs_diff {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Op.far.eval x - Op.far.eval y| = |x - y| / ((1 + x) * (1 + y)) := by
  have h1 : (0 : K) < 1 + x := by positivity
  have h2 : (0 : K) < 1 + y := by positivity
  have e : Op.far.eval x - Op.far.eval y = -((x - y) / ((1 + x) * (1 + y))) := by simp only [Op.eval]; field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos (mul_pos h1 h2)]

theorem division_gain {l x y : K} (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y) :
    |x - y| / ((1 + x) * (1 + y)) ≤ |x - y| / (1 + l) ^ 2 := by
  have hl1 : (1 + l) > 0 := by positivity
  have hll : (1 + l) ^ 2 ≤ (1 + x) * (1 + y) := by
    rw [pow_two]; exact mul_le_mul (by linarith) (by linarith) hl1.le (by linarith)
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hll

theorem near_lipschitz {l x y : K} (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y) :
    |Op.near.eval x - Op.near.eval y| ≤ |x - y| / (1 + l) ^ 2 := by
  rw [near_abs_diff (hl.trans hx) (hl.trans hy)]; exact division_gain hl hx hy

theorem far_lipschitz {l x y : K} (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y) :
    |Op.far.eval x - Op.far.eval y| ≤ |x - y| / (1 + l) ^ 2 := by
  rw [far_abs_diff (hl.trans hx) (hl.trans hy)]; exact division_gain hl hx hy

theorem division_step_bound {s : Op} {l x y z ε : K} (hs : s = .near ∨ s = .far)
    (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y) (hδ : |z - s.eval y| ≤ ε) :
    |z - s.eval x| ≤ |y - x| / (1 + l) ^ 2 + ε := by
  have ht : |s.eval y - s.eval x| ≤ |y - x| / (1 + l) ^ 2 := by
    rcases hs with rfl | rfl
    · exact near_lipschitz hl hy hx
    · exact far_lipschitz hl hy hx
  calc
    |z - s.eval x| = |(z - s.eval y) + (s.eval y - s.eval x)| := by congr 1; ring
    _ ≤ |z - s.eval y| + |s.eval y - s.eval x| := abs_add_le _ _
    _ ≤ _ := by linarith
end Ordered

structure Interval (K : Type*) where
  lo : K
  hi : K
  deriving DecidableEq, Repr
namespace Interval
section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Valid (I : Interval K) : Prop := 0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ 1
def Contains (I : Interval K) (x : K) : Prop := I.lo ≤ x ∧ x ≤ I.hi
instance decidableValid (I : Interval K) : Decidable I.Valid := by unfold Valid; infer_instance

def step (I : Interval K) (s : Op) (εh εd : K) : Interval K :=
  match s with
  | .half => ⟨s.eval I.lo - εh, s.eval I.hi + εh⟩
  | .near => ⟨s.eval I.lo - εd, s.eval I.hi + εd⟩
  | .far => ⟨s.eval I.hi - εd, s.eval I.lo + εd⟩
  | .flip => ⟨s.eval I.hi, s.eval I.lo⟩

theorem step_contains {I : Interval K} {s : Op} {x y εh εd : K}
    (hv : I.Valid) (hx : I.Contains x) (h : |y - s.eval x| ≤ s.allowance εh εd) :
    (I.step s εh εd).Contains y := by
  obtain ⟨hl, _, _⟩ := hv
  obtain ⟨hx₁, hx₂⟩ := hx
  have hx₀ := hl.trans hx₁
  have he := abs_le.mp h
  cases s with
  | half =>
    simp only [step, Contains, Op.eval, Op.allowance] at he ⊢
    constructor <;> linarith [he.1, he.2]
  | near =>
    have h₁ := near_mono hl hx₁
    have h₂ := near_mono hx₀ hx₂
    simp only [step, Contains, Op.allowance] at he ⊢
    constructor <;> linarith [he.1, he.2]
  | far =>
    have h₁ := far_anti hx₀ hx₂
    have h₂ := far_anti hl hx₁
    simp only [step, Contains, Op.allowance] at he ⊢
    constructor <;> linarith [he.1, he.2]
  | flip =>
    simp only [step, Contains, Op.eval, Op.allowance] at he ⊢
    constructor <;> linarith [he.1, he.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem step_flip_flip (I : Interval K) (εh εd : K) : (I.step .flip εh εd).step .flip εh εd = I := by
  cases I; simp [step, flip_flip]

def checked (εh εd : K) : List Op → Interval K → Option (Interval K)
  | [], I => if I.Valid ∧ 0 ≤ εh ∧ 0 ≤ εd then some I else none
  | s :: w, I => if I.Valid ∧ 0 ≤ εh ∧ 0 ≤ εd then checked εh εd w (I.step s εh εd) else none

inductive Runs (εh εd : K) : List Op → K → K → Prop
  | nil (x : K) : Runs εh εd [] x x
  | cons {s w x y z} (h : |y - s.eval x| ≤ s.allowance εh εd)
      (ht : Runs εh εd w y z) : Runs εh εd (s :: w) x z

theorem checked_sound {εh εd : K} {w : List Op} {I J : Interval K} {x y : K}
    (hc : checked εh εd w I = some J) (hx : I.Contains x) (hr : Runs εh εd w x y) : J.Valid ∧ J.Contains y := by
  induction w generalizing I x y with
  | nil =>
    simp only [checked] at hc
    split_ifs at hc with h
    · cases hc; cases hr; exact ⟨h.1, hx⟩
  | cons s w ih =>
    simp only [checked] at hc
    split_ifs at hc with h
    · cases hr with
      | cons hstep htail => exact ih hc (step_contains h.1 hx hstep) htail

theorem ideal_runs (εh εd : K) (hh : 0 ≤ εh) (hd : 0 ≤ εd) (w : List Op) (x : K) :
    Runs εh εd w x (evalProgram w x) := by
  induction w generalizing x with
  | nil => exact .nil x
  | cons s w ih =>
    refine .cons (y := s.eval x) ?_ (ih (s.eval x))
    cases s <;> simp [Op.allowance, hh, hd]

def worst (I : Interval K) (target : K) : K := max (target - I.lo) (I.hi - target)

theorem worst_bound {I : Interval K} {x target : K} (hx : I.Contains x) : |x - target| ≤ I.worst target := by
  unfold worst; apply abs_le.mpr
  have h₁ := le_max_left (target - I.lo) (I.hi - target)
  have h₂ := le_max_right (target - I.lo) (I.hi - target)
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem reference_certificate {w : List Op} {εh εd target tol : K} {J : Interval K} {actual : K}
    (hh : 0 ≤ εh) (hd : 0 ≤ εd) (hc : checked εh εd w ⟨1, 1⟩ = some J)
    (htol : J.worst target ≤ tol) (hr : Runs εh εd w 1 actual) :
    J.Valid ∧ |evalProgram w (1 : K) - target| ≤ tol ∧ |actual - target| ≤ tol := by
  have hi : (⟨1, 1⟩ : Interval K).Contains 1 := ⟨le_rfl, le_rfl⟩
  have ha := checked_sound hc hi hr
  have hid := checked_sound hc hi (ideal_runs εh εd hh hd w 1)
  exact ⟨ha.1, (worst_bound hid.2).trans htol, (worst_bound ha.2).trans htol⟩
end Ordered

noncomputable def toReal (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

theorem valid_toReal (I : Interval ℚ) : I.toReal.Valid ↔ I.Valid := by
  change ((0 : ℝ) ≤ (I.lo : ℝ) ∧ (I.lo : ℝ) ≤ (I.hi : ℝ) ∧ (I.hi : ℝ) ≤ 1) ↔ (0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ 1)
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

theorem step_toReal (I : Interval ℚ) (s : Op) (εh εd : ℚ) :
    (I.step s εh εd).toReal = I.toReal.step s (εh : ℝ) (εd : ℝ) := by
  cases s <;> simp [step, toReal, Op.eval]

theorem checked_toReal (εh εd : ℚ) (w : List Op) (I : Interval ℚ) :
    (checked εh εd w I).map toReal = checked (εh : ℝ) (εd : ℝ) w I.toReal := by
  induction w generalizing I with
  | nil => simp only [checked, valid_toReal, Rat.cast_nonneg]; split_ifs <;> rfl
  | cons s w ih =>
    simp only [checked, valid_toReal, Rat.cast_nonneg]
    split_ifs
    · rw [← step_toReal, ih]
    · rfl

theorem worst_toReal (I : Interval ℚ) (t : ℚ) : I.toReal.worst (t : ℝ) = (I.worst t : ℝ) := by
  simp [worst, toReal, Rat.cast_max]

theorem rational_certificate_real {w : List Op} {εh εd target tol : ℚ} {J : Interval ℚ}
    {actual : ℝ} (hh : 0 ≤ εh) (hd : 0 ≤ εd)
    (hc : checked εh εd w ⟨1, 1⟩ = some J) (htol : J.worst target ≤ tol)
    (hr : Runs (εh : ℝ) (εd : ℝ) w 1 actual) : |actual - (target : ℝ)| ≤ (tol : ℝ) := by
  have hcheck := checked_toReal εh εd w ⟨1, 1⟩
  rw [hc] at hcheck
  have hreal : checked (εh : ℝ) (εd : ℝ) w ⟨1, 1⟩ = some J.toReal := by simpa [toReal] using hcheck.symm
  have hworst : J.toReal.worst (target : ℝ) ≤ (tol : ℝ) := by rw [worst_toReal]; exact_mod_cast htol
  exact (reference_certificate (by exact_mod_cast hh) (by exact_mod_cast hd) hreal hworst hr).2.2
end Interval
end Fujimoto.Calibration
end
