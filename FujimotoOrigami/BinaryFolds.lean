module

public import FujimotoOrigami.TwistOrigami
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-regime normal form for fold programs

The convergent method (漸近法) repeats a finite sequence of folds, each laying one end of
the strip onto the newest mark. This file puts every such *fold program* into one normal
form and reads off what a finite number of folds can and cannot do.

Strip `[0, 1]`, end `A = 0`, end `B = 1`. Folding `A` onto a mark `y` creases at `y/2`;
folding `B` onto `y` creases at `(1 + y)/2`. A program is a list of folds, **head = last
fold performed**.

## Results
* `run_normal` — **normal form**: a program `w` of length `L` acts as
  `y ↦ (N_w + y) / 2^L` with `N_w = num w < 2^L` (`num_lt`). Every finite fold program is
  an affine map with slope exactly `2^{-L}`: one bit per fold.
* `exists_program` — **finite reachability**: from an edge, `L` folds reach exactly the
  dyadic marks `N / 2^L`, `N < 2^L`.
* `cycle_error` — repeating `w` converges to `fixedPt w = N_w / (2^L − 1)`, with error
  multiplied by exactly `2^{-L}` per cycle.
* `odd_denominator_complete` — **every** `p/q ∈ [0,1]` with `q` odd is the limit of some
  finite cycle (of length `φ(q)`, Euler's totient).
* `cycle_length_dvd` — **lower bound**: if a cycle of length `L` has limit `p/q` in lowest
  terms, then `q ∣ 2^L − 1`; e.g. sevenths need `3 ∣ L`, fifths need `4 ∣ L`.
* `fifths_comparison` — Fujimoto's fifths round (3 folds, ratio 3/8) versus the binary
  cycle `AABB` (4 folds, ratio 1/16): over 12 folds the binary cycle is 81× sharper.
-/

@[expose] public section

namespace Fujimoto

/-- A single fold: lay end `A = 0` or end `B = 1` onto the newest mark. -/
inductive Fold
  | A
  | B
  deriving DecidableEq, Repr

namespace Fold

/-- The binary digit a fold contributes. -/
def bit : Fold → ℕ
  | A => 0
  | B => 1

/-- The crease produced by laying the fold's end onto the mark `y`. -/
def step {K : Type*} [Field K] (s : Fold) (y : K) : K := (s.bit + y) / 2

theorem step_A {K : Type*} [Field K] (y : K) : A.step y = y / 2 := by simp [step, bit]
theorem step_B {K : Type*} [Field K] (y : K) : B.step y = (1 + y) / 2 := by simp [step, bit]

theorem bit_le_one (s : Fold) : s.bit ≤ 1 := by cases s <;> simp [bit]

end Fold

open Fold

/-- Run a program on a starting mark; the head of the list is the last fold. -/
def run {K : Type*} [Field K] : List Fold → K → K
  | [], y => y
  | s :: w, y => s.step (run w y)

/-- The dyadic numerator of a program. -/
def num : List Fold → ℕ
  | [] => 0
  | s :: w => s.bit * 2 ^ w.length + num w

theorem num_lt : ∀ w : List Fold, num w < 2 ^ w.length
  | [] => by simp [num]
  | s :: w => by
    have h := num_lt w
    have hb := bit_le_one s
    simp only [num, List.length_cons, pow_succ]
    nlinarith

section Normal
variable {K : Type*} [Field K] [CharZero K]

/-- **Normal form.** A program of length `L` is the affine map `y ↦ (N + y)/2^L`. -/
theorem run_normal : ∀ (w : List Fold) (y : K), run w y = (num w + y) / 2 ^ w.length
  | [], y => by simp [run, num]
  | s :: w, y => by
    rw [run, run_normal w y, Fold.step]
    simp only [num, List.length_cons, pow_succ]
    push_cast
    field_simp
    ring

/-- **Finite reachability.** From the edge `A`, `L` folds reach exactly the dyadic marks. -/
theorem exists_program : ∀ (L N : ℕ), N < 2 ^ L → ∃ w : List Fold, w.length = L ∧ num w = N
  | 0, N, h => ⟨[], rfl, by simp at h; simp [num, h]⟩
  | L + 1, N, h => by
    by_cases hN : N < 2 ^ L
    · obtain ⟨w, hl, hn⟩ := exists_program L N hN
      exact ⟨A :: w, by simp [hl], by simp [num, bit, hn]⟩
    · obtain ⟨w, hl, hn⟩ := exists_program L (N - 2 ^ L) (by rw [pow_succ] at h; omega)
      exact ⟨B :: w, by simp [hl], by simp [num, bit, hl, hn]; omega⟩

theorem run_zero (w : List Fold) : run w (0 : K) = num w / 2 ^ w.length := by
  simp [run_normal]

/-- The limit of repeating the cycle `w`. -/
noncomputable def fixedPt (w : List Fold) : K := num w / (2 ^ w.length - 1)

theorem two_pow_sub_one_ne_zero {L : ℕ} (hL : L ≠ 0) : (2 : K) ^ L - 1 ≠ 0 := by
  have : (2 : K) ^ L ≠ 1 := by
    exact_mod_cast (Nat.one_lt_two_pow hL).ne'
  exact sub_ne_zero.mpr this

/-- **Cycle error law.** Repeating a cycle `n` times multiplies the error by `(2^{-L})ⁿ`. -/
theorem cycle_error (w : List Fold) (hL : w.length ≠ 0) (y : K) (n : ℕ) :
    (run w)^[n] y - fixedPt w = (1 / 2 ^ w.length) ^ n * (y - fixedPt w) := by
  have hrun : run w = fun y : K => (1 / 2 ^ w.length) * y + num w / 2 ^ w.length := by
    funext y; rw [run_normal]; ring
  rw [hrun]
  apply iterate_affine
  have h1 := two_pow_sub_one_ne_zero (K := K) hL
  have h2 : (2 : K) ^ w.length ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold fixedPt
  field_simp
  ring

/-- **Completeness for odd denominators.** Every `p/q ∈ [0,1]` with `q` odd is the limit
of a finite fold cycle, of length `φ(q)`. -/
theorem odd_denominator_complete {p q : ℕ} (hq : Odd q) (hpq : p ≤ q) :
    ∃ w : List Fold, w.length = Nat.totient q ∧ fixedPt w = (p : K) / q := by
  have hq0 : 0 < q := hq.pos
  set L := Nat.totient q
  have hL : L ≠ 0 := (Nat.totient_pos.mpr hq0).ne'
  have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr hq
  have hmod : 2 ^ L ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop
  have h1le : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hdvd : q ∣ 2 ^ L - 1 := (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := Nat.one_lt_two_pow hL
    omega
  have hN : p * m < 2 ^ L := by
    have : p * m ≤ q * m := Nat.mul_le_mul_right m hpq
    omega
  obtain ⟨w, hl, hn⟩ := exists_program L (p * m) hN
  refine ⟨w, hl, ?_⟩
  have hcast : ((2 : K) ^ L - 1) = (q : K) * m := by
    have : ((2 ^ L - 1 : ℕ) : K) = (q * m : ℕ) := by rw [hm]
    push_cast [Nat.cast_sub h1le] at this
    exact this
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq0.ne'
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm0
  unfold fixedPt
  rw [hl, hcast, hn]
  push_cast
  field_simp

/-- **Lower bound on cycle length.** A cycle whose limit is `p/q` in lowest terms has
`q ∣ 2^L − 1`. -/
theorem cycle_length_dvd {w : List Fold} (hL : w.length ≠ 0) {p q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p q) (h : fixedPt w = (p : K) / q) : q ∣ 2 ^ w.length - 1 := by
  have h1 := two_pow_sub_one_ne_zero (K := K) hL
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  have h1le : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  unfold fixedPt at h
  rw [div_eq_div_iff h1 hqK] at h
  have hnat : num w * q = p * (2 ^ w.length - 1) := by
    have : ((num w * q : ℕ) : K) = ((p * (2 ^ w.length - 1) : ℕ) : K) := by
      push_cast [Nat.cast_sub h1le]
      linear_combination h
    exact_mod_cast this
  have : q ∣ p * (2 ^ w.length - 1) := ⟨num w, by rw [← hnat, mul_comm]⟩
  exact hcop.symm.dvd_of_dvd_mul_left this

end Normal

/-- Fujimoto's thirds round is the binary cycle `[B, A]` (fold `A`, then `B`). -/
theorem thirds_is_binary {K : Type*} [Field K] [CharZero K] :
    run [B, A] = (thirdsRound : K → K) := by
  funext y; simp [run, Fold.step, Fold.bit, thirdsRound, foldA, foldB]

/-- The cycle `[B, B, A, A]` (fold `A`, `A`, `B`, `B`) has limit `4/5`, the 1/5 point
from `B`, with error ratio `1/16` per cycle. -/
theorem fifths_binary {K : Type*} [Field K] [CharZero K] :
    fixedPt [B, B, A, A] = (4 / 5 : K) := by
  simp [fixedPt, num, bit]; norm_num

/-- Per 12 folds: Fujimoto's 3-fold fifths round (ratio `3/8`) four times, versus the
binary 4-fold cycle (ratio `1/16`) three times. -/
theorem fifths_comparison : ((1 : ℚ) / 16) ^ 3 * 81 = (3 / 8) ^ 4 := by norm_num

end Fujimoto

end
