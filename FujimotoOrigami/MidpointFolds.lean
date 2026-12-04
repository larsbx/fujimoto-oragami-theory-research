module

public import FujimotoOrigami.BinaryFolds

/-!
# Midpoint folds: normal form, completeness and optimality

`BinaryFolds` covers programs that lay an *end* of the strip onto the newest mark.
Fujimoto's own fifths round (p. 55) also lays a *mark onto a mark* ("fold that in half").
Here every crease may be the midpoint of **any** two existing marks: the ends `0`, `1`,
the guess `y`, or earlier creases. A construction is a tree of midpoints; its **depth** is
the longest chain of folds it needs, which is at most the number of folds made.

## Results
* `eval_normal` — **normal form**: a mark of depth `d` is `y ↦ (c·y + N)/2^d` with
  naturals `c + N ≤ 2^d`.
* `realize` — **completeness**: conversely, every such map is realized at depth `≤ d`.
  So `midpoint_iff` characterizes the midpoint-constructible maps exactly.
* `rate_ge` — **binary is optimal**: a round of depth `d` that depends on the guess
  contracts the error by `c/2^d ≥ 2^{-d}`, with equality exactly when `c = 1`
  (`binary_mark` shows the binary programs are such marks).
* `cycle_complete` — **rate/length trade-off**: every `p/q ∈ [0,1]` with `q < 2^d` is the
  limit of a depth-`d` midpoint round, with contraction `1 − q/2^d`. Fujimoto's fifths
  round is the case `q = 5, d = 3` (`fujimotoFifths_eval`).
-/

@[expose] public section

namespace Fujimoto

/-- A crease built by midpoint folds from the two ends and the guess. -/
inductive Mark
  | zero
  | one
  | guess
  | mid (a b : Mark)
  deriving DecidableEq, Repr

namespace Mark

/-- The longest chain of folds needed to make the mark. -/
def depth : Mark → ℕ
  | zero | one | guess => 0
  | mid a b => max a.depth b.depth + 1

/-- Where the mark lies, as a function of the guess `y`. -/
def eval {K : Type*} [Field K] (y : K) : Mark → K
  | zero => 0
  | one => 1
  | guess => y
  | mid a b => (a.eval y + b.eval y) / 2

/-- The creases left behind by the mark's construction. -/
def creases : Mark → Finset Mark
  | zero | one | guess => ∅
  | mid a b => insert (mid a b) (a.creases ∪ b.creases)

theorem depth_le_of_mem : ∀ {m s : Mark}, s ∈ m.creases → s.depth ≤ m.depth
  | zero, _, h | one, _, h | guess, _, h => by simp [creases] at h
  | mid a b, s, h => by
    simp only [creases, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := depth_le_of_mem h; simp only [depth]; omega
    · have := depth_le_of_mem h; simp only [depth]; omega

/-- **Depth counts folds.** A mark needs at least `depth` distinct creases. -/
theorem depth_le_card : ∀ m : Mark, m.depth ≤ m.creases.card
  | zero | one | guess => by simp [depth]
  | mid a b => by
    have hnot : mid a b ∉ a.creases ∪ b.creases := by
      intro h
      rcases Finset.mem_union.mp h with h | h <;>
      · have := depth_le_of_mem h
        simp only [depth] at this
        omega
    simp only [depth, creases, Finset.card_insert_of_notMem hnot]
    have ha := (depth_le_card a).trans
      (Finset.card_le_card (Finset.subset_union_left : a.creases ⊆ a.creases ∪ b.creases))
    have hb := (depth_le_card b).trans
      (Finset.card_le_card (Finset.subset_union_right : b.creases ⊆ a.creases ∪ b.creases))
    omega

end Mark

open Mark

section Normal
variable {K : Type*} [Field K] [CharZero K]

/-- Re-express a level-`a` normal form at a deeper level `b`. -/
theorem lift_level {a b c N : ℕ} (hab : a ≤ b) (y : K) :
    ((c : K) * y + N) / 2 ^ a =
      ((c * 2 ^ (b - a) : ℕ) * y + (N * 2 ^ (b - a) : ℕ)) / 2 ^ b := by
  have hb : (2 : K) ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
  have h2a : (2 : K) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2ba : (2 : K) ^ (b - a) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hb]
  push_cast
  field_simp

theorem lift_bound {a b c N : ℕ} (hab : a ≤ b) (h : c + N ≤ 2 ^ a) :
    c * 2 ^ (b - a) + N * 2 ^ (b - a) ≤ 2 ^ b := by
  rw [← add_mul, ← Nat.pow_sub_mul_pow 2 hab, mul_comm]
  exact Nat.mul_le_mul_left _ h

/-- **Normal form.** A mark of depth `d` is `y ↦ (c·y + N)/2^d` with `c + N ≤ 2^d`. -/
theorem eval_normal : ∀ m : Mark, ∃ c N : ℕ, c + N ≤ 2 ^ m.depth ∧
    ∀ y : K, m.eval y = (c * y + N) / 2 ^ m.depth
  | zero => ⟨0, 0, by simp, fun y => by simp [eval, depth]⟩
  | one => ⟨0, 1, by simp [depth], fun y => by simp [eval, depth]⟩
  | guess => ⟨1, 0, by simp [depth], fun y => by simp [eval, depth]⟩
  | mid a b => by
    obtain ⟨ca, Na, hA, ea⟩ := eval_normal a
    obtain ⟨cb, Nb, hB, eb⟩ := eval_normal b
    set d := max a.depth b.depth
    have ha : a.depth ≤ d := le_max_left _ _
    have hb : b.depth ≤ d := le_max_right _ _
    refine ⟨ca * 2 ^ (d - a.depth) + cb * 2 ^ (d - b.depth),
      Na * 2 ^ (d - a.depth) + Nb * 2 ^ (d - b.depth), ?_, fun y => ?_⟩
    · have h1 := lift_bound ha hA
      have h2 := lift_bound hb hB
      show _ ≤ 2 ^ (d + 1)
      rw [pow_succ]
      omega
    · rw [eval, ea, eb, lift_level ha, lift_level hb]
      simp only [depth, pow_succ]
      push_cast
      field_simp
      ring

/-- **Completeness.** Every `y ↦ (c·y + N)/2^d` with `c + N ≤ 2^d` is a midpoint mark of
depth at most `d`. -/
theorem realize : ∀ (d c N : ℕ), c + N ≤ 2 ^ d →
    ∃ m : Mark, m.depth ≤ d ∧ ∀ y : K, m.eval y = (c * y + N) / 2 ^ d
  | 0, c, N, h => by
    have h' : c + N ≤ 1 := by simpa using h
    rcases (by omega : (c = 0 ∧ N = 0) ∨ (c = 1 ∧ N = 0) ∨ (c = 0 ∧ N = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨zero, le_rfl, fun y => by simp [eval]⟩
    · exact ⟨guess, le_rfl, fun y => by simp [eval]⟩
    · exact ⟨one, le_rfl, fun y => by simp [eval]⟩
  | d + 1, c, N, h => by
    -- split `(c, N)` into two halves that each fit at level `d`
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    set c₁ := min c (2 ^ d)
    set N₁ := min N (2 ^ d - c₁)
    have h₁ : c₁ + N₁ ≤ 2 ^ d := by omega
    have h₂ : (c - c₁) + (N - N₁) ≤ 2 ^ d := by omega
    obtain ⟨m₁, hd₁, e₁⟩ := realize d c₁ N₁ h₁
    obtain ⟨m₂, hd₂, e₂⟩ := realize d (c - c₁) (N - N₁) h₂
    refine ⟨mid m₁ m₂, by simp only [depth]; omega, fun y => ?_⟩
    have hc : ((c₁ : ℕ) : K) + ((c - c₁ : ℕ) : K) = c := by
      rw [← Nat.cast_add]; congr 1; omega
    have hN : ((N₁ : ℕ) : K) + ((N - N₁ : ℕ) : K) = N := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [eval, e₁, e₂, ← hc, ← hN, pow_succ]
    field_simp
    ring

/-- **Characterization.** `y ↦ (c·y + N)/2^d` is constructible by midpoint folds of depth
at most `d` if and only if `c + N ≤ 2^d`. -/
theorem midpoint_iff (d c N : ℕ) :
    (∃ m : Mark, m.depth ≤ d ∧ ∀ y : K, m.eval y = (c * y + N) / 2 ^ d) ↔ c + N ≤ 2 ^ d := by
  refine ⟨fun ⟨m, hd, hm⟩ => ?_, realize d c N⟩
  obtain ⟨c', N', hb, e⟩ := eval_normal (K := K) m
  have h2 : (2 : K) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : ∀ y : K, (c : K) * y + N = (c' * 2 ^ (d - m.depth) : ℕ) * y +
      (N' * 2 ^ (d - m.depth) : ℕ) := by
    intro y
    have := (hm y).symm.trans ((e y).trans (lift_level hd y))
    rwa [div_left_inj₀ h2] at this
  have hN : N = N' * 2 ^ (d - m.depth) := by
    have := key 0
    simp only [mul_zero, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact_mod_cast this
  have hc : c = c' * 2 ^ (d - m.depth) := by
    have := key 1
    rw [hN] at this
    simp only [mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact_mod_cast add_right_cancel this
  rw [hc, hN]
  exact lift_bound hd hb

end Normal

section Rounds
variable {K : Type*} [Field K] [CharZero K]

/-- The binary programs of `BinaryFolds` are midpoint marks with `c = 1`. -/
def ofProgram : List Fold → Mark
  | [] => guess
  | Fold.A :: w => mid zero (ofProgram w)
  | Fold.B :: w => mid one (ofProgram w)

theorem ofProgram_depth : ∀ w : List Fold, (ofProgram w).depth = w.length
  | [] => rfl
  | Fold.A :: w => by simp [ofProgram, depth, ofProgram_depth w]
  | Fold.B :: w => by simp [ofProgram, depth, ofProgram_depth w]

theorem binary_mark : ∀ (w : List Fold) (y : K), (ofProgram w).eval y = run w y
  | [], y => rfl
  | Fold.A :: w, y => by simp [ofProgram, eval, run, Fold.step, Fold.bit, binary_mark w y]
  | Fold.B :: w, y => by
      simp [ofProgram, eval, run, Fold.step, Fold.bit, binary_mark w y]

/-- **Rate/length trade-off.** Every `p/q ∈ [0,1]` with `0 < q < 2^d` is the fixed point of
a depth-`d` midpoint round with contraction `1 − q/2^d`. -/
theorem cycle_complete {p q d : ℕ} (hpq : p ≤ q) (hq : 0 < q) (hqd : q < 2 ^ d) :
    ∃ m : Mark, m.depth ≤ d ∧
      (∀ y : K, m.eval y = (1 - q / 2 ^ d) * y + p / 2 ^ d) ∧
      ∀ (y : K) (n : ℕ), (fun y => m.eval y)^[n] y - p / q =
        (1 - q / 2 ^ d) ^ n * (y - p / q) := by
  obtain ⟨m, hd, hm⟩ := realize (K := K) d (2 ^ d - q) p (by omega)
  have h2 : (2 : K) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  have hform : ∀ y : K, m.eval y = (1 - q / 2 ^ d) * y + p / 2 ^ d := by
    intro y
    rw [hm, Nat.cast_sub hqd.le]
    push_cast
    field_simp
  refine ⟨m, hd, hform, fun y n => ?_⟩
  have hfun : (fun y => m.eval y) = fun y : K => (1 - q / 2 ^ d) * y + p / 2 ^ d :=
    funext hform
  rw [hfun]
  apply iterate_affine
  field_simp
  ring

/-- Fujimoto's fifths round (p. 55): fold `A` onto the guess, fold that crease onto the
guess, then fold `B` onto the result. -/
def fujimotoFifths : Mark := mid one (mid (mid zero guess) guess)

theorem fujimotoFifths_depth : fujimotoFifths.depth = 3 := rfl

theorem fujimotoFifths_eval (y : K) : fujimotoFifths.eval y = (3 * y + 4) / 2 ^ 3 := by
  simp only [fujimotoFifths, eval]; ring

theorem fujimotoFifths_eq_fifthsRound (y : K) : fujimotoFifths.eval y = fifthsRound y := by
  simp only [fujimotoFifths, eval, fifthsRound, foldA, foldB]; ring

end Rounds

/-- **Binary is optimal.** A round of depth `d` whose result depends on the guess
contracts the error by `c/2^d ≥ 1/2^d`; equality holds exactly when `c = 1`. -/
theorem rate_ge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d c : ℕ} (hc : c ≠ 0) :
    (1 : K) / 2 ^ d ≤ c / 2 ^ d ∧ ((1 : K) / 2 ^ d = c / 2 ^ d ↔ c = 1) := by
  have h2 : (0 : K) < 2 ^ d := by positivity
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc) h2.le,
    ?_⟩
  rw [div_left_inj₀ h2.ne']
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; simp [h]


end Fujimoto

end
