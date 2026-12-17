import FujimotoOrigami.ContextCertificate
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Kernel controls for the ladder instances in
`research/context-certificate/instances/` (one model, steps 2^-f).
The accept check holds at f = 3 and fails at f = 0, 1, 2; the f = 0 witness
replays to a flip; and the error-decay counterexample from the charter keeps two
faithful trajectories apart forever even though the affine part contracts. -/

open Fujimoto.ContextCertificate Matrix

namespace ContextCertificateControls

def A : Matrix (Fin 2) (Fin 2) ℚ := !![((-1 : ℚ) / 4), ((1 : ℚ) / 8); ((7 : ℚ) / 8), (1 : ℚ)]
def W : Matrix (Fin 3) (Fin 2) ℚ := !![(-1 : ℚ), ((7 : ℚ) / 4); ((1 : ℚ) / 2), ((3 : ℚ) / 2); ((-1 : ℚ) / 4), ((5 : ℚ) / 4)]
def u : Fin 3 → ℚ := ![((-5 : ℚ) / 4), (0 : ℚ), ((7 : ℚ) / 4)]
def h0 : Fin 2 → ℚ := ![(0 : ℚ), (0 : ℚ)]
def b : ℕ → Fin 2 → ℚ := fun t => if t = 0 then ![((-23 : ℚ) / 16), ((103 : ℚ) / 16)] else if t = 1 then ![((-3 : ℚ) / 8), ((-21 : ℚ) / 8)] else ![((-13 : ℚ) / 8), ((-3 : ℚ) / 8)]
def step (f : ℕ) : ℕ → ℚ := fun _ => 1 / 2 ^ f

example : check A b (step 3) W u h0 3 2 = true := by decide +kernel
example : check A b (step 2) W u h0 3 2 = false := by decide +kernel
example : check A b (step 1) W u h0 3 2 = false := by decide +kernel
example : check A b (step 0) W u h0 3 2 = false := by decide +kernel

def flip : ℕ → Fin 2 → Bool :=
  fun t => if t = 0 then ![true, true] else if t = 1 then ![true, true] else ![false, true]

example : W 2 ⬝ᵥ replay A b (step 0) flip h0 3 + u 2 ≤ W 0 ⬝ᵥ replay A b (step 0) flip h0 3 + u 0 := by
  decide +kernel

/-- x ↦ R(x/2 + 1/4) on ℤ: contraction 1/2, yet 0 and 1 are both faithful fixed points. -/
def half : Matrix (Fin 1) (Fin 1) ℚ := !![(1 : ℚ) / 2]
def quarter : ℕ → Fin 1 → ℚ := fun _ => ![(1 : ℚ) / 4]

example : replay half quarter (fun _ => 1) (fun _ _ => false) ![0] 8 = ![0] := by decide +kernel
example : replay half quarter (fun _ => 1) (fun _ _ => true) ![1] 8 = ![1] := by decide +kernel

end ContextCertificateControls
