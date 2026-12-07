import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_3

namespace BurkeQian

/-- Concatenation of primal and dual vectors into the product-space vector. -/
def productVector {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.addCases x y

/-- The matrix iteration in equation (25), after the directions and metric are chosen. -/
noncomputable def vpmIterationStep {n m : ℕ}
    (x v : Fin n → ℝ) (y u : Fin m → ℝ)
    (H : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) : Fin (n + m) → ℝ :=
  productVector x y + Matrix.mulVec H (productVector v u)

/-- A restricted VPM specification, equations (23)--(25), with a finite
function-value tolerance and compatible Euclidean proximal/Broyden run.
The run compatibility is supplied data, not a consequence of the subproblem. -/
structure VPMAlgorithm {n m : ℕ} (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (f : Fin m → (Fin n → ℝ) → ℝ)
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin (n + m)))
      (EuclideanSpace ℝ (Fin (n + m)))) where
  x : ℕ → Fin n → ℝ
  y : ℕ → Fin m → ℝ
  u : ℕ → Fin m → ℝ
  v : ℕ → Fin n → ℝ
  c : ℕ → ℝ
  H : ℕ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ
  tolerance : ℕ → EReal
  y0_nonnegative : ∀ i, 0 ≤ y 0 i
  c_ge_one : ∀ k, 1 ≤ c k
  /-- Explicit finite function-value error convention for equation (23).
      This is a documented variant; the printed approximation sign does not
      specify this particular error criterion. -/
  tolerance_nonneg : ∀ k, 0 ≤ tolerance k
  tolerance_finite : ∀ k, tolerance k < ⊤
  subproblem : ∀ k q,
    augmentedLagrangian C f0 f (x k + v k) (y k) (c k)
      (by linarith [c_ge_one k]) + ((dotProduct (v k) (v k) / 2 : ℝ) : EReal) ≤
    augmentedLagrangian C f0 f (x k + q) (y k) (c k)
      (by linarith [c_ge_one k]) + ((dotProduct q q / 2 : ℝ) : EReal) + tolerance k
  residual : ∀ k i, u k i = max (-(y k i)) (c k * f i (x k + v k))
  initial_matrix : H 0 = 1
  /-- The metric is determined by the Section 3.3 non-symmetric procedure,
      including its acceptance test and possible reset to the identity. -/
  broyden_updating : BroydenUpdating T
  updating_iterates : (∀ k, WithLp.ofLp (broyden_updating.run.z k) =
      productVector (x k) (y k)) ∧
    (∀ k, WithLp.ofLp (broyden_updating.run.w k) = productVector (v k) (u k))
  updating_metrics : broyden_updating.H = H
  updating_penalties : broyden_updating.run.c = c
  updating_d : ∀ k, broyden_updating.d k =
    productVector (v k - v (k + 1)) (u k - u (k + 1))
  updating_s : ∀ k, broyden_updating.s k =
    productVector (x (k + 1) - x k) (y (k + 1) - y k)
  step : ∀ k, productVector (x (k + 1)) (y (k + 1)) =
    productVector (x k) (y k) + Matrix.mulVec (H k) (productVector (v k) (u k))

end BurkeQian
