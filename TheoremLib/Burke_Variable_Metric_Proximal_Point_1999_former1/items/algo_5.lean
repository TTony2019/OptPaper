import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_3

namespace BurkeQian

/-- The nonnegative orthant. -/
def nonnegativeOrthant {m : ℕ} : Set (Fin m → ℝ) := {y | ∀ i, 0 ≤ y i}

/-- The multiplier iteration in equation (22), after choosing the primal point,
residual, and metric. -/
def vdaStep {m : ℕ} (y u : Fin m → ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → ℝ :=
  y + Matrix.mulVec H u

/-- A restricted VDA specification, equations (20)--(22), with finite additive
subproblem tolerances and certification by a Broyden proximal run for `T`.
This specifies admissible data and does not assert existence or convergence;
the operator is supplied explicitly, without identifying it with a dual operator. -/
structure VDAAlgorithm {n m : ℕ} (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (f : Fin m → (Fin n → ℝ) → ℝ)
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m))) where
  x : ℕ → Fin n → ℝ
  y : ℕ → Fin m → ℝ
  u : ℕ → Fin m → ℝ
  c : ℕ → ℝ
  H : ℕ → Matrix (Fin m) (Fin m) ℝ
  tolerance : ℕ → ℝ
  tolerance_nonnegative : ∀ k, 0 ≤ tolerance k
  y0_nonnegative : y 0 ∈ nonnegativeOrthant
  c_ge_one : ∀ k, 1 ≤ c k
  subproblem : ∀ k q, augmentedLagrangian C f0 f (x (k + 1)) (y k) (c k)
    (by linarith [c_ge_one k]) ≤ augmentedLagrangian C f0 f q (y k) (c k)
    (by linarith [c_ge_one k]) + (tolerance k : EReal)
  residual : ∀ k i, u k i = max (-(y k i)) (c k * f i (x (k + 1)))
  initial_matrix : H 0 = 1
  /-- The metric is determined by the Section 3.3 non-symmetric procedure,
      including its acceptance test and possible reset to the identity. -/
  broyden_updating : BroydenUpdating T
  updating_iterates :
    (∀ k, WithLp.ofLp (broyden_updating.run.z k) = y k) ∧
    (∀ k, WithLp.ofLp (broyden_updating.run.w k) = u k)
  updating_metrics : broyden_updating.H = H
  updating_penalties : broyden_updating.run.c = c
  updating_differences : broyden_updating.d = fun k => u k - u (k + 1)
  updating_displacements : broyden_updating.s = fun k => y (k + 1) - y k
  step : ∀ k, y (k + 1) = vdaStep (y k) (u k) (H k)

end BurkeQian
