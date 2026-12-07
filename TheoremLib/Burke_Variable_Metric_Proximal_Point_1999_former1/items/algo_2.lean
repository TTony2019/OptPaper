import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1

namespace BurkeQian

/-- The rank-one outer product of two finite-dimensional real vectors. -/
def outer {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => u i * v j

/-- The BFGS inverse-Hessian update used in Section 3.3. -/
noncomputable def bfgsUpdate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (d s : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if 0 < dotProduct d s then
    let r := s - Matrix.mulVec H d
    H + (1 / dotProduct d s) • (outer r s + outer s r) -
      ((dotProduct r d) / (dotProduct d s) ^ 2) • outer s s
  else H

/-- Coordinate vectors measured using the canonical Euclidean-space norm. -/
noncomputable def bfgsCoordinateNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

/-- BFGS updating and its Euclidean metric reset test, for the same proximal run
and exact residuals used to define the acceptance parameter. This specifies
admissible run data and does not assert existence of such a run. -/
structure BFGSUpdating {n : ℕ} where
  T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  run : VariableMetricProximalPoint T
  zbar : EuclideanSpace ℝ (Fin n)
  isSolution : 0 ∈ T zbar
  z : ℕ → Fin n → ℝ
  w : ℕ → Fin n → ℝ
  H : ℕ → Matrix (Fin n) (Fin n) ℝ
  z_eq : ∀ k i, z k i = run.z k i
  w_eq : ∀ k i, w k i = run.w k i
  H_eq : ∀ k (v : EuclideanSpace ℝ (Fin n)) i,
    run.H k v i = Matrix.mulVec (H k) (fun j => v j) i
  Hhat : ℕ → Matrix (Fin n) (Fin n) ℝ
  xi : ℕ → ℝ
  gammaTilde : ℕ → ℝ
  gamma : ℕ → ℝ
  gamma_eq : ∀ k, gamma k = acceptanceParameter (run.d k) (run.z k) zbar
  initial : H 0 = 1 ∧ Hhat 0 = 1
  d : ℕ → Fin n → ℝ
  s : ℕ → Fin n → ℝ
  d_eq : ∀ k, d k = w k - w (k + 1)
  s_eq : ∀ k, s k = z (k + 1) - z k
  update : ∀ k, Hhat (k + 1) = bfgsUpdate (Hhat k) (d k) (s k)
  estimate : ∀ k, 0 ≤ gammaTilde (k + 1) ∧ gammaTilde (k + 1) ≤ gamma (k + 1)
  xi_initial : 0 ≤ xi 0 ∧ xi 0 < 1
  xi_range : ∀ k, 0.95 ≤ xi (k + 1) ∧ xi (k + 1) < 1
  reset_rule : ∀ k, H (k + 1) =
    if bfgsCoordinateNorm (Matrix.mulVec (1 - Hhat (k + 1)) (w (k + 1))) >
      xi (k + 1) * gammaTilde (k + 1) * bfgsCoordinateNorm (w (k + 1))
    then 1 else Hhat (k + 1)

end BurkeQian
