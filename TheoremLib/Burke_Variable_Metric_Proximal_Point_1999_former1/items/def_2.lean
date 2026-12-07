import Mathlib.Analysis.InnerProductSpace.PiL2

namespace BurkeQian

/-- Definition 1 on Euclidean ℝ^N, representing the derivative matrix by its linear map. -/
structure SetValuedDifferentiableAt {N : ℕ}
    (Psi : EuclideanSpace ℝ (Fin N) → Set (EuclideanSpace ℝ (Fin N)))
    (wbar zbar : EuclideanSpace ℝ (Fin N))
    (J : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) : Prop where
  value_singleton : Psi wbar = {zbar}
  first_order : ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
    ∀ w, ‖w - wbar‖ ≤ delta → (Psi w).Nonempty ∧
      ∀ z ∈ Psi w, ‖z - zbar - J (w - wbar)‖ ≤ eps * ‖w - wbar‖

/-- The quadratic-growth condition (4), with the derivative supplied by Definition 1. -/
structure HasSetValuedQuadraticGrowthAt {N : ℕ}
    (Psi : EuclideanSpace ℝ (Fin N) → Set (EuclideanSpace ℝ (Fin N)))
    (wbar zbar : EuclideanSpace ℝ (Fin N))
    (J : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) where
  differentiable : SetValuedDifferentiableAt Psi wbar zbar J
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  radius : ℝ
  radius_pos : 0 < radius
  quadratic_bound : ∀ w, ‖w - wbar‖ ≤ radius → (Psi w).Nonempty ∧ ∀ z ∈ Psi w,
    ‖z - zbar - J (w - wbar)‖ ≤ constant * ‖w - wbar‖ ^ 2

end BurkeQian
