import Mathlib
import Foundation.Projection.BestApproximation

open scoped InnerProductSpace

/-- Every point of Euclidean space has a unique best approximation in a nonempty
closed convex set. -/
theorem euclidean_isChebyshev {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) : IsChebyshev K :=
  isChebyshev_of_nonempty_isClosed_convex hK hc hv

/-- The Euclidean projection is characterized by the variational inequality. -/
theorem eq_euclidean_projection_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = projectionPoint K (euclidean_isChebyshev hK hc hv) x ↔
      p ∈ K ∧ ∀ z ∈ K, ⟪x - p, z - p⟫_ℝ ≤ 0 := by
  rw [eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    hK hc hv]
  simp only [real_inner_comm]
