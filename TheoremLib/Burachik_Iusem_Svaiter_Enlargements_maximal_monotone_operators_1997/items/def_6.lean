import Mathlib
import Foundation.Differentiation.Gateaux

open Filter Topology

noncomputable section

/-- The distance formula for finite `x` and `y`, with `y` in the differentiable
interior of the effective domain. The real representative agrees with `g`
throughout a neighborhood of such a `y`. -/
def bregmanDistance {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let realValue := fun z ↦ (g z).untopD 0
  realValue x - realValue y - inner ℝ (gradient realValue y) (x - y)

/-- The five axioms B1--B5 defining a Bregman function, bundled with its zone. -/
structure IsBregmanFunction {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ) : Prop where
  closed : IsClosed C
  convex : Convex ℝ C
  zone_eq_interior : C0 = interior C
  effective_domain_contains : C ⊆ {x | g x ≠ ⊤}
  convex_on_domain : Convex ℝ
    {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ (p.2 : WithTop ℝ)}
  continuouslyDifferentiable_on : ContDiffOn ℝ 1 (fun x ↦ (g x).untopD 0) C0
  strictConvex_on : StrictConvexOn ℝ C (fun x ↦ (g x).untopD 0)
  continuous_on : ContinuousOn (fun x ↦ (g x).untopD 0) C
  bounded_level_sets : ∀ x ∈ C, ∀ δ : ℝ,
    Bornology.IsBounded {y | y ∈ C0 ∧ bregmanDistance g x y ≤ δ}
  convergence_to_zero : ∀ y : ℕ → EuclideanSpace ℝ (Fin n), ∀ ystar,
    (∀ k, y k ∈ C0) → Tendsto y atTop (𝓝 ystar) →
      Tendsto (fun k ↦ bregmanDistance g ystar (y k)) atTop (𝓝 0)
  vanishing_distance : ∀ x y : ℕ → EuclideanSpace ℝ (Fin n), ∀ ystar,
    (∀ k, x k ∈ C) → (∀ k, y k ∈ C0) → Bornology.IsBounded (Set.range x) →
    Tendsto y atTop (𝓝 ystar) →
    Tendsto (fun k ↦ bregmanDistance g (x k) (y k)) atTop (𝓝 0) →
    Tendsto x atTop (𝓝 ystar)

end
