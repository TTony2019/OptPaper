import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bornology.Basic

/-!
# Planar moving-curve setting

The assumptions used in Section II: a smooth simple closed planar curve is
parametrized with its interior to the left, and evolves normally with a speed
which depends on its curvature.
-/

namespace OsherSethian1988

/-- The planar moving-curve setting of Section II.

`X s t` parametrizes the curve `γ t` for `0 ≤ s ≤ period` and `0 ≤ t`.
The explicitly recorded tangent and velocity fields make the geometric
curvature and normal-velocity laws part of the assumption, rather than merely
names for otherwise unconstrained functions. -/
structure PlanarMovingCurveSetting where
  /-- The upper endpoint `S` of the curve parameter interval. -/
  period : ℝ
  period_pos : 0 < period
  /-- The one-parameter family of planar curves. -/
  γ : ℝ → Set (EuclideanSpace ℝ (Fin 2))
  /-- A position-vector parametrization `X(s,t)`. -/
  X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The interior enclosed by the curve at time `t`. -/
  interior : ℝ → Set (EuclideanSpace ℝ (Fin 2))
  /-- Tangent, left normal, velocity, and curvature fields along `X`. -/
  tangent : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  normal : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  velocity : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  curvature : ℝ → ℝ → ℝ
  /-- The scalar speed as a function of curvature. -/
  speed : ℝ → ℝ
  parametrizes :
    ∀ t, 0 ≤ t → γ t = (X · t) '' Set.Icc 0 period
  closed :
    ∀ t, 0 ≤ t → X 0 t = X period t
  /-- Use periodic representatives of the closed parametrizations. -/
  periodic :
    ∀ t, 0 ≤ t → Function.Periodic (X · t) period
  /-- Global smoothness of the initial periodic representative includes
  smoothness at the identified endpoints of the parameter interval. -/
  initial_smooth :
    ContDiff ℝ ⊤ (X · 0)
  initial_simple :
    Set.InjOn (X · 0) (Set.Ico 0 period)
  tangent_derivative :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      HasDerivWithinAt (X · t) (tangent s t) (Set.Icc 0 period) s
  regular :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t → tangent s t ≠ 0
  /-- Fix the signed-curvature convention by choosing the left unit normal. -/
  normal_is_left_unit :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      normal s t =
        (‖tangent s t‖)⁻¹ • !₂[-(tangent s t) 1, (tangent s t) 0]
  /-- `curvature` is the geometric curvature: the derivative of the unit
  tangent is curvature times arclength speed times the left unit normal. -/
  curvature_derivative :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      HasDerivWithinAt
        (fun r => (‖tangent r t‖)⁻¹ • tangent r t)
        ((curvature s t * ‖tangent s t‖) • normal s t)
        (Set.Icc 0 period) s
  velocity_derivative :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      HasDerivWithinAt (X s) (velocity s t) (Set.Ici 0) t
  /-- The evolution is normal motion with speed `speed (curvature s t)`. -/
  evolves_by_curvature_speed :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      velocity s t = speed (curvature s t) • normal s t
  /-- The enclosed region consists of the bounded complementary components.
  Explicit exclusion of the curve matters: `connectedComponentIn` is empty
  outside its defining set, and the empty set is bounded. -/
  interior_is_enclosed :
    ∀ t, 0 ≤ t → interior t =
      {p | p ∉ γ t ∧ Bornology.IsBounded (connectedComponentIn (γ t)ᶜ p)}
  boundary_is_curve :
    ∀ t, 0 ≤ t → frontier (interior t) = γ t
  /-- The parametrization is oriented so that its enclosed interior lies
  locally to the left as `s` increases. -/
  interior_on_left :
    ∀ s t, s ∈ Set.Icc 0 period → 0 ≤ t →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → δ < ε →
          X s t + δ • normal s t ∈ interior t

end OsherSethian1988
