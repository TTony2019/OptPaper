import Mathlib

open Filter MeasureTheory Set
open scoped Topology

namespace OsherSethian1988

/-- The piecewise-constant initial datum for a scalar Riemann problem. -/
noncomputable def scalarRiemannInitialData (xStar uL uR x : ℝ) : ℝ :=
  if x ≤ xStar then uL else uR

/--
The Riemann problem at `xStar` for the scalar conservation law
`u_t + (H(u))_x = 0`.

The weak conservation identity and the Kružkov entropy inequalities make the
phrase "entropy solution" explicit.  Test functions are continuously
differentiable, compactly supported in the open upper half-plane, and are
nonnegative for the entropy inequality.  The last field records the
right-time trace at the interface, whose image under `H` is the interface
flux.
-/
structure ScalarConservationRiemannProblem
    (H : ℝ → ℝ) (xStar uL uR : ℝ) where
  /-- The entropy solution, as a function of space and time. -/
  solution : ℝ → ℝ → ℝ
  /-- Local integrability needed for the weak formulation. -/
  solution_locally_integrable :
    LocallyIntegrable (fun z : ℝ × ℝ => solution z.1 z.2) volume
  /-- The flux along the solution is also locally integrable. -/
  flux_locally_integrable :
    LocallyIntegrable (fun z : ℝ × ℝ => H (solution z.1 z.2)) volume
  /-- The piecewise-constant Riemann initial data. -/
  initial_data : ∀ x : ℝ,
    solution x 0 = scalarRiemannInitialData xStar uL uR x
  /-- The positive-time solution attains the Riemann datum as a local `L¹`
  trace.  This is the initial condition relevant to the weak entropy solution;
  merely assigning values on the time-zero slice would not constrain it. -/
  initial_trace : ∀ a b : ℝ, a < b →
    Tendsto
      (fun t : ℝ => ∫ x in Icc a b,
        |solution x t - scalarRiemannInitialData xStar uL uR x|)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)
  /-- Distributional form of `u_t + (H(u))_x = 0` for test functions supported
  at positive times. -/
  weak_conservation : ∀ φ : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 φ →
    HasCompactSupport φ →
    (∀ z, φ z ≠ 0 → 0 < z.2) →
    (∫ t : ℝ, ∫ x : ℝ,
      (solution x t * deriv (fun s : ℝ => φ (x, s)) t +
        H (solution x t) * deriv (fun y : ℝ => φ (y, t)) x)) = 0
  /-- Kružkov's entropy inequalities for every constant state `k`. -/
  entropy_inequality : ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ),
    ContDiff ℝ 1 φ →
    HasCompactSupport φ →
    (∀ z, φ z ≠ 0 → 0 < z.2) →
    (∀ z, 0 ≤ φ z) →
    0 ≤ ∫ t : ℝ, ∫ x : ℝ,
      (|solution x t - k| * deriv (fun s : ℝ => φ (x, s)) t +
        (solution x t - k).sign * (H (solution x t) - H k) *
          deriv (fun y : ℝ => φ (y, t)) x)
  /-- The right-time trace `u(xStar, 0+)`. -/
  interfaceState : ℝ
  interface_trace : Tendsto (fun t : ℝ => solution xStar t)
    (nhdsWithin 0 (Ioi 0)) (𝓝 interfaceState)

/-- The flux supplied at the interface by the entropy solution. -/
def ScalarConservationRiemannProblem.interfaceFlux
    {H : ℝ → ℝ} {xStar uL uR : ℝ}
    (problem : ScalarConservationRiemannProblem H xStar uL uR) : ℝ :=
  H problem.interfaceState

end OsherSethian1988
