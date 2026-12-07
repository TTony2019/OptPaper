import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import Mathlib

/-- A classical `C²` trajectory satisfying `(IGS)_γ` on `[t₀, ∞)`.
The witnesses `v` and `a` give successive derivatives within this domain,
including right derivatives at `t₀`, through `InertialGradientSystem`.
Values outside the time domain are unrestricted. -/
def IsClassicalIGSSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H)
    (x : ℝ → H) : Prop :=
  ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
    ∃ v a : ℝ → H, InertialGradientSystem t₀ γ Φ gradΦ x v a
