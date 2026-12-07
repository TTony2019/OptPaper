import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import Mathlib

/-- `θ`-power convexity, for a function with an attained minimum. -/
noncomputable def IsPowerConvex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : H → ℝ) (θ : ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) : Prop :=
  0 < θ ∧ Set.Nonempty (argminSet Φ hmin) ∧
    ConvexOn ℝ Set.univ (fun z => Real.rpow (Φ z - minimumValue Φ hmin) θ)
