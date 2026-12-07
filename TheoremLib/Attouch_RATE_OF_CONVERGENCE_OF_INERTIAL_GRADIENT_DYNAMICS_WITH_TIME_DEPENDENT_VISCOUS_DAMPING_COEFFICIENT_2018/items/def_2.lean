import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1

/-- The global energy `W` on `[t₀, ∞)`: attained potential gap plus kinetic
energy. The velocity is the derivative of `x` within that interval, including
the right derivative at `t₀`. -/
noncomputable def globalEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v : ℝ → H)
    (_hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (t : ℝ) (_ht : t₀ ≤ t) : ℝ :=
  Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v t‖ ^ 2
