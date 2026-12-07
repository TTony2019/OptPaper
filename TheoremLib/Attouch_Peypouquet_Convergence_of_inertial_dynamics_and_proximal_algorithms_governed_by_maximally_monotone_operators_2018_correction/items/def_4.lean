import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_1

/-! Equation (82): quadratic growth with the paper's distance notation. -/
def HasQuadraticGrowth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : SetValuedOperator H H) : Prop :=
  A.IsMaximalMonotone ∧ ∃ hS : (zeroSet A).Nonempty, ∃ nu : ℝ, 0 < nu ∧
    ∀ ⦃x xstar z : H⦄, xstar ∈ A x → z ∈ zeroSet A →
      nu * (distanceFromSet x (zeroSet A) hS) ^ 2 ≤ inner ℝ xstar (x - z)
