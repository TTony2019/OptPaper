import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_1

/-- The forward-backward residual operator `T_s`. -/
noncomputable def forwardBackwardResidual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (s : ℝ) (hs : 0 < s)
    (prox : H → H)
    (_hprox : ∀ u, prox u ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs u)
    (y : H) : H :=
  s⁻¹ • (y - prox (y - s • A.grad y))
