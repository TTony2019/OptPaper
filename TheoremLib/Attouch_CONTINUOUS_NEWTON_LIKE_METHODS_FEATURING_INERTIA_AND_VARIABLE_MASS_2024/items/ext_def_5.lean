import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_4

namespace AttouchContinuousNewton

/-- Assumption 5: integrability of the first three derivatives and the
additional square-over-mass condition. -/
structure Assumption5 (α ε : ℝ → ℝ) : Prop where
  epsilon_deriv_integrable : MeasureTheory.IntegrableOn (deriv ε) (Set.Ici 0)
  epsilon_second_deriv_integrable : MeasureTheory.IntegrableOn (deriv (deriv ε)) (Set.Ici 0)
  epsilon_third_deriv_integrable : MeasureTheory.IntegrableOn (deriv (deriv (deriv ε))) (Set.Ici 0)
  alpha_deriv_integrable : MeasureTheory.IntegrableOn (deriv α) (Set.Ici 0)
  alpha_second_deriv_integrable : MeasureTheory.IntegrableOn (deriv (deriv α)) (Set.Ici 0)
  alpha_third_deriv_integrable : MeasureTheory.IntegrableOn (deriv (deriv (deriv α))) (Set.Ici 0)
  epsilon_tends_to_zero : Filter.Tendsto ε Filter.atTop (nhds 0)
  square_deriv_over_epsilon_integrable :
    MeasureTheory.IntegrableOn (fun t => (deriv ε t)^2 / ε t) (Set.Ici 0)

end AttouchContinuousNewton
