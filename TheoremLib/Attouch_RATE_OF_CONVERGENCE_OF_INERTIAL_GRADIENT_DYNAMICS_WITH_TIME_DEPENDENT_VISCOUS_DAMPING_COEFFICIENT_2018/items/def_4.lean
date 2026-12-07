import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import Mathlib

/-- A restricted finite-tail version of the paper's `Γ`, at finite times `t ≥ t₀`.
The added interval-integrability and reciprocal-tail-integrability hypotheses
are explicit well-definedness conditions, not verified standing paper assumptions.
The exponential representative in the integral agrees with
`dampingIntegratingFactor t₀ γ s hs` for `hs : t₀ ≤ s`. -/
noncomputable def dampingTailFactor (t₀ : ℝ) (γ : ℝ → ℝ)
    (_hγ : ∀ u : ℝ, t₀ ≤ u → IntervalIntegrable γ MeasureTheory.volume t₀ u)
    (_htail : MeasureTheory.IntegrableOn
      (fun s : ℝ => (Real.exp (∫ u in t₀..s, γ u))⁻¹) (Set.Ici t₀))
    (t : Set.Ici t₀) : NNReal :=
  ⟨(∫ s in Set.Ici (t : ℝ), (Real.exp (∫ u in t₀..s, γ u))⁻¹) *
      dampingIntegratingFactor t₀ γ (t : ℝ) t.property, by
    have _hfinite : MeasureTheory.IntegrableOn
        (fun s : ℝ => (Real.exp (∫ u in t₀..s, γ u))⁻¹) (Set.Ici (t : ℝ)) :=
      _htail.mono_set (by
        intro s hs
        change t₀ ≤ s
        exact le_trans t.property hs)
    apply mul_nonneg
    · exact MeasureTheory.integral_nonneg (fun s => inv_nonneg.mpr (Real.exp_pos _).le)
    · exact (Real.exp_pos _).le⟩
