import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3
namespace AttouchBalhagChbaniRiahi2022
/-- The expression `c₀ p_γ^(3p₀)`. Its use as the model coefficient in
equation (43) requires interval integrability of `γ` from `t₀` to `t`. -/
noncomputable def modelCoefficient (t₀ c₀ p₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₀ * (pGamma t₀ γ t) ^ (3 * p₀)

/-- The exponential coefficient formula on the domain of equation (43). -/
theorem modelCoefficient_eq_exp (t₀ c₀ p₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ)
    (_hp₀ : 0 ≤ p₀) (_ht : t₀ ≤ t) (_hγ : IntervalIntegrable γ MeasureTheory.volume t₀ t) :
    modelCoefficient t₀ c₀ p₀ γ t = c₀ * Real.exp (3 * p₀ * ∫ s in t₀..t, γ s) := by
  unfold modelCoefficient pGamma
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (∫ s in t₀..t, γ s)]

/-- Equation (43) for the classical gradient of the objective. -/
def IsModel43 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c₀ p₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) : Prop :=
  let I := Set.Ici t₀
  let v := derivWithin x I
  0 ≤ p₀ ∧ ContDiffOn ℝ 2 x I ∧
    ∀ t ∈ I, IntervalIntegrable γ MeasureTheory.volume t₀ t ∧
      DifferentiableAt ℝ f (x t) ∧
      derivWithin v I t + γ t • v t +
        modelCoefficient t₀ c₀ p₀ γ t • gradient f (x t) = 0
end AttouchBalhagChbaniRiahi2022
