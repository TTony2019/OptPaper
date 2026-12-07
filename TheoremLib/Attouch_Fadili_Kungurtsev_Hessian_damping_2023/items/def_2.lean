import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1

open ERealFunction

namespace AttouchFadiliKungurtsevHessianDamping2023

/-- A strong trajectory of `z' + ∂g(z) + D(t,z) ∋ 0`, represented with a chosen derivative. -/
def IsStrongSolutionTrajectory {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H → EReal) (D : ℝ → H → H) (z dz : ℝ → H) (t₀ T : ℝ) : Prop :=
  IsGamma0 g ∧ t₀ ≤ T ∧ ContinuousOn z (Set.Icc t₀ T) ∧
  (∀ a b, t₀ < a → b ≤ T → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
  ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
    HasDerivWithinAt z (dz t) (Set.Icc t₀ T) t ∧ z t ∈ convexSubdifferentialDomain g ∧
    -dz t - D t (z t) ∈ subdifferential g (z t)

/-- A global strong solution is a strong solution on every finite interval after `t₀`. -/
def IsGlobalStrongSolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H → EReal) (D : ℝ → H → H) (z dz : ℝ → H) (t₀ : ℝ) : Prop :=
  ∀ T, t₀ < T → IsStrongSolutionTrajectory g D z dz t₀ T

end AttouchFadiliKungurtsevHessianDamping2023
