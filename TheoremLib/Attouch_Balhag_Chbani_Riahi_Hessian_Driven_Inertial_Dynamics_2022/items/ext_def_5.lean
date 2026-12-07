import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3
namespace AttouchBalhagChbaniRiahi2022
/-- The polynomially scaled equation (48). -/
def IsModel48 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c₀ q α : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  let I := Set.Ici t₀
  let v := derivWithin x I
  0 < t₀ ∧ 0 < c₀ ∧ 0 ≤ q ∧ 0 < α ∧ ContDiffOn ℝ 2 x I ∧
    ∀ t ∈ I, DifferentiableAt ℝ f (x t) ∧
      derivWithin v I t + (α / t) • v t + (c₀ * t ^ q) • gradient f (x t) = 0

/-- The integrating factor for the damping in equation (48). -/
theorem pGamma_model48 (t₀ t α : ℝ) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    pGamma t₀ (fun s => α / s) t = (t / t₀) ^ α := by
  have htpos := ht₀.trans_le ht
  have hint : (∫ s in t₀..t, α / s) = α * Real.log (t / t₀) := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos ht₀ htpos]
  unfold pGamma
  rw [hint]
  rw [Real.rpow_def_of_pos (div_pos htpos ht₀), mul_comm]
end AttouchBalhagChbaniRiahi2022
