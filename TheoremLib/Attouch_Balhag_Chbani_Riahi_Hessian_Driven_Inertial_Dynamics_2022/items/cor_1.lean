import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_9
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
namespace AttouchBalhagChbaniRiahi2022
/-- Corollary 3, the linear convergence case `q=1`. -/
theorem corollary_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α μ : ℝ) (f : H → ℝ) (x : ℝ → H)
    (ht₀ : 0 < t₀) (hμ : 0 ≤ μ) (hα : 0 < α) (h : α ≤ μ)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H) (hz : z ∈ Optimization.argminSet f)
    (hx : IsClassicalIGSSolution t₀ f x (fun _ => α) (fun _ => 0)
      (fun t => Real.exp (μ * t))) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => Real.exp (-((2 * α + μ) / 3) * t)) := by
  have h54 := theorem_5_4 t₀ α μ 1 f x ht₀ hμ le_rfl hα
    (by simpa only [mul_one] using h) hf z hz
    (by simpa only [sub_self, Real.rpow_zero, div_one, Real.rpow_one] using hx)
  simpa only [mul_one, Real.rpow_one] using h54
end AttouchBalhagChbaniRiahi2022
