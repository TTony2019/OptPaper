import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_4

namespace AttouchChbaniRiahi2019

open Filter

/-- The rate in Corollary 1 with unit time scale and the damping product bound. -/
theorem corollary_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hγnonneg : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - (fun _ : ℝ => (1 : ℝ)) t • gradΦ (x t))
        (Set.Ici t0) t)
    (hH1 : ∀ t ≥ t0, γ t * Gamma t0 γ t ≤ 3 / 2) :
    ∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / Gamma t0 γ t ^ 2 := by
  have hβpos : ∀ t ≥ t0, 0 < (fun _ : ℝ => (1 : ℝ)) t := by
    intro t ht
    norm_num
  have hβdiff : ∀ t ≥ t0,
      DifferentiableWithinAt ℝ (fun _ : ℝ => (1 : ℝ)) (Set.Ici t0) t :=
    fun t _ => (hasDerivAt_const t (1 : ℝ)).differentiableAt.differentiableWithinAt
  have hHG : HGammaBetaOn t0 γ (fun _ : ℝ => (1 : ℝ)) := by
    intro t ht
    simp only [derivWithin_fun_const, Pi.zero_apply, mul_zero, one_mul]
    nlinarith only [hH1 t ht]
  have hgeneral := theorem_2_1_on t0 γ (fun _ : ℝ => (1 : ℝ)) Φ gradΦ m x v
    hconvex hC1 hmin hγcont continuous_const.continuousOn hγnonneg hβpos hH0 hgrad
    hβdiff hxdiff hvdiff hHG
  simpa using hgeneral.1

end AttouchChbaniRiahi2019
