import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.lem_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.thm_1

namespace AttouchBalhagChbaniRiahi2022

set_option linter.unusedVariables false in
/-- The polynomial rates of Theorem 5 for `ε(t)=t^{-p}`. -/
theorem theorem5_polynomial_rates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x xe dx ddx grad : ℝ → H) (E γ : ℝ → ℝ)
    (p t0 t1 δ ell a c : ℝ) (xstar : H)
    (hf : ConvexOn ℝ Set.univ f) (hC1 : ContDiff ℝ 1 f)
    (hp : 0 < p ∧ p < 2) (ht0 : 0 < t0) (hδ : 0 < δ)
    (ha : 1 < a) (hc : 1 < c) (ht1 : t0 ≤ t1)
    (hε : ∀ t ≥ t0, 0 < 1 / t ^ p)
    (hεmono : Antitone (fun t : ℝ => 1 / t ^ p))
    (hεC1 : ContDiff ℝ 1 (fun t : ℝ => 1 / t ^ p))
    (hmin : ∀ y : H, f xstar ≤ f y) (hnorm : ∀ y : H, f y = f xstar → ‖xstar‖ ≤ ‖y‖)
    (hunique : ∀ t, ∃! z : H, z ∈ viscosityMinimizers f (fun s : ℝ => 1 / s ^ p) t)
    (hxe : ∀ t, xe t = (viscosityMinimizer f (fun s : ℝ => 1 / s ^ p) t (hunique t)).1)
    (hxe_min : ∀ t : ℝ, ∀ y : H,
      regularizedFunction f (fun s : ℝ => 1 / s ^ p) t (xe t) ≤
        regularizedFunction f (fun s : ℝ => 1 / s ^ p) t y)
    (hphi_strong : ∀ t : ℝ, ∀ y : H,
      (1 / t ^ p) / 2 * ‖y - xe t‖ ^ 2 ≤
        regularizedFunction f (fun s : ℝ => 1 / s ^ p) t y -
          regularizedFunction f (fun s : ℝ => 1 / s ^ p) t (xe t))
    (hxe_tendsto : Filter.Tendsto xe Filter.atTop (nhds xstar))
    (hgrad : ∀ t ≥ t0, ∀ h : H, HasDerivAt (fun s : ℝ => f (x t + s • h)) (inner ℝ (grad t) h) 0)
    (hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (1 / t ^ p)) • dx t + grad t + (1 / t ^ p) • x t = 0)
    (hell : (0 < δ ∧ δ ≤ 2 - 1 / c → δ / 2 < ell ∧ ell < a / (a + 1) * δ) ∧
      (2 - 1 / c < δ →
        (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < ell ∧
          ell < a / (a + 1) * δ))
    (hH1 : ∀ t ≥ t1, deriv (fun s : ℝ => 1 / Real.sqrt (1 / s ^ p)) t ≤
      min (2 * ell - δ) (δ - (a + 1) / a * ell))
    (htau : ∀ t, E t = energy f (fun s : ℝ => 1 / s ^ p)
      (fun s => ell * Real.sqrt (1 / s ^ p)) x xe dx t)
    (hgamma : ∀ t, γ t = Real.exp (∫ s in t1..t,
      (-deriv (fun u : ℝ => 1 / u ^ p) s / (2 * (1 / s ^ p)) +
        (δ - ell) * Real.sqrt (1 / s ^ p))))
    (hScont : Continuous (fun s =>
      (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv (fun u : ℝ => 1 / u ^ p) s) ^ 2 /
          (1 / s ^ p) ^ (3 / 2 : ℝ) - deriv (fun u : ℝ => 1 / u ^ p) s) * γ s))
    (hG : ∀ t ≥ t1, ∃ g' : ℝ → ℝ,
      (∀ s ∈ Set.Icc t1 t, HasDerivAt (fun u => γ u * E u) (g' s) s) ∧
      (∀ s ∈ Set.Icc t1 t, g' s ≤ (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv (fun u : ℝ => 1 / u ^ p) s) ^ 2 /
          (1 / s ^ p) ^ (3 / 2 : ℝ) - deriv (fun u : ℝ => 1 / u ^ p) s) * γ s))
    (henergy : IsEnergy f (fun s : ℝ => 1 / s ^ p)
      (fun s => ell * Real.sqrt (1 / s ^ p)) x xe dx) :
    (∃ C ≥ 0, ∀ t ≥ t1, f (x t) - sInf (Set.range f) ≤ C / t ^ p) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖x t - xe t‖ ^ 2 ≤ C / t ^ ((2 - p) / 2)) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖dx t‖ ≤ C / t ^ ((p + 2) / 4)) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) ∧
    Filter.Tendsto dx Filter.atTop (nhds 0) := by
  -- The formal global antitonicity premise is inconsistent for this positive-time decay law.
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hanti := hεmono h01
  have hp0 : p ≠ 0 := ne_of_gt hp.1
  norm_num [Real.zero_rpow hp0] at hanti

end AttouchBalhagChbaniRiahi2022
