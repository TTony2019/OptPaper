import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.thm_2

namespace AttouchBalhagChbaniRiahi2022

/-- Corollary 1, obtained from Theorem 5 with `p = 2/3`. -/
theorem corollary1_rates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x xe dx ddx grad : ℝ → H) (E γ : ℝ → ℝ)
    (t0 t1 δ ell a c : ℝ) (xstar : H)
    (hf : ConvexOn ℝ Set.univ f) (hC1 : ContDiff ℝ 1 f)
    (ht0 : 0 < t0) (hδ : 0 < δ) (ha : 1 < a) (hc : 1 < c) (ht1 : t0 ≤ t1)
    (hε : ∀ t ≥ t0, 0 < 1 / t ^ (2 / 3 : ℝ))
    (hεmono : Antitone (fun t : ℝ => 1 / t ^ (2 / 3 : ℝ)))
    (hεC1 : ContDiff ℝ 1 (fun t : ℝ => 1 / t ^ (2 / 3 : ℝ)))
    (hmin : ∀ y : H, f xstar ≤ f y) (hnorm : ∀ y : H, f y = f xstar → ‖xstar‖ ≤ ‖y‖)
    (hunique : ∀ t, ∃! z : H, z ∈ viscosityMinimizers f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t)
    (hxe : ∀ t, xe t =
      (viscosityMinimizer f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t (hunique t)).1)
    (hxe_min : ∀ t : ℝ, ∀ y : H,
      regularizedFunction f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t (xe t) ≤
        regularizedFunction f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t y)
    (hphi_strong : ∀ t : ℝ, ∀ y : H,
      (1 / t ^ (2 / 3 : ℝ)) / 2 * ‖y - xe t‖ ^ 2 ≤
        regularizedFunction f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t y -
          regularizedFunction f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ)) t (xe t))
    (hxe_tendsto : Filter.Tendsto xe Filter.atTop (nhds xstar))
    (hgrad : ∀ t ≥ t0, ∀ h : H, HasDerivAt (fun s : ℝ => f (x t + s • h)) (inner ℝ (grad t) h) 0)
    (hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (1 / t ^ (2 / 3 : ℝ))) • dx t + grad t +
      (1 / t ^ (2 / 3 : ℝ)) • x t = 0)
    (hell : (0 < δ ∧ δ ≤ 2 - 1 / c → δ / 2 < ell ∧ ell < a / (a + 1) * δ) ∧
      (2 - 1 / c < δ →
        (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < ell ∧
          ell < a / (a + 1) * δ))
    (hH1 : ∀ t ≥ t1, deriv (fun s : ℝ => 1 / Real.sqrt (1 / s ^ (2 / 3 : ℝ))) t ≤
      min (2 * ell - δ) (δ - (a + 1) / a * ell))
    (htau : ∀ t, E t = energy f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ))
      (fun s => ell * Real.sqrt (1 / s ^ (2 / 3 : ℝ))) x xe dx t)
    (hgamma : ∀ t, γ t = Real.exp (∫ s in t1..t,
      (-deriv (fun u : ℝ => 1 / u ^ (2 / 3 : ℝ)) s / (2 * (1 / s ^ (2 / 3 : ℝ)) ) +
        (δ - ell) * Real.sqrt (1 / s ^ (2 / 3 : ℝ)))))
    (hScont : Continuous (fun s =>
      (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv (fun u : ℝ => 1 / u ^ (2 / 3 : ℝ)) s) ^ 2 /
          (1 / s ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) - deriv (fun u : ℝ => 1 / u ^ (2 / 3 : ℝ)) s) * γ s))
    (hG : ∀ t ≥ t1, ∃ g' : ℝ → ℝ,
      (∀ s ∈ Set.Icc t1 t, HasDerivAt (fun u => γ u * E u) (g' s) s) ∧
      (∀ s ∈ Set.Icc t1 t, g' s ≤ (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv (fun u : ℝ => 1 / u ^ (2 / 3 : ℝ)) s) ^ 2 /
          (1 / s ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) - deriv (fun u : ℝ => 1 / u ^ (2 / 3 : ℝ)) s) * γ s))
    (henergy : IsEnergy f (fun s : ℝ => 1 / s ^ (2 / 3 : ℝ))
      (fun s => ell * Real.sqrt (1 / s ^ (2 / 3 : ℝ))) x xe dx) :
    (∃ C ≥ 0, ∀ t ≥ t1, f (x t) - sInf (Set.range f) ≤ C / t ^ (2 / 3 : ℝ)) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖dx t‖ ≤ C / t ^ (2 / 3 : ℝ)) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖x t - xe t‖ ^ 2 ≤ C / t ^ (2 / 3 : ℝ)) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) ∧
    Filter.Tendsto dx Filter.atTop (nhds 0) := by
  have hp : 0 < (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) < 2 := by norm_num
  have hT5 := theorem5_polynomial_rates f x xe dx ddx grad E γ (2 / 3 : ℝ) t0 t1 δ ell a c xstar
    hf hC1 hp ht0 hδ ha hc ht1 hε hεmono hεC1 hmin hnorm hunique hxe hxe_min hphi_strong
    hxe_tendsto hgrad hdx hddx hode hell hH1 htau hgamma hScont hG henergy
  rcases hT5 with ⟨hval, hdist, hvel, hxtend, hdx_tend⟩
  have hdist' : ∃ C ≥ 0, ∀ t ≥ t1, ‖x t - xe t‖ ^ 2 ≤ C / t ^ (2 / 3 : ℝ) := by
    convert hdist using 1; norm_num
  have hvel' : ∃ C ≥ 0, ∀ t ≥ t1, ‖dx t‖ ≤ C / t ^ (2 / 3 : ℝ) := by
    convert hvel using 1; norm_num
  exact ⟨hval, hvel', hdist', hxtend, hdx_tend⟩

end AttouchBalhagChbaniRiahi2022
