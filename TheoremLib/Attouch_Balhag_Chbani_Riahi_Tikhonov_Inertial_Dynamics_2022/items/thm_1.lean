import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_4
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.lem_3

namespace AttouchBalhagChbaniRiahi2022

private theorem integrating_factor_estimate
    (E γ R : ℝ → ℝ) (t1 t K : ℝ) (ht : t1 ≤ t)
    (hγpos : ∀ s, 0 < γ s)
    (hScont : Continuous (fun s => K * R s * γ s))
    (g' : ℝ → ℝ)
    (hG : ∀ s ∈ Set.Icc t1 t, HasDerivAt (fun u => γ u * E u) (g' s) s)
    (hG_le : ∀ s ∈ Set.Icc t1 t, g' s ≤ K * R s * γ s) :
    E t ≤ K / γ t * (∫ s in t1..t, R s * γ s) + γ t1 * E t1 / γ t := by
  have hSint : MeasureTheory.IntegrableOn (fun s => K * R s * γ s) (Set.Icc t1 t) :=
    hScont.continuousOn.integrableOn_Icc
  have hIntegrated : γ t * E t - γ t1 * E t1 ≤
      ∫ s in t1..t, K * R s * γ s := by
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
      hSint (fun s hs => hG_le s ⟨hs.1.le, hs.2.le⟩)
  have hfactor : (∫ s in t1..t, K * R s * γ s) =
      K * ∫ s in t1..t, R s * γ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hmain : γ t * E t ≤ K * (∫ s in t1..t, R s * γ s) + γ t1 * E t1 := by
    rw [hfactor] at hIntegrated
    linarith
  calc
    E t ≤ (K * (∫ s in t1..t, R s * γ s) + γ t1 * E t1) / γ t := by
      apply (le_div_iff₀ (hγpos t)).2
      simpa [mul_comm] using hmain
    _ = K / γ t * (∫ s in t1..t, R s * γ s) + γ t1 * E t1 / γ t := by
      field_simp [ne_of_gt (hγpos t)]

/-- The Lyapunov integrating-factor estimate of Theorem 4. -/
theorem theorem4_energy_estimate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x xe dx ddx grad : ℝ → H) (E ε γ : ℝ → ℝ) (t0 t1 δ ell a c : ℝ) (xstar : H)
    (hf : ConvexOn ℝ Set.univ f) (hC1 : ContDiff ℝ 1 f) (hδ : 0 < δ) (ha : 1 < a) (hc : 1 < c)
    (ht1 : t0 ≤ t1) (hε : ∀ t ≥ t0, 0 < ε t) (hεmono : Antitone ε)
    (hεC1 : ContDiff ℝ 1 ε)
    (hgrad : ∀ t ≥ t0, ∀ h : H, HasDerivAt (fun s : ℝ => f (x t + s • h)) (inner ℝ (grad t) h) 0)
    (hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (ε t)) • dx t + grad t + ε t • x t = 0)
    (hell : (0 < δ ∧ δ ≤ 2 - 1 / c → δ / 2 < ell ∧ ell < a / (a + 1) * δ) ∧
      (2 - 1 / c < δ →
        (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < ell ∧
          ell < a / (a + 1) * δ))
    (hmin : ∀ y : H, f xstar ≤ f y)
    (hnorm : ∀ y : H, f y = f xstar → ‖xstar‖ ≤ ‖y‖)
    (hunique : ∀ t, ∃! z : H, z ∈ viscosityMinimizers f ε t)
    (hxe : ∀ t ≥ t0, xe t = (viscosityMinimizer f ε t (hunique t)).1)
    (hH1 : ∀ t ≥ t1, deriv (fun s => 1 / Real.sqrt (ε s)) t ≤
      min (2 * ell - δ) (δ - (a + 1) / a * ell))
    (htau : ∀ t, E t = energy f ε (fun s => ell * Real.sqrt (ε s)) x xe dx t)
    (hgamma : ∀ t, γ t = Real.exp (∫ s in t1..t,
      (-deriv ε s / (2 * ε s) + (δ - ell) * Real.sqrt (ε s))))
    (hScont : Continuous (fun s =>
      (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv ε s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) - deriv ε s) * γ s))
    (hG : ∀ t ≥ t1, ∃ g' : ℝ → ℝ,
      (∀ s ∈ Set.Icc t1 t, HasDerivAt (fun u => γ u * E u) (g' s) s) ∧
      (∀ s ∈ Set.Icc t1 t, g' s ≤ (‖xstar‖ ^ 2 / 2) *
        ((ell * c + a) * ell * (deriv ε s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) - deriv ε s) * γ s)) :
    ∀ t ≥ t1, E t ≤ ‖xstar‖ ^ 2 / 2 / γ t *
      (∫ s in t1..t, ((ell * c + a) * ell * (deriv ε s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) - deriv ε s) * γ s) +
      γ t1 * E t1 / γ t := by
  intro t ht
  have hγpos : ∀ s, 0 < γ s := fun s => by
    rw [hgamma s]
    exact Real.exp_pos _
  obtain ⟨g', hGderiv, hGle⟩ := hG t ht
  exact integrating_factor_estimate E γ
    (fun s => (ell * c + a) * ell * (deriv ε s) ^ 2 /
      (ε s) ^ (3 / 2 : ℝ) - deriv ε s)
    t1 t (‖xstar‖ ^ 2 / 2) ht hγpos hScont g' hGderiv hGle

end AttouchBalhagChbaniRiahi2022
