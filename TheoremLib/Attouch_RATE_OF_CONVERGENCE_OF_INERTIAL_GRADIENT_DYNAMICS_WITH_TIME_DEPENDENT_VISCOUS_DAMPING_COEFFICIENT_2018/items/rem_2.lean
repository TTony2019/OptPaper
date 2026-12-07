import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1

/-- Remark 2: `(H_{γ,r})` is monotone in the parameter on an eventually
nonnegative damping tail; values before that tail are unrestricted. -/
theorem dampingCondition_mono_parameter (γ : ℝ → ℝ) {r r' : ℝ}
    (hγ : ∃ U : ℝ, ∀ t, U ≤ t → 0 ≤ γ t) (hr : 0 < r') (hle : r' ≤ r)
    (h : ∃ T, ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ T, ∀ t, T ≤ t → 2 * r' ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
  rcases h with ⟨T, hT⟩
  rcases hγ with ⟨U, hU⟩
  refine ⟨max T U, ?_⟩
  intro t ht
  have hrpos : 0 < r := lt_of_lt_of_le hr hle
  have hsum : 0 ≤ (r - r') * (r + r') :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hrpos.le hr.le)
  have hsq : r' ^ 2 ≤ r ^ 2 := by
    nlinarith [hsum]
  have hγcube : 0 ≤ γ t ^ 3 := pow_nonneg (hU t ((le_max_right T U).trans ht)) 3
  have hfactor : 0 ≤ 2 * γ t ^ 3 := mul_nonneg (by norm_num) hγcube
  have hscaled : (2 * γ t ^ 3) * r' ^ 2 ≤ (2 * γ t ^ 3) * r ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hfactor
  calc
    2 * r' ^ 2 * γ t ^ 3 = (2 * γ t ^ 3) * r' ^ 2 := by ring
    _ ≤ (2 * γ t ^ 3) * r ^ 2 := hscaled
    _ = 2 * r ^ 2 * γ t ^ 3 := by ring
    _ ≤ deriv (deriv γ) t := hT t ((le_max_left T U).trans ht)

/-- Remark 2, rate application at `1/3`. This retains the imported theorem's
restriction to globally antitone damping extensions and its global boundedness
premise for the velocity estimate. -/
theorem inertial_gradient_rate_of_parameter_ge_one_third
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : Differentiable ℝ Φ)
    (hattain : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hminimum : ∀ y, minimumValue Φ hattain ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hγmono : Antitone γ) (hr : (1 / 3 : ℝ) ≤ r)
    (hcond : ∃ T : ℝ, ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    IsBigOAtTop (fun t => Φ (x t) - minimumValue Φ hattain)
      (fun t => Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) ∧
    ((∃ R : ℝ, ∀ t : ℝ, ‖x t‖ ≤ R) →
      IsBigOAtTop (fun t => ‖deriv x t‖)
        (fun t => Real.exp (-(1 / 3 : ℝ) * ∫ s in t₀..t, γ s))) := by
  have hγnonneg : ∃ U : ℝ, ∀ t, U ≤ t → 0 ≤ γ t := by
    rcases hx.2 with ⟨v, a, hsystem⟩
    exact ⟨t₀, fun t ht => (hsystem.2.1 t ht).le⟩
  have hcond_third := dampingCondition_mono_parameter γ hγnonneg
    (by norm_num : (0 : ℝ) < 1 / 3) hr hcond
  simpa only [show (-2 : ℝ) * (1 / 3) = -(2 / 3) by norm_num] using
    (inertial_gradient_rate t₀ (1 / 3) Φ x γ gradΦ hconv hΦ hattain
      hminimum hgrad hγmono (by norm_num) (le_refl _) hcond_third hx)
