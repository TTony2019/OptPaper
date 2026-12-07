import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_7
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

open scoped RealInnerProductSpace
open MeasureTheory Filter

/-- The comparison in Remark 4.2 follows from Proposition 2.5(iv). -/
theorem rem_3 (t₀ c c' : ℝ) (γ p Γ : ℝ → ℝ) (hc : 0 ≤ c ∧ c < 1 / 3) (hc' : c < c')
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀)) (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hdiv : (∫⁻ t in Set.Ici t₀, ENNReal.ofReal (Γ t)) = ⊤)
    (hderiv : ∀ᶠ t in atTop, -c ≤ derivWithin γ (Set.Ici t₀) t / γ t ^ 2) :
    ∀ᶠ t in atTop, γ t * (∫ s in t₀..t, Γ s) ≥ Γ t / (2 * c') := by
  have hnot : ¬ IntegrableOn Γ (Set.Ici t₀) := by
    intro hint
    have hfinite := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hfinite
    have hle := lintegral_mono (μ := volume.restrict (Set.Ici t₀))
      (fun t => Real.ofReal_le_enorm (Γ t))
    rw [hdiv] at hle
    exact (not_lt_of_ge hle) hfinite
  obtain ⟨a, ha⟩ := eventually_atTop.mp hderiv
  let b := max a (t₀ + 1)
  have hb : t₀ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hd (t : ℝ) (ht : b ≤ t) : -c ≤ deriv γ t / γ t ^ 2 := by
    have hh := ha t ((le_max_left _ _).trans ht)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds (hb.trans_le ht))] at hh
  have hprop := prop_3 t₀ b c γ Γ p ⟨hc.1, by linarith [hc.2]⟩ hb.le
    (fun t ht => ⟨hpos t ht, by rw [hp]; positivity⟩) hγdiff hp hΓ hd
  have hquot := hprop.2.2.2.2.2.2.2 hnot c' hc'
  filter_upwards [hquot, eventually_ge_atTop t₀] with t ht htt₀
  have hcpos : 0 < c' := hc.1.trans_lt hc'
  have hmul := (div_le_iff₀ (hpos t htt₀)).mp ht
  apply (div_le_iff₀ (mul_pos (by norm_num) hcpos)).2
  calc
    Γ t ≤ (2 * c' * (∫ s in t₀..t, Γ s)) * γ t := hmul
    _ = (γ t * (∫ s in t₀..t, Γ s)) * (2 * c') := by ring

private theorem rem_3_inv_time_formulas {t₀ r : ℝ} {γ p Γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hr : 1 < r)
    (hγ : ∀ t ≥ t₀, γ t = r / t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    (∀ t ≥ t₀, derivWithin γ (Set.Ici t₀) t / γ t ^ 2 = -(1 / r)) ∧
    (∀ t ≥ t₀, (∫ s in t₀..t, γ s) = r * Real.log (t / t₀)) ∧
    (∀ t ≥ t₀, Real.exp (-(∫ s in t₀..t, γ s)) = (t₀ / t) ^ r) ∧
    ∀ t ≥ t₀, Γ t = t / (r - 1) := by
  have hI := uniqueDiffOn_Ici (a := t₀)
  have hlog (t : ℝ) (ht : t₀ ≤ t) :
      (∫ s in t₀..t, γ s) = r * Real.log (t / t₀) := by
    rw [intervalIntegral.integral_congr (g := fun s => r * (1 / s)) ?_,
      intervalIntegral.integral_const_mul, integral_one_div_of_pos ht₀ (ht₀.trans_le ht)]
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    rw [hγ s hs.1]
    ring
  have hinv (t : ℝ) (ht : t₀ ≤ t) :
      Real.exp (-(∫ s in t₀..t, γ s)) = (t₀ / t) ^ r := by
    rw [hlog t ht, Real.rpow_def_of_pos (div_pos ht₀ (ht₀.trans_le ht)),
      Real.log_div ht₀.ne' (ht₀.trans_le ht).ne',
      Real.log_div (ht₀.trans_le ht).ne' ht₀.ne']
    congr 1
    ring
  refine ⟨?_, hlog, hinv, ?_⟩
  · intro t ht
    have htpos := ht₀.trans_le ht
    have hrpos : 0 < r := by linarith
    have hd := (hasDerivAt_const t r).div (hasDerivAt_id t) htpos.ne'
    have heq : derivWithin γ (Set.Ici t₀) t = (0 * t - r * 1) / t ^ 2 := by
      exact (hd.hasDerivWithinAt.congr (s := Set.Ici t₀) hγ (hγ t ht)).derivWithin (hI t ht)
    rw [heq, hγ t ht]
    field_simp <;> ring
  · intro t ht
    have htpos := ht₀.trans_le ht
    have hprecision (s : ℝ) (hs : t₀ ≤ s) : (p s)⁻¹ = t₀ ^ r * s ^ (-r) := by
      rw [hp s hs, ← Real.exp_neg, hinv s hs, Real.div_rpow ht₀.le (ht₀.trans_le hs).le,
        Real.rpow_neg (ht₀.trans_le hs).le, div_eq_mul_inv]
    have htail : (∫ s, if t ≤ s then (p s)⁻¹ else 0) =
        t₀ ^ r * (-(t ^ (-r + 1)) / (-r + 1)) := by
      change (∫ s, (Set.Ici t).indicator (fun s => (p s)⁻¹) s) = _
      rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (g := fun s => t₀ ^ r * s ^ (-r))
          (fun s hs => hprecision s (ht.trans hs.le)),
        MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -r < -1) htpos]
    have hcancel : t ^ (-r + 1) = t ^ (-r) * t := by
      rw [Real.rpow_add htpos, Real.rpow_one]
    have hmul : p t * (t₀ ^ r * t ^ (-r)) = 1 := by
      rw [← hprecision t ht, mul_inv_cancel₀]
      rw [hp t ht]
      exact (Real.exp_pos _).ne'
    calc
      Γ t = p t * (t₀ ^ r * (-(t ^ (-r + 1)) / (-r + 1))) := by rw [hΓ t ht, htail]
      _ = (p t * (t₀ ^ r * t ^ (-r))) * (t / (r - 1)) := by
        rw [hcancel]
        have hn : -r + 1 = -(r - 1) := by ring
        rw [hn, neg_div_neg_eq]
        ring
      _ = t / (r - 1) := by rw [hmul, one_mul]

/-- The inverse-time case satisfies the derivative restrictions of Theorem 4.1
at the two thresholds stated in Corollary 4.3. -/
theorem rem_3_inverse_time {t₀ r : ℝ} {γ p Γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hr : 1 < r) (hγ : ∀ t ≥ t₀, γ t = r / t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    (∀ t ≥ t₀, derivWithin γ (Set.Ici t₀) t / γ t ^ 2 = -(1 / r)) ∧
    (∀ t ≥ t₀, (∫ s in t₀..t, γ s) = r * Real.log (t / t₀)) ∧
    (∀ t ≥ t₀, Real.exp (-(∫ s in t₀..t, γ s)) = (t₀ / t) ^ r) ∧
    (∀ t ≥ t₀, Γ t = t / (r - 1)) ∧
    ((1 / r ≤ 1 / 3) ↔ 3 ≤ r) ∧ ((1 / r < 1 / 3) ↔ 3 < r) := by
  obtain ⟨hd, hi, he, hkernel⟩ := rem_3_inv_time_formulas ht₀ hr hγ hp hΓ
  have hr0 : 0 < r := by linarith
  exact ⟨hd, hi, he, hkernel,
    by rw [div_le_div_iff₀ hr0 (by norm_num)]; simpa,
    by rw [div_lt_div_iff₀ hr0 (by norm_num)]; simpa⟩

/-- The two equivalent energy expressions in the inverse-time case. -/
theorem rem_3_inverse_time_energy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (_ht₀ : 0 < t₀) (_hr : 1 < r)
    (hx : DifferentiableOn ℝ x (Set.Ici t₀)) (t : ℝ) (ht : t₀ ≤ t) :
    let v := derivWithin x (Set.Ici t₀)
    let h := fun s => (1 / 2 : ℝ) * ‖x s - xbar‖ ^ 2
    let W := fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2 + (Phi (x s) - Phi xbar)
    t ^ 2 / (r - 1) ^ 2 * W t + h t + t / (r - 1) * derivWithin h (Set.Ici t₀) t =
      t ^ 2 / (r - 1) ^ 2 * (Phi (x t) - Phi xbar) +
        (1 / 2 : ℝ) * ‖x t - xbar + (t / (r - 1)) • v t‖ ^ 2 := by
  dsimp only
  have hu := (uniqueDiffOn_Ici t₀) t ht
  have hd := (hx t ht).hasDerivWithinAt.sub (hasDerivWithinAt_const t (Set.Ici t₀) xbar)
  have hinner := HasDerivWithinAt.inner ℝ hd hd
  simp only [sub_zero, Pi.sub_apply] at hinner
  have hh := hinner.const_mul (1 / 2 : ℝ)
  simp only [real_inner_self_eq_norm_sq, real_inner_comm (derivWithin x (Set.Ici t₀) t)] at hh
  rw [hh.derivWithin hu, norm_add_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    real_inner_comm (x t - xbar) (derivWithin x (Set.Ici t₀) t)]
  ring

