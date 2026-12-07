import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.prop_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.prop_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import Mathlib

private theorem reciprocal_extension_eq (α t₀ t : ℝ) (ht : t₀ ≤ t) :
    α / max t t₀ = α / t := by
  rw [max_eq_left ht]

private theorem reciprocal_extension_antitone {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀) :
    Antitone (fun t : ℝ => α / max t t₀) := by
  intro u v huv
  have hu : 0 < max u t₀ := lt_of_lt_of_le ht₀ (le_max_right _ _)
  have huvmax : max u t₀ ≤ max v t₀ := max_le_max_right _ huv
  have hinv : 1 / max v t₀ ≤ 1 / max u t₀ :=
    one_div_le_one_div_of_le hu huvmax
  simpa [div_eq_mul_inv, mul_comm] using (mul_le_mul_of_nonneg_left hinv hα.le)

private theorem reciprocal_extension_deriv {α t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) :
    deriv (fun s : ℝ => α / max s t₀) t = -α / t ^ 2 := by
  have hnear : (fun s : ℝ => α / max s t₀) =ᶠ[nhds t] (fun s : ℝ => α / s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [max_eq_left hs.le]
  have hderiv := (hasDerivAt_const t α).div (hasDerivAt_id t) (ne_of_gt (lt_trans ht₀ ht))
  rw [hnear.deriv_eq]
  simpa using hderiv.deriv

private theorem reciprocal_extension_second_deriv {α t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) :
    deriv (deriv (fun s : ℝ => α / max s t₀)) t = 2 * α / t ^ 3 := by
  have hnear : deriv (fun s : ℝ => α / max s t₀) =ᶠ[nhds t] (fun s : ℝ => -α / s ^ 2) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact reciprocal_extension_deriv ht₀ hs
  have hderiv := (hasDerivAt_const t (-α)).div ((hasDerivAt_id t).pow 2)
    (pow_ne_zero 2 (ne_of_gt (lt_trans ht₀ ht)))
  rw [hnear.deriv_eq]
  convert hderiv.deriv using 1 <;> simp [Pi.pow_apply] <;> field_simp <;> ring

/-- The reciprocal extension has the expected logarithmic interval integral on its positive tail. -/
private theorem reciprocal_extension_interval_integral {α t₀ t : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (∫ s in t₀..t, α / max s t₀) = α * (Real.log t - Real.log t₀) := by
  calc
    (∫ s in t₀..t, α / max s t₀) = ∫ s in t₀..t, α / s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact congrArg (fun u => α / u) (max_eq_left hs.1)
    _ = α * ∫ s in t₀..t, s⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      congr
    _ = α * Real.log (t / t₀) := by
      rw [integral_inv_of_pos ht₀ (lt_of_lt_of_le ht₀ ht)]
    _ = α * (Real.log t - Real.log t₀) := by
      rw [Real.log_div (ne_of_gt (lt_of_lt_of_le ht₀ ht)) (ne_of_gt ht₀)]

/-- The reciprocal extension is not integrable on its positive half-line. -/
private theorem reciprocal_extension_not_integrableOn_Ici {α t₀ : ℝ}
    (hα : 0 < α) :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ => α / max t t₀) (Set.Ici t₀) := by
  intro h
  have hscaled : MeasureTheory.IntegrableOn
      (fun t : ℝ => α⁻¹ * (α / max t t₀)) (Set.Ici t₀) := h.const_mul α⁻¹
  have hinv : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ici t₀) := by
    apply hscaled.congr_fun
    · intro t ht
      rw [Set.mem_Ici] at ht
      change α⁻¹ * (α / max t t₀) = t⁻¹
      rw [max_eq_left ht]
      field_simp [ne_of_gt hα]
    · exact measurableSet_Ici
  exact not_integrableOn_Ici_inv hinv

/-- The exponential reciprocal weight is a real power on the positive tail. -/
private theorem exp_reciprocal_interval_rpow {α t₀ t r : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    Real.exp (-r * (∫ s in t₀..t, α / max s t₀)) = Real.rpow (t / t₀) (-r * α) := by
  rw [reciprocal_extension_interval_integral ht₀ ht]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos]
  · congr 1
    rw [Real.log_div (ne_of_gt (lt_of_lt_of_le ht₀ ht)) (ne_of_gt ht₀)]
    ring
  · exact div_pos (lt_of_lt_of_le ht₀ ht) ht₀

private theorem reciprocal_extension_damping_condition {α t₀ r : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀)
    (hr : 0 < r) (hrthird : r ≤ 1 / 3) (hrα : r ≤ 1 / α) :
    0 < r ∧ r ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * (α / max t t₀) ^ 3 ≤
        deriv (deriv (fun t : ℝ => α / max t t₀)) t := by
  refine ⟨hr, hrthird, t₀ + 1, ?_⟩
  intro t ht
  have htt₀ : t₀ < t := lt_of_lt_of_le (lt_add_of_pos_right t₀ zero_lt_one) ht
  have ht : 0 < t := lt_trans ht₀ htt₀
  change 2 * r ^ 2 * (α / max t t₀) ^ 3 ≤ deriv (deriv (fun t : ℝ => α / max t t₀)) t
  rw [reciprocal_extension_second_deriv ht₀ htt₀, max_eq_left htt₀.le]
  have hmul : r * α ≤ 1 := (le_div_iff₀ hα).mp hrα
  have hnonneg : 0 ≤ r * α := mul_nonneg hr.le hα.le
  have hsq' : (r * α) ^ 2 ≤ 1 ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self hnonneg hmul
  have hsq : r ^ 2 * α ^ 2 ≤ 1 := by nlinarith [hsq']
  field_simp [ne_of_gt ht]
  nlinarith

private theorem rpow_div_tail_as_constant_mul {t t₀ a : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) :
    Real.rpow (t / t₀) (-a) = Real.rpow t (-a) * Real.rpow t₀ a := by
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow (le_of_lt (lt_of_lt_of_le ht₀ ht)) ht₀.le,
    Real.rpow_neg ht₀.le]
  simp only [div_inv_eq_mul]

private theorem reciprocal_weight_potential_tail {α t₀ t : ℝ}
    (hα : 0 < α) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (α / max t t₀) * Real.exp
        (2 * (1 / α) * (∫ s in t₀..t, α / max s t₀)) =
      (α / t₀ ^ 2) * t := by
  rw [max_eq_left ht]
  have hpow := exp_reciprocal_interval_rpow (α := α) (t₀ := t₀) (t := t)
    (r := -(2 / α : ℝ)) ht₀ ht
  have hexp : Real.exp (2 * (1 / α) * (∫ s in t₀..t, α / max s t₀)) =
      Real.rpow (t / t₀) 2 := by
    convert hpow using 1 <;> field_simp [ne_of_gt hα] <;> ring
  rw [hexp]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_two]
  field_simp [ne_of_gt hα, ne_of_gt ht₀, ne_of_gt (lt_of_lt_of_le ht₀ ht)]

/-- The reciprocal extension preserves the classical solution on its time domain. -/
private theorem reciprocal_extension_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H)
    (gamma : ℝ → ℝ) (gradPhi : H → H) (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x) :
    IsClassicalIGSSolution t0 (fun t => alpha / max t t0) Phi gradPhi x := by
  have heq : ∀ t, t0 ≤ t → alpha / max t t0 = gamma t := by
    intro t ht
    rw [reciprocal_extension_eq alpha t0 t ht, hgamma t ht]
  have hC2 : ContDiffOn ℝ 2 (fun t => alpha / max t t0) (Set.Ici t0) := by
    apply (contDiffOn_const.div contDiffOn_id
      fun t ht => ne_of_gt (lt_of_lt_of_le ht0 ht)).congr
    intro t ht
    exact reciprocal_extension_eq alpha t0 t ht
  rcases hx with ⟨hxC2, v, a, hgC2, hgpos, hxv, hva, hgrad, hode⟩
  refine ⟨hxC2, v, a, hC2, ?_, hxv, hva, hgrad, ?_⟩
  · intro t ht
    change 0 < alpha / max t t0
    rw [heq t ht]
    exact hgpos t ht
  · intro t ht
    change a t + (alpha / max t t0) • v t + gradPhi (x t) = 0
    rw [heq t ht]
    exact hode t ht

/-- Clamping time below the initial time preserves the solution on its domain. -/
private theorem classical_solution_clamp_time {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {t0 : ℝ} {gamma : ℝ → ℝ} {Phi : H → ℝ} {gradPhi : H → H} {x : ℝ → H}
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x) :
    IsClassicalIGSSolution t0 gamma Phi gradPhi (fun t => x (max t t0)) := by
  have heq : ∀ t ∈ Set.Ici t0, x (max t t0) = x t := by
    intro t ht
    rw [max_eq_left ht]
  rcases hx with ⟨hxC2, v, a, hgC2, hgpos, hxv, hva, hgrad, hode⟩
  refine ⟨hxC2.congr heq, v, a, hgC2, hgpos, ?_, hva, ?_, ?_⟩
  · intro t ht
    exact (hxv t ht).congr heq (heq t ht)
  · intro t ht
    simpa only [max_eq_left ht] using hgrad t ht
  · intro t ht
    simpa only [max_eq_left ht] using hode t ht

/-- A bound on the time domain becomes a global bound after clamping time. -/
private theorem clamp_time_norm_bound {H : Type*} [NormedAddCommGroup H]
    {t0 R : ℝ} {x : ℝ → H}
    (hbounded : ∀ t, t0 ≤ t → ‖x t‖ ≤ R) :
    ∀ t : ℝ, ‖x (max t t0)‖ ≤ R := by
  intro t
  exact hbounded (max t t0) (le_max_right _ _)

/-- Clamping below the initial time leaves ordinary derivatives on the open tail unchanged. -/
private theorem clamp_time_deriv_eq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {t0 t : ℝ} {x : ℝ → H} (ht : t0 < t) :
    deriv (fun s => x (max s t0)) t = deriv x t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [max_eq_left hs.le]

/-- Convert the paper's explicit big-O predicate through an eventual positive rescaling. -/
private theorem bigOAtTop_of_eventual_positive_rescale {f g h : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ᶠ t in Filter.atTop, g t = c * h t)
    (hfg : IsBigOAtTop f g) : IsBigOAtTop f h := by
  rcases Filter.eventually_atTop.1 heq with ⟨A, hA⟩
  rcases hfg with ⟨⟨B, hB, hpos⟩, C, T, hC, hT, hbound⟩
  refine ⟨⟨max B A, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩,
    C * c, max T A, mul_pos hC hc, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  · intro t ht
    have hp := hpos t (le_trans (le_max_left _ _) ht)
    rw [hA t (le_trans (le_max_right _ _) ht)] at hp
    exact (mul_pos_iff_of_pos_left hc).mp hp
  · intro t ht
    have hb := hbound t (le_trans (le_max_left _ _) ht)
    rw [hA t (le_trans (le_max_right _ _) ht)] at hb
    simpa only [mul_assoc] using hb

/-- Convert the paper's explicit little-o predicate through an eventual positive rescaling. -/
private theorem littleOAtTop_of_eventual_positive_rescale {f g h : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ᶠ t in Filter.atTop, g t = c * h t)
    (hfg : IsLittleOAtTop f g) : IsLittleOAtTop f h := by
  rcases Filter.eventually_atTop.1 heq with ⟨A, hA⟩
  rcases hfg with ⟨⟨B, hB, hpos⟩, hlim⟩
  refine ⟨⟨max B A, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩, ?_⟩
  · intro t ht
    have hp := hpos t (le_trans (le_max_left _ _) ht)
    rw [hA t (le_trans (le_max_right _ _) ht)] at hp
    exact (mul_pos_iff_of_pos_left hc).mp hp
  · have hl := hlim.mul_const c
    simp only [zero_mul] at hl
    apply hl.congr'
    filter_upwards [heq] with t ht
    rw [ht]
    field_simp [ne_of_gt hc]

/-- The exponential weight differs from the target power by a positive constant. -/
private theorem exp_reciprocal_positive_rescale {alpha t0 k : ℝ} (ht0 : 0 < t0) :
    ∀ᶠ t in Filter.atTop,
      Real.exp (-k * (∫ s in t0..t, alpha / max s t0)) =
        Real.rpow t0 (k * alpha) * Real.rpow t (-(k * alpha)) := by
  filter_upwards [Filter.eventually_ge_atTop t0] with t ht
  rw [exp_reciprocal_interval_rpow ht0 ht]
  rw [show -k * alpha = -(k * alpha) by ring]
  exact (rpow_div_tail_as_constant_mul ht0 ht).trans (mul_comm _ _)

/- Corollary 1 is split into its six independent conclusions. Genuine global
   attainment and the canonical solution predicate identify the paper's objects.
   Part (a) uses differentiability and boundedness only on [t0, infinity).
   The authorized restricted variant in part (b) assumes C¹ Phi; both little-o
   rates and velocity integrability also assume continuity of ordinary x′ on
   [t0, infinity), including its extension-dependent endpoint value.
   Nonnegative finite weighted improper integrals are encoded by IntegrableOn. -/

/-- Corollary 1(a): potential decay for alpha at most three. -/
theorem reciprocal_damping_rates_potential_bigO {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : Differentiable ℝ Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hcase : alpha ≤ 3) :
    IsBigOAtTop (fun t => Phi (x t) - minimumValue Phi hattain)
      (fun t => Real.rpow t (-(2 * alpha / 3))) := by
  have hr : (0 : ℝ) < 1 / 3 := by norm_num
  have hc := reciprocal_extension_damping_condition ha ht0 hr le_rfl
    ((le_div_iff₀ ha).2 (by linarith : (1 / 3 : ℝ) * alpha ≤ 1))
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hb := (inertial_gradient_rate t0 (1 / 3) Phi x _ gradPhi hconv hPhi
    hattain hminimum hgrad (reciprocal_extension_antitone ha ht0) hr le_rfl hc.2.2 hx').1
  have hb' : IsBigOAtTop (fun t => Phi (x t) - minimumValue Phi hattain)
      (fun t => Real.exp (-(2 / 3 : ℝ) * (∫ s in t0..t, alpha / max s t0))) := by
    convert hb using 1 <;> funext t <;> congr 1 <;> ring
  have hf := bigOAtTop_of_eventual_positive_rescale
    (Real.rpow_pos_of_pos ht0 ((2 / 3 : ℝ) * alpha))
    (exp_reciprocal_positive_rescale (alpha := alpha) (k := 2 / 3) ht0) hb'
  convert hf using 1 <;> funext t <;> congr 1 <;> ring

/-- Corollary 1(a): velocity decay for a bounded trajectory. -/
theorem reciprocal_damping_rates_velocity_bigO {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : Differentiable ℝ Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hcase : alpha ≤ 3)
    (hbounded : ∃ R : ℝ, ∀ t, t0 ≤ t → ‖x t‖ ≤ R) :
    IsBigOAtTop (fun t => ‖deriv x t‖)
      (fun t => Real.rpow t (-(alpha / 3))) := by
  have hr : (0 : ℝ) < 1 / 3 := by norm_num
  have hc := reciprocal_extension_damping_condition ha ht0 hr le_rfl
    ((le_div_iff₀ ha).2 (by linarith : (1 / 3 : ℝ) * alpha ≤ 1))
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hX := classical_solution_clamp_time hx'
  rcases hbounded with ⟨R, hR⟩
  have hb := (inertial_gradient_rate t0 (1 / 3) Phi (fun t => x (max t t0)) _
    gradPhi hconv hPhi hattain hminimum hgrad (reciprocal_extension_antitone ha ht0)
    hr le_rfl hc.2.2 hX).2 ⟨R, clamp_time_norm_bound hR⟩
  have hf := bigOAtTop_of_eventual_positive_rescale
    (Real.rpow_pos_of_pos ht0 ((1 / 3 : ℝ) * alpha))
    (exp_reciprocal_positive_rescale (alpha := alpha) (k := 1 / 3) ht0) hb
  have hf' : IsBigOAtTop (fun t => ‖deriv (fun s => x (max s t0)) t‖)
      (fun t => Real.rpow t (-(alpha / 3))) := by
    convert hf using 1 <;> funext t <;> congr 1 <;> ring
  rcases hf' with ⟨hp, C, T, hC, hT, hbnd⟩
  refine ⟨hp, C, max T (t0 + 1), hC,
    lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro t ht
  have htail : t0 < t := by linarith [le_trans (le_max_right T (t0 + 1)) ht]
  have hbound := hbnd t (le_trans (le_max_left _ _) ht)
  simpa only [clamp_time_deriv_eq htail] using hbound

/-- Corollary 1(b): potential decay for alpha greater than three. -/
theorem reciprocal_damping_rates_potential_littleO {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t0))
    (hcase : 3 < alpha) :
    IsLittleOAtTop (fun t => Phi (x t) - minimumValue Phi hattain)
      (fun t => Real.rpow t (-2)) := by
  have hr : 1 / alpha < (1 : ℝ) / 3 :=
    (div_lt_div_iff₀ ha (by norm_num)).2 (by linarith)
  have hc := reciprocal_extension_damping_condition ha ht0 (one_div_pos.mpr ha) hr.le le_rfl
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hb := inertial_gradient_littleO_rate_potential t0 (1 / alpha) Phi x _ gradPhi
    hconv hPhi hattain hgrad (reciprocal_extension_antitone ha ht0)
    ⟨hc.1, hc.2.2⟩ hr hx' hderivx_cont (reciprocal_extension_not_integrableOn_Ici ha)
  have hb' : IsLittleOAtTop (fun t => Phi (x t) - minimumValue Phi hattain)
      (fun t => Real.exp (-(2 / alpha) * (∫ s in t0..t, alpha / max s t0))) := by
    convert hb using 1 <;> funext t <;> congr 1 <;> ring
  have hf := littleOAtTop_of_eventual_positive_rescale
    (Real.rpow_pos_of_pos ht0 ((2 / alpha) * alpha))
    (exp_reciprocal_positive_rescale (alpha := alpha) (k := 2 / alpha) ht0) hb'
  have he : (2 / alpha) * alpha = 2 := by field_simp
  simpa only [he] using hf

/-- Corollary 1(b): velocity decay for alpha greater than three. -/
theorem reciprocal_damping_rates_velocity_littleO {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t0))
    (hcase : 3 < alpha) :
    IsLittleOAtTop (fun t => ‖deriv x t‖) (fun t => t⁻¹) := by
  have hr : 1 / alpha < (1 : ℝ) / 3 :=
    (div_lt_div_iff₀ ha (by norm_num)).2 (by linarith)
  have hc := reciprocal_extension_damping_condition ha ht0 (one_div_pos.mpr ha) hr.le le_rfl
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hb := inertial_gradient_littleO_rate_velocity t0 (1 / alpha) Phi x _ gradPhi
    hconv hPhi hattain hgrad (reciprocal_extension_antitone ha ht0)
    ⟨hc.1, hc.2.2⟩ hr hx' hderivx_cont (reciprocal_extension_not_integrableOn_Ici ha)
  have hf := littleOAtTop_of_eventual_positive_rescale
    (Real.rpow_pos_of_pos ht0 ((1 / alpha) * alpha))
    (exp_reciprocal_positive_rescale (alpha := alpha) (k := 1 / alpha) ht0) hb
  have he : (1 / alpha) * alpha = 1 := by field_simp
  simpa only [he, Real.rpow_eq_pow, Real.rpow_neg_one] using hf

/-- Corollary 1(b): finiteness of the time-weighted potential integral. -/
theorem reciprocal_damping_rates_potential_integrable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hcase : 3 < alpha) :
    MeasureTheory.IntegrableOn
      (fun t => t * (Phi (x t) - minimumValue Phi hattain)) (Set.Ici t0) := by
  have hr : 1 / alpha < (1 : ℝ) / 3 :=
    (div_lt_div_iff₀ ha (by norm_num)).2 (by linarith)
  have hc := reciprocal_extension_damping_condition ha ht0 (one_div_pos.mpr ha) hr.le le_rfl
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hi := weighted_potential_gap_integrable t0 (1 / alpha) Phi _ x gradPhi
    (reciprocal_extension_antitone ha ht0) ⟨hc.1, hc.2.2⟩ hr hconv hPhi
    hattain hminimum hgrad hx'
  apply MeasureTheory.IntegrableOn.congr_fun (hi.const_mul (t0 ^ 2 / alpha))
  · intro t ht
    change (t0 ^ 2 / alpha) *
      ((alpha / max t t0) * Real.exp
        (2 * (1 / alpha) * (∫ s in t0..t, alpha / max s t0)) *
          (Phi (x t) - minimumValue Phi hattain)) = _
    rw [reciprocal_weight_potential_tail ha ht0 ht]
    field_simp [ne_of_gt ha, ne_of_gt ht0]
  · exact measurableSet_Ici

/-- Corollary 1(b): finiteness of the time-weighted squared velocity integral. -/
theorem reciprocal_damping_rates_velocity_integrable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha t0 : ℝ) (Phi : H → ℝ) (x : ℝ → H) (gamma : ℝ → ℝ) (gradPhi : H → H)
    (ha : 0 < alpha) (ht0 : 0 < t0)
    (hgamma : ∀ t, t0 ≤ t → gamma t = alpha / t)
    (hconv : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hattain : ∃ z : H, ∀ y : H, Phi z ≤ Phi y)
    (hminimum : ∀ y : H, minimumValue Phi hattain ≤ Phi y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Phi (y + s • h))
      (inner ℝ (gradPhi y) h) 0)
    (hx : IsClassicalIGSSolution t0 gamma Phi gradPhi x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t0))
    (hcase : 3 < alpha) :
    MeasureTheory.IntegrableOn (fun t => t * ‖deriv x t‖ ^ 2) (Set.Ici t0) := by
  have hr : 1 / alpha < (1 : ℝ) / 3 :=
    (div_lt_div_iff₀ ha (by norm_num)).2 (by linarith)
  have hc := reciprocal_extension_damping_condition ha ht0 (one_div_pos.mpr ha) hr.le le_rfl
  have hx' := reciprocal_extension_solution alpha t0 Phi x gamma gradPhi ha ht0 hgamma hx
  have hi := weighted_velocity_square_integrable t0 (1 / alpha) Phi _ x gradPhi
    (reciprocal_extension_antitone ha ht0) hc hr hconv hPhi hattain hgrad hx' hderivx_cont
  apply MeasureTheory.IntegrableOn.congr_fun (hi.const_mul (t0 ^ 2 / alpha))
  · intro t ht
    change (t0 ^ 2 / alpha) *
      ((alpha / max t t0) * Real.exp
        (2 * (1 / alpha) * (∫ s in t0..t, alpha / max s t0)) * ‖deriv x t‖ ^ 2) = _
    rw [reciprocal_weight_potential_tail ha ht0 ht]
    field_simp [ne_of_gt ha, ne_of_gt ht0]
  · exact measurableSet_Ici

