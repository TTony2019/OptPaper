import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

private theorem prop_4_hasDeriv_tail {q : ℝ → ℝ} {a t : ℝ}
    (ht : a < t) (hq : MeasureTheory.IntegrableOn q (Set.Ici a))
    (hqmeas : StronglyMeasurableAtFilter q (nhds t) MeasureTheory.volume)
    (hqc : ContinuousAt q t) :
    HasDerivAt (fun x => ∫ s in Set.Ioi x, q s) (-q t) t := by
  have hq' : MeasureTheory.IntegrableOn q (Set.Ioi a) :=
    hq.mono_set Set.Ioi_subset_Ici_self
  have hint : IntervalIntegrable q MeasureTheory.volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    apply hq.mono_set
    intro x hx
    exact hx.1.le
  have hd : HasDerivAt (fun x => ∫ s in a..x, q s) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      hqmeas hqc
  have heq : (fun x => ∫ s in Set.Ioi x, q s) =ᶠ[nhds t]
      fun x => (∫ s in Set.Ioi a, q s) - ∫ s in a..x, q s := by
    filter_upwards [eventually_ge_nhds ht] with x hx
    linarith [intervalIntegral.integral_Ioi_sub_Ioi hq' hx]
  simpa using ((hasDerivAt_const t (∫ s in Set.Ioi a, q s)).sub hd).congr_of_eventuallyEq heq

private theorem prop_4_tendsto_tail_zero {q : ℝ → ℝ} {a : ℝ}
    (hq : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    Filter.Tendsto (fun t => ∫ s in Set.Ioi t, q s) Filter.atTop (nhds 0) := by
  have ht := MeasureTheory.tendsto_setIntegral_of_antitone (ι := ℝ)
      (s := fun t : ℝ => Set.Ici t) (fun _ => measurableSet_Ici)
      (fun _ _ h => Set.Ici_subset_Ici.mpr h) ⟨a, hq⟩
  have hempty : (⋂ n : ℝ, Set.Ici n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hx' : x + 1 ≤ x := by
      exact (Set.mem_iInter.mp hx) (x + 1)
    linarith
  convert ht using 1
  · ext t
    simp [MeasureTheory.integral_Ici_eq_integral_Ioi]
  · change nhds 0 = nhds (∫ x in ⋂ n : ℝ, Set.Ici n, q x)
    rw [hempty]
    simp

private theorem prop_4_hasDeriv_p (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt p (γ t * p t) t := by
  have hcont : ContinuousOn γ (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht.le]
    exact hγdiff.continuousOn.mono (fun x hx => hx.1)
  have hγcont : ContinuousAt γ t :=
    (hγdiff.continuousOn.continuousAt (Ici_mem_nhds ht))
  have hmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => (hγdiff.continuousOn.continuousAt (Ici_mem_nhds hx))) t ht
  have hI : HasDerivAt (fun x => ∫ s in t₀..x, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hcont.intervalIntegrable hmeas hγcont
  have hexp := (Real.hasDerivAt_exp (∫ s in t₀..t, γ s)).comp t hI
  have heq : p =ᶠ[nhds t] fun x => Real.exp (∫ s in t₀..x, γ s) :=
    Filter.Eventually.of_forall hp
  convert hexp.congr_of_eventuallyEq heq using 1
  rw [← hp]
  ring

private theorem prop_4_hasDeriv_inv_gamma_mul_p (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun x => (γ x * p x)⁻¹)
      (-(deriv γ t / γ t ^ 2 + 1) * (p t)⁻¹) t := by
  have hγne : γ t ≠ 0 := ne_of_gt (hpos t ht.le).1
  have hpne : p t ≠ 0 := ne_of_gt (hpos t ht.le).2
  have hγd : HasDerivAt γ (deriv γ t) t :=
    ((hγdiff _ ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  have hprod : HasDerivAt (fun x => γ x * p x)
      (deriv γ t * p t + γ t * (γ t * p t)) t := by
    simpa only [Pi.mul_apply] using hγd.mul (prop_4_hasDeriv_p t₀ γ p hγdiff hp ht)
  have hinv := hprod.inv (mul_ne_zero hγne hpne)
  convert hinv using 1
  field_simp <;> ring

/-- Integrating an eventual logarithmic-derivative bound controls the
reciprocal damping coefficient.  This is the first quantitative step of the
source proof of Proposition 2.5(ii). -/
private theorem prop_4_reciprocal_gamma_interval_bound
    {t₀ t₁ d : ℝ} {γ : ℝ → ℝ}
    (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (ht₁ : t₀ ≤ t₁)
    (hγ : ∀ t ≥ t₁, deriv γ t / (γ t)^2 ≥ -d)
    {t : ℝ} (ht : t₁ ≤ t) :
    (γ t)⁻¹ - (γ t₁)⁻¹ ≤ d * (t - t₁) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let r : ℝ → ℝ := fun x => (γ x)⁻¹
  have hcont : ContinuousOn r (Set.Icc t₁ t) := by
    apply (hγdiff.continuousOn.mono (fun x hx => ht₁.trans hx.1)).inv₀
    intro x hx
    exact ne_of_gt (hpos x (ht₁.trans hx.1))
  have hderiv : ∀ x ∈ Set.Ioo t₁ t, deriv r x ≤ d := by
    intro x hx
    have hx₀ : t₀ ≤ x := ht₁.trans hx.1.le
    have hγx : γ x ≠ 0 := ne_of_gt (hpos x hx₀)
    have hdiff : DifferentiableAt ℝ γ x := by
      apply (hγdiff x hx₀).differentiableAt
      exact Ici_mem_nhds (lt_of_le_of_lt ht₁ hx.1)
    have hinv := hdiff.hasDerivAt.inv hγx
    have hformula : deriv r x = - deriv γ x / (γ x)^2 := by
      simpa [r, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc] using hinv.deriv
    rw [hformula, neg_div]
    linarith [hγ x hx.1.le]
  have hanti : AntitoneOn (fun x => r x - d * x) (Set.Icc t₁ t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont.sub (continuous_const.mul continuous_id).continuousOn)
    · intro x hx
      rw [interior_Icc] at hx
      have hd := (hγdiff x (ht₁.trans hx.1.le)).differentiableAt
        (Ici_mem_nhds (lt_of_le_of_lt ht₁ hx.1))
      exact ((hd.hasDerivAt.inv (ne_of_gt (hpos x (ht₁.trans hx.1.le)))).sub
        ((hasDerivAt_id x).const_mul d)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := (hγdiff x (ht₁.trans hx.1.le)).differentiableAt
        (Ici_mem_nhds (lt_of_le_of_lt ht₁ hx.1))
      have hr : DifferentiableAt ℝ r x :=
        (hd.hasDerivAt.inv (ne_of_gt (hpos x (ht₁.trans hx.1.le)))).differentiableAt
      change deriv (r - fun y => d * id y) x ≤ 0
      rw [deriv_sub hr ((hasDerivAt_id x).const_mul d).differentiableAt,
        ((hasDerivAt_id x).const_mul d).deriv, mul_one]
      linarith [hderiv x hx]
  have hh := hanti (show t₁ ∈ Set.Icc t₁ t from ⟨le_rfl, ht.le⟩)
    (show t ∈ Set.Icc t₁ t from ⟨ht.le, le_rfl⟩) ht.le
  dsimp [r] at hh
  linarith

private theorem prop_4_p_continuousOn (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ContinuousOn p (Set.Ici t₀) := by
  intro t ht
  change t₀ ≤ t at ht
  rcases ht.eq_or_lt with rfl | ht
  · have hfun : p = fun u => Real.exp (∫ s in t₀..u, γ s) := funext hp
    rw [hfun]
    have hcont : ContinuousOn γ (Set.Ici t₀) := hγdiff.continuousOn
    have hI : IntervalIntegrable γ MeasureTheory.volume t₀ t₀ := by simp
    exact (intervalIntegral.integral_hasDerivWithinAt_right hI
      ((hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi t₀)
      ((hcont t₀ (by simp)).mono Set.Ioi_subset_Ici_self)).exp.continuousWithinAt
  · exact (prop_4_hasDeriv_p t₀ γ p hγdiff hp ht).continuousAt.continuousWithinAt

private theorem prop_4_gamma_mul_p_monotoneOn (t₀ t₁ : ℝ) (γ p : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (ht₀₁ : t₀ ≤ t₁)
    (hApos : ∀ t ≥ t₁, 0 < deriv γ t / γ t ^ 2 + 1) :
    MonotoneOn (fun t => γ t * p t) (Set.Ici t₁) := by
  have hcontγ : ContinuousOn γ (Set.Ici t₁) :=
    hγdiff.continuousOn.mono (fun x hx => ht₀₁.trans hx)
  have hcontp : ContinuousOn p (Set.Ici t₁) :=
    (prop_4_p_continuousOn t₀ γ p hγdiff hp).mono (fun x hx => ht₀₁.trans hx)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₁) (hcontγ.mul hcontp)
  · intro x hx
    rw [interior_Ici] at hx
    have hx₀ : t₀ < x := lt_of_le_of_lt ht₀₁ hx
    have hγd : HasDerivAt γ (deriv γ x) x :=
      ((hγdiff _ hx₀.le).differentiableAt (Ici_mem_nhds hx₀)).hasDerivAt
    have hpd := prop_4_hasDeriv_p t₀ γ p hγdiff hp hx₀
    convert (hγd.mul hpd).hasDerivWithinAt using 1 <;> ring
  · intro x hx
    rw [interior_Ici] at hx
    have hx₀ : t₀ ≤ x := ht₀₁.trans hx.le
    have hγx : 0 < γ x := (hpos x hx₀).1
    have hpx : 0 < p x := (hpos x hx₀).2
    have hsq : 0 < γ x ^ 2 := sq_pos_of_pos hγx
    have hcoef : 0 < deriv γ x + γ x ^ 2 := by
      have h := hApos x hx.le
      calc
        deriv γ x + γ x ^ 2 = (deriv γ x / γ x ^ 2 + 1) * γ x ^ 2 := by
          field_simp [ne_of_gt hsq]
        _ > 0 := mul_pos h hsq
    have hnonneg : 0 ≤ (deriv γ x + γ x ^ 2) * p x :=
      mul_nonneg hcoef.le hpx.le
    convert hnonneg using 1 <;> ring

private theorem prop_4_p_le_affine_of_gamma_mul_p_le
    (t₀ t₁ : ℝ) (γ p : ℝ → ℝ)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (ht₀₁ : t₀ ≤ t₁) {M : ℝ}
    (hM : ∀ s ≥ t₁, γ s * p s ≤ M) :
    ∀ t ≥ t₁, p t ≤ p t₁ + M * (t - t₁) := by
  have hcont : ContinuousOn (fun x => p x - M * x) (Set.Ici t₁) :=
    ((prop_4_p_continuousOn t₀ γ p hγdiff hp).mono
      (fun x hx => ht₀₁.trans hx)).sub (continuousOn_const.mul continuousOn_id)
  have hanti : AntitoneOn (fun x => p x - M * x) (Set.Ici t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁) hcont
    · intro x hx
      rw [interior_Ici] at hx
      have hx₀ : t₀ < x := lt_of_le_of_lt ht₀₁ hx
      have hpd := prop_4_hasDeriv_p t₀ γ p hγdiff hp hx₀
      convert (hpd.sub ((hasDerivAt_const x M).mul (hasDerivAt_id x))).hasDerivWithinAt using 1 <;> ring
    · intro x hx
      rw [interior_Ici] at hx
      linarith [hM x hx.le]
  intro t ht
  have h := hanti (by simpa using le_rfl) (by simpa using ht) ht
  linarith

private theorem prop_4_not_integrableOn_Ici_inv_affine {a k m : ℝ}
    (hk : 0 < k) (hm : 0 < m) :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ => (k + m * (t - a))⁻¹) (Set.Ici a) := by
  intro h
  let R : ℝ := max a 1
  have hRa : a ≤ R := le_max_left _ _
  have hRone : 1 ≤ R := le_max_right _ _
  have htail : MeasureTheory.IntegrableOn (fun t : ℝ => (k + m * (t - a))⁻¹)
      (Set.Ici R) := h.mono_set (Set.Ici_subset_Ici.mpr hRa)
  let C : ℝ := m + |k - m * a|
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hcompare : ∀ t ≥ R, t⁻¹ ≤ C * (k + m * (t - a))⁻¹ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hRone.trans ht)
    have hdenpos : 0 < k + m * (t - a) := by
      have hta : 0 ≤ t - a := sub_nonneg.mpr (hRa.trans ht)
      positivity
    have hdenle : k + m * (t - a) ≤ C * t := by
      have hz : k - m * a ≤ |k - m * a| := le_abs_self _
      have hzt : |k - m * a| ≤ |k - m * a| * t := by
        nlinarith [abs_nonneg (k - m * a)]
      calc
        k + m * (t - a) = m * t + (k - m * a) := by ring
        _ ≤ m * t + |k - m * a| := by linarith
        _ ≤ m * t + |k - m * a| * t := by linarith
        _ = C * t := by dsimp [C]; ring
    have hinv : (C * t)⁻¹ ≤ (k + m * (t - a))⁻¹ :=
      (inv_le_inv₀ (mul_pos hC htpos) hdenpos).mpr hdenle
    calc
      t⁻¹ = C * (C * t)⁻¹ := by field_simp [ne_of_gt hC, ne_of_gt htpos]
      _ ≤ C * (k + m * (t - a))⁻¹ := mul_le_mul_of_nonneg_left hinv hC.le
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => t⁻¹)
      (MeasureTheory.volume.restrict (Set.Ici R)) := by
    apply (continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one (hRone.trans hx))).aestronglyMeasurable
    exact measurableSet_Ici
  have hintegrable : MeasureTheory.Integrable (fun t : ℝ => t⁻¹)
      (MeasureTheory.volume.restrict (Set.Ici R)) := by
    apply (htail.integrable.const_mul C).mono' hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    simpa [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (hRone.trans ht)),
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le zero_lt_one (hRone.trans ht))))] using
      hcompare t ht
  exact not_integrableOn_Ici_inv hintegrable

/-- The growth conclusion of Proposition 2.5(ii), reconstructed locally so
this item does not depend on the currently unbuildable predecessor module. -/
private theorem prop_4_gamma_mul_p_tendsto_atTop (t₀ : ℝ) (γ p : ℝ → ℝ) (c : ℝ)
    (hc : 0 ≤ c ∧ c < 1)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hγ : Filter.Tendsto (fun t => deriv γ t / γ t ^ 2) Filter.atTop (nhds (-c))) :
    Filter.Tendsto (fun t => γ t * p t) Filter.atTop Filter.atTop := by
  let d : ℝ := (c + 1) / 2
  have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith [hc.1]
  have hd_lt_one : d < 1 := by dsimp [d]; linarith [hc.2]
  have hbound_eventually : ∀ᶠ t in Filter.atTop, -d ≤ deriv γ t / γ t ^ 2 := by
    apply hγ.eventually
    filter_upwards [eventually_gt_nhds (show -d < -c by
      dsimp [d]
      linarith [hc.2])] with y hy
    exact hy.le
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hbound_eventually
  let t₁ : ℝ := max t₀ b
  have ht₀t₁ : t₀ ≤ t₁ := le_max_left _ _
  have hbt₁ : b ≤ t₁ := le_max_right _ _
  have hbound : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -d := by
    intro t ht
    exact hb t (hbt₁.trans ht)
  have hreciprocal : ∀ {t : ℝ}, t₁ ≤ t →
      (γ t)⁻¹ - (γ t₁)⁻¹ ≤ d * (t - t₁) := by
    intro t ht
    exact prop_4_reciprocal_gamma_interval_bound
      (fun x hx => (hpos x hx).1) hγdiff ht₀t₁ hbound ht
  have hApos : ∀ t ≥ t₁, 0 < deriv γ t / γ t ^ 2 + 1 := by
    intro t ht
    linarith [hbound t ht, hd_lt_one]
  have hmono : MonotoneOn (fun t => γ t * p t) (Set.Ici t₁) :=
    prop_4_gamma_mul_p_monotoneOn t₀ t₁ γ p hpos hγdiff hp ht₀t₁ hApos
  let v : ℝ → ℝ := fun x => γ (max t₁ x) * p (max t₁ x)
  have hvmono : Monotone v := by
    intro x y hxy
    exact hmono (show t₁ ≤ max t₁ x from le_max_left _ _)
      (show t₁ ≤ max t₁ y from le_max_left _ _) (max_le_max_left _ hxy)
  have hvunbdd : ¬ BddAbove (Set.range v) := by
    rintro ⟨M, hM⟩
    have hMtail : ∀ t ≥ t₁, γ t * p t ≤ M := by
      intro t ht
      have h := hM (Set.mem_range_self t)
      simpa [v, max_eq_right ht] using h
    have hMpos : 0 < M := by
      have hprod : 0 < γ t₁ * p t₁ :=
        mul_pos (hpos t₁ ht₀t₁).1 (hpos t₁ ht₀t₁).2
      exact lt_of_lt_of_le hprod (hMtail t₁ le_rfl)
    have hKpos : 0 < p t₁ := (hpos t₁ ht₀t₁).2
    have hpbound : ∀ t ≥ t₁, p t ≤ p t₁ + M * (t - t₁) :=
      prop_4_p_le_affine_of_gamma_mul_p_le t₀ t₁ γ p hγdiff hp ht₀t₁ hMtail
    have hptail : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₁) :=
      h₀.mono_set (Set.Ici_subset_Ici.mpr ht₀t₁)
    have haffpos : ∀ t ∈ Set.Ici t₁, 0 < p t₁ + M * (t - t₁) := by
      intro t ht
      have : 0 ≤ t - t₁ := sub_nonneg.mpr ht
      positivity
    have haffmeas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => (p t₁ + M * (t - t₁))⁻¹)
        (MeasureTheory.volume.restrict (Set.Ici t₁)) := by
      apply (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).inv₀
          (fun x hx => ne_of_gt (haffpos x hx)) |>.aestronglyMeasurable
      exact measurableSet_Ici
    have haffint : MeasureTheory.IntegrableOn
        (fun t : ℝ => (p t₁ + M * (t - t₁))⁻¹) (Set.Ici t₁) := by
      change MeasureTheory.Integrable (fun t : ℝ => (p t₁ + M * (t - t₁))⁻¹)
        (MeasureTheory.volume.restrict (Set.Ici t₁))
      refine hptail.integrable.mono' haffmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have hpinv : (p t₁ + M * (t - t₁))⁻¹ ≤ (p t)⁻¹ :=
        (inv_le_inv₀ (haffpos t ht) (hpos t (ht₀t₁.trans ht)).2).mpr (hpbound t ht)
      simpa [Real.norm_eq_abs,
        abs_of_pos (haffpos t ht),
        abs_of_nonneg (inv_nonneg.mpr (le_of_lt (haffpos t ht)))] using hpinv
    exact prop_4_not_integrableOn_Ici_inv_affine hKpos hMpos haffint
  have hvtop : Filter.Tendsto v Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone' hvmono hvunbdd
  apply hvtop.congr'
  filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
  simp [v, max_eq_right ht]

/-- Proposition 2.6 gives the asymptotic equivalent of the tail kernel. -/
theorem prop_4 (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c ∧ c < 1)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hγ : Filter.Tendsto (fun t => deriv γ t / γ t ^ 2) Filter.atTop (nhds (-c))) :
    Filter.Tendsto (fun t => Γ t / (1 / ((1 - c) * γ t))) Filter.atTop (nhds 1) := by
  let F : ℝ → ℝ := fun t => ∫ s in Set.Ioi t, (p s)⁻¹
  let g : ℝ → ℝ := fun t => (γ t * p t)⁻¹
  let A : ℝ → ℝ := fun t => deriv γ t / γ t ^ 2 + 1
  have hLpos : 0 < 1 - c := by linarith [hc.2]
  have hLne : 1 - c ≠ 0 := ne_of_gt hLpos
  have hA : Filter.Tendsto A Filter.atTop (nhds (1 - c)) := by
    dsimp [A]
    convert hγ.add tendsto_const_nhds using 1 <;> ring
  have hAevent : ∀ᶠ x in Filter.atTop, 0 < A x := by
    apply hA.eventually
    exact eventually_gt_nhds hLpos
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hAevent
  let a : ℝ := max t₀ b + 1
  have hxa : ∀ x ∈ Set.Ioi a, t₀ < x ∧ 0 < A x := by
    intro x hx
    have hxb : b ≤ x := by
      exact le_of_lt <| calc
        b ≤ max t₀ b := le_max_right _ _
        _ < max t₀ b + 1 := lt_add_one _
        _ < x := by simpa [a] using hx
    have hxt₀ : t₀ < x := by
      calc
        t₀ ≤ max t₀ b := le_max_left _ _
        _ < max t₀ b + 1 := lt_add_one _
        _ < x := by simpa [a] using hx
    exact ⟨hxt₀, hb x hxb⟩
  have h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀) := by
    let δ : ℝ := (1 - c) / 2
    have hδ : 0 < δ := half_pos hLpos
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (hA.eventually (eventually_gt_nhds
      (show δ < 1 - c by dsimp [δ]; linarith)))
    let a : ℝ := max t₀ b + 1
    have ha₀ : t₀ < a := (le_max_left t₀ b).trans_lt (lt_add_one _)
    have haB : b ≤ a := (le_max_right t₀ b).trans (le_add_of_nonneg_right zero_le_one)
    let f : ℝ → ℝ := fun s => (p s)⁻¹
    have hfcont : ContinuousOn f (Set.Ici t₀) :=
      (prop_4_p_continuousOn t₀ γ p hγdiff hp).inv₀ (fun s hs => ne_of_gt (hpos s hs).2)
    have hlocal (T : ℝ) (hT : a ≤ T) : IntervalIntegrable f MeasureTheory.volume a T :=
      (hfcont.mono fun _ hs => ha₀.le.trans hs.1).intervalIntegrable_of_Icc hT
    have hgcont : ContinuousOn g (Set.Ici t₀) :=
      (hγdiff.continuousOn.mul (prop_4_p_continuousOn t₀ γ p hγdiff hp)).inv₀
        (fun s hs => mul_ne_zero (ne_of_gt (hpos s hs).1) (ne_of_gt (hpos s hs).2))
    have hpartial (T : ℝ) (hT : a ≤ T) : (∫ s in a..T, f s) ≤ g a / δ := by
      let Q : ℝ → ℝ := fun t => ∫ s in a..t, f s
      have hQcont : ContinuousOn Q (Set.Icc a T) := by
        simpa [Q, Set.uIcc_of_le hT] using
          intervalIntegral.continuousOn_primitive_interval' (hlocal T hT)
            (show a ∈ Set.uIcc a T by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
      have hD (t : ℝ) (ht : t ∈ interior (Set.Icc a T)) :
          ∃ D ≤ 0, HasDerivAt (fun u => g u + δ * Q u) D t := by
        rw [interior_Icc] at ht
        have ht₀ := ha₀.trans ht.1
        have hf := hfcont.mono Set.Ioi_subset_Ici_self
        have hQD : HasDerivAt Q (f t) t :=
          intervalIntegral.integral_hasDerivAt_right (hlocal t ht.1.le)
            (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht₀)
            (hf.continuousAt (Ioi_mem_nhds ht₀))
        have hgD : HasDerivAt g (-A t * f t) t :=
          prop_4_hasDeriv_inv_gamma_mul_p t₀ γ p hpos hγdiff hp ht₀
        refine ⟨-A t * f t + δ * f t, ?_, hgD.add (hQD.const_mul δ)⟩
        have hle := mul_le_mul_of_nonneg_right (hb t (haB.trans ht.1.le)).le
          (inv_nonneg.mpr (hpos t ht₀.le).2.le : 0 ≤ f t)
        linarith
      have hmono : AntitoneOn (fun u => g u + δ * Q u) (Set.Icc a T) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          ((hgcont.mono fun _ hs => ha₀.le.trans hs.1).add (hQcont.const_mul δ))
        · intro t ht
          obtain ⟨D, _, hd⟩ := hD t ht
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          obtain ⟨D, hle, hd⟩ := hD t ht
          change deriv (fun u => g u + δ * Q u) t ≤ 0
          rw [hd.deriv]
          exact hle
      have h := hmono (show a ∈ Set.Icc a T from ⟨le_rfl, hT⟩)
        (show T ∈ Set.Icc a T from ⟨hT, le_rfl⟩) hT
      have hgT : 0 ≤ g T := inv_nonneg.mpr
        (mul_nonneg (hpos T (ha₀.le.trans hT)).1.le (hpos T (ha₀.le.trans hT)).2.le)
      have h' : g T + δ * (∫ s in a..T, f s) ≤ g a := by simpa [Q] using h
      apply (le_div_iff₀ hδ).mpr
      linarith
    have htail : MeasureTheory.IntegrableOn f (Set.Ioi a) := by
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (g a / δ) a ?_
        (Filter.tendsto_id : Filter.Tendsto (id : ℝ → ℝ) Filter.atTop Filter.atTop) ?_
      · intro T
        change MeasureTheory.IntegrableOn f (Set.Ioc a T)
        by_cases hT : a ≤ T
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hlocal T hT)
        · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
          exact MeasureTheory.integrableOn_empty
      · filter_upwards [Filter.eventually_ge_atTop a] with T hT
        refine le_trans ?_ (hpartial T hT)
        apply le_of_eq
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        change t ∈ Set.uIoc a T at ht
        rw [Set.uIoc_of_le hT] at ht
        exact Real.norm_of_nonneg (inv_nonneg.mpr (hpos t (ha₀.le.trans ht.1.le)).2.le)
    have hhead : MeasureTheory.IntegrableOn f (Set.Icc t₀ a) :=
      (hfcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hset : Set.Icc t₀ a ∪ Set.Ioi a = Set.Ici t₀ := by
      ext t
      constructor
      · rintro (ht | ht)
        · exact ht.1
        · exact ha₀.le.trans ht.le
      · intro ht
        by_cases h : t ≤ a
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (lt_of_not_ge h)
    simpa only [hset] using hhead.union htail
  have hFderiv : ∀ x ∈ Set.Ioi a, HasDerivAt F (-(p x)⁻¹) x := by
    intro x hx
    have hxt := (hxa x hx).1
    have hpne : p x ≠ 0 := ne_of_gt (hpos x hxt.le).2
    have hpd := prop_4_hasDeriv_p t₀ γ p hγdiff hp hxt
    have hqcont : ContinuousAt (fun s => (p s)⁻¹) x := hpd.continuousAt.inv₀ hpne
    have hqmeas : StronglyMeasurableAtFilter (fun s => (p s)⁻¹) (nhds x)
        MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy => (prop_4_hasDeriv_p t₀ γ p hγdiff hp hy).continuousAt.inv₀
          (ne_of_gt (hpos y hy.le).2)) x hxt
    simpa [F] using prop_4_hasDeriv_tail (a := t₀) hxt h₀ hqmeas hqcont
  have hgderiv : ∀ x ∈ Set.Ioi a, HasDerivAt g (-A x * (p x)⁻¹) x := by
    intro x hx
    have hxt := (hxa x hx).1
    simpa [g, A] using prop_4_hasDeriv_inv_gamma_mul_p t₀ γ p hpos hγdiff hp hxt
  have hgnz : ∀ x ∈ Set.Ioi a, -A x * (p x)⁻¹ ≠ 0 := by
    intro x hx
    have hAx : A x ≠ 0 := ne_of_gt (hxa x hx).2
    have hpne : p x ≠ 0 := ne_of_gt (hpos x (hxa x hx).1.le).2
    exact mul_ne_zero (neg_ne_zero.mpr hAx) (inv_ne_zero hpne)
  have hFzero : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using prop_4_tendsto_tail_zero h₀
  have hgtop : Filter.Tendsto (fun t => γ t * p t) Filter.atTop Filter.atTop :=
    prop_4_gamma_mul_p_tendsto_atTop t₀ γ p c hc hpos hγdiff hp h₀ hγ
  have hgzero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun t => (γ t * p t)⁻¹) Filter.atTop (nhds 0)
    exact hgtop.inv_tendsto_atTop
  have hderivquot : Filter.Tendsto (fun x => (-(p x)⁻¹) / (-A x * (p x)⁻¹))
      Filter.atTop (nhds ((1 - c)⁻¹)) := by
    have hAinv : Filter.Tendsto (fun x => (A x)⁻¹) Filter.atTop (nhds ((1 - c)⁻¹)) :=
      hA.inv₀ hLne
    apply hAinv.congr'
    filter_upwards [Filter.eventually_gt_atTop a] with x hx
    have hAx : A x ≠ 0 := ne_of_gt (hxa x hx).2
    have hpne : p x ≠ 0 := ne_of_gt (hpos x (hxa x hx).1.le).2
    field_simp [hAx, hpne]
  have hquot : Filter.Tendsto (fun t => F t / g t) Filter.atTop
      (nhds ((1 - c)⁻¹)) :=
    HasDerivAt.lhopital_zero_atTop_on_Ioi hFderiv hgderiv hgnz hFzero hgzero hderivquot
  have hΓF : ∀ t ≥ t₀, Γ t = p t * F t := by
    intro t ht
    rw [hΓ t ht]
    have hi : (fun s => if t ≤ s then (p s)⁻¹ else 0) =
        (Set.Ici t).indicator (fun s => (p s)⁻¹) := by
      ext s
      simp [Set.indicator, Set.mem_Ici]
    rw [hi, MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hscaled := hquot.const_mul (1 - c)
  have hscaled' : Filter.Tendsto (fun t => (1 - c) * (F t / g t)) Filter.atTop (nhds 1) := by
    simpa [hLne] using hscaled
  apply hscaled'.congr'
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  rw [hΓF t ht]
  have hγne : γ t ≠ 0 := ne_of_gt (hpos t ht).1
  have hpne : p t ≠ 0 := ne_of_gt (hpos t ht).2
  dsimp [g]
  field_simp [hγne, hpne, hLne]
