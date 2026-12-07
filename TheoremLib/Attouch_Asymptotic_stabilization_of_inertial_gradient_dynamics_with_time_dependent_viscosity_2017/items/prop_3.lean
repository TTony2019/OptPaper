import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

/-- Integrating the logarithmic-derivative lower bound gives the affine
upper bound for the reciprocal damping coefficient. -/
private theorem prop_3_compare_increment {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hf : ContinuousOn f (Set.Icc a b))
    (hD : ∀ t ∈ Set.Ioo a b, ∃ d ≤ f t, HasDerivAt F d t) :
    F b - F a ≤ ∫ t in a..b, f t := by
  let P : ℝ → ℝ := fun u => ∫ t in a..u, f t
  have hP : ContinuousOn P (Set.Icc a b) := by
    simpa [P, Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' (hf.intervalIntegrable_of_Icc hab)
        (show a ∈ Set.uIcc a b by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
  have hderiv (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      ∃ d ≤ 0, HasDerivAt (fun u => F u - P u) d t := by
    rw [interior_Icc] at ht
    have hfc : ContinuousOn f (Set.Ioo a b) := hf.mono Set.Ioo_subset_Icc_self
    have hi : IntervalIntegrable f MeasureTheory.volume a t :=
      (hf.mono (fun _ (hs : _ ∈ Set.Icc a t) => ⟨hs.1, hs.2.trans ht.2.le⟩)).intervalIntegrable_of_Icc ht.1.le
    have hp : HasDerivAt P (f t) t :=
      intervalIntegral.integral_hasDerivAt_right hi
        (hfc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hfc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    obtain ⟨d, hle, hd⟩ := hD t ht
    exact ⟨d - f t, sub_nonpos.mpr hle, hd.sub hp⟩
  have hm : AntitoneOn (fun u => F u - P u) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hF.sub hP)
    · intro t ht
      obtain ⟨d, _, hd⟩ := hderiv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hle, hd⟩ := hderiv t ht
      simpa [hd.deriv] using hle
  have h := hm (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩) hab
  simp [P] at h
  linarith

private theorem reciprocal_gamma_interval_bound_local
    {t₀ t₁ c : ℝ} {γ : ℝ → ℝ}
    (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (ht₁ : t₀ ≤ t₁)
    (hγ : ∀ t ≥ t₁, deriv γ t / (γ t)^2 ≥ -c)
    {t : ℝ} (ht : t₁ ≤ t) :
    (γ t)⁻¹ - (γ t₁)⁻¹ ≤ c * (t - t₁) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let r : ℝ → ℝ := fun x => (γ x)⁻¹
  have hcont : ContinuousOn r (Set.Icc t₁ t) := by
    apply (hγdiff.continuousOn.mono (fun x hx => ht₁.trans hx.1)).inv₀
    · intro x hx
      exact ne_of_gt (hpos x (ht₁.trans hx.1))
  have hderiv : ∀ x ∈ Set.Ioo t₁ t, deriv r x ≤ c := by
    intro x hx
    have hx₀ : t₀ ≤ x := ht₁.trans hx.1.le
    have hγx : γ x ≠ 0 := ne_of_gt (hpos x hx₀)
    have hdiff : DifferentiableAt ℝ γ x := by
      apply (hγdiff x hx₀).differentiableAt
      exact Ici_mem_nhds (lt_of_le_of_lt ht₁ hx.1)
    have hinv := hdiff.hasDerivAt.inv hγx
    have hformula : deriv r x = - deriv γ x / (γ x)^2 := by
      simpa [r, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc] using hinv.deriv
    rw [hformula]
    rw [neg_div]
    linarith [hγ x hx.1.le]
  have hcmp := prop_3_compare_increment ht.le hcont (continuousOn_const (c := c))
    (fun x hx => ⟨deriv r x, hderiv x hx, by
      have hd := (hγdiff x (ht₁.trans hx.1.le)).differentiableAt
        (Ici_mem_nhds (lt_of_le_of_lt ht₁ hx.1))
      exact ((hd.hasDerivAt.inv (ne_of_gt (hpos x (ht₁.trans hx.1.le)))).differentiableAt
        : DifferentiableAt ℝ r x).hasDerivAt⟩)
  simpa [r, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hcmp

private theorem gamma_primitive_tendsto_atTop_local
    {t₀ t₁ c : ℝ} {γ : ℝ → ℝ}
    (hc : 0 ≤ c) (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀)) (ht₁ : t₀ ≤ t₁)
    (hγ : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c) :
    Filter.Tendsto (fun t => ∫ s in t₁..t, γ s) Filter.atTop Filter.atTop := by
  let K : ℝ := (γ t₁)⁻¹
  have hK : 0 < K := inv_pos.mpr (hpos t₁ ht₁)
  have hlower : ∀ t ≥ t₁, (K + c * (t - t₁))⁻¹ ≤ γ t := by
    intro t ht
    have hrec := reciprocal_gamma_interval_bound_local hpos hγdiff ht₁ hγ ht
    have hden : 0 < K + c * (t - t₁) := by
      have htail : 0 ≤ t - t₁ := sub_nonneg.mpr ht
      have hmul : 0 ≤ c * (t - t₁) := mul_nonneg hc htail
      linarith
    have hγt : 0 < γ t := hpos t (ht₁.trans ht)
    have hupper : (γ t)⁻¹ ≤ K + c * (t - t₁) := by
      dsimp [K]
      linarith
    have hinv := one_div_le_one_div_of_le (inv_pos.mpr hγt) hupper
    simpa [one_div_one_div] using hinv
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0` the comparison is the positive constant `K⁻¹`.
    have hconst : ∀ t ≥ t₁, K⁻¹ ≤ γ t := by
      intro t ht
      simpa using hlower t ht
    have hKinv : 0 < K⁻¹ := inv_pos.mpr hK
    have hcomp : ∀ t ≥ t₁, (∫ s in t₁..t, K⁻¹) ≤ ∫ s in t₁..t, γ s := by
      intro t ht
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht
      · exact intervalIntegrable_const
      · exact (hγdiff.continuousOn.mono (fun s hs => ht₁.trans hs.1)).intervalIntegrable_of_Icc ht
      · intro s hs
        exact hconst s (le_of_lt hs.1)
    have hsub : Filter.Tendsto (fun t : ℝ => t - t₁) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (B + t₁)] with t ht
      linarith
    have hlinear : Filter.Tendsto (fun t : ℝ => K⁻¹ * (t - t₁))
        Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop hKinv hsub
    apply Filter.tendsto_atTop_mono' Filter.atTop ?_ hlinear
    filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
    calc
      K⁻¹ * (t - t₁) = ∫ s in t₁..t, K⁻¹ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ ∫ s in t₁..t, γ s := hcomp t ht
  · -- For `c > 0`, substitute `u = K + c * (s - t₁)` and use its logarithm.
    have haffpos : ∀ s ≥ t₁, 0 < K + c * (s - t₁) := by
      intro s hs
      have htail : 0 ≤ s - t₁ := sub_nonneg.mpr hs
      have hmul : 0 ≤ c * (s - t₁) := mul_nonneg hc.le htail
      linarith
    have hcomp : ∀ t ≥ t₁,
        (∫ s in t₁..t, (K + c * (s - t₁))⁻¹) ≤ ∫ s in t₁..t, γ s := by
      intro t ht
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht
      · exact ((continuousOn_const.add
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).inv₀
          (fun s hs => ne_of_gt (haffpos s hs.1))).intervalIntegrable_of_Icc ht
      · exact (hγdiff.continuousOn.mono (fun s hs => ht₁.trans hs.1)).intervalIntegrable_of_Icc ht
      · intro s hs
        exact hlower s (le_of_lt hs.1)
    have hformula : ∀ t ≥ t₁,
        (∫ s in t₁..t, (K + c * (s - t₁))⁻¹) =
          c⁻¹ * (Real.log (K + c * (t - t₁)) - Real.log K) := by
      intro t ht
      let A : ℝ → ℝ := fun s => K + c * (s - t₁)
      have hAderiv : ∀ s : ℝ, HasDerivAt A c s := by
        intro s
        dsimp [A]
        convert (hasDerivAt_const s K).add
          ((hasDerivAt_const s c).mul ((hasDerivAt_id s).sub_const t₁)) using 1 <;> ring
      have hApos : ∀ s ∈ Set.uIcc t₁ t, 0 < A s := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact haffpos s hs.1
      have hAinvcont : ContinuousOn (fun u : ℝ => u⁻¹) (A '' Set.uIcc t₁ t) := by
        apply continuousOn_inv₀.mono
        rintro u ⟨s, hs, rfl⟩
        exact ne_of_gt (hApos s hs)
      have hsubst := intervalIntegral.integral_comp_mul_deriv'
        (a := t₁) (b := t) (f := A) (f' := fun _ : ℝ => c)
        (g := fun u : ℝ => u⁻¹)
        (fun s hs => hAderiv s) (continuousOn_const) (by
          simpa only using hAinvcont)
      have hmul : (∫ s in t₁..t, (A s)⁻¹) * c =
          ∫ u in A t₁..A t, u⁻¹ := by
        rw [← intervalIntegral.integral_mul_const]
        simpa [Function.comp_def] using hsubst
      have hinv : (∫ u in A t₁..A t, u⁻¹) = Real.log (A t / A t₁) :=
        integral_inv_of_pos (hApos t₁ (by simp [ht]))
          (hApos t (by simp [ht]))
      have hAt₁ : A t₁ = K := by
        dsimp [A]
        ring
      calc
        (∫ s in t₁..t, (K + c * (s - t₁))⁻¹) =
            c⁻¹ * ((∫ s in t₁..t, (A s)⁻¹) * c) := by
              dsimp [A]
              field_simp [ne_of_gt hc]
        _ = c⁻¹ * (∫ u in A t₁..A t, u⁻¹) := by rw [hmul]
        _ = c⁻¹ * Real.log (A t / A t₁) := by rw [hinv]
        _ = c⁻¹ * (Real.log (K + c * (t - t₁)) - Real.log K) := by
              rw [Real.log_div (ne_of_gt (hApos t (by simp [ht])))
                (ne_of_gt (hApos t₁ (by simp [ht]))), hAt₁]
    have hsub : Filter.Tendsto (fun t : ℝ => t - t₁) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (B + t₁)] with t ht
      linarith
    have hlinear : Filter.Tendsto (fun t : ℝ => K + c * (t - t₁))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop K
        (Filter.Tendsto.const_mul_atTop hc hsub)
    have hlog : Filter.Tendsto (fun t : ℝ =>
        Real.log (K + c * (t - t₁)) - Real.log K) Filter.atTop Filter.atTop :=
      by
        simpa [sub_eq_add_neg, add_comm] using Filter.tendsto_atTop_add_const_left Filter.atTop
          (-Real.log K) (Real.tendsto_log_atTop.comp hlinear)
    have hcmp : Filter.Tendsto (fun t : ℝ =>
        ∫ s in t₁..t, (K + c * (s - t₁))⁻¹) Filter.atTop Filter.atTop := by
      have := Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hlog
      apply this.congr'
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      exact (hformula t ht).symm
    apply Filter.tendsto_atTop_mono' Filter.atTop ?_ hcmp
    filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
    exact hcomp t ht

/-- The integrating-factor formula is differentiable in the interior of its
tail.  This is kept separate because both product estimates below use it. -/
private theorem p_hasDerivAt_local (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ∀ t > t₀, HasDerivAt p (γ t * p t) t := by
  intro t ht
  have hγcont : ContinuousOn γ (Set.Ici t₀) := hγ.continuousOn
  have hint : IntervalIntegrable γ MeasureTheory.volume t₀ t :=
    (hγcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hγIoi : ContinuousOn γ (Set.Ioi t₀) :=
    hγcont.mono Set.Ioi_subset_Ici_self
  have hdint : HasDerivAt (fun u : ℝ => ∫ s in t₀..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hγIoi.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hγIoi.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hexp := hdint.exp
  have hfun : p = (fun u : ℝ => Real.exp (∫ s in t₀..u, γ s)) := by
    funext u
    exact hp u
  rw [hfun]
  convert hexp using 1 <;> ring

private theorem p_continuousOn_local (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ContinuousOn p (Set.Ici t₀) := by
  intro t ht
  change t₀ ≤ t at ht
  rcases ht.eq_or_lt with rfl | ht
  · have hint : IntervalIntegrable γ MeasureTheory.volume t₀ t₀ := by
      rw [intervalIntegrable_iff]
      simp
    have hγcont : ContinuousOn γ (Set.Ici t₀) := hγ.continuousOn
    have hγIoi : ContinuousOn γ (Set.Ioi t₀) :=
      hγcont.mono Set.Ioi_subset_Ici_self
    have hd : HasDerivWithinAt (fun u : ℝ => ∫ s in t₀..u, γ s) (γ t₀)
        (Set.Ici t₀) t₀ :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (hγIoi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀)
        ((hγcont.continuousWithinAt Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
    have hfun : p = (fun u : ℝ => Real.exp (∫ s in t₀..u, γ s)) := by
      funext u
      exact hp u
    rw [hfun]
    exact hd.exp.continuousWithinAt
  · exact (p_hasDerivAt_local t₀ γ p hγ hp t ht).continuousAt.continuousWithinAt

/-- The reciprocal integrating factor has the derivative used in the compact
tail estimate of Proposition 2.5(iii). -/
private theorem inv_gamma_mul_p_hasDerivAt_local (t₀ : ℝ) (γ p : ℝ → ℝ)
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
    simpa only [Pi.mul_apply] using hγd.mul (p_hasDerivAt_local t₀ γ p hγdiff hp t ht)
  have hinv := hprod.inv (mul_ne_zero hγne hpne)
  convert hinv using 1
  field_simp <;> ring

/-- Logarithmic form of the product derivative.  This isolates the exact
calculus identity needed to prove divergence of `γ * p`. -/
private theorem log_gamma_mul_p_hasDerivAt_local (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun x => Real.log (γ x * p x))
      (deriv γ t / γ t + γ t) t := by
  have hγne : γ t ≠ 0 := ne_of_gt (hpos t ht.le).1
  have hpne : p t ≠ 0 := ne_of_gt (hpos t ht.le).2
  have hγd : HasDerivAt γ (deriv γ t) t :=
    ((hγdiff _ ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  have hprod : HasDerivAt (fun x => γ x * p x)
      (deriv γ t * p t + γ t * (γ t * p t)) t := by
    simpa only [Pi.mul_apply] using hγd.mul (p_hasDerivAt_local t₀ γ p hγdiff hp t ht)
  have hlog := hprod.log (mul_ne_zero hγne hpne)
  convert hlog using 1
  field_simp [hγne, hpne]

/-- Compact-interval logarithmic growth estimate for the integrating-factor
product.  Endpoints are handled through `derivWithin`, rather than by using
the interior derivative formula at a closed endpoint. -/
private theorem log_gamma_mul_p_interval_lower_local
    {t₀ t₁ c : ℝ} {γ p : ℝ → ℝ}
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (ht₁ : t₀ ≤ t₁) (hγ : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c)
    {a b : ℝ} (ha : t₁ ≤ a) (hab : a ≤ b) :
    (1 - c) * (∫ x in a..b, γ x) ≤
      Real.log (γ b * p b) - Real.log (γ a * p a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let L : ℝ → ℝ := fun x => Real.log (γ x * p x)
  have ha₀ : t₀ ≤ a := ht₁.trans ha
  have hγcont : ContinuousOn γ (Set.Icc a b) :=
    hγdiff.continuousOn.mono (fun x hx => ha₀.trans hx.1)
  have hpcont : ContinuousOn p (Set.Icc a b) :=
    (p_continuousOn_local t₀ γ p hγdiff hp).mono (fun x hx => ha₀.trans hx.1)
  have hLcont : ContinuousOn L (Set.Icc a b) := by
    apply (hγcont.mul hpcont).log
    intro x hx
    exact ne_of_gt (mul_pos (hpos x (ha₀.trans hx.1)).1 (hpos x (ha₀.trans hx.1)).2)
  have hcmp := prop_3_compare_increment hab.le hLcont.neg (hγcont.const_mul (-(1-c)))
    (fun x hx => by
      have hx₀ := lt_of_le_of_lt ha₀ hx.1
      have hxγ := (hpos x hx₀.le).1
      have hd := (log_gamma_mul_p_hasDerivAt_local t₀ γ p hpos hγdiff hp hx₀).neg
      refine ⟨_, ?_, hd⟩
      have hcoef : 1-c ≤ deriv γ x / γ x ^ 2 + 1 := by linarith [hγ x (ha.trans hx.1.le)]
      have hm := mul_le_mul_of_nonneg_right hcoef hxγ.le
      have he : (deriv γ x / γ x ^ 2 + 1) * γ x = deriv γ x / γ x + γ x := by
        field_simp [ne_of_gt hxγ]
      rw [he] at hm
      linarith)
  rw [intervalIntegral.integral_const_mul] at hcmp
  dsimp [L] at hcmp
  linarith

/-- A nonnegative continuous function with uniformly bounded finite tail
primitives is integrable on that tail. -/
private theorem integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local
    {a : ℝ} {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ici a))
    (hnonneg : ∀ x ≥ a, 0 ≤ f x) (B : ℝ)
    (hbound : ∀ b ≥ a, ∫ x in a..b, f x ≤ B) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded B a
    (b := fun x : ℝ => x) ?_ Filter.tendsto_id ?_
  · intro b
    exact ((hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · filter_upwards [Filter.eventually_ge_atTop a] with b hb
    have hnorm : (∫ x in a..b, ‖f x‖) = ∫ x in a..b, f x := by
      rw [intervalIntegral.integral_of_le hb]
      rw [intervalIntegral.integral_of_le hb]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.norm_of_nonneg (hnonneg x hx.1.le)
    rw [hnorm]
    exact hbound b hb

/-- Differentiating the defining tail of `Γ` in the interior.  This is the
local form of the computation in Proposition 2.1, kept here because this item
is checked without compiling that earlier item. -/
private theorem gamma_hasDerivAt_local (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hpInv : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t > t₀, HasDerivAt Γ (γ t * Γ t - 1) t := by
  intro t ht
  have hpderiv := p_hasDerivAt_local t₀ γ p hγ hp t ht
  have hpne : p t ≠ 0 := by
    rw [hp t]
    exact ne_of_gt (Real.exp_pos _)
  let f : ℝ → ℝ := fun s => (p s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hpcont : ContinuousOn p (Set.Ici t₀) := p_continuousOn_local t₀ γ p hγ hp
  have hfcont : ContinuousOn f (Set.Ici t₀) := by
    intro u hu
    apply (hpcont u hu).inv₀
    rw [hp u]
    exact ne_of_gt (Real.exp_pos _)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhds t] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hpInv.mono_set (fun x hx => le_trans ht.le (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hpInv.mono_set (fun x hx => by
        show t₀ ≤ x
        exact (show t₀ < u from hu).le.trans (show u < x from hx).le)
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hint : IntervalIntegrable f MeasureTheory.volume t t := by simp
  have hfAt : ContinuousAt f t :=
    hfcont.continuousAt (Ici_mem_nhds ht)
  have hprim : HasDerivAt (fun u => F t - ∫ s in t..u, f s) (-(f t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hint
      ((hfcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      hfAt).const_sub (F t)
  have hT : HasDerivAt T (-(f t)) t := by
    apply hprim.congr_of_eventuallyEq hlocal
  have hprod := hpderiv.mul hT
  have hΓlocal : Γ =ᶠ[nhds t] fun u => p u * T u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hΓ u hu.le
  have hder : HasDerivAt Γ (γ t * p t * T t + p t * -f t) t := by
    apply hprod.congr_of_eventuallyEq hΓlocal
  change HasDerivAt Γ (γ t * Γ t - 1) t
  convert hder using 1
  dsimp [f]
  field_simp [hpne]
  rw [hΓ t ht.le]
  ring

/-- The tail formula is continuous also at the initial endpoint. -/
private theorem gamma_continuousOn_local (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hpInv : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ContinuousOn Γ (Set.Ici t₀) := by
  let f : ℝ → ℝ := fun s => (p s)⁻¹
  have hpInvIoi : MeasureTheory.IntegrableOn f (Set.Ioi t₀) := by
    simpa [f] using ((integrableOn_Ici_iff_integrableOn_Ioi).mp hpInv)
  have htail : ContinuousOn (fun t => ∫ s in Set.Ioi t, f s) (Set.Ici t₀) := by
    exact hpInvIoi.continuousOn_Ici_primitive_Ioi
  have hrepr : ∀ t ≥ t₀, Γ t = p t * ∫ s in Set.Ioi t, f s := by
    intro t ht
    rw [hΓ t ht]
    change p t * (∫ s, if t ≤ s then f s else 0) = _
    rw [show (fun s => if t ≤ s then f s else 0) = (Set.Ici t).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  apply ((p_continuousOn_local t₀ γ p hγdiff hp).mul htail).congr
  intro t ht
  exact hrepr t ht

/-- The tail representation of `Γ` is pointwise nonnegative. -/
private theorem gamma_nonneg_local {t₀ : ℝ} {γ p Γ : ℝ → ℝ}
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ t₀, 0 ≤ Γ t := by
  intro t ht
  rw [hΓ t ht]
  apply mul_nonneg (hpos t ht).2.le
  apply MeasureTheory.integral_nonneg
  intro s
  change 0 ≤ if t ≤ s then (p s)⁻¹ else 0
  by_cases hts : t ≤ s
  · simp [hts, inv_nonneg.mpr (hpos s (ht.trans hts)).2.le]
  · simp [hts]

/-- A nonintegrable nonnegative continuous tail has divergent primitives. -/
private theorem Gamma_primitive_tendsto_atTop_of_not_integrable_local
    {t₀ : ℝ} {Γ : ℝ → ℝ} (hcont : ContinuousOn Γ (Set.Ici t₀))
    (hnonneg : ∀ t ≥ t₀, 0 ≤ Γ t)
    (hnot : ¬ MeasureTheory.IntegrableOn Γ (Set.Ici t₀)) :
    Filter.Tendsto (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hcross : ∃ a ≥ t₀, B ≤ ∫ s in t₀..a, Γ s := by
    by_contra h
    push_neg at h
    apply hnot
    apply integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local hcont hnonneg B
    intro b hb
    exact (h b hb).le
  rcases hcross with ⟨a, ha, hBa⟩
  filter_upwards [Filter.eventually_ge_atTop a] with t ht
  have hint : IntervalIntegrable Γ MeasureTheory.volume a t :=
    (hcont.mono (fun x hx => ha.trans hx.1)).intervalIntegrable_of_Icc ht
  have hnonnegInt : 0 ≤ ∫ s in a..t, Γ s := by
    apply intervalIntegral.integral_nonneg
    · exact ht
    · intro s hs
      exact hnonneg s (ha.trans hs.1)
  have hadd : ∫ s in t₀..t, Γ s = (∫ s in t₀..a, Γ s) + ∫ s in a..t, Γ s := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ha) hint]
  rw [hadd]
  linarith

/-- Finite-tail form of the reciprocal-product estimate.  It is public because
it is also the useful quantitative input for later damping estimates. -/
theorem prop_3_finite_tail_bound
    {t₀ t₁ c : ℝ} {γ p : ℝ → ℝ}
    (hc : 0 ≤ c ∧ c < 1) (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (ht₁ : t₀ ≤ t₁) (h : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c)
    {a b : ℝ} (ha : t₁ ≤ a) (hab : a ≤ b) :
    (1 - c) * (∫ x in a..b, (p x)⁻¹) ≤
      (γ a * p a)⁻¹ - (γ b * p b)⁻¹ := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let g : ℝ → ℝ := fun x => (γ x * p x)⁻¹
  have ha₀ : t₀ ≤ a := ht₁.trans ha
  have hpcont : ContinuousOn p (Set.Icc a b) :=
    (p_continuousOn_local t₀ γ p hγdiff hp).mono (fun x hx => ha₀.trans hx.1)
  have hγcont : ContinuousOn γ (Set.Icc a b) :=
    hγdiff.continuousOn.mono (fun x hx => ha₀.trans hx.1)
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    apply (hγcont.mul hpcont).inv₀
    intro x hx
    exact mul_ne_zero (ne_of_gt (hpos x (ha₀.trans hx.1)).1)
      (ne_of_gt (hpos x (ha₀.trans hx.1)).2)
  have hf : ContinuousOn (fun x => (-(1-c)) * (p x)⁻¹) (Set.Icc a b) :=
    (hpcont.inv₀ (fun x hx => ne_of_gt (hpos x (ha₀.trans hx.1)).2)).const_mul _
  have hcmp := prop_3_compare_increment hab.le hgcont hf (fun x hx => by
    have hx₀ := lt_of_le_of_lt ha₀ hx.1
    refine ⟨_, ?_, inv_gamma_mul_p_hasDerivAt_local t₀ γ p hpos hγdiff hp hx₀⟩
    have hcoef : 1-c ≤ deriv γ x / γ x ^ 2 + 1 := by linarith [h x (ha.trans hx.1.le)]
    have hm := mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr (hpos x hx₀.le).2.le)
    linarith)
  rw [intervalIntegral.integral_const_mul] at hcmp
  dsimp [g] at hcmp
  linarith

/-- The finite-tail estimate implies the pointwise upper estimate for the
tail factor. -/
theorem prop_3_gamma_Gamma_bound
    {t₀ t₁ c : ℝ} {γ p Γ : ℝ → ℝ}
    (hc : 0 ≤ c ∧ c < 1) (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (ht₁ : t₀ ≤ t₁) (h : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c)
    (hpInv : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀)) :
    ∀ t ≥ t₁, γ t * Γ t ≤ 1 / (1-c) := by
  intro t ht
  let f : ℝ → ℝ := fun x => (p x)⁻¹
  have hden : 0 < 1-c := by linarith [hc.2]
  have htail : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
    hpInv.mono_set (fun x hx => (ht₁.trans ht).trans hx.le)
  have hfinite : ∀ T ≥ t, (1-c) * (∫ x in t..T, f x) ≤ (γ t * p t)⁻¹ := by
    intro T hT
    have hfin := prop_3_finite_tail_bound hc hpos hγdiff hp ht₁ h ht hT
    have hnonneg : 0 ≤ (γ T * p T)⁻¹ := inv_nonneg.mpr
      (mul_nonneg (hpos T ((ht₁.trans ht).trans hT)).1.le
        (hpos T ((ht₁.trans ht).trans hT)).2.le)
    dsimp [f]
    linarith
  have htailzero : Filter.Tendsto (fun T : ℝ => ∫ x in Set.Ioi T, f x)
      Filter.atTop (nhds 0) := by
    have hanti : Antitone (fun T : ℝ => Set.Ici T) := fun u v huv => Set.Ici_subset_Ici.mpr huv
    have hten := MeasureTheory.tendsto_setIntegral_of_antitone
      (f := f) (s := fun T : ℝ => Set.Ici T) (fun _ => measurableSet_Ici) hanti
      ⟨t, hpInv.mono_set (fun x hx => (ht₁.trans ht).trans hx)⟩
    have hinter : ⋂ T : ℝ, Set.Ici T = (∅ : Set ℝ) := by
      ext x
      constructor
      · intro hx
        exact (not_le_of_gt (lt_add_one x)) (Set.mem_iInter.mp hx (x+1))
      · simp
    simpa [MeasureTheory.integral_Ici_eq_integral_Ioi, hinter] using hten
  have hevent : ∀ᶠ T : ℝ in Filter.atTop,
      (1-c) * ((∫ x in Set.Ioi t, f x) - ∫ x in Set.Ioi T, f x) ≤
        (γ t * p t)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop t] with T hT
    rw [intervalIntegral.integral_Ioi_sub_Ioi htail hT]
    exact hfinite T hT
  have htend : Filter.Tendsto (fun T : ℝ =>
      (1-c) * ((∫ x in Set.Ioi t, f x) - ∫ x in Set.Ioi T, f x))
      Filter.atTop (nhds ((1-c) * ∫ x in Set.Ioi t, f x)) := by
    convert tendsto_const_nhds.mul (tendsto_const_nhds.sub htailzero) using 1 <;> simp
  have htailbound : (1-c) * (∫ x in Set.Ioi t, f x) ≤ (γ t * p t)⁻¹ :=
    le_of_tendsto htend hevent
  have hΓtail : Γ t = p t * ∫ x in Set.Ioi t, f x := by
    rw [hΓ t (ht₁.trans ht)]
    change p t * (∫ x, if t ≤ x then f x else 0) = _
    rw [show (fun x => if t ≤ x then f x else 0) = (Set.Ici t).indicator f by
      funext x; simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [hΓtail]
  have hprod : 0 < γ t * p t := mul_pos (hpos t (ht₁.trans ht)).1 (hpos t (ht₁.trans ht)).2
  apply (le_div_iff₀ hden).2
  calc
    γ t * (p t * ∫ x in Set.Ioi t, f x) * (1-c) =
        (γ t * p t) * ((1-c) * ∫ x in Set.Ioi t, f x) := by ring
    _ ≤ (γ t * p t) * (γ t * p t)⁻¹ :=
      mul_le_mul_of_nonneg_left htailbound hprod.le
    _ = 1 := div_self (ne_of_gt hprod)

/-- Compact-interval form of the differential estimate for `Γ / γ`. -/
private theorem Gamma_div_gamma_interval_upper_local
    {t₀ t₁ c : ℝ} {γ p Γ : ℝ → ℝ}
    (hc : 0 ≤ c ∧ c < 1) (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hpInv : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (ht₁ : t₀ ≤ t₁) (hγ : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c)
    {a b : ℝ} (ha : t₁ ≤ a) (hab : a ≤ b) :
    Γ b / γ b - Γ a / γ a ≤ 2 * c * ∫ x in a..b, Γ x := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let Q : ℝ → ℝ := fun x => Γ x / γ x
  have ha₀ : t₀ ≤ a := ht₁.trans ha
  have hΓcont : ContinuousOn Γ (Set.Icc a b) :=
    (gamma_continuousOn_local t₀ γ p Γ hγdiff hp hpInv hΓ).mono
      (fun x hx => ha₀.trans hx.1)
  have hγcont : ContinuousOn γ (Set.Icc a b) :=
    hγdiff.continuousOn.mono (fun x hx => ha₀.trans hx.1)
  have hQcont : ContinuousOn Q (Set.Icc a b) := by
    apply hΓcont.div hγcont
    intro x hx
    exact ne_of_gt (hpos x (ha₀.trans hx.1)).1
  have hpoint : ∀ x ∈ Set.Ioo a b, deriv Q x ≤ 2 * c * Γ x := by
    intro x hx
    have hx₀ : t₀ < x := lt_of_le_of_lt ha₀ hx.1
    have hγx : 0 < γ x := (hpos x hx₀.le).1
    have hnonneg : 0 ≤ Γ x := gamma_nonneg_local hpos hΓ x hx₀.le
    have hcoef : 1 - deriv γ x / γ x ^ 2 ≤ 1 + c := by
      linarith [hγ x (ha.trans hx.1.le)]
    have hmul := mul_le_mul_of_nonneg_right hcoef hnonneg
    have hbound := prop_3_gamma_Gamma_bound hc hpos hγdiff hp hΓ ht₁ hγ hpInv x
      (ha.trans hx.1.le)
    have hrecip : (1 - c) * Γ x ≤ 1 / γ x := by
      apply (le_div_iff₀ hγx).2
      calc
        ((1 - c) * Γ x) * γ x = (γ x * Γ x) * (1 - c) := by ring
        _ ≤ (1 / (1 - c)) * (1 - c) :=
          mul_le_mul_of_nonneg_right hbound (by linarith [hc.2])
        _ = 1 := by
          have hne : 1 - c ≠ 0 := by linarith [hc.2]
          field_simp [hne]
    have hγd : HasDerivAt γ (deriv γ x) x := by
      exact ((hγdiff x hx₀.le).differentiableAt
        (Ici_mem_nhds hx₀)).hasDerivAt
    rw [show deriv Q x = (1 - deriv γ x / (γ x)^2) * Γ x - 1 / γ x by
      have hdiv := (gamma_hasDerivAt_local t₀ γ p Γ hγdiff hp hpInv hΓ x hx₀).div
        hγd (ne_of_gt hγx)
      rw [show deriv Q x = ((γ x * Γ x - 1) * γ x - Γ x * deriv γ x) / (γ x)^2 by
        simpa [Q] using hdiv.deriv]
      field_simp [ne_of_gt hγx]
      ring]
    calc
      (1 - deriv γ x / (γ x)^2) * Γ x - 1 / γ x ≤
          (1 + c) * Γ x - 1 / γ x := by linarith
      _ ≤ (1 + c) * Γ x - (1 - c) * Γ x := by linarith
      _ = 2 * c * Γ x := by ring
  have hcmp := prop_3_compare_increment hab.le hQcont (hΓcont.const_mul (2*c))
    (fun x hx => by
      have hx₀ := lt_of_le_of_lt ha₀ hx.1
      have hd := ((hγdiff x hx₀.le).differentiableAt (Ici_mem_nhds hx₀)).hasDerivAt
      have hdiv := (gamma_hasDerivAt_local t₀ γ p Γ hγdiff hp hpInv hΓ x hx₀).div
        hd (ne_of_gt (hpos x hx₀.le).1)
      exact ⟨_, hpoint x hx, hdiv.differentiableAt.hasDerivAt⟩)
  rw [intervalIntegral.integral_const_mul] at hcmp
  exact hcmp

private theorem integrable_inv_p_local
    {t₀ t₁ c : ℝ} {γ p : ℝ → ℝ}
    (hc : 0 ≤ c ∧ c < 1) (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (ht₁ : t₀ ≤ t₁) (h : ∀ t ≥ t₁, deriv γ t / γ t ^ 2 ≥ -c) :
    MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) := by
  let f : ℝ → ℝ := fun t => (p t)⁻¹
  have hden : 0 < 1-c := by linarith [hc.2]
  have hfcont : ContinuousOn f (Set.Ici t₀) := by
    apply (p_continuousOn_local t₀ γ p hγdiff hp).inv₀
    intro x hx
    exact ne_of_gt (hpos x hx).2
  have htail : MeasureTheory.IntegrableOn f (Set.Ici t₁) := by
    apply integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local
      (hfcont.mono (fun x hx => ht₁.trans hx))
      (fun x hx => inv_nonneg.mpr (hpos x (ht₁.trans hx)).2.le)
      ((γ t₁ * p t₁)⁻¹ / (1-c))
    intro b hb
    have hfin := prop_3_finite_tail_bound hc hpos hγdiff hp ht₁ h (a := t₁) (b := b)
      le_rfl hb
    have hgb : 0 ≤ (γ b * p b)⁻¹ := inv_nonneg.mpr
      (mul_nonneg (hpos b (ht₁.trans hb)).1.le (hpos b (ht₁.trans hb)).2.le)
    have htop : (1-c) * (∫ x in t₁..b, f x) ≤ (γ t₁ * p t₁)⁻¹ := by
      dsimp [f]
      linarith
    apply (le_div_iff₀ hden).2
    simpa [mul_comm] using htop
  have hpref : MeasureTheory.IntegrableOn f (Set.Icc t₀ t₁) :=
    (hfcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have htail' : MeasureTheory.IntegrableOn f (Set.Ioi t₁) :=
    htail.mono_set Set.Ioi_subset_Ici_self
  have hunion := hpref.union htail'
  have hset : Set.Icc t₀ t₁ ∪ Set.Ioi t₁ = Set.Ici t₀ := by
    ext x
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact ht₁.trans hx.le
    · intro hx
      by_cases hxt : x ≤ t₁
      · exact Or.inl ⟨hx, hxt⟩
      · exact Or.inr (lt_of_not_ge hxt)
  rwa [hset] at hunion

/-- Proposition 2.5 estimates `Γ` under a logarithmic derivative condition. -/
theorem prop_3 (t₀ t₁ c : ℝ) (γ Γ p : ℝ → ℝ) (hc : 0 ≤ c ∧ c < 1) (ht₁ : t₀ ≤ t₁)
    (hpos : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hγ : ∀ t ≥ t₁, deriv γ t / (γ t)^2 ≥ -c) :
    (∀ t ≥ t₁, γ t ≥ 1 / (c * (t - t₁) + 1 / γ t₁)) ∧
    MonotoneOn (fun t => γ t * p t) (Set.Ici t₁) ∧
    Filter.Tendsto (fun t => γ t * p t) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t => ∫ s in t₁..t, γ s) Filter.atTop Filter.atTop ∧
    Filter.Tendsto p Filter.atTop Filter.atTop ∧
    MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) ∧
    (∀ t ≥ t₁, Γ t ≤ 1 / ((1 - c) * γ t)) ∧
    (¬ MeasureTheory.IntegrableOn Γ (Set.Ici t₀) → ∀ c' > c,
      ∀ᶠ t in Filter.atTop, Γ t / γ t ≤ 2 * c' * ∫ s in t₀..t, Γ s) := by
  have hprimitive : Filter.Tendsto (fun t => ∫ s in t₁..t, γ s) Filter.atTop Filter.atTop :=
    gamma_primitive_tendsto_atTop_local hc.1 (fun t ht => (hpos t ht).1) hγdiff ht₁ hγ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hrec := reciprocal_gamma_interval_bound_local (fun x hx => (hpos x hx).1) hγdiff ht₁ hγ ht
    have hγt₀ : 0 < γ t₁ := (hpos t₁ ht₁).1
    have hγt : 0 < γ t := (hpos t (ht₁.trans ht)).1
    have hupper : 1 / γ t ≤ c * (t - t₁) + 1 / γ t₁ := by
      rw [inv_eq_one_div, inv_eq_one_div] at hrec
      linarith
    have hrecip_pos : 0 < 1 / γ t := one_div_pos.mpr hγt
    have hinv := one_div_le_one_div_of_le hrecip_pos hupper
    simpa [one_div_one_div] using hinv
  · have hcontγ : ContinuousOn γ (Set.Ici t₁) :=
      hγdiff.continuousOn.mono (fun x hx => ht₁.trans hx)
    have hcontp : ContinuousOn p (Set.Ici t₁) :=
      (p_continuousOn_local t₀ γ p hγdiff hp).mono (fun x hx => ht₁.trans hx)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₁) (hcontγ.mul hcontp)
    · intro t ht
      rw [interior_Ici] at ht
      have ht₀ : t₀ < t := lt_of_le_of_lt ht₁ ht
      have hγd : HasDerivAt γ (deriv γ t) t := by
        exact ((hγdiff t ht₀.le).differentiableAt
          (Ici_mem_nhds ht₀)).hasDerivAt
      have hpd := p_hasDerivAt_local t₀ γ p hγdiff hp t ht₀
      have hmul := hγd.mul hpd
      convert hmul.hasDerivWithinAt using 1 <;> ring
    · intro t ht
      rw [interior_Ici] at ht
      have ht₀ : t₀ ≤ t := ht₁.trans ht.le
      have hγt : 0 < γ t := (hpos t ht₀).1
      have hpt : 0 < p t := (hpos t ht₀).2
      have hsq : 0 < (γ t)^2 := sq_pos_of_pos hγt
      have hderiv : -c * (γ t)^2 ≤ deriv γ t := by
        have := hγ t ht.le
        exact (le_div_iff₀ hsq).mp (by linarith)
      have hcoef : 0 ≤ deriv γ t + (γ t)^2 := by
        nlinarith [hc.1, hc.2]
      have : 0 ≤ (deriv γ t + (γ t)^2) * p t :=
        mul_nonneg hcoef hpt.le
      convert this using 1 <;> ring
  · have hcoef : 0 < 1 - c := by linarith [hc.2]
    have hscaled : Filter.Tendsto (fun t => (1-c) * ∫ s in t₁..t, γ s)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hcoef hprimitive
    let B : ℝ := Real.log (γ t₁ * p t₁)
    have hsum : Filter.Tendsto (fun t => B + (1-c) * ∫ s in t₁..t, γ s)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop B hscaled
    have hlog : Filter.Tendsto (fun t => Real.log (γ t * p t))
        Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono' Filter.atTop ?_ hsum
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      have hbound := log_gamma_mul_p_interval_lower_local hpos hγdiff hp ht₁ hγ
        (a := t₁) (b := t) le_rfl ht
      dsimp [B]
      linarith
    have hexp := Real.tendsto_exp_atTop.comp hlog
    apply hexp.congr'
    filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
    simp only [Function.comp_apply, Real.exp_log
      (mul_pos (hpos t (ht₁.trans ht)).1 (hpos t (ht₁.trans ht)).2)]
  · change Filter.Tendsto (fun t => ∫ s in t₁..t, γ s) Filter.atTop Filter.atTop
    exact hprimitive
  · let A : ℝ := ∫ s in t₀..t₁, γ s
    have hprefix : IntervalIntegrable γ MeasureTheory.volume t₀ t₁ :=
      (hγdiff.continuousOn.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁
    have hadd : (fun t => ∫ s in t₀..t, γ s) =ᶠ[Filter.atTop]
        fun t => A + ∫ s in t₁..t, γ s := by
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      have htail : IntervalIntegrable γ MeasureTheory.volume t₁ t :=
        (hγdiff.continuousOn.mono (fun s hs => ht₁.trans hs.1)).intervalIntegrable_of_Icc ht
      dsimp [A]
      rw [intervalIntegral.integral_add_adjacent_intervals hprefix htail]
    have hsum : Filter.Tendsto (fun t => A + ∫ s in t₁..t, γ s)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop A hprimitive
    have hexp : Filter.Tendsto (fun t => Real.exp (A + ∫ s in t₁..t, γ s))
        Filter.atTop Filter.atTop := Real.tendsto_exp_atTop.comp hsum
    apply hexp.congr'
    filter_upwards [hadd] with t ht
    rw [hp t, ht]
  · exact integrable_inv_p_local hc hpos hγdiff hp ht₁ hγ
  · intro t ht
    have hpInv : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) :=
      integrable_inv_p_local hc hpos hγdiff hp ht₁ hγ
    have hbound := prop_3_gamma_Gamma_bound hc hpos hγdiff hp hΓ ht₁ hγ hpInv t ht
    have hden : 0 < (1 - c) * γ t :=
      mul_pos (by linarith [hc.2]) (hpos t (ht₁.trans ht)).1
    apply (le_div_iff₀ hden).2
    calc
      Γ t * ((1 - c) * γ t) = (γ t * Γ t) * (1 - c) := by ring
      _ ≤ (1 / (1 - c)) * (1 - c) :=
        mul_le_mul_of_nonneg_right hbound (by linarith [hc.2])
      _ = 1 := by
        have hne : 1 - c ≠ 0 := by linarith [hc.2]
        field_simp
  · intro hnot c' hc'
    have hpInv : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) :=
      integrable_inv_p_local hc hpos hγdiff hp ht₁ hγ
    have hΓcont : ContinuousOn Γ (Set.Ici t₀) :=
      gamma_continuousOn_local t₀ γ p Γ hγdiff hp hpInv hΓ
    have hΓnonneg : ∀ t ≥ t₀, 0 ≤ Γ t := gamma_nonneg_local hpos hΓ
    have hdiv : Filter.Tendsto (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop :=
      Gamma_primitive_tendsto_atTop_of_not_integrable_local hΓcont hΓnonneg hnot
    let M : ℝ := Γ t₁ / γ t₁ - 2 * c * ∫ s in t₀..t₁, Γ s
    have hmain : ∀ t ≥ t₁, Γ t / γ t ≤ 2 * c * (∫ s in t₀..t, Γ s) + M := by
      intro t ht
      have hquot := Gamma_div_gamma_interval_upper_local hc hpos hγdiff hp hΓ hpInv ht₁ hγ
        (a := t₁) (b := t) le_rfl ht
      have hprefix : IntervalIntegrable Γ MeasureTheory.volume t₀ t₁ :=
        (hΓcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁
      have htail : IntervalIntegrable Γ MeasureTheory.volume t₁ t :=
        (hΓcont.mono (fun x hx => ht₁.trans hx.1)).intervalIntegrable_of_Icc ht
      have hadd : (∫ s in t₀..t, Γ s) =
          (∫ s in t₀..t₁, Γ s) + ∫ s in t₁..t, Γ s := by
        rw [intervalIntegral.integral_add_adjacent_intervals hprefix htail]
      dsimp [M]
      rw [hadd]
      linarith
    have hcoef : 0 < 2 * (c' - c) := by linarith
    have habs : ∀ᶠ t in Filter.atTop,
        M ≤ 2 * (c' - c) * (∫ s in t₀..t, Γ s) :=
      (Filter.Tendsto.const_mul_atTop hcoef hdiv).eventually
        (Filter.eventually_ge_atTop M)
    filter_upwards [Filter.eventually_ge_atTop t₁, habs] with t ht hM
    have hbase := hmain t ht
    calc
      Γ t / γ t ≤ 2 * c * (∫ s in t₀..t, Γ s) + M := hbase
      _ ≤ 2 * c * (∫ s in t₀..t, Γ s) +
          2 * (c' - c) * (∫ s in t₀..t, Γ s) := by linarith
      _ = 2 * c' * ∫ s in t₀..t, Γ s := by ring
