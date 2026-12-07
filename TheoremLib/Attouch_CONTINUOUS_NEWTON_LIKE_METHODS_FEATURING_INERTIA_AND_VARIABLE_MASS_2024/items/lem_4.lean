import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.asymptotic_support
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.rem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_4
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_5

set_option maxHeartbeats 4000000

namespace AttouchContinuousNewton

private lemma lemma_4_deriv_p
    (α ε p : ℝ → ℝ) (β lam : ℝ)
    (hα : ContDiff ℝ 1 α) (hε : ContDiff ℝ 1 ε)
    (hp : ∀ u, p u = (α u + β * lam) / ε u)
    (t : ℝ) (hεt : ε t ≠ 0) :
    deriv p t =
      (deriv α t * ε t - (α t + β * lam) * deriv ε t) / (ε t)^2 := by
  rw [show p = fun u : ℝ => (α u + β * lam) / ε u from funext hp]
  exact (((hα.differentiable (by norm_num) t).hasDerivAt.add_const (β * lam)).div
    (hε.differentiable (by norm_num) t).hasDerivAt hεt).deriv

/-- The second derivative of the quotient defining `p`, obtained by differentiating
the first-derivative formula on a neighborhood where `ε` does not vanish. -/
private lemma lemma_4_deriv_p_second
    (α ε p : ℝ → ℝ) (β lam : ℝ)
    (hα : ContDiff ℝ 3 α) (hε : ContDiff ℝ 3 ε)
    (hp : ∀ u, p u = (α u + β * lam) / ε u)
    (t : ℝ) (hεt : ε t ≠ 0) :
    deriv (deriv p) t =
      (deriv (deriv α) t * ε t ^ 2
        - 2 * deriv α t * deriv ε t * ε t
        - (α t + β * lam) * deriv (deriv ε) t * ε t
        + 2 * (α t + β * lam) * (deriv ε t) ^ 2) / ε t ^ 3 := by
  have hεev : ∀ᶠ u in nhds t, ε u ≠ 0 :=
    hε.continuous.continuousAt.eventually_ne hεt
  let q : ℝ → ℝ :=
    (deriv α * ε - (fun u => α u + β * lam) * deriv ε) / ε ^ 2
  have hp'ev : deriv p =ᶠ[nhds t] q := by
    filter_upwards [hεev] with u hu
    simpa [q] using lemma_4_deriv_p α ε p β lam (hα.of_le (by norm_num))
      (hε.of_le (by norm_num)) hp u hu
  rw [hp'ev.deriv_eq]
  have hα' : HasDerivAt α (deriv α t) t :=
    (hα.differentiable (by norm_num) t).hasDerivAt
  have hα'' : HasDerivAt (deriv α) (deriv (deriv α) t) t :=
    ((hα.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hε' : HasDerivAt ε (deriv ε t) t :=
    (hε.differentiable (by norm_num) t).hasDerivAt
  have hε'' : HasDerivAt (deriv ε) (deriv (deriv ε) t) t :=
    ((hε.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  change deriv q t = _
  have hq := ((hα''.mul hε').sub ((hα'.add_const (β * lam)).mul hε'')).div
    (hε'.pow 2) (pow_ne_zero 2 hεt)
  dsimp [q]
  rw [hq.deriv]
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hεt]
  ring

private lemma lemma_4_r_positive
    (α ε p r : ℝ → ℝ) (β lam : ℝ)
    (h4 : Assumption4 α ε β lam) (hLam : 0 < lam) (hβ : 0 < β)
    (hα0 : ∀ t, 0 ≤ t → 0 ≤ α t)
    (hα' : ∀ t, 0 ≤ t → deriv α t ≤ 0)
    (hε : ∀ t, 0 ≤ t → 0 < ε t)
    (hεmono : AntitoneOn ε (Set.Ici 0))
    (hε' : ∀ t, 0 ≤ t → deriv ε t ≤ 0)
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    (hr : ∀ t, r t = (p t)^2 / 4 + deriv p t / 2 - lam / ε t) :
    ∀ t, 0 ≤ t → 0 < r t := by
  intro t ht
  have he : 0 < ε t := hε t ht
  have ha : 0 ≤ α t := hα0 t ht
  have hbl : 0 < β * lam := mul_pos hβ hLam
  have hda : deriv α t ≤ 0 := hα' t ht
  have hde : deriv ε t ≤ 0 := hε' t ht
  have he0 : ε t ≤ ε 0 := hεmono (by simp) ht ht
  have hbound := h4.epsilon_zero_bound t ht
  rw [hr t, hp t,
    lemma_4_deriv_p α ε p β lam
      (h4.alpha_three_times_continuously_differentiable.of_le (by norm_num))
      (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hp t
      (ne_of_gt he)]
  have hmain : 0 < (β * lam)^2 - (2 * |deriv α t| + 4 * lam) * ε t := by
    have hden : 0 < 2 * |deriv α t| + 4 * lam := by positivity
    have he0bound : (2 * |deriv α t| + 4 * lam) * ε 0 < (β * lam)^2 := by
      rw [lt_div_iff₀ hden] at hbound
      simpa [mul_comm] using hbound
    have hcoef : 0 ≤ 2 * |deriv α t| + 4 * lam := by positivity
    nlinarith
  have hdaabs : |deriv α t| = -deriv α t := abs_of_nonpos hda
  field_simp [ne_of_gt he]
  nlinarith [sq_nonneg (α t + β * lam)]

/-- An integrable continuously differentiable function whose derivative is
integrable on the positive half-line vanishes at infinity. -/
private lemma lemma_4_tendsto_zero_of_integrable_of_deriv_integrable
    (g : ℝ → ℝ) (hgC1 : ContDiff ℝ 1 g)
    (hg : MeasureTheory.IntegrableOn g (Set.Ici 0))
    (hgd : MeasureTheory.IntegrableOn (deriv g) (Set.Ici 0)) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  have hgdIoi : MeasureTheory.IntegrableOn (deriv g) (Set.Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hgd
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g t) t := by
    intro t _
    exact (hgC1.differentiable (by norm_num) t).hasDerivAt
  have hlim : Filter.Tendsto g Filter.atTop
      (nhds (Filter.atTop.limUnder g)) :=
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hgdIoi
  have hgAt : MeasureTheory.IntegrableAtFilter g Filter.atTop :=
    ⟨Set.Ici 0, Filter.Ici_mem_atTop 0, hg⟩
  have hzero : Filter.atTop.limUnder g = 0 :=
    hgAt.eq_zero_of_tendsto (by
      intro s hs
      rcases Filter.mem_atTop_sets.1 hs with ⟨b, hb⟩
      rw [← top_le_iff, ← Real.volume_Ici (a := b)]
      exact MeasureTheory.measure_mono hb) hlim
  simpa [hzero] using hlim

/-- The first derivative of the Liouville--Green coefficient. -/
private lemma lemma_4_deriv_r
    (p ε r : ℝ → ℝ) (lam : ℝ) (t : ℝ)
    (hpC2 : ContDiffAt ℝ 2 p t) (hεC1 : ContDiffAt ℝ 1 ε t)
    (hr : ∀ u, r u = (p u)^2 / 4 + deriv p u / 2 - lam / ε u)
    (hεt : ε t ≠ 0) :
    deriv r t = p t * deriv p t / 2 + deriv (deriv p) t / 2
      + lam * deriv ε t / ε t ^ 2 := by
  rw [show r = fun u : ℝ => (p u)^2 / 4 + deriv p u / 2 - lam / ε u from funext hr]
  have hp' : HasDerivAt p (deriv p t) t :=
    (hpC2.differentiableAt (by norm_num)).hasDerivAt
  have hdp' : HasDerivAt (deriv p) (deriv (deriv p) t) t :=
    ((hpC2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hε' : HasDerivAt ε (deriv ε t) t :=
    (hεC1.differentiableAt (by norm_num)).hasDerivAt
  convert (((hp'.pow 2).div_const 4).add (hdp'.div_const 2) |>.sub
    ((hasDerivAt_const t lam).div hε' hεt)).deriv using 1 <;> field_simp [hεt] <;> ring

/-- Lemma 4.7: the Liouville--Green error coefficient is integrable. -/
theorem lemma_4_7_phi_integrable
    (α ε p r φ : ℝ → ℝ) (β lam : ℝ)
    (h4 : Assumption4 α ε β lam) (h5 : Assumption5 α ε)
    (hLam : 0 < lam) (hβ : 0 < β)
    (hα_nonneg : ∀ t, 0 ≤ t → 0 ≤ α t)
    (hα_deriv_nonpos : ∀ t, 0 ≤ t → deriv α t ≤ 0)
    (hε_pos : ∀ t, 0 ≤ t → 0 < ε t)
    (hε_antitone : AntitoneOn ε (Set.Ici 0))
    (hε_deriv_nonpos : ∀ t, 0 ≤ t → deriv ε t ≤ 0)
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    (hr : ∀ t, r t = (p t)^2 / 4 + deriv p t / 2 - lam / ε t)
    (hφ : ∀ t,
      φ t = (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) /
        (16 * r t ^ (5 / 2 : ℝ))) :
    MeasureTheory.IntegrableOn (fun t => |φ t|) (Set.Ici 0) := by
  have hrpos := lemma_4_r_positive α ε p r β lam h4 hLam hβ hα_nonneg
    hα_deriv_nonpos hε_pos hε_antitone hε_deriv_nonpos hp hr
  have hε'lim : Filter.Tendsto (deriv ε) Filter.atTop (nhds 0) := by
    apply lemma_4_tendsto_zero_of_integrable_of_deriv_integrable
      (deriv ε)
      ((ContDiff.deriv' (n := 2) h4.epsilon_three_times_continuously_differentiable).of_le
        (by norm_num))
      h5.epsilon_deriv_integrable h5.epsilon_second_deriv_integrable
  have hε''lim : Filter.Tendsto (deriv (deriv ε)) Filter.atTop (nhds 0) := by
    apply lemma_4_tendsto_zero_of_integrable_of_deriv_integrable
      (deriv (deriv ε))
      (ContDiff.deriv' (n := 1)
        (ContDiff.deriv' (n := 2) h4.epsilon_three_times_continuously_differentiable))
      h5.epsilon_second_deriv_integrable h5.epsilon_third_deriv_integrable
  have hα'lim : Filter.Tendsto (deriv α) Filter.atTop (nhds 0) := by
    apply lemma_4_tendsto_zero_of_integrable_of_deriv_integrable
      (deriv α)
      ((ContDiff.deriv' (n := 2) h4.alpha_three_times_continuously_differentiable).of_le
        (by norm_num))
      h5.alpha_deriv_integrable h5.alpha_second_deriv_integrable
  have hα''lim : Filter.Tendsto (deriv (deriv α)) Filter.atTop (nhds 0) := by
    apply lemma_4_tendsto_zero_of_integrable_of_deriv_integrable
      (deriv (deriv α))
      (ContDiff.deriv' (n := 1)
        (ContDiff.deriv' (n := 2) h4.alpha_three_times_continuously_differentiable))
      h5.alpha_second_deriv_integrable h5.alpha_third_deriv_integrable
  have hαanti : AntitoneOn α (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
      h4.alpha_three_times_continuously_differentiable.continuous.continuousOn
    · exact (h4.alpha_three_times_continuously_differentiable.differentiable
        (by norm_num)).differentiableOn
    · intro t ht
      exact hα_deriv_nonpos t (interior_subset ht)
  obtain ⟨Lα, hLα, hαlim⟩ := coefficient_limit_of_antitone_nonnegative α hαanti hα_nonneg
  let A := fun t => α t + β * lam
  let R := fun t => ((A t)^2 + 2 * deriv α t * ε t -
    2 * A t * deriv ε t - 4 * lam * ε t) / 4
  let R₁ := fun t => (A t * deriv α t + deriv (deriv α) t * ε t -
    A t * deriv (deriv ε) t) / 2 - lam * deriv ε t
  let R₂ := fun t => ((deriv α t)^2 + A t * deriv (deriv α) t +
    deriv (deriv (deriv α)) t * ε t + deriv (deriv α) t * deriv ε t -
    deriv α t * deriv (deriv ε) t - A t * deriv (deriv (deriv ε)) t) / 2 -
    lam * deriv (deriv ε) t
  have hαC2 : ContDiff ℝ 2 (deriv α) := h4.alpha_three_times_continuously_differentiable.deriv'
  have hεC2 : ContDiff ℝ 2 (deriv ε) := h4.epsilon_three_times_continuously_differentiable.deriv'
  have hαC1 : ContDiff ℝ 1 (deriv (deriv α)) := hαC2.deriv'
  have hεC1 : ContDiff ℝ 1 (deriv (deriv ε)) := hεC2.deriv'
  have hAC : ContDiff ℝ 3 A := h4.alpha_three_times_continuously_differentiable.add contDiff_const
  have hRC : ContDiff ℝ 2 R := by
    exact ((((hAC.of_le (by norm_num)).pow 2).add
      ((contDiff_const.mul hαC2).mul (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)))).sub
      ((contDiff_const.mul (hAC.of_le (by norm_num))).mul hεC2)).sub
      (contDiff_const.mul (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num))) |>.div_const 4
  have hR₁C : ContDiff ℝ 1 R₁ := by
    exact ((((hAC.of_le (by norm_num)).mul (hαC2.of_le (by norm_num))).add
      (hαC1.mul (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)))).sub
      ((hAC.of_le (by norm_num)).mul hεC1)).div_const 2 |>.sub
      (contDiff_const.mul (hεC2.of_le (by norm_num)))
  have hRderiv : ∀ t, HasDerivAt R (R₁ t) t := by
    intro t
    have ha := (h4.alpha_three_times_continuously_differentiable.differentiable (by norm_num) t).hasDerivAt
    have he := (h4.epsilon_three_times_continuously_differentiable.differentiable (by norm_num) t).hasDerivAt
    have ha' := (hαC2.differentiable (by norm_num) t).hasDerivAt
    have he' := (hεC2.differentiable (by norm_num) t).hasDerivAt
    have hA := ha.add_const (β * lam)
    have hh := ((((hA.pow 2).add (((ha'.const_mul 2).mul he))).sub
      ((hA.const_mul 2).mul he')).sub (he.const_mul (4 * lam))).div_const 4
    convert hh using 1 <;> dsimp [R, R₁, A] <;> ring
  have hR₁deriv : ∀ t, HasDerivAt R₁ (R₂ t) t := by
    intro t
    have ha := (h4.alpha_three_times_continuously_differentiable.differentiable (by norm_num) t).hasDerivAt
    have he := (h4.epsilon_three_times_continuously_differentiable.differentiable (by norm_num) t).hasDerivAt
    have ha' := (hαC2.differentiable (by norm_num) t).hasDerivAt
    have he' := (hεC2.differentiable (by norm_num) t).hasDerivAt
    have ha'' := (hαC1.differentiable (by norm_num) t).hasDerivAt
    have he'' := (hεC1.differentiable (by norm_num) t).hasDerivAt
    have hA := ha.add_const (β * lam)
    have hh := ((((hA.mul ha').add (ha''.mul he)).sub (hA.mul he'')).div_const 2).sub
      (he'.const_mul lam)
    convert hh using 1 <;> dsimp [R₁, R₂, A] <;> ring
  have hrlink : ∀ t, ε t ≠ 0 → r t = R t / (ε t)^2 := by
    intro t het
    rw [hr t, hp t, lemma_4_deriv_p α ε p β lam
      (h4.alpha_three_times_continuously_differentiable.of_le (by norm_num))
      (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hp t het]
    dsimp [R, A]
    field_simp [het]
    ring
  have hRpos : ∀ t, 0 ≤ t → 0 < R t := by
    intro t ht
    have hh := hrpos t ht
    rw [hrlink t (hε_pos t ht).ne'] at hh
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (hε_pos t ht))).1 hh
  have hAlim : Filter.Tendsto A Filter.atTop (nhds (Lα + β * lam)) :=
    hαlim.add_const (β * lam)
  have hRlim : Filter.Tendsto R Filter.atTop (nhds ((Lα + β * lam)^2 / 4)) := by
    have hh := ((((hAlim.pow 2).add ((hα'lim.const_mul 2).mul h5.epsilon_tends_to_zero)).sub
      ((hAlim.const_mul 2).mul hε'lim)).sub (h5.epsilon_tends_to_zero.const_mul (4 * lam))).div_const 4
    simpa only [R, A, mul_zero, zero_mul, add_zero, sub_zero] using hh
  have hR₁lim : Filter.Tendsto R₁ Filter.atTop (nhds 0) := by
    have hh := ((((hAlim.mul hα'lim).add (hα''lim.mul h5.epsilon_tends_to_zero)).sub
      (hAlim.mul hε''lim)).div_const 2).sub (hε'lim.const_mul lam)
    simpa only [R₁, A, mul_zero, zero_mul, add_zero, sub_zero, zero_div] using hh
  have hcoeff : ∀ (g : ℝ → ℝ) (l : ℝ), ContinuousOn g (Set.Ici 0) →
      Filter.Tendsto g Filter.atTop (nhds l) →
      ∀ u, MeasureTheory.IntegrableOn u (Set.Ici 0) →
        MeasureTheory.IntegrableOn (fun t => g t * u t) (Set.Ici 0) := by
    intro g l hc hl u hu
    obtain ⟨C, _, hC⟩ := bounded_on_ray_of_tendsto g l hc hl
    exact integrableOn_bounded_coefficient_mul g u hc ⟨C, hC⟩ hu
  have hAα₁ := hcoeff A _ hAC.continuous.continuousOn hAlim _ h5.alpha_deriv_integrable
  have hAα₂ := hcoeff A _ hAC.continuous.continuousOn hAlim _ h5.alpha_second_deriv_integrable
  have hAε₂ := hcoeff A _ hAC.continuous.continuousOn hAlim _ h5.epsilon_second_deriv_integrable
  have hAε₃ := hcoeff A _ hAC.continuous.continuousOn hAlim _ h5.epsilon_third_deriv_integrable
  have hεα₂ := hcoeff ε _ h4.epsilon_three_times_continuously_differentiable.continuous.continuousOn
    h5.epsilon_tends_to_zero _ h5.alpha_second_deriv_integrable
  have hεα₃ := hcoeff ε _ h4.epsilon_three_times_continuously_differentiable.continuous.continuousOn
    h5.epsilon_tends_to_zero _ h5.alpha_third_deriv_integrable
  have hα₁sq := hcoeff (deriv α) _ hαC2.continuous.continuousOn hα'lim _ h5.alpha_deriv_integrable
  have hε₁α₂ := hcoeff (deriv ε) _ hεC2.continuous.continuousOn hε'lim _ h5.alpha_second_deriv_integrable
  have hα₁ε₂ := hcoeff (deriv α) _ hαC2.continuous.continuousOn hα'lim _ h5.epsilon_second_deriv_integrable
  have hR₁int : MeasureTheory.IntegrableOn R₁ (Set.Ici 0) := by
    change MeasureTheory.Integrable R₁ (MeasureTheory.volume.restrict (Set.Ici 0))
    convert (((hAα₁.add hεα₂).sub hAε₂).div_const 2).sub (h5.epsilon_deriv_integrable.const_mul lam) using 1
    ext t
    dsimp [R₁]
    ring
  have hR₂int : MeasureTheory.IntegrableOn R₂ (Set.Ici 0) := by
    change MeasureTheory.Integrable R₂ (MeasureTheory.volume.restrict (Set.Ici 0))
    convert ((((((hα₁sq.add hAα₂).add hεα₃).add hε₁α₂).sub hα₁ε₂).sub hAε₃).div_const 2).sub
      (h5.epsilon_second_deriv_integrable.const_mul lam) using 1
    ext t
    dsimp [R₂]
    ring
  apply scaled_lg_residual_integrable ε R R₁ R₂ φ ((Lα + β * lam)^2 / 4)
    (by positivity) h4.epsilon_three_times_continuously_differentiable.continuous.continuousOn
    hRC.continuous.continuousOn hR₁C.continuous.continuousOn hRpos
    h5.epsilon_tends_to_zero hRlim hR₁lim hR₁int hR₂int h5.epsilon_deriv_integrable
    h5.epsilon_second_deriv_integrable h5.square_deriv_over_epsilon_integrable
  intro t ht
  rw [hφ t]
  exact scaled_lg_residual_identity ε R r R₁ R₂
    (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hRC
    hRderiv hR₁deriv hrlink t (hε_pos t ht) (hRpos t ht)

end AttouchContinuousNewton
