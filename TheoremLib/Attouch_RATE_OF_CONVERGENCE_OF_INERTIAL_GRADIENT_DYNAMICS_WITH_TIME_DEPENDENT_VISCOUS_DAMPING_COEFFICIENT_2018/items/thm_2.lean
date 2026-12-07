import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.prop_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.prop_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_thm_2
import Mathlib

open Filter Topology

private theorem local_globalEnergy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → ℝ) (x : ℝ → H)
    (γ : ℝ → ℝ) (gradΦ : H → H) (m s : ℝ) (hΦ : Differentiable ℝ Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0) (hx1 : HasDerivAt x (deriv x s) s)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) s) s)
    (hode : deriv (deriv x) s + γ s • deriv x s + gradΦ (x s) = 0) :
    HasDerivAt (fun u => Φ (x u) - m + (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (-γ s * ‖deriv x s‖ ^ 2) s := by
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x s)) (x s) :=
    (hΦ (x s)).hasFDerivAt
  have hline : HasDerivAt (fun q : ℝ => x s + q • deriv x s) (deriv x s) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x s)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x s))) using 1 <;> simp
  have hdir : fderiv ℝ Φ (x s) (deriv x s) =
      inner ℝ (gradΦ (x s)) (deriv x s) := by
    have hleft : HasDerivAt (fun q : ℝ => Φ (x s + q • deriv x s))
        (fderiv ℝ Φ (x s) (deriv x s)) 0 := by
      have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x s))
          (x s + (0 : ℝ) • deriv x s) := by simpa using hΦ'
      simpa using hΦzero.comp_hasDerivAt 0 hline
    exact hleft.unique (hgrad (x s) (deriv x s))
  have hpot : HasDerivAt (fun u => Φ (x u))
      (inner ℝ (gradΦ (x s)) (deriv x s)) s := by
    simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt s hx1
  have hkin : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (inner ℝ (deriv x s) (deriv (deriv x) s)) s := by
    have hnorm : HasDerivAt (fun u => ‖deriv x u‖ ^ 2)
        (2 * inner ℝ (deriv x s) (deriv (deriv x) s)) s := hx2.norm_sq
    convert (hnorm.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have henergy := (hpot.sub_const m).add hkin
  have hode_inner := congrArg (fun q => inner ℝ (deriv x s) q) hode
  have hscalar : inner ℝ (gradΦ (x s)) (deriv x s) +
      inner ℝ (deriv x s) (deriv (deriv x) s) = -γ s * ‖deriv x s‖ ^ 2 := by
    dsimp at hode_inner
    rw [inner_add_right, inner_add_right, real_inner_smul_right, inner_zero_right] at hode_inner
    rw [real_inner_self_eq_norm_sq] at hode_inner
    rw [real_inner_comm (gradΦ (x s)) (deriv x s)] at hode_inner
    linarith
  simpa [hscalar] using henergy

private theorem local_globalEnergy_antitoneOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ : ℝ) (Φ : H → ℝ)
    (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H) (m : ℝ) (hΦ : Differentiable ℝ Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0) (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    AntitoneOn (fun t => Φ (x t) - m + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2)
      (Set.Ioi t₀) := by
  obtain ⟨hxC2, hγC2, hγpos, hode⟩ := classicalIGSSolution_tail t₀ γ Φ gradΦ x hx
  have hvelocity : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
    apply (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  have hcont : ContinuousOn
      (fun t => Φ (x t) - m + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) (Set.Ioi t₀) := by
    apply ContinuousOn.add
    · exact (hΦ.continuous.comp_continuousOn
        (hxC2.continuousOn.mono Set.Ioi_subset_Ici_self)).sub continuousOn_const
    · exact continuousOn_const.mul (hvelocity.continuousOn.norm.pow 2)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi t₀) hcont
  · intro s hs
    rw [interior_Ioi] at hs
    have hx1 : HasDerivAt x (deriv x s) s :=
      ((hxC2.contDiffAt (Ici_mem_nhds hs)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hx2 : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
      ((hvelocity.contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    exact (local_globalEnergy_hasDerivAt Φ x γ gradΦ m s hΦ hgrad hx1 hx2
      (hode s hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have hx1 : HasDerivAt x (deriv x s) s :=
      ((hxC2.contDiffAt (Ici_mem_nhds hs)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hx2 : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
      ((hvelocity.contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    rw [(local_globalEnergy_hasDerivAt Φ x γ gradΦ m s hΦ hgrad hx1 hx2
      (hode s hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγpos s hs.le).le)
      (sq_nonneg _)

private theorem local_integrableOn_Ici_of_nonneg_compact_integral_bound {a : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ T, a ≤ T → ContinuousOn f (Set.Icc a T))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ f t) (C : ℝ)
    (hbound : ∀ T, a ≤ T → (∫ t in a..T, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  let S : ℕ → Set ℝ := fun n => Set.Icc a (a + n)
  have hcover : MeasureTheory.AECover (MeasureTheory.volume.restrict (Set.Ici a))
      Filter.atTop S := by
    refine ⟨?_, fun n => (measurableSet_Icc : MeasurableSet (S n))⟩
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
    refine Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩
    constructor
    · exact ht
    · dsimp [S]
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  have hfi : ∀ n, MeasureTheory.IntegrableOn f (S n)
      (MeasureTheory.volume.restrict (Set.Ici a)) := by
    intro n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hc : MeasureTheory.IntegrableOn f (Set.Icc a (a + n)) MeasureTheory.volume :=
      (hcont (a + n) hna).integrableOn_Icc
    apply hc.mono_measure
    exact MeasureTheory.Measure.restrict_le_self
  have hnn : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici a)), 0 ≤ f t := by
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici hnonneg
  have hb : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ t in S n, f t ∂(MeasureTheory.volume.restrict (Set.Ici a))) ≤ C := by
    filter_upwards with n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hS : MeasurableSet (S n) := by dsimp [S]; exact measurableSet_Icc
    rw [MeasureTheory.Measure.restrict_restrict hS,
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hna]
    exact hbound (a + n) hna
  exact hcover.integrable_of_integral_bounded_of_nonneg_ae C hfi hnn hb

private theorem local_tendsto_intervalIntegral_atTop_of_not_integrable_nonneg {t₀ : ℝ}
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ici t₀))
    (hnonneg : ∀ t, t₀ ≤ t → 0 ≤ f t)
    (hnot : ¬ MeasureTheory.IntegrableOn f (Set.Ici t₀)) :
    Tendsto (fun t => ∫ s in t₀..t, f s) Filter.atTop Filter.atTop := by
  have hint (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc huv
      (hcont.mono (fun s hs => hu.trans hs.1))
  have hmono : MonotoneOn (fun t => ∫ s in t₀..t, f s) (Set.Ici t₀) := by
    intro u hu v hv huv
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₀ u le_rfl hu)
      (hint u v hu huv)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg huv
      (fun s hs => hnonneg s (hu.trans hs.1)))
  have hunbounded : ∀ C : ℝ, ∃ T, t₀ ≤ T ∧ C < ∫ s in t₀..T, f s := by
    intro C
    by_contra h
    push Not at h
    exact hnot (local_integrableOn_Ici_of_nonneg_compact_integral_bound
      (fun T _ => hcont.mono Set.Icc_subset_Ici_self) hnonneg C h)
  apply Filter.tendsto_atTop.2
  intro C
  obtain ⟨T, hT, hCT⟩ := hunbounded C
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hCT.le.trans (hmono hT (hT.trans ht) ht)

private theorem local_weight_primitive {t₀ r : ℝ} {γ : ℝ → ℝ}
    (hr : 0 < r) (hγC2 : ContDiffOn ℝ 2 γ (Set.Ici t₀)) :
    ∀ t, t₀ ≤ t →
      (∫ s in t₀..t, γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u)) =
        (Real.exp (2 * r * ∫ u in t₀..t, γ u) - 1) / (2 * r) := by
  intro t ht
  let I : ℝ → ℝ := fun q => ∫ u in t₀..q, γ u
  let P : ℝ → ℝ := fun q => Real.exp (2 * r * I q)
  let F : ℝ → ℝ := fun q => (P q - 1) / (2 * r)
  have h2r : 2 * r ≠ 0 := ne_of_gt (mul_pos (by norm_num) hr)
  have hI_deriv : ∀ s, s ∈ Set.Ioo t₀ t → HasDerivAt I (γ s) s := by
    intro s hs
    have hs0 : t₀ < s := hs.1
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ s := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hs0.le]
      exact hγC2.continuousOn.mono (fun u hu => hu.1)
    have hγcont : ContinuousAt γ s :=
      (hγC2.contDiffAt (Ici_mem_nhds hs0)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds s) MeasureTheory.volume :=
      (hγC2.continuousOn.mono (fun u hu => le_of_lt hu)).stronglyMeasurableAtFilter
        isOpen_Ioi s hs0
    simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
  have hF_deriv : ∀ s, s ∈ Set.Ioo t₀ t → HasDerivAt F (γ s * P s) s := by
    intro s hs
    have hinner : HasDerivAt (fun q => 2 * r * I q) (2 * r * γ s) s :=
      (hI_deriv s hs).const_mul (2 * r)
    have hP := (Real.hasDerivAt_exp (2 * r * I s)).comp s hinner
    have hF := (hP.sub_const 1).div_const (2 * r)
    convert hF using 1 <;> simp [P] <;> field_simp [h2r] <;> ring
  have hγcont : ContinuousOn γ (Set.Icc t₀ t) :=
    hγC2.continuousOn.mono Set.Icc_subset_Ici_self
  have hI_cont : ContinuousOn I (Set.Icc t₀ t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval
      (show MeasureTheory.IntegrableOn γ (Set.uIcc t₀ t) from by
        rw [Set.uIcc_of_le ht]
        exact hγcont.integrableOn_Icc)
    simpa only [Set.uIcc_of_le ht] using hc
  have hP_cont : ContinuousOn P (Set.Icc t₀ t) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont)
  have hF_cont : ContinuousOn F (Set.Icc t₀ t) := by
    exact (hP_cont.sub continuousOn_const).div_const _
  have hint : IntervalIntegrable (fun s => γ s * P s) MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact hγcont.mul hP_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hint
  have hI0 : I t₀ = 0 := by simp [I]
  have hF0 : F t₀ = 0 := by simp [F, P, hI0]
  simpa [I, P, F, hF0] using hftc

/-- The canonical within-derivative witnesses agree with ordinary derivatives
and the total energy formula strictly inside the time domain. -/
private lemma local_canonical_velocity_and_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (γ : ℝ → ℝ) (gradΦ : H → H)
    (x v a : ℝ → H) (hmin : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hsys : InertialGradientSystem t₀ γ Φ gradΦ x v a) :
    ∀ t (ht : t₀ < t), v t = deriv x t ∧ a t = deriv (deriv x) t ∧
      globalEnergy t₀ Φ hmin x v hsys.2.2.1 t ht.le =
        Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by
  intro t ht
  have hv : ∀ s, t₀ < s → v s = deriv x s := by
    intro s hs
    exact ((hsys.2.2.1 s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv.symm
  have heq : deriv x =ᶠ[𝓝 t] v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hv s hs).symm
  have ha : a t = deriv (deriv x) t := by
    exact (((hsys.2.2.2.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
      heq).deriv.symm
  exact ⟨hv t ht, ha, by simp only [globalEnergy, hv t ht]⟩

/-- Continuity of the total energy formula on the open time domain. -/
private lemma local_globalEnergy_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (t₀ m : ℝ) (Φ : H → ℝ) (x : ℝ → H)
    (hΦ : Differentiable ℝ Φ) (hxC2 : ContDiffOn ℝ 2 x (Set.Ici t₀)) :
    ContinuousOn (fun t => Φ (x t) - m + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2)
      (Set.Ioi t₀) := by
  have hvelocity : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
    apply (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  exact ((hΦ.continuous.comp_continuousOn
    (hxC2.continuousOn.mono Set.Ioi_subset_Ici_self)).sub continuousOn_const).add
      (continuousOn_const.mul (hvelocity.continuousOn.norm.pow 2))

/-- The positive exponential weight is locally integrable on every interior tail. -/
private lemma local_weight_tail_regular {t₀ b r : ℝ} {γ : ℝ → ℝ}
    (hb : t₀ < b) (hγC2 : ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hγpos : ∀ t, t₀ ≤ t → 0 < γ t) :
    (∀ t, b ≤ t → 0 ≤ γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s)) ∧
    (∀ u v, b ≤ u → u ≤ v → IntervalIntegrable
      (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s))
      MeasureTheory.volume u v) := by
  constructor
  · intro t ht
    exact mul_nonneg (hγpos t (hb.le.trans ht)).le (Real.exp_pos _).le
  · intro u v hu huv
    have ht₀v : t₀ ≤ v := hb.le.trans (hu.trans huv)
    have hc : ContinuousOn γ (Set.Icc t₀ v) :=
      hγC2.continuousOn.mono Set.Icc_subset_Ici_self
    have hI : ContinuousOn (fun t => ∫ s in t₀..t, γ s) (Set.Icc t₀ v) := by
      simpa only [Set.uIcc_of_le ht₀v] using
        intervalIntegral.continuousOn_primitive_interval
          (show MeasureTheory.IntegrableOn γ (Set.uIcc t₀ v) from by
            rw [Set.uIcc_of_le ht₀v]
            exact hc.integrableOn_Icc)
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact (hc.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hI))).mono (fun t ht => ⟨hb.le.trans (hu.trans ht.1), ht.2⟩)

/-- The retained primitive shifted from the original endpoint to an interior tail. -/
private lemma local_weight_tail_primitive {t₀ b r : ℝ} {γ : ℝ → ℝ}
    (hb : t₀ < b) (hr : 0 < r) (hγC2 : ContDiffOn ℝ 2 γ (Set.Ici t₀)) :
    ∀ t, b ≤ t →
      (∫ s in b..t, γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u)) =
        (Real.exp (2 * r * ∫ u in t₀..t, γ u) -
          Real.exp (2 * r * ∫ u in t₀..b, γ u)) / (2 * r) := by
  intro t ht
  have hint (q : ℝ) (hq : t₀ ≤ q) : IntervalIntegrable
      (fun s => γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u))
      MeasureTheory.volume t₀ q := by
    have hc : ContinuousOn γ (Set.Icc t₀ q) :=
      hγC2.continuousOn.mono Set.Icc_subset_Ici_self
    have hI : ContinuousOn (fun t => ∫ s in t₀..t, γ s) (Set.Icc t₀ q) := by
      simpa only [Set.uIcc_of_le hq] using
        intervalIntegral.continuousOn_primitive_interval
          (show MeasureTheory.IntegrableOn γ (Set.uIcc t₀ q) from by
            rw [Set.uIcc_of_le hq]
            exact hc.integrableOn_Icc)
    exact ContinuousOn.intervalIntegrable_of_Icc hq
      (hc.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI)))
  rw [← intervalIntegral.integral_interval_sub_left (hint t (hb.le.trans ht)) (hint b hb.le),
    local_weight_primitive hr hγC2 t (hb.le.trans ht),
    local_weight_primitive hr hγC2 b hb.le]
  ring

/-- Divergence and the exact normalization of the shifted weight primitive. -/
private lemma local_weight_tail_asymptotics {t₀ b r : ℝ} {γ : ℝ → ℝ}
    (hb : t₀ < b) (hr : 0 < r) (hγC2 : ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hγpos : ∀ t, t₀ ≤ t → 0 < γ t)
    (hγint : ¬ MeasureTheory.IntegrableOn γ (Set.Ici t₀)) :
    Tendsto (fun t => ∫ s in b..t,
      γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u)) atTop atTop ∧
    Tendsto (fun t => (∫ s in b..t,
      γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u)) /
      Real.exp (2 * r * ∫ u in t₀..t, γ u)) atTop (𝓝 (1 / (2 * r))) := by
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  let P : ℝ → ℝ := fun t => Real.exp (2 * r * I t)
  let A : ℝ → ℝ := fun t => ∫ s in b..t,
    γ s * Real.exp (2 * r * ∫ u in t₀..s, γ u)
  have h2r : 0 < 2 * r := mul_pos (by norm_num) hr
  have hI : Tendsto I atTop atTop :=
    local_tendsto_intervalIntegral_atTop_of_not_integrable_nonneg
      hγC2.continuousOn (fun t ht => (hγpos t ht).le) hγint
  have hinner : Tendsto (fun t => 2 * r * I t) atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [tendsto_atTop.1 hI (C / (2 * r))] with t ht
    simpa only [mul_comm] using (div_le_iff₀ h2r).mp ht
  have hP : Tendsto P atTop atTop := Real.tendsto_exp_atTop.comp hinner
  have hformula : ∀ᶠ t in atTop, A t = (P t - P b) / (2 * r) := by
    filter_upwards [eventually_ge_atTop b] with t ht
    exact local_weight_tail_primitive hb hr hγC2 t ht
  have hA : Tendsto A atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [hformula, tendsto_atTop.1 hP (C * (2 * r) + P b)] with t ht hlarge
    rw [ht]
    apply (le_div_iff₀ h2r).2
    linarith
  have hPinv : Tendsto (fun t => (P t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hP
  have hnorm : Tendsto (fun t => (1 - P b * (P t)⁻¹) / (2 * r))
      atTop (𝓝 (1 / (2 * r))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := P b)).mul hPinv)).div_const (2 * r))
  refine ⟨hA, hnorm.congr' ?_⟩
  filter_upwards [hformula] with t ht
  change (1 - P b * (P t)⁻¹) / (2 * r) = A t / P t
  rw [ht]
  have hPt : P t ≠ 0 := Real.exp_ne_zero _
  field_simp
  <;> ring

/-- Convert decay against a reciprocal primitive with a nonzero limiting
normalization into decay against the negative exponential. -/
private lemma local_littleO_exponential_conversion (E A I : ℝ → ℝ) (r : ℝ)
    (hscale : Tendsto (fun t => A t / Real.exp (2 * r * I t))
      atTop (𝓝 (1 / (2 * r)))) (hr : 0 < r)
    (hdecay : IsLittleOAtTop E (fun t => (A t)⁻¹)) :
    IsLittleOAtTop E (fun t => Real.exp (-2 * r * I t)) := by
  refine ⟨⟨1, by norm_num, fun t _ => Real.exp_pos _⟩, ?_⟩
  have hc : (1 / (2 * r) : ℝ) ≠ 0 := by positivity
  have hquot := hdecay.2.div hscale hc
  have hzero : (0 : ℝ) / (1 / (2 * r)) = 0 := zero_div _
  rw [hzero] at hquot
  apply hquot.congr'
  obtain ⟨T, hTpos, hT⟩ := hdecay.1
  filter_upwards [eventually_ge_atTop T] with t ht
  have hAt : A t ≠ 0 := by
    have hi := (hT t ht).ne'
    simpa only [ne_eq, inv_eq_zero] using hi
  have hP : Real.exp (2 * r * I t) ≠ 0 := Real.exp_ne_zero _
  change (E t / (A t)⁻¹) / (A t / Real.exp (2 * r * I t)) =
    E t / Real.exp (-2 * r * I t)
  rw [show -2 * r * I t = -(2 * r * I t) by ring, Real.exp_neg]
  field_simp [hAt, hP]


/-- Nonnegative components dominated by energy inherit the potential and
velocity scales, respectively. -/
private lemma local_component_rates (E F N I : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hF : ∀ᶠ t in atTop, 0 ≤ F t ∧ F t ≤ E t)
    (hN : ∀ᶠ t in atTop, 0 ≤ N t ∧ (N t) ^ 2 ≤ 2 * E t)
    (hE : IsLittleOAtTop E (fun t => Real.exp (-2 * r * I t))) :
    IsLittleOAtTop F (fun t => Real.exp (-2 * r * I t)) ∧
    IsLittleOAtTop N (fun t => Real.exp (-r * I t)) := by
  have hP (t : ℝ) : 0 < Real.exp (-2 * r * I t) := Real.exp_pos _
  have hQ (t : ℝ) : 0 < Real.exp (-r * I t) := Real.exp_pos _
  have hQsq (t : ℝ) : (Real.exp (-r * I t)) ^ 2 = Real.exp (-2 * r * I t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  constructor
  · refine ⟨⟨1, by norm_num, fun t _ => hP t⟩, ?_⟩
    apply squeeze_zero' _ _ hE.2
    · filter_upwards [hF] with t ht
      exact div_nonneg ht.1 (hP t).le
    · filter_upwards [hF] with t ht
      exact div_le_div_of_nonneg_right ht.2 (hP t).le
  · refine ⟨⟨1, by norm_num, fun t _ => hQ t⟩, ?_⟩
    have hsq : Tendsto (fun t => (N t / Real.exp (-r * I t)) ^ 2) atTop (𝓝 0) := by
      have hupper : Tendsto (fun t => 2 * (E t / Real.exp (-2 * r * I t)))
          atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hE.2
      apply squeeze_zero' (Eventually.of_forall (fun t => sq_nonneg _)) _ hupper
      filter_upwards [hN] with t ht
      rw [div_pow, hQsq]
      simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right ht.2 (hP t).le
    have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hroot
    apply hroot.congr'
    filter_upwards [hN] with t ht
    dsimp only [Function.comp_def]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg ht.1 (hQ t).le)]


/- Authorized restricted variant (round 16): Φ is globally C¹, γ is globally
antitone, and the ordinary velocity is continuous on the closed time domain.
The eventual damping inequality uses the same explicit r as the rate.
The total energy expression below agrees with the domain-dependent canonical
energy on the open tail by local_canonical_velocity_and_energy. -/
/-- Theorem 3.1: the global energy has the stated little-o rate. -/
theorem inertial_gradient_littleO_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) (hr : r < 1 / 3)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t₀))
    (hγint : ¬ MeasureTheory.IntegrableOn γ (Set.Ici t₀)) :
    IsLittleOAtTop (fun t => Φ (x t) - minimumValue Φ hmin +
      (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2)
      (fun t => Real.exp (-2 * r * ∫ s in t₀..t, γ s)) := by
  have hminimum : ∀ y : H, minimumValue Φ hmin ≤ Φ y := hmin.choose_spec
  obtain ⟨hrpos, htail, hdd⟩ := hcond
  obtain ⟨hxC2, hγC2, hγpos, hode⟩ := classicalIGSSolution_tail t₀ γ Φ gradΦ x hx
  have hgap_nonneg : ∀ t : ℝ, 0 ≤ Φ (x t) - minimumValue Φ hmin := by
    intro t
    exact sub_nonneg.mpr (hminimum (x t))
  have hW_nonneg : ∀ t : ℝ, 0 ≤ Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by
    intro t
    exact add_nonneg (hgap_nonneg t)
      (mul_nonneg (by norm_num) (sq_nonneg ‖deriv x t‖))
  have hvelocity_sq_le : ∀ t : ℝ,
      ‖deriv x t‖ ^ 2 ≤ 2 * (Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by
    intro t
    nlinarith [hgap_nonneg t, sq_nonneg ‖deriv x t‖]
  -- Reuse the verified dependency interfaces with the explicit restricted assumptions.
  have hvel : MeasureTheory.IntegrableOn
      (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * ‖deriv x t‖ ^ 2)
      (Set.Ici t₀) := by
    exact weighted_velocity_square_integrable t₀ r Φ γ x gradΦ hmono
      ⟨hrpos, hr.le, htail, hdd⟩ hr hconv hΦ hmin hgrad hx hderivx_cont
  have hpot : MeasureTheory.IntegrableOn
      (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) *
        (Φ (x t) - minimumValue Φ hmin)) (Set.Ici t₀) := by
    exact weighted_potential_gap_integrable t₀ r Φ γ x gradΦ hmono ⟨hrpos, htail, hdd⟩ hr
      hconv hΦ hmin hminimum hgrad hx
  have hvelhalf : MeasureTheory.IntegrableOn
      (fun t => (1 / 2 : ℝ) *
        (γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * ‖deriv x t‖ ^ 2))
      (Set.Ici t₀) := by
    exact hvel.const_mul (1 / 2 : ℝ)
  have hweighted : MeasureTheory.IntegrableOn
      (fun t => (γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s)) *
        (Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2)) (Set.Ici t₀) := by
    rw [show (fun t => (γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s)) *
        (Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2)) =
        (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) *
          (Φ (x t) - minimumValue Φ hmin) +
          (1 / 2 : ℝ) *
            (γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * ‖deriv x t‖ ^ 2)) by
      funext t
      dsimp only
      ring]
    exact hpot.add hvelhalf
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  let P : ℝ → ℝ := fun t => Real.exp (2 * r * I t)
  let a : ℝ → ℝ := fun t => γ t * P t
  let W : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hmin +
    (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2
  have hweighted' : MeasureTheory.IntegrableOn (fun t => a t * W t) (Set.Ici t₀) := by
    simpa [a, P, W, I] using hweighted
  have hW_nonneg' : ∀ t, t₀ ≤ t → 0 ≤ W t := by
    intro t _
    exact hW_nonneg t
  have hW_antitone : AntitoneOn W (Set.Ioi t₀) := by
    simpa [W] using local_globalEnergy_antitoneOn t₀ Φ x γ gradΦ (minimumValue Φ hmin)
      (hΦ.differentiable (by norm_num)) hgrad hx
  have hI_atTop : Tendsto I Filter.atTop Filter.atTop := by
    simpa [I] using local_tendsto_intervalIntegral_atTop_of_not_integrable_nonneg
      hγC2.continuousOn (fun t ht => (hγpos t ht).le) hγint
  have ha_nonneg : ∀ t, t₀ ≤ t → 0 ≤ a t := by
    intro t ht
    exact mul_nonneg (hγpos t ht).le (Real.exp_pos _).le
  have hγ_interval : ∀ u v, t₀ ≤ u → u ≤ v → IntervalIntegrable γ MeasureTheory.volume u v := by
    intro u v hu huv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact hγC2.continuousOn.mono (fun s hs => hu.trans hs.1)
  let b : ℝ := t₀ + 1
  have hb : t₀ < b := by dsimp [b]; linarith
  obtain ⟨ha_tail, ha_local⟩ := local_weight_tail_regular (r := r) hb hγC2 hγpos
  obtain ⟨hA, hscale⟩ := local_weight_tail_asymptotics (r := r) hb hrpos hγC2 hγpos hγint
  have hdecay : IsLittleOAtTop W (fun t => (∫ s in b..t, a s)⁻¹) := by
    apply weighted_monotone_decay a W ha_tail ha_local
    · intro t ht
      exact hW_nonneg t
    · exact hW_antitone.mono (fun t ht => hb.trans_le ht)
    · exact hA
    · exact hweighted'.mono_set (fun t ht => hb.le.trans ht)
  exact local_littleO_exponential_conversion W (fun t => ∫ s in b..t, a s) I r
    hscale hrpos hdecay

/-- Theorem 3.1: little-o rate of the objective gap. -/
theorem inertial_gradient_littleO_rate_potential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) (hr : r < 1 / 3)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t₀))
    (hγint : ¬ MeasureTheory.IntegrableOn γ (Set.Ici t₀)) :
    IsLittleOAtTop (fun t => Φ (x t) - minimumValue Φ hmin)
      (fun t => Real.exp (-2 * r * ∫ s in t₀..t, γ s)) := by
  have hE := inertial_gradient_littleO_rate t₀ r Φ x γ gradΦ hconv hΦ hmin
    hgrad hmono hcond hr hx hderivx_cont hγint
  have hgap (t : ℝ) : 0 ≤ Φ (x t) - minimumValue Φ hmin :=
    sub_nonneg.mpr (hmin.choose_spec (x t))
  have hF : ∀ᶠ t in atTop, 0 ≤ Φ (x t) - minimumValue Φ hmin ∧
      Φ (x t) - minimumValue Φ hmin ≤
        Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by
    filter_upwards with t
    exact ⟨hgap t, le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))⟩
  have hN : ∀ᶠ t in atTop, 0 ≤ ‖deriv x t‖ ∧ ‖deriv x t‖ ^ 2 ≤
      2 * (Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by
    filter_upwards with t
    exact ⟨norm_nonneg _, by nlinarith [hgap t]⟩
  exact (local_component_rates _ _ _ _ r hcond.1 hF hN hE).1

/-- Theorem 3.1: little-o rate of the velocity norm. -/
theorem inertial_gradient_littleO_rate_velocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) (hr : r < 1 / 3)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t₀))
    (hγint : ¬ MeasureTheory.IntegrableOn γ (Set.Ici t₀)) :
    IsLittleOAtTop (fun t => ‖deriv x t‖)
      (fun t => Real.exp (-r * ∫ s in t₀..t, γ s)) := by
  have hE := inertial_gradient_littleO_rate t₀ r Φ x γ gradΦ hconv hΦ hmin
    hgrad hmono hcond hr hx hderivx_cont hγint
  have hgap (t : ℝ) : 0 ≤ Φ (x t) - minimumValue Φ hmin :=
    sub_nonneg.mpr (hmin.choose_spec (x t))
  have hF : ∀ᶠ t in atTop, 0 ≤ Φ (x t) - minimumValue Φ hmin ∧
      Φ (x t) - minimumValue Φ hmin ≤
        Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by
    filter_upwards with t
    exact ⟨hgap t, le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))⟩
  have hN : ∀ᶠ t in atTop, 0 ≤ ‖deriv x t‖ ∧ ‖deriv x t‖ ^ 2 ≤
      2 * (Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by
    filter_upwards with t
    exact ⟨norm_nonneg _, by nlinarith [hgap t]⟩
  exact (local_component_rates _ _ _ _ r hcond.1 hF hN hE).2
