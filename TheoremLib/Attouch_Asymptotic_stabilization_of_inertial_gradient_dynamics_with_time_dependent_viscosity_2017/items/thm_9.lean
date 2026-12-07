import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_lem_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_3

private theorem thm_9_tail_kernel_derivative (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ t₀, HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
  have hp_pos : ∀ t, t₀ ≤ t → 0 < p t := by
    intro t ht
    rw [hp t ht]
    exact Real.exp_pos _
  have hp_ne : ∀ t, t₀ ≤ t → p t ≠ 0 := fun t ht => ne_of_gt (hp_pos t ht)
  have hp_deriv : ∀ t, t₀ ≤ t →
      HasDerivWithinAt p (γ t * p t) (Set.Ici t₀) t := by
    intro t ht
    have hInt : IntervalIntegrable γ MeasureTheory.volume t₀ t :=
      (hγ.mono (by intro x hx; exact hx.1)).intervalIntegrable_of_Icc ht
    have hprim : HasDerivWithinAt (fun u => ∫ τ in t₀..u, γ τ) (γ t)
        (Set.Ici t₀) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · have hright : HasDerivWithinAt (fun u => ∫ τ in t₀..u, γ τ) (γ t₀)
            (Set.Ici t₀) t₀ := by
          apply intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Set.Ici t₀) (t := Set.Ioi t₀)
          · exact ⟨Set.Ioi t₀, self_mem_nhdsWithin,
              (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
          · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
        exact hright
      · have hcont : ContinuousAt γ t :=
          hγ.continuousAt (Ici_mem_nhds hlt)
        exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t₀, Ici_mem_nhds hlt,
            hγ.aestronglyMeasurable measurableSet_Ici⟩ hcont).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ τ in t₀..t, γ τ)).comp_hasDerivWithinAt t hprim
    have heq : (fun u => Real.exp (∫ τ in t₀..u, γ τ)) =ᶠ[nhdsWithin t (Set.Ici t₀)] p := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hp u hu).symm
    have hpexp : HasDerivWithinAt (fun u => Real.exp (∫ τ in t₀..u, γ τ))
        (Real.exp (∫ τ in t₀..t, γ τ) * γ t) (Set.Ici t₀) t := by
      simpa only [Function.comp_apply] using hexp
    have hder := hpexp.congr_of_eventuallyEq heq.symm (hp t ht)
    convert hder using 1
    rw [hp t ht]
    ring
  have hp_cont : ContinuousOn p (Set.Ici t₀) := by
    intro t ht
    exact (hp_deriv t ht).continuousWithinAt
  intro t ht
  let f : ℝ → ℝ := fun s => (p s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t₀) := by
    intro u hu
    exact (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator]
    , MeasureTheory.integral_indicator measurableSet_Ici
    , MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t₀)]
      fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      h₀.mono_set (by intro x hx; exact le_trans ht (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      h₀.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t₀) t := by
    have hInt : IntervalIntegrable f MeasureTheory.volume t t := by simp
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t₀) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t₀) (t := Set.Ioi t₀)
        · exact ⟨Set.Ioi t₀, self_mem_nhdsWithin,
            (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hf_cont.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · have hcont : ContinuousAt f t := hf_cont.continuousAt (Ici_mem_nhds hlt)
        exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t₀, Ici_mem_nhds hlt,
            hf_cont.aestronglyMeasurable measurableSet_Ici⟩ hcont).hasDerivWithinAt
    simpa using hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t₀) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht).mul hT
  have hΓlocal : Γ =ᶠ[nhdsWithin t (Set.Ici t₀)] fun u => p u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hΓ u hu
  have hder := hprod.congr_of_eventuallyEq hΓlocal (hΓ t ht)
  change HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t
  convert hder using 1
  dsimp [f]
  field_simp [hp_ne t ht]
  rw [hΓ t ht]
  ring

private theorem thm_9_energy_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Phi : H → ℝ}
    (hconvex : ConvexOn ℝ Set.univ Phi) {z : H} (hdiff : DifferentiableAt ℝ Phi z)
    (y : H) : inner ℝ (gradient Phi z) (y - z) ≤ Phi y - Phi z := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hconvex' : ConvexOn ℝ Set.univ (Phi ∘ L) := by
    simpa using hconvex.comp_affineMap L
  have hdL : HasDerivAt L (y - z) 0 := by
    change HasDerivAt (fun u : ℝ => AffineMap.lineMap z y u) (y - z) 0
    simp only [AffineMap.lineMap_apply_module']
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).add_const z)
  have hdPhi : HasFDerivAt Phi (fderiv ℝ Phi z) (L 0) := by
    simpa [L] using hdiff.hasFDerivAt
  have hline := hdPhi.comp_hasDerivAt 0 hdL
  have hsupport := hconvex'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hline
  simpa [L, Function.comp_def, slope_def_field, inner_gradient_left hdiff] using hsupport

private theorem thm_9_integral_bound (t₁ m M : ℝ) (Γ valueGap : ℝ → ℝ)
    (hm : m < 3 / 2) (hΓpos : ∀ t ≥ t₁, 0 < Γ t)
    (hgap : ∀ t ≥ t₁, 0 ≤ valueGap t)
    (hstrict : ∀ t ≥ t₁, (3 - 2 * m) * ∫ s in t₁..t, Γ s * valueGap s ≤ 2 * M)
    (hlocal : ∀ t ≥ t₁,
      MeasureTheory.IntegrableOn (fun s => Γ s * valueGap s) (Set.Ioc t₁ t)) :
    MeasureTheory.IntegrableOn (fun t => Γ t * valueGap t) (Set.Ici t₁) ∧
    (∫ t in Set.Ici t₁, Γ t * valueGap t) ≤ 2 * M / (3 - 2 * m) := by
  have hden : 0 < 3 - 2 * m := by linarith
  have hweight_nonneg : ∀ t ≥ t₁, 0 ≤ Γ t * valueGap t := by
    intro t ht
    exact mul_nonneg (le_of_lt (hΓpos t ht)) (hgap t ht)
  have hnorm_partial : ∀ t ≥ t₁,
      (∫ s in t₁..t, ‖Γ s * valueGap s‖) ≤ 2 * M / (3 - 2 * m) := by
    intro t ht
    calc
      (∫ s in t₁..t, ‖Γ s * valueGap s‖) = ∫ s in t₁..t, Γ s * valueGap s :=
        intervalIntegral.integral_congr (by
          intro s hs
          rw [Set.uIcc_of_le ht] at hs
          change |Γ s * valueGap s| = Γ s * valueGap s
          exact abs_of_nonneg (hweight_nonneg s hs.1))
      _ ≤ 2 * M / (3 - 2 * m) := by
        apply (le_div_iff₀ hden).2
        simpa [mul_comm] using hstrict t ht
  let f : ℝ → ℝ := fun s => Γ s * valueGap s
  have htend : Filter.Tendsto (fun n : ℕ => t₁ + n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    apply Filter.eventually_atTop.2
    refine ⟨⌈b - t₁⌉₊, ?_⟩
    intro n hn
    have hcast : (⌈b - t₁⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    have hceil : b - t₁ ≤ (⌈b - t₁⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hioi : MeasureTheory.IntegrableOn f (Set.Ioi t₁) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
      (2 * M / (3 - 2 * m)) t₁ (b := fun n : ℕ => t₁ + n)
    · intro n
      apply hlocal
      exact le_add_of_nonneg_right (Nat.cast_nonneg n)
    · exact htend
    · apply Filter.Eventually.of_forall
      intro n
      exact hnorm_partial (t₁ + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hici : MeasureTheory.IntegrableOn f (Set.Ici t₁) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := f) (by finiteness)).2 hioi
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₁ hioi htend
  have hioi_bound : (∫ s in Set.Ioi t₁, f s) ≤ 2 * M / (3 - 2 * m) := by
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro n
    apply (le_div_iff₀ hden).2
    simpa [f, mul_comm] using hstrict (t₁ + n)
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  refine ⟨hici, ?_⟩
  change (∫ t in Set.Ici t₁, f t) ≤ 2 * M / (3 - 2 * m)
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi'
    (MeasureTheory.measure_singleton (μ := MeasureTheory.volume) _)]
  exact hioi_bound

private theorem thm_9_kernel_pos (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hγcont : ContinuousOn γ (Set.Ici t₀))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ t₀, 0 < Γ t := by
  have hpPos (t : ℝ) (ht : t₀ ≤ t) : 0 < p t := hp t ht ▸ Real.exp_pos _
  have hpCont : ContinuousOn p (Set.Ici t₀) := by
    intro t ht
    have hγIoi := hγcont.mono Set.Ioi_subset_Ici_self
    have hfun : p =ᶠ[nhdsWithin t (Set.Ici t₀)] (fun u => Real.exp (∫ s in t₀..u, γ s)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hp u hu
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hfun (hp t ht)
    · rcases (show t₀ ≤ t from ht).eq_or_lt with rfl | ht'
      · exact (intervalIntegral.integral_hasDerivWithinAt_right
          (s := Set.Ici t₀) (t := Set.Ioi t₀)
          (show IntervalIntegrable γ MeasureTheory.volume t₀ t₀ by simp)
          ⟨Set.Ioi t₀, self_mem_nhdsWithin, hγIoi.aestronglyMeasurable measurableSet_Ioi⟩
          ((hγcont t₀ Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)).exp.continuousWithinAt
      · have hi : IntervalIntegrable γ MeasureTheory.volume t₀ t :=
          (hγcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht'.le
        exact (intervalIntegral.integral_hasDerivAt_right hi
          (hγIoi.stronglyMeasurableAtFilter isOpen_Ioi t ht')
          (hγIoi.continuousAt (Ioi_mem_nhds ht'))).exp.continuousAt.continuousWithinAt

  let q : ℝ → ℝ := fun t => (p t)⁻¹
  have hrepr (t : ℝ) (ht : t₀ ≤ t) : Γ t = p t * ∫ s in Set.Ioi t, q s := by
    rw [hΓ t ht]
    change p t * (∫ s, if t ≤ s then q s else 0) = _
    rw [show (fun s => if t ≤ s then q s else 0) = (Set.Ici t).indicator q by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hΓcont : ContinuousOn Γ (Set.Ici t₀) := by
    apply (hpCont.mul (((integrableOn_Ici_iff_integrableOn_Ioi).mp h₀).continuousOn_Ici_primitive_Ioi)).congr
    intro t ht
    exact hrepr t ht
  have hresult (t : ℝ) (ht : t₀ ≤ t) : 0 < Γ t := by
    rw [hrepr t ht]
    apply mul_pos (hpPos t ht)
    have hb : t ≤ t + 1 := by linarith
    have hqCont : ContinuousOn q (Set.Icc t (t + 1)) :=
      (hpCont.mono (fun _ (hs : _ ∈ Set.Icc t (t + 1)) => ht.trans hs.1)).inv₀ (fun s hs => ne_of_gt (hpPos s (ht.trans hs.1)))
    have hcompact : 0 < ∫ s in t..t + 1, q s := by
      apply intervalIntegral.integral_pos (show t < t + 1 by linarith) hqCont
      · exact fun s hs => inv_nonneg.mpr (hpPos s (ht.trans hs.1.le)).le
      · exact ⟨t, ⟨le_rfl, hb⟩, inv_pos.mpr (hpPos t ht)⟩
    apply hcompact.trans_le
    rw [intervalIntegral.integral_of_le hb]
    have hi := ((integrableOn_Ici_iff_integrableOn_Ioi).mp h₀).mono_set (Set.Ioi_subset_Ioi ht)
    apply MeasureTheory.setIntegral_mono_set hi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      exact inv_nonneg.mpr (hpPos s (ht.trans hs.le)).le
    · exact Filter.Eventually.of_forall fun _ hs => hs.1
  exact hresult

/-- Theorem 6.1 for the perturbed inertial-gradient equation. -/
theorem thm_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x forcing : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hxbar : xbar ∈ Optimization.argminSet Phi)
    (htraj : IsPerturbedInertialGradientTrajectory t₀ γ Phi x forcing)
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hg : MeasureTheory.IntegrableOn (fun t => Γ t * ‖forcing t‖) (Set.Ici t₀)) :
    let v := derivWithin x (Set.Ici t₀)
    let gap := fun t => Phi (x t) - Phi xbar
    let C := fun t => Γ t ^ 2 * ((1 / 2 : ℝ) * ‖v t‖ ^ 2 + gap t) +
      (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 + Γ t * |inner ℝ (v t) (x t - xbar)|
    let B := fun a => ∫ t in Set.Ici a, Γ t * ‖forcing t‖
    let M := fun a => C a + (Real.sqrt (2 * C a) + B a) * B a
    (∀ a ≥ t₀, (∀ t ≥ a, γ t * Γ t ≤ 3 / 2) →
      ∀ t ≥ a, gap t ≤ M a / Γ t ^ 2) ∧
    (∀ a ≥ t₀, ∀ m < 3 / 2, (∀ t ≥ a, γ t * Γ t ≤ m) →
      MeasureTheory.IntegrableOn (fun t => Γ t * gap t) (Set.Ici a) ∧
      (∫ t in Set.Ici a, Γ t * gap t) ≤ 2 * M a / (3 - 2 * m)) := by
  intro v gap C B M
  let I := Set.Ici t₀
  let Y : ℝ → H := fun t => x t - xbar + Γ t • v t
  let E : ℝ → ℝ := fun t => Γ t ^ 2 * gap t + ‖Y t‖ ^ 2 / 2
  let q : ℝ → ℝ := fun t => Γ t * ‖forcing t‖
  let f : ℝ → ℝ := fun t => Γ t * gap t
  let P : ℝ → ℝ := fun t => inner ℝ (Y t) (Γ t • forcing t)
  have hΓpos := thm_9_kernel_pos t₀ γ p Γ hp hγcont h₀ hΓ
  have hΓD := thm_9_tail_kernel_derivative t₀ γ p Γ hγcont hp h₀ hΓ
  have hΓcont : ContinuousOn Γ I := fun t ht => (hΓD t ht).continuousWithinAt
  have hgap (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  have hv : ContDiffOn ℝ 1 v I := htraj.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hgapCont : ContinuousOn gap I := (hPhi.continuous.comp_continuousOn htraj.1.continuousOn).sub
    continuousOn_const
  have hY : ContinuousOn Y I :=
    (htraj.1.continuousOn.sub continuousOn_const).add (hΓcont.smul hv.continuousOn)
  have hgrad : Continuous (gradient Phi) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hPhi.continuous_fderiv (by norm_num))
  have hforcing : ContinuousOn forcing I := by
    refine ((hv.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).add
      (hγcont.smul hv.continuousOn) |>.add
      (hgrad.comp_continuousOn htraj.1.continuousOn)).congr ?_
    intro t ht
    exact (htraj.2 t ht).2.symm
  have hqCont : ContinuousOn q I := hΓcont.mul hforcing.norm
  have hfCont : ContinuousOn f I := hΓcont.mul hgapCont
  have hPCont : ContinuousOn P I := hY.inner (hΓcont.smul hforcing)
  have hEnonneg (t : ℝ) : 0 ≤ E t :=
    add_nonneg (mul_nonneg (sq_nonneg _) (hgap t)) (by positivity)
  have hEcont : ContinuousOn E I :=
    ((hΓcont.pow 2).mul hgapCont).add ((hY.norm.pow 2).div_const 2)
  have hC (t : ℝ) (ht : t₀ ≤ t) : E t ≤ C t := by
    dsimp [E, C, Y]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (hΓpos t ht),
      real_inner_smul_right, real_inner_comm (x t - xbar) (v t)]
    nlinarith only [mul_le_mul_of_nonneg_left
      (le_abs_self (inner ℝ (x t - xbar) (v t))) (hΓpos t ht).le]
  have hD (t : ℝ) (ht : t₀ ≤ t) :
      ∃ D, HasDerivWithinAt E D I t ∧
        D ≤ P t - (3 - 2 * (γ t * Γ t)) * f t := by
    have hxD : HasDerivWithinAt x (v t) I t :=
      (htraj.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD : HasDerivWithinAt v (derivWithin v I t) I t :=
      (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    obtain ⟨hPt, hODE⟩ := htraj.2 t ht
    have ha : derivWithin v I t = forcing t - (γ t • v t + gradient Phi (x t)) := by
      apply eq_sub_of_add_eq
      simpa only [← add_assoc] using hODE
    have hgD := (hPt.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Phi xbar)
    have hYD : HasDerivWithinAt Y (Γ t • forcing t - Γ t • gradient Phi (x t)) I t := by
      convert (hxD.sub_const xbar).add ((hΓD t ht).smul hvD) using 1
      rw [ha]
      module
    have hED := (((hΓD t ht).pow 2).mul hgD).add (hYD.norm_sq.div_const 2)
    have he : HasDerivWithinAt E
        (P t + 2 * Γ t * (γ t * Γ t - 1) * gap t -
          Γ t * inner ℝ (gradient Phi (x t)) (x t - xbar)) I t := by
      convert hED using 1
      simp only [P, Y, inner_sub_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_right, ← inner_gradient_left hPt, pow_one, Nat.cast_ofNat,
        Pi.pow_apply, Function.comp_apply, gap]
      rw [real_inner_comm (gradient Phi (x t)) (x t - xbar),
        real_inner_comm (gradient Phi (x t)) (v t)]
      simp only [inner_sub_right]
      ring
    refine ⟨_, he, ?_⟩
    have hs := thm_9_energy_gradient_support hconvex hPt xbar
    rw [show xbar - x t = -(x t - xbar) by abel, inner_neg_right] at hs
    have hs' : gap t ≤ inner ℝ (gradient Phi (x t)) (x t - xbar) := by
      dsimp [gap]
      linarith
    have hm := mul_le_mul_of_nonneg_left hs' (hΓpos t ht).le
    dsimp [f]
    nlinarith only [hm]
  have hIntegrated (a : ℝ) (ha : t₀ ≤ a) (k : ℝ)
      (hk : ∀ s ≥ a, k ≤ 3 - 2 * (γ s * Γ s)) (t : ℝ) (ht : a ≤ t) :
      E t + k * (∫ s in a..t, f s) ≤ C a + ∫ s in a..t, P s := by
    let R : ℝ → ℝ := fun s => k * f s - P s
    let A : ℝ → ℝ := fun s => ∫ u in a..s, R u
    have hRc : ContinuousOn R I := (hfCont.const_mul k).sub hPCont
    have hloc (b : ℝ) (hb : a ≤ b) : IntervalIntegrable R MeasureTheory.volume a b :=
      (hRc.mono (fun _ (hs : _ ∈ Set.Icc a b) => ha.trans hs.1)).intervalIntegrable_of_Icc hb
    have hAc : ContinuousOn A (Set.Icc a t) := by
      simpa [A, Set.uIcc_of_le ht] using
        intervalIntegral.continuousOn_primitive_interval' (hloc t ht)
          (show a ∈ Set.uIcc a t by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩)
    have hanti : AntitoneOn (fun s => E s + A s) (Set.Icc a t) := by
      have hd (s : ℝ) (hs : s ∈ interior (Set.Icc a t)) :
          ∃ D ≤ 0, HasDerivAt (fun u => E u + A u) D s := by
        rw [interior_Icc] at hs
        have hs₀ := ha.trans_lt hs.1
        obtain ⟨D, hED, hle⟩ := hD s hs₀.le
        have hc := hRc.mono Set.Ioi_subset_Ici_self
        have hAD : HasDerivAt A (R s) s :=
          intervalIntegral.integral_hasDerivAt_right (hloc s hs.1.le)
            (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs₀)
            (hc.continuousAt (Ioi_mem_nhds hs₀))
        refine ⟨_, ?_, (hED.hasDerivAt (Ici_mem_nhds hs₀)).add hAD⟩
        have hmul := mul_le_mul_of_nonneg_right (hk s hs.1.le)
          (mul_nonneg (hΓpos s hs₀.le).le (hgap s))
        change k * f s ≤ (3 - 2 * (γ s * Γ s)) * f s at hmul
        dsimp [R]
        linarith
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((hEcont.mono (fun _ (hs : _ ∈ Set.Icc a t) => ha.trans hs.1)).add hAc)
      · intro s hs
        obtain ⟨_, _, hds⟩ := hd s hs
        exact hds.differentiableAt.differentiableWithinAt
      · intro s hs
        obtain ⟨_, hle, hds⟩ := hd s hs
        change deriv (fun u => E u + A u) s ≤ 0
        rwa [hds.deriv]
    have hle := hanti (show a ∈ Set.Icc a t from ⟨le_rfl, ht⟩)
      (show t ∈ Set.Icc a t from ⟨ht, le_rfl⟩) ht
    have hfInt : IntervalIntegrable f MeasureTheory.volume a t :=
      (hfCont.mono (fun _ (hs : _ ∈ Set.Icc a t) => ha.trans hs.1)).intervalIntegrable_of_Icc ht
    have hPInt : IntervalIntegrable P MeasureTheory.volume a t :=
      (hPCont.mono (fun _ (hs : _ ∈ Set.Icc a t) => ha.trans hs.1)).intervalIntegrable_of_Icc ht
    change E t + A t ≤ E a + A a at hle
    dsimp [A, R] at hle
    rw [intervalIntegral.integral_sub (hfInt.const_mul k) hPInt,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_same, add_zero] at hle
    linarith [hC a ha]
  have hq (s : ℝ) (hs : t₀ ≤ s) : 0 ≤ q s :=
    mul_nonneg (hΓpos s hs).le (norm_nonneg _)
  have hP (s : ℝ) (hs : t₀ ≤ s) : P s ≤ q s * ‖Y s‖ := by
    apply (le_abs_self (P s)).trans
    simpa [P, q, norm_smul, Real.norm_eq_abs, abs_of_pos (hΓpos s hs), mul_comm] using
      abs_real_inner_le_norm (Y s) (Γ s • forcing s)
  have hForced (a : ℝ) (ha : t₀ ≤ a) (h₁ : ∀ t ≥ a, γ t * Γ t ≤ 3 / 2)
      (t : ℝ) (ht : a ≤ t) : (∫ s in a..t, P s) ≤ (Real.sqrt (2 * C a) + B a) * B a := by
    have hCa := (hEnonneg a).trans (hC a ha)
    have hqInt : MeasureTheory.IntegrableOn q (Set.Ici a) :=
      hg.mono_set (Set.Ici_subset_Ici.mpr ha)
    have hB (b : ℝ) (hb : a ≤ b) : (∫ s in a..b, q s) ≤ B a := by
      rw [intervalIntegral.integral_of_le hb]
      apply MeasureTheory.setIntegral_mono_set hqInt
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        exact hq s (ha.trans hs)
      · exact Filter.Eventually.of_forall fun _ hs => hs.1.le
    have hBnonneg : 0 ≤ B a := by simpa using hB a le_rfl
    have hbound (b : ℝ) (hb : a ≤ b) : ‖Y b‖ ≤ Real.sqrt (2 * C a) + B a := by
      have hsqrt : Real.sqrt (2 * C a) ^ 2 / 2 = C a := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hsubset : Set.Icc a b ⊆ I := fun _ hs => ha.trans hs.1
      have hroot := integral_gronwall_sqrt_inequality a b (Real.sqrt (2 * C a))
        q (fun s => ‖Y s‖) (Real.sqrt_nonneg _) (hqCont.mono hsubset)
        (hY.norm.mono hsubset) (fun s hs => hq s (hsubset hs)) ?_ b ⟨hb, le_rfl⟩
      · rw [abs_of_nonneg (norm_nonneg _)] at hroot
        exact hroot.trans (add_le_add le_rfl (hB b hb))
      · intro s hs
        rw [hsqrt]
        have he := hIntegrated a ha 0 (by intro u hu; linarith [h₁ u hu]) s hs.1
        simp only [zero_mul, add_zero] at he
        have he' : ‖Y s‖ ^ 2 / 2 ≤ E s := le_add_of_nonneg_left
          (mul_nonneg (sq_nonneg _) (hgap s))
        apply he'.trans (he.trans (add_le_add le_rfl ?_))
        have hsub : Set.Icc a s ⊆ I := fun _ hu => ha.trans hu.1
        exact intervalIntegral.integral_mono_on hs.1
          ((hPCont.mono hsub).intervalIntegrable_of_Icc hs.1)
          (((hqCont.mul hY.norm).mono hsub).intervalIntegrable_of_Icc hs.1)
          (fun u hu => hP u (hsub hu))
    let K := Real.sqrt (2 * C a) + B a
    have hK : 0 ≤ K := add_nonneg (Real.sqrt_nonneg _) hBnonneg
    have hsub : Set.Icc a t ⊆ I := fun _ hs => ha.trans hs.1
    calc
      (∫ s in a..t, P s) ≤ ∫ s in a..t, K * q s := by
        exact intervalIntegral.integral_mono_on ht
          ((hPCont.mono hsub).intervalIntegrable_of_Icc ht)
          (((hqCont.const_mul K).mono hsub).intervalIntegrable_of_Icc ht)
          (fun s hs => (hP s (hsub hs)).trans (by
            rw [mul_comm K]
            exact mul_le_mul_of_nonneg_left (hbound s hs.1) (hq s (hsub hs))))
      _ ≤ K * B a := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hB t ht) hK
  have hEnergy (a : ℝ) (ha : t₀ ≤ a) (h₁ : ∀ t ≥ a, γ t * Γ t ≤ 3 / 2)
      (t : ℝ) (ht : a ≤ t) : E t ≤ M a := by
    have he := hIntegrated a ha 0 (by intro u hu; linarith [h₁ u hu]) t ht
    simp only [zero_mul, add_zero] at he
    exact he.trans (add_le_add le_rfl (hForced a ha h₁ t ht))
  constructor
  · intro a ha h₁ t ht
    apply (le_div_iff₀ (sq_pos_of_pos (hΓpos t (ha.trans ht)))).2
    rw [mul_comm]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ ‖Y t‖ ^ 2 / 2)).trans
      (hEnergy a ha h₁ t ht)
  · intro a ha m hm h₁
    have hweak (t : ℝ) (ht : a ≤ t) := (h₁ t ht).trans hm.le
    apply thm_9_integral_bound a m (M a) Γ gap hm (fun t ht => hΓpos t (ha.trans ht))
      (fun t _ => hgap t)
    · intro t ht
      have he := hIntegrated a ha (3 - 2 * m) (by intro u hu; linarith [h₁ u hu]) t ht
      have hp := hForced a ha hweak t ht
      have hn := hEnonneg t
      have hM := hn.trans (hEnergy a ha hweak t ht)
      dsimp [M] at hM ⊢
      change E t + (3 - 2 * m) * (∫ s in a..t, Γ s * gap s) ≤ _ at he
      linarith
    · intro t ht
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      exact (hfCont.mono (fun _ (hs : _ ∈ Set.Icc a t) => ha.trans hs.1)).intervalIntegrable_of_Icc ht
