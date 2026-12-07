import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_4
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_thm_1

set_option maxHeartbeats 3000000
namespace AttouchContinuousNewton

/-- Corrected Theorem 4.8. The theorem constructs the LG modes and their error
bounds, proves the exact modal phases and their `o(ε)` expansion, and represents
any solution. Independence of the selected modes is proved by construction;
the growing-mode bound includes the explicit initialization allowance `C ≤ 1/2`.
The logarithmic derivative is integrated exactly to obtain the square-root prefactors. -/
theorem theorem_4_8_asymptotic_representation
    (x α ε p r φ : ℝ → ℝ) (β lam x₀ v₀ : ℝ)
    (h4 : Assumption4 α ε β lam) (h5 : Assumption5 α ε)
    (hLam : 0 < lam) (hmodel : Q1VMDINAVD ε α β lam hLam x) (hβ : 0 < β)
    (hα_nonneg : ∀ t, 0 ≤ t → 0 ≤ α t)
    (hα_deriv_nonpos : ∀ t, 0 ≤ t → deriv α t ≤ 0)
    (hε_pos : ∀ t, 0 < ε t) (hε_antitone : AntitoneOn ε (Set.Ici 0))
    (hε_deriv_nonpos : ∀ t, 0 ≤ t → deriv ε t ≤ 0)
    (hεslow : Filter.Tendsto (fun t => deriv ε t / ε t) Filter.atTop (nhds 0))
    (hx : ContDiff ℝ 2 x) (hx₀ : x 0 = x₀) (hv₀ : deriv x 0 = v₀)
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    (hr : ∀ t, r t = (p t)^2 / 4 + deriv p t / 2 - lam / ε t)
    (hφ : ∀ t, φ t =
      (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) / (16 * (r t)^(5/2:ℝ))) :
    ∃ Y₁ V₁ Y₂ V₂ q : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1/2 ∧
      LGNormalizedMode r φ 1 Y₁ V₁ ∧ LGNormalizedMode r φ (-1) Y₂ V₂ ∧
      (∀ t, 0 ≤ t → |Y₁ t - 1| ≤ (1+C) * Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1) ∧
      (∀ t, 0 ≤ t → |Y₂ t - 1| ≤ Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1) ∧
      Filter.Tendsto (fun t => q t / ε t) Filter.atTop (nhds 0) ∧
      (∀ t, 0 ≤ t → Real.sqrt (r t) - p t / 2 =
        deriv p t / (2 * p t) - lam / (α t + β * lam) -
          lam^2 * ε t / (α t + β * lam)^3 + q t) ∧
      ∃ A B : ℝ, ∀ t, 0 ≤ t → x t =
          A * (r t)^(-1/4:ℝ) * Real.sqrt (p t) * Y₁ t *
            Real.exp (∫ s in (0:ℝ)..t,
              -lam / (α s + β * lam) - lam^2 * ε s / (α s + β * lam)^3 + q s) +
          B * (r t)^(-1/4:ℝ) / Real.sqrt (p t) * Y₂ t *
            Real.exp (∫ s in (0:ℝ)..t,
              -p s + lam / (α s + β * lam) + lam^2 * ε s / (α s + β * lam)^3 - q s) := by
  let P := fun t => ∫ s in (0:ℝ)..t, p s / 2
  let y := fun t => x t * Real.exp (P t)
  have hεne : ∀ t, ε t ≠ 0 := fun t => (hε_pos t).ne'
  have hpC3 : ContDiff ℝ 3 p := by
    rw [show p = fun t => (α t + β * lam) / ε t from funext hp]
    exact (h4.alpha_three_times_continuously_differentiable.add contDiff_const).div
      h4.epsilon_three_times_continuously_differentiable hεne
  have hrC : ContDiff ℝ 2 r := by
    rw [show r = fun t => (p t)^2 / 4 + deriv p t / 2 - lam / ε t from funext hr]
    exact (((hpC3.of_le (by norm_num)).pow 2).div_const 4).add
      ((ContDiff.deriv' (n := 2) hpC3).div_const 2) |>.sub
      (contDiff_const.div (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hεne)
  have hPd : ∀ t, HasDerivAt P (p t / 2) t := fun t =>
    ((hpC3.continuous.div_const 2).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hPC : ContDiff ℝ 2 P := by
    change ContDiff ℝ (1 + 1) P
    apply contDiff_succ_iff_deriv.2
    refine ⟨fun t => (hPd t).differentiableAt, by norm_num, ?_⟩
    rw [show deriv P = fun t => p t / 2 from funext (fun t => (hPd t).deriv)]
    exact (hpC3.of_le (by norm_num)).div_const 2
  have hyC : ContDiff ℝ 2 y := hx.mul hPC.exp
  obtain ⟨_, _, hrpos, _, hyode⟩ := lemma_4_5_liouville_transformation α ε x p r y β lam x₀ v₀
    h4 hLam hmodel hβ hα_nonneg hα_deriv_nonpos hε_pos
    (fun s t hs hst => hε_antitone hs (hs.trans hst) hst)
    hε_deriv_nonpos hx hp hr (fun t => rfl) hx₀ hv₀
  have hφc : ContinuousOn φ (Set.Ici 0) := by
    rw [show φ = fun t =>
      (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) / (16 * (r t)^(5/2:ℝ)) from funext hφ]
    have hrc := hrC.continuous
    have hrd := hrC.continuous_deriv (by norm_num)
    have hrdd := (ContDiff.deriv' (n := 1) hrC).continuous_deriv (by norm_num)
    exact (((hrc.const_mul 4).mul hrdd).sub ((hrd.pow 2).const_mul 5)).continuousOn.div
      ((hrc.continuousOn.rpow_const (fun t ht => Or.inl (hrpos t ht).ne')).const_mul 16)
      (fun t ht => by have h := hrpos t ht; positivity)
  have hφi := lemma_4_7_phi_integrable α ε p r φ β lam h4 h5 hLam hβ hα_nonneg
    hα_deriv_nonpos (fun t ht => hε_pos t) hε_antitone hε_deriv_nonpos hp hr hφ
  obtain ⟨Y₁, V₁, Y₂, V₂, C, hC, hChalf, hM₁, hM₂, he₁, he₂, hW⟩ :=
    liouville_green_basis r φ hrpos hrC hφc (fun t ht => hφ t) hφi
  have hode₁ : ∀ t, 0 < t → HasDerivAt (deriv (LGMode r 1 Y₁)) (r t * LGMode r 1 Y₁ t) t := by
    intro t ht
    exact (normalized_lg_to_scalar_ode r φ Y₁ V₁ 1 (by norm_num) hrpos
      (fun t ht => hrC.contDiffAt) (fun t ht => hM₁.2.2.1 t ht.le)
      (fun t ht => hM₁.2.2.2 t ht.le) (fun t ht => hφ t) hrC.continuous.continuousOn t ht).2
  have hode₂ : ∀ t, 0 < t → HasDerivAt (deriv (LGMode r (-1) Y₂)) (r t * LGMode r (-1) Y₂ t) t := by
    intro t ht
    exact (normalized_lg_to_scalar_ode r φ Y₂ V₂ (-1) (by norm_num) hrpos
      (fun t ht => hrC.contDiffAt) (fun t ht => hM₂.2.2.1 t ht.le)
      (fun t ht => hM₂.2.2.2 t ht.le) (fun t ht => hφ t) hrC.continuous.continuousOn t ht).2
  have hαanti : AntitoneOn α (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) h4.alpha_three_times_continuously_differentiable.continuous.continuousOn
    · exact (h4.alpha_three_times_continuously_differentiable.differentiable (by norm_num)).differentiableOn
    · intro t ht; exact hα_deriv_nonpos t (interior_subset ht)
  obtain ⟨L, hL, hαlim⟩ := coefficient_limit_of_antitone_nonnegative α hαanti hα_nonneg
  have hαdlim : Filter.Tendsto (deriv α) Filter.atTop (nhds 0) := by
    have hi : MeasureTheory.IntegrableOn (deriv (deriv α)) (Set.Ioi 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mp h5.alpha_second_deriv_integrable
    have hh := MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => ((ContDiff.deriv' (n := 2) h4.alpha_three_times_continuously_differentiable).differentiable (by norm_num) t).hasDerivAt) hi
    have hg : MeasureTheory.IntegrableAtFilter (deriv α) Filter.atTop :=
      ⟨Set.Ici 0, Filter.Ici_mem_atTop 0, h5.alpha_deriv_integrable⟩
    have hz := hg.eq_zero_of_tendsto (by
      intro s hs
      obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.1 hs
      rw [← top_le_iff, ← Real.volume_Ici (a := b)]
      exact MeasureTheory.measure_mono hb) hh
    simpa only [hz] using hh
  obtain ⟨q, hq, hphase⟩ := lg_slow_phase_expansion α ε p r β lam
    (h4.alpha_three_times_continuously_differentiable.of_le (by norm_num))
    (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num))
    hβ hLam hα_nonneg (fun t ht => hε_pos t) hrpos L hL hαlim hαdlim
    h5.epsilon_tends_to_zero hεslow hp hr
  refine ⟨Y₁, V₁, Y₂, V₂, q, C, hC, hChalf, hM₁, hM₂, he₁, he₂, hq, hphase, ?_⟩
  obtain ⟨hz₁, hdz₁, hz₁'⟩ := lg_mode_ray_regularity r φ Y₁ V₁ 1 hrC hrpos hM₁
  obtain ⟨hz₂, hdz₂, hz₂'⟩ := lg_mode_ray_regularity r φ Y₂ V₂ (-1) hrC hrpos hM₂
  obtain ⟨A, B, hrep⟩ := scalar_ray_basis_representation r y (LGMode r 1 Y₁) (LGMode r (-1) Y₂)
    hrC.continuous.continuousOn hyC.continuous.continuousOn hz₁ hz₂
    (hyC.continuous_deriv (by norm_num)).continuousOn hdz₁ hdz₂
    (fun t ht => (hyC.differentiable (by norm_num) t).hasDerivAt)
    (fun t ht => hz₁' t ht.le) (fun t ht => hz₂' t ht.le)
    (fun t ht => by
      have hd := ((ContDiff.deriv' (n := 1) hyC).differentiable (by norm_num) t).hasDerivAt
      rwa [sub_eq_zero.mp (hyode t ht.le)] at hd) hode₁ hode₂ hW
  have hraw : ∀ t, 0 ≤ t → x t =
      A * (r t)^(-1/4:ℝ) * Y₁ t * Real.exp (∫ s in (0:ℝ)..t, Real.sqrt (r s) - p s / 2) +
      B * (r t)^(-1/4:ℝ) * Y₂ t * Real.exp (∫ s in (0:ℝ)..t, -Real.sqrt (r s) - p s / 2) := by
    intro t ht
    have hh := congrArg (fun v => v * Real.exp (-P t)) (hrep t ht)
    have hcS : Continuous (fun s => Real.sqrt (r s)) := Real.continuous_sqrt.comp hrC.continuous
    have hcp : Continuous (fun s => p s / 2) := hpC3.continuous.div_const 2
    have heplus : Real.exp (∫ s in (0:ℝ)..t, Real.sqrt (r s) - p s / 2) =
        Real.exp (∫ s in (0:ℝ)..t, Real.sqrt (r s)) * Real.exp (-P t) := by
      rw [intervalIntegral.integral_sub (hcS.intervalIntegrable 0 t) (hcp.intervalIntegrable 0 t), Real.exp_sub]
      simp only [P, Real.exp_neg, div_eq_mul_inv]
    have heminus : Real.exp (∫ s in (0:ℝ)..t, -Real.sqrt (r s) - p s / 2) =
        Real.exp (-(∫ s in (0:ℝ)..t, Real.sqrt (r s))) * Real.exp (-P t) := by
      rw [intervalIntegral.integral_sub (hcS.neg.intervalIntegrable 0 t) (hcp.intervalIntegrable 0 t),
        intervalIntegral.integral_neg, Real.exp_sub]
      simp only [P, Real.exp_neg, div_eq_mul_inv]
    have hcancel : Real.exp (P t) * Real.exp (-P t) = 1 := by rw [← Real.exp_add]; simp
    dsimp [y] at hh
    rw [mul_assoc, hcancel, mul_one] at hh
    rw [heplus, heminus]
    dsimp [LGMode] at hh
    simp only [one_mul, neg_one_mul] at hh
    nlinarith only [hh]

  have hppos : ∀ t, 0 ≤ t → 0 < p t := by
    intro t ht
    rw [hp t]
    exact div_pos (add_pos_of_nonneg_of_pos (hα_nonneg t ht) (mul_pos hβ hLam)) (hε_pos t)
  obtain ⟨A', B', hconverted⟩ := lg_modal_prefactor_conversion p r Y₁ Y₂ x A B
    (hpC3.of_le (by norm_num)) hppos hrC.continuous hraw
  refine ⟨A', B', ?_⟩
  intro t ht
  have hslow : (∫ s in (0:ℝ)..t, Real.sqrt (r s) - p s / 2 - deriv p s / (2*p s)) =
      ∫ s in (0:ℝ)..t, -lam / (α s + β*lam) - lam^2*ε s/(α s+β*lam)^3 + q s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hh := hphase s hs.1
    dsimp only
    linear_combination hh
  have hfast : (∫ s in (0:ℝ)..t, -Real.sqrt (r s) - p s / 2 + deriv p s / (2*p s)) =
      ∫ s in (0:ℝ)..t, -p s + lam / (α s + β*lam) + lam^2*ε s/(α s+β*lam)^3 - q s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hh := hphase s hs.1
    dsimp only
    linear_combination -hh
  simpa only [hslow, hfast] using hconverted t ht

end AttouchContinuousNewton
