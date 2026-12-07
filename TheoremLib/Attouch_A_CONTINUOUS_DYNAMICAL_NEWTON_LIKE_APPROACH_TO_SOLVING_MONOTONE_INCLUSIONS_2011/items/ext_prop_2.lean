import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Foundation.FixedPoint.Nonexpansive
import Foundation.SetValued.Monotone
import Foundation.SetValued.MaximalMonotone
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_6
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.lem_1

namespace AttouchSvaiter2011

open Filter Topology

/-- The cocoercivity estimate specialized to a zero of the operator. -/
theorem cocoercive_residual_inner_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → H) (theta : ℝ) (hC : CocoerciveOn theta Set.univ (fun x : Set.univ => A x))
    {x p : H} (hp : A p = 0) :
    theta * ‖A x‖ ^ 2 ≤ inner ℝ (A x) (x - p) := by
  simpa [hp, real_inner_comm] using
    hC.ineq (⟨x, Set.mem_univ x⟩ : Set.univ) (⟨p, Set.mem_univ p⟩ : Set.univ)

/-- Along a classical cocoercive flow, the half squared distance to a zero dissipates energy. -/
theorem cocoercive_flow_energy_derivative_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → H) (theta : ℝ) (z dz : ℝ → H)
    (hC : CocoerciveOn theta Set.univ (fun x : Set.univ => A x))
    {p : H} {t : ℝ} (hp : A p = 0)
    (hflow : HasDerivAt z (dz t) t ∧ dz t + A (z t) = 0) :
    deriv (fun s => ‖z s - p‖ ^ 2 / 2) t ≤ -theta * ‖A (z t)‖ ^ 2 := by
  have hz : HasDerivAt (fun s => z s - p) (dz t) t := hflow.1.sub_const p
  have hF : HasDerivAt (fun s => ‖z s - p‖ ^ 2 / 2) (inner ℝ (z t - p) (dz t)) t := by
    convert hz.norm_sq.div_const 2 using 1
    all_goals ring
  rw [hF.deriv]
  rw [eq_neg_of_add_eq_zero_left hflow.2, inner_neg_right]
  have hbound := cocoercive_residual_inner_bound A theta hC hp (x := z t)
  rw [real_inner_comm] at hbound
  linarith

/-- The finite-time Lyapunov inequality for a classical cocoercive flow.  This is the
compact-interval part of the energy argument used in Proposition 3.11. -/
theorem cocoercive_flow_energy_on_Icc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → H) (theta : ℝ) (z dz : ℝ → H)
    (_htheta : 0 < theta) (hC : CocoerciveOn theta Set.univ (fun x : Set.univ => A x))
    (p : H) (hp : A p = 0)
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (dz t) t ∧ dz t + A (z t) = 0) :
    ∀ t : ℝ, 0 ≤ t →
      ‖z t - p‖ ^ 2 / 2 + theta * ∫ s in 0..t, ‖A (z s)‖ ^ 2 ≤ ‖z 0 - p‖ ^ 2 / 2 := by
  intro t ht
  let F : ℝ → ℝ := fun s => ‖z s - p‖ ^ 2 / 2
  let g : ℝ → ℝ := fun s => inner ℝ (z s - p) (dz s)
  have hFderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (g s) s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
      exact hs'.1
    have hz := (hflow s hs0).1.sub_const p
    dsimp [F, g]
    convert hz.norm_sq.div_const 2 using 1
    all_goals ring
  have hAcont : Continuous A := by
    have hsub : Continuous (fun x : H => (⟨x, Set.mem_univ x⟩ : Set.univ)) := by fun_prop
    simpa using (lipschitzWith_of_cocoercive hC).continuous.comp hsub
  have hzcont : ContinuousOn z (Set.uIcc 0 t) := by
    intro s hs
    have hs0 : 0 ≤ s := by
      have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
      exact hs'.1
    exact (hflow s hs0).1.continuousAt.continuousWithinAt
  have hdzcont : ContinuousOn dz (Set.uIcc 0 t) := by
    refine (hAcont.comp_continuousOn hzcont).neg.congr ?_
    intro s hs
    have hs0 : 0 ≤ s := by
      have hs' : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
      exact hs'.1
    exact eq_neg_of_add_eq_zero_left (hflow s hs0).2
  have hgcont : ContinuousOn g (Set.uIcc 0 t) := by
    exact ((hzcont.sub continuousOn_const).inner hdzcont)
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 t := hgcont.intervalIntegrable
  have hftc : (∫ s in 0..t, g s) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hgint
  have hderiv : ∀ s ∈ Set.Icc 0 t, g s ≤ -theta * ‖A (z s)‖ ^ 2 := by
    intro s hs
    have h := cocoercive_flow_energy_derivative_bound A theta z dz hC hp (hflow s hs.1)
    change deriv F s ≤ -theta * ‖A (z s)‖ ^ 2 at h
    rw [(hFderiv s (Set.Icc_subset_uIcc hs)).deriv] at h
    exact h
  have hBint : IntervalIntegrable (fun s => -theta * ‖A (z s)‖ ^ 2)
      MeasureTheory.volume 0 t := by
    exact ((hAcont.comp_continuousOn hzcont).norm.pow 2).const_mul (-theta) |>.intervalIntegrable
  have hmono : (∫ s in 0..t, g s) ≤ ∫ s in 0..t, -theta * ‖A (z s)‖ ^ 2 := by
    exact intervalIntegral.integral_mono_on ht hgint hBint hderiv
  rw [intervalIntegral.integral_const_mul] at hmono
  dsimp [F] at hftc ⊢
  rw [hftc] at hmono
  linarith

/-- Barbalat's lemma on the half-line, in the form needed for the residual. -/
private theorem uniformContinuousOn_tendsto_zero_of_sq_integrable
    {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (huc : UniformContinuousOn f (Set.Ici 0))
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2) (Set.Ici 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  rcases h with ⟨ε, hε, hbad⟩
  have htail : Tendsto (fun n : ℕ => ∫ x in Set.Ici (n : ℝ), ‖f x‖ ^ 2)
      atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_setIntegral_of_antitone
      (f := fun x : ℝ => ‖f x‖ ^ 2) (fun n : ℕ => measurableSet_Ici)
      (fun m n hmn => Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn))
      ⟨0, hint.mono_set (Set.Ici_subset_Ici.mpr (by norm_num))⟩
    have hempty : (⋂ n : ℕ, Set.Ici (n : ℝ)) = (∅ : Set ℝ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact False.elim ((not_le_of_gt hn) (Set.mem_iInter.mp hx n))
      · simp
    simpa [hempty] using h
  have hδ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) (by linarith)
  rcases hδ with ⟨δ, hδ, hδprop⟩
  have hc : 0 < (ε / 2) ^ 2 * (δ / 2) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htail) _ hc
  obtain ⟨u, huN, hubad⟩ := hbad (N : ℝ)
  have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg N) huN
  have hlow : ∀ x ∈ Set.Ioc u (u + δ / 2), (ε / 2) ^ 2 ≤ ‖f x‖ ^ 2 := by
    intro x hx
    have hxu : |x - u| < δ := by
      rw [abs_of_nonneg (le_of_lt (sub_pos.mpr hx.1))]
      linarith [hx.2, hδ]
    have hfx : dist (f x) (f u) < ε / 2 := by
      exact hδprop x (le_trans hu0 (le_of_lt hx.1)) u hu0
        (by simpa [Real.dist_eq] using hxu)
    have hub : ε ≤ ‖f u‖ := by simpa using hubad
    have htri : ‖f u‖ ≤ ‖f x‖ + ‖f x - f u‖ := by
      calc
        ‖f u‖ = ‖f x + (f u - f x)‖ := by
          congr 1
          all_goals abel
        _ ≤ ‖f x‖ + ‖f u - f x‖ := norm_add_le _ _
        _ = ‖f x‖ + ‖f x - f u‖ := by rw [norm_sub_rev]
    have hnorm : ε / 2 < ‖f x‖ := by
      rw [dist_eq_norm] at hfx
      linarith
    nlinarith [norm_nonneg (f x)]
  have hint_lower : (ε / 2) ^ 2 * (δ / 2) ≤
      ∫ x in Set.Ioc u (u + δ / 2), ‖f x‖ ^ 2 := by
    calc
      (ε / 2) ^ 2 * (δ / 2) = ∫ x in Set.Ioc u (u + δ / 2), (ε / 2) ^ 2 := by
        rw [MeasureTheory.integral_const]
        simp [max_eq_left (by linarith : 0 ≤ δ / 2)]
        ring
      _ ≤ ∫ x in Set.Ioc u (u + δ / 2), ‖f x‖ ^ 2 := by
        apply MeasureTheory.integral_mono_ae
        · exact MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc]) (by simp)
        · exact hint.mono_set
            (by
              intro x hx
              exact le_trans hu0 (le_of_lt hx.1))
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
          exact hlow x hx
  have hinter : Set.Ioc u (u + δ / 2) ⊆ Set.Ici (N : ℝ) := by
    intro x hx
    exact le_trans huN (le_of_lt hx.1)
  have hint_upper : ∫ x in Set.Ioc u (u + δ / 2), ‖f x‖ ^ 2 ≤
      ∫ x in Set.Ici (N : ℝ), ‖f x‖ ^ 2 := by
    apply MeasureTheory.setIntegral_mono_set
    · exact hint.mono_set (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg N))
    · filter_upwards with x
      exact sq_nonneg _
    · exact hinter.eventuallyLE
  have hN' := hN N le_rfl
  have htail_nonneg : 0 ≤ ∫ x in Set.Ici (N : ℝ), ‖f x‖ ^ 2 := by
    apply MeasureTheory.integral_nonneg
    intro x
    exact sq_nonneg _
  change |(∫ x in Set.Ici (N : ℝ), ‖f x‖ ^ 2) - 0| < _ at hN'
  simp only [sub_zero, abs_of_nonneg htail_nonneg] at hN'
  linarith

/-- A nonnegative antitone scalar function on the half-line has a limit at infinity. -/
private theorem tendsto_of_antitone_nonneg_on_Ici (F : ℝ → ℝ)
    (hanti : AntitoneOn F (Set.Ici 0))
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ F t) :
    ∃ L, Tendsto F atTop (𝓝 L) := by
  let G : ℝ → ℝ := fun t => F (max t 0)
  have hGanti : Antitone G := by
    intro s t hst
    exact hanti (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hGbelow : BddBelow (Set.range G) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hnonneg _ (le_max_right _ _)
  refine ⟨⨅ t, G t, ?_⟩
  apply (tendsto_atTop_ciInf hGanti hGbelow).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [G, max_eq_left ht]

/-- Proposition 3.11: a cocoercive monotone flow converges weakly to a zero. -/
theorem cocoercive_flow_convergence :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : H → H) (theta : ℝ) (z dz : ℝ → H),
      SetValuedOperator.IsMaximalMonotone
        (SetValuedOperator.ofFunction Set.univ (fun x : Set.univ => A x)) →
      0 < theta → CocoerciveOn theta Set.univ (fun x : Set.univ => A x) → (∃ z0, A z0 = 0) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt z (dz t) t ∧ dz t + A (z t) = 0) →
      (∃ zbar, A zbar = 0 ∧ Tendsto (fun t => toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H zbar))) ∧ Tendsto dz atTop (𝓝 0) := by
  intro H _ _ _ A theta z dz hmax htheta hc hzero hflow
  rcases hzero with ⟨p, hp⟩
  have hdz : ∀ t : ℝ, 0 ≤ t → dz t = -A (z t) := by
    intro t ht
    exact eq_neg_of_add_eq_zero_left (hflow t ht).2
  have henergy_deriv : ∀ t : ℝ, 0 ≤ t →
      deriv (fun s => ‖z s - p‖ ^ 2 / 2) t ≤ -theta * ‖A (z t)‖ ^ 2 := by
    intro t ht
    exact cocoercive_flow_energy_derivative_bound A theta z dz hc hp (hflow t ht)
  have hdz_tail : dz =ᶠ[atTop] fun t => -A (z t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdz t ht
  have henergy : ∀ t : ℝ, 0 ≤ t →
      ‖z t - p‖ ^ 2 / 2 + theta * ∫ s in 0..t, ‖A (z s)‖ ^ 2 ≤ ‖z 0 - p‖ ^ 2 / 2 :=
    cocoercive_flow_energy_on_Icc A theta z dz htheta hc p hp hflow
  have hdist_sq : ∀ t : ℝ, 0 ≤ t → ‖z t - p‖ ^ 2 ≤ ‖z 0 - p‖ ^ 2 := by
    intro t ht
    have hint : 0 ≤ ∫ s in 0..t, ‖A (z s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg ‖A (z s)‖)
    have h := henergy t ht
    nlinarith
  have hAcont : Continuous A := by
    have hsub : Continuous (fun x : H => (⟨x, Set.mem_univ x⟩ : Set.univ)) := by fun_prop
    simpa using (lipschitzWith_of_cocoercive hc).continuous.comp hsub
  have hzcont : ContinuousOn z (Set.Ici 0) := by
    intro t ht
    exact (hflow t ht).1.continuousAt.continuousWithinAt
  have hB_int : MeasureTheory.IntegrableOn (fun t : ℝ => ‖A (z t)‖ ^ 2) (Set.Ici 0) := by
    let f : ℝ → ℝ := fun t => ‖A (z t)‖ ^ 2
    have hlocal : ∀ r : ℝ, MeasureTheory.IntegrableOn f (Set.Ioc 0 r) := by
      intro r
      by_cases hr : r ≤ 0
      · rw [Set.Ioc_eq_empty_of_le hr]
        simp
      · have hr' : 0 ≤ r := le_of_lt (lt_of_not_ge hr)
        have hcont : ContinuousOn f (Set.Icc 0 r) := by
          exact ((hAcont.comp_continuousOn (hzcont.mono Set.Icc_subset_Ici_self)).norm.pow 2)
        have hcont' : ContinuousOn f (Set.uIcc 0 r) := by
          simpa [Set.uIcc_of_le hr'] using hcont
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr']
        exact hcont'.intervalIntegrable
    have hbound : ∀ᶠ r : ℝ in atTop, (∫ s in 0..r, ‖f s‖) ≤ ‖z 0 - p‖ ^ 2 / (2 * theta) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hnonneg : ∀ s : ℝ, 0 ≤ f s := fun s => sq_nonneg _
      have hnorm : (∫ s in 0..r, ‖f s‖) = ∫ s in 0..r, f s := by
        apply intervalIntegral.integral_congr
        intro s _
        change ‖f s‖ = f s
        exact Real.norm_of_nonneg (hnonneg s)
      rw [hnorm]
      have h := henergy r hr
      have hsquare : 0 ≤ ‖z r - p‖ ^ 2 := sq_nonneg _
      apply (le_div_iff₀ (by positivity : 0 < 2 * theta)).mpr
      nlinarith
    have hIoi : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
      MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (‖z 0 - p‖ ^ 2 / (2 * theta)) 0 hlocal tendsto_id hbound
    exact (integrableOn_Ici_iff_integrableOn_Ioi (f := f) (b := 0)).mpr hIoi
  have hzd_bound : ∀ t : ℝ, t ∈ Set.Ici 0 →
      ‖z t - p‖ ≤ ‖z 0 - p‖ := by
    intro t ht
    have hs := hdist_sq t ht
    nlinarith [norm_nonneg (z t - p), norm_nonneg (z 0 - p)]
  have hAz_bound : ∀ t : ℝ, t ∈ Set.Ici 0 →
      ‖A (z t)‖ ≤ ‖z 0 - p‖ / theta := by
    intro t ht
    have hinner := cocoercive_residual_inner_bound A theta hc hp (x := z t)
    have hcs : inner ℝ (A (z t)) (z t - p) ≤ ‖A (z t)‖ * ‖z t - p‖ := by
      exact le_trans (le_abs_self _) (norm_inner_le_norm (𝕜 := ℝ) (A (z t)) (z t - p))
    have hdist := hzd_bound t ht
    have htheta0 : 0 ≤ theta := htheta.le
    have hright : theta * ‖A (z t)‖ ^ 2 ≤ ‖A (z t)‖ * ‖z 0 - p‖ := by
      calc
        theta * ‖A (z t)‖ ^ 2 ≤ inner ℝ (A (z t)) (z t - p) := hinner
        _ ≤ ‖A (z t)‖ * ‖z t - p‖ := hcs
        _ ≤ ‖A (z t)‖ * ‖z 0 - p‖ :=
          mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    by_cases hA : ‖A (z t)‖ = 0
    · rw [hA]
      exact div_nonneg (norm_nonneg _) htheta0
    · apply (le_div_iff₀ htheta).mpr
      have hApos : 0 < ‖A (z t)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)
      nlinarith
  have hdz_bound : ∀ t : ℝ, t ∈ Set.Ici 0 →
      ‖dz t‖ ≤ ‖z 0 - p‖ / theta := by
    intro t ht
    rw [hdz t ht]
    simpa using hAz_bound t ht
  have hz_lip : LipschitzOnWith (Real.toNNReal (‖z 0 - p‖ / theta)) z (Set.Ici 0) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
    · intro t ht
      exact (hflow t ht).1.differentiableAt
    · intro t ht
      rw [(hflow t ht).1.deriv]
      apply NNReal.coe_le_coe.mp
      simpa [Real.toNNReal_of_nonneg (div_nonneg (norm_nonneg _) htheta.le)] using hdz_bound t ht
  have hA_uc : UniformContinuous A := by
    have hsub_uc : UniformContinuous (fun x : H => (⟨x, Set.mem_univ x⟩ : Set.univ)) :=
      uniformContinuous_id.subtype_mk (fun _ => Set.mem_univ _)
    simpa using (lipschitzWith_of_cocoercive hc).uniformContinuous.comp hsub_uc
  have hres_uc : UniformContinuousOn (fun t : ℝ => A (z t)) (Set.Ici 0) := by
    simpa only [Function.comp_apply] using hA_uc.comp_uniformContinuousOn hz_lip.uniformContinuousOn
  have hAz_zero : Tendsto (fun t : ℝ => A (z t)) atTop (𝓝 0) :=
    uniformContinuousOn_tendsto_zero_of_sq_integrable (fun t : ℝ => A (z t)) hres_uc hB_int
  have hdz_zero : Tendsto dz atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -A (z t)) atTop (𝓝 0) := by
      simpa using hAz_zero.neg
    exact hneg.congr' hdz_tail.symm
  have hdist : ∀ q : H, A q = 0 → ∃ l : ℝ,
      Tendsto (fun t => ‖z t - q‖) atTop (𝓝 l) := by
    intro q hq
    let F : ℝ → ℝ := fun t => ‖z t - q‖ ^ 2 / 2
    have hFanti : AntitoneOn F (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · intro t ht
        simpa [F] using (((hflow t ht).1.sub_const q).norm_sq.div_const 2).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        simpa [F] using (((hflow t ht0).1.sub_const q).norm_sq.div_const 2).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        have h := cocoercive_flow_energy_derivative_bound A theta z dz hc hq (hflow t ht0)
        change deriv F t ≤ -theta * ‖A (z t)‖ ^ 2 at h
        nlinarith [sq_nonneg ‖A (z t)‖]
    have hFnonneg : ∀ t, 0 ≤ t → 0 ≤ F t := by
      intro t ht
      dsimp [F]
      positivity
    rcases tendsto_of_antitone_nonneg_on_Ici F hFanti hFnonneg with ⟨L, hL⟩
    refine ⟨Real.sqrt (2 * L), ?_⟩
    have hsqrt := (Real.continuous_sqrt.tendsto (2 * L)).comp (hL.const_mul 2)
    have heq : (fun t => ‖z t - q‖) = fun t => Real.sqrt (2 * F t) := by
      funext t
      have hident : 2 * F t = ‖z t - q‖ ^ 2 := by simp [F]; ring
      rw [hident, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    simpa only [Function.comp_def] using hsqrt
  let S : Set H := {q | A q = 0}
  have hS : S.Nonempty := ⟨p, hp⟩
  have hcluster : ∀ q : H, (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ y : H, Tendsto (fun n => inner ℝ (z (τ n)) y) atTop
        (𝓝 (inner ℝ q y))) → q ∈ S := by
    intro q hq
    rcases hq with ⟨τ, hτ, hτweak⟩
    have hweak : Tendsto (fun n => toWeakSpace ℝ H (z (τ n))) atTop
        (𝓝 (toWeakSpace ℝ H q)) :=
      (weakConvergence_iff_forall_tendsto_inner_right (fun n => z (τ n)) q).2 hτweak
    have hres : Tendsto (fun n => A (z (τ n))) atTop (𝓝 0) := hAz_zero.comp hτ
    have hmem : ∀ n : ℕ, A (z (τ n)) ∈
        SetValuedOperator.ofFunction Set.univ (fun x : Set.univ => A x) (z (τ n)) := by
      intro n
      simp [SetValuedOperator.ofFunction]
    have hz := maximal_monotone_graph_weak_strong_closed
      (SetValuedOperator.ofFunction Set.univ (fun x : Set.univ => A x)) hmax
      (fun n => z (τ n)) (fun n => A (z (τ n))) q 0 hweak hres hmem
    rcases hz with ⟨_, hz⟩
    simpa [S] using hz.symm
  rcases opial_continuous_time z S hS hcluster
      (fun q hq => hdist q hq) with ⟨zbar, hzbar, hweak⟩
  refine ⟨⟨zbar, hzbar, ?_⟩, hdz_zero⟩
  exact (weakConvergence_iff_forall_tendsto_inner_right z zbar).2 hweak

end AttouchSvaiter2011
