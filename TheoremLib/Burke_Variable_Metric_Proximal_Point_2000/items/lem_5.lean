import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.cor_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_6
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.prop_1
namespace BurkeVariableMetric
private theorem unit_step_residual_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (data : ChenFukushimaObjects E)
    (alg : ChenFukushimaAlgorithm E data) (Hinv : ℕ → E →L[ℝ] E)
    (hHinv_left : ∀ k x, Hinv k (alg.H k x) = x) {k : ℕ} (htau : alg.tau k = 1) :
    Hinv k (alg.z (k + 1) - (alg.z k + alg.H k (data.D (alg.z k)))) =
      alg.w k - data.D (alg.z k) := by
  have hpA : alg.pA k = alg.z k + alg.w k := by
    rw [alg.approximate_displacement]
    abel
  have hunit : alg.z (k + 1) = alg.z k + alg.H k (alg.w k) := by
    rw [alg.update, htau, one_smul, hpA]
    abel
  rw [hunit]
  have harg :
      (alg.z k + alg.H k (alg.w k)) - (alg.z k + alg.H k (data.D (alg.z k))) =
        alg.H k (alg.w k - data.D (alg.z k)) := by
    calc
      (alg.z k + alg.H k (alg.w k)) - (alg.z k + alg.H k (data.D (alg.z k))) =
          alg.H k (alg.w k) - alg.H k (data.D (alg.z k)) := by abel
      _ = alg.H k (alg.w k - data.D (alg.z k)) := (alg.H k).map_sub _ _ |>.symm
  rw [harg]
  exact hHinv_left k _

private theorem id_add_scaled_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam) (x : E) :
    ‖(ContinuousLinearMap.id ℝ E + lam⁻¹ • J) x‖ ≤ (1 + ‖J‖ / lam) * ‖x‖ := by
  calc
    ‖(ContinuousLinearMap.id ℝ E + lam⁻¹ • J) x‖ ≤
        ‖ContinuousLinearMap.id ℝ E + lam⁻¹ • J‖ * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (‖ContinuousLinearMap.id ℝ E‖ + ‖lam⁻¹ • J‖) * ‖x‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (1 + |lam⁻¹| * ‖J‖) * ‖x‖ := by
      gcongr
      · exact ContinuousLinearMap.norm_id_le
      · simpa only [norm_smul, Real.norm_eq_abs] using (le_refl (|lam⁻¹| * ‖J‖))
    _ = (1 + ‖J‖ / lam) * ‖x‖ := by
      rw [abs_of_pos (inv_pos.mpr hlam)]
      field_simp [hlam.ne']

/-- Local inverse-subdifferential and inexact-step estimates (Lemma 6). -/
theorem chen_fukushima_local_estimates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (criteria : ChenFukushimaCriteria E data)
    (alg : ChenFukushimaAlgorithm E data) (zbar : E)
    (hfinite : ∀ x, data.f x < ⊤) (hconvex : Guler1991.ConvexFunction ℝ data.f)
    (hmin : Set.Nonempty {x | data.f x = sInf (Set.range data.f)} ∧
      Bornology.IsBounded {x | data.f x = sInf (Set.range data.f)})
    (hH : criteria.H = alg.H) (hrho : criteria.rho = alg.rho)
    (hsigma : criteria.sigma = alg.sigmaK) (hepsilon : 0 < criteria.epsilonBar)
    (hinverse_zero : (Guler1991.subdifferential data.f data.proper hconvex).inverse 0 = {zbar})
    (hderivative : ∀ eps : ℝ, 0 < eps → ∃ tau : ℝ, 0 < tau ∧ ∀ w z,
      0 < ‖w‖ → ‖w‖ ≤ tau →
        ((Guler1991.subdifferential data.f data.proper hconvex).inverse w).Nonempty ∧
        (z ∈ (Guler1991.subdifferential data.f data.proper hconvex).inverse w →
          ‖z - zbar - criteria.J w‖ ≤ eps * ‖w‖))
    (hnot : ∀ k, alg.z k ≠ zbar)
    (hdelta_nonneg : ∀ k, 0 ≤ criteria.delta k)
    (Hinv : ℕ → E →L[ℝ] E)
    (hinv : ∀ k, (alg.H k).comp (Hinv k) = ContinuousLinearMap.id ℝ E)
    (hHinv_left : ∀ k x, Hinv k (alg.H k x) = x) :
    (∀ eps : ℝ, 0 < eps → ∀ᶠ k in Filter.atTop, ∀ z' ∈
      (Guler1991.subdifferential data.f data.proper hconvex).inverse
        (-(data.lam)⁻¹ • data.D (alg.z k)),
      ‖z' - zbar - criteria.J (-(data.lam)⁻¹ • data.D (alg.z k))‖ ≤ eps * ‖data.D (alg.z k)‖) ∧
    (∀ k, alg.tau k = 1 →
      ‖(ContinuousLinearMap.id ℝ E + data.lam⁻¹ • criteria.J)
        (Hinv k (alg.z (k + 1) - (alg.z k + alg.H k (data.D (alg.z k)))))‖ ≤
        criteria.delta k * (1 + ‖criteria.J‖ / data.lam) * ‖alg.w k‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in Filter.atTop, alg.tau k = 1 →
      ‖(ContinuousLinearMap.id ℝ E + data.lam⁻¹ • criteria.J)
        (Hinv k (alg.z (k + 1) - (alg.z k + alg.H k (data.D (alg.z k)))))‖ ≤
        C * (criteria.delta k * ‖data.D (alg.z k)‖)) := by
  let J := criteria.J
  have hw (k : ℕ) : alg.w k = data.w k := by
    rw [alg.approximate_displacement, alg.approximate_proximal, alg.outer_point,
      data.approximate_displacement]
  have hK : 0 < 1 + ‖J‖ / data.lam :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) data.lambda_pos.le)
  have hdb : 0 ≤ criteria.deltaBound := (hdelta_nonneg 0).trans (criteria.delta_le_bound 0)
  let ratio (k : ℕ) : ℝ := ‖alg.H k (alg.w k)‖ / ‖alg.w k‖
  have hratio (k : ℕ) : ratio k ≤ 1 + ‖J‖ / data.lam + criteria.beta k := by
    let L := ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J
    have hbeta : criteria.beta k = ‖(alg.H k - L) (alg.w k)‖ / ‖alg.w k‖ := by
      rw [criteria.beta_eq, hH, ← hw k]
    by_cases hzero : alg.w k = 0
    · simpa [ratio, hzero, hbeta] using hK.le
    · have hnorm := norm_pos_iff.mpr hzero
      rw [hbeta]
      apply (div_le_iff₀ hnorm).2
      rw [add_mul, div_mul_cancel₀ _ hnorm.ne']
      calc
        ‖alg.H k (alg.w k)‖ = ‖L (alg.w k) + (alg.H k - L) (alg.w k)‖ := by
          rw [ContinuousLinearMap.sub_apply, add_sub_cancel]
        _ ≤ ‖L (alg.w k)‖ + ‖(alg.H k - L) (alg.w k)‖ := norm_add_le _ _
        _ ≤ (1 + ‖J‖ / data.lam) * ‖alg.w k‖ + ‖(alg.H k - L) (alg.w k)‖ :=
          add_le_add_left (id_add_scaled_le J data.lambda_pos _) _
  obtain ⟨k0, hk0⟩ := criteria.theorem_six_parameters
  let tailBound := 1 + ‖J‖ / data.lam + alg.rho * (1 - criteria.deltaBound)
  have htail (k : ℕ) (hk : k0 ≤ k) : ratio k ≤ tailBound := by
    have h := hk0 k hk
    rw [hrho] at h
    have hterm : 0 ≤ (1 + ‖J‖ / data.lam) * criteria.deltaBound := mul_nonneg hK.le hdb
    dsimp [tailBound]
    change criteria.epsilonBar + criteria.beta k +
      (1 + ‖J‖ / data.lam) * criteria.deltaBound ≤ alg.rho * (1 - criteria.deltaBound) at h
    linarith [hratio k]
  let prefixBound := ∑ j ∈ Finset.range k0, ratio j
  have hratio_nonneg (k : ℕ) : 0 ≤ ratio k := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hall (k : ℕ) : ratio k ≤ max tailBound prefixBound := by
    by_cases hk : k0 ≤ k
    · exact (htail k hk).trans (le_max_left _ _)
    · have hmem : k ∈ Finset.range k0 := Finset.mem_range.mpr (lt_of_not_ge hk)
      exact (Finset.single_le_sum (fun j _ => hratio_nonneg j) hmem).trans (le_max_right _ _)
  have hmetric : Bornology.IsBounded (Set.range ratio) := by
    refine Metric.isBounded_range_iff.mpr ⟨max tailBound prefixBound, ?_⟩
    intro i j
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hall i, hall j, hratio_nonneg i, hratio_nonneg j]
  have hdiff : SetValuedDifferentiableAt
      (Guler1991.subdifferential data.f data.proper hconvex).inverse 0 := by
    refine ⟨zbar, hinverse_zero, J, ?_⟩
    simpa only [sub_zero] using hderivative
  obtain ⟨_, _, _, hD_tendsto, _⟩ :=
    chen_fukushima_converges_to_local_solution data alg hfinite hmin hmetric hconvex hdiff
  have hF (x : E) : data.f x = ((data.f x).toReal : EReal) :=
    (EReal.coe_toReal (hfinite x).ne (data.proper.1 x)).symm
  have hconvexReal : ConvexOn ℝ (ERealFunction.dom data.f) (fun x => (data.f x).toReal) := by
    have hdom : ERealFunction.dom data.f = Set.univ := by
      ext x
      simpa [ERealFunction.dom] using hfinite x
    rw [hdom]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := hconvex x y a b ha hb hab
    rw [hF (a • x + b • y), hF x, hF y, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  have happ (k : ℕ) :
      ‖alg.w k - data.D (alg.z k)‖ ≤ criteria.delta k * ‖alg.w k‖ ∧
      (1 - criteria.delta k) * ‖alg.w k‖ ≤ ‖data.D (alg.z k)‖ := by
    have hsecond := criteria.second_criterion k
    rw [criteria.inner_point_eq, criteria.outer_point_eq, ← data.approximate_proximal_eq,
      ← data.approximate_displacement] at hsecond
    obtain ⟨herror, hlower, _⟩ := bundle_criteria_imply_local_approximation
      data hconvexReal k (criteria.delta k) (hdelta_nonneg k) hsecond
    rw [hw, alg.outer_point]
    exact ⟨herror, hlower⟩
  constructor
  · intro eps heps
    obtain ⟨r, hr_pos, hr⟩ := hderivative (eps * data.lam) (mul_pos heps data.lambda_pos)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hD_tendsto) (data.lam * r)
      (mul_pos data.lambda_pos hr_pos)
    filter_upwards [Filter.eventually_atTop.2 ⟨N, hN⟩] with k hk
    have hk' : ‖data.D (alg.z k)‖ < data.lam * r := by simpa using hk
    intro z' hz'
    by_cases hD : data.D (alg.z k) = 0
    · rw [hD] at hz' ⊢
      simp only [smul_zero] at hz'
      rw [hinverse_zero] at hz'
      have hzbar : z' = zbar := by simpa only [Set.mem_singleton_iff] using hz'
      subst z'
      simp
    · have hv_pos : 0 < ‖-(data.lam)⁻¹ • data.D (alg.z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr data.lambda_pos)]
        exact mul_pos (inv_pos.mpr data.lambda_pos) (norm_pos_iff.mpr hD)
      have hv_le : ‖-(data.lam)⁻¹ • data.D (alg.z k)‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr data.lambda_pos)]
        apply le_of_lt
        rw [show data.lam⁻¹ * ‖data.D (alg.z k)‖ = ‖data.D (alg.z k)‖ / data.lam by
          rw [div_eq_mul_inv]
          ring]
        apply (div_lt_iff₀ data.lambda_pos).2
        nlinarith [hk']
      have hrem := (hr (-(data.lam)⁻¹ • data.D (alg.z k)) z' hv_pos hv_le).2 hz'
      calc
        ‖z' - zbar - J (-(data.lam)⁻¹ • data.D (alg.z k))‖ ≤
            (eps * data.lam) * ‖-(data.lam)⁻¹ • data.D (alg.z k)‖ := hrem
        _ = eps * ‖data.D (alg.z k)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr data.lambda_pos)]
          field_simp [data.lambda_pos.ne']
  · have hunit (k : ℕ) (htau : alg.tau k = 1) :
        ‖(ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J)
          (Hinv k (alg.z (k + 1) - (alg.z k + alg.H k (data.D (alg.z k)))))‖ ≤
          criteria.delta k * (1 + ‖J‖ / data.lam) * ‖alg.w k‖ := by
      rw [unit_step_residual_eq data alg Hinv hHinv_left htau]
      calc
        ‖(ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J) (alg.w k - data.D (alg.z k))‖ ≤
            (1 + ‖J‖ / data.lam) * ‖alg.w k - data.D (alg.z k)‖ :=
          id_add_scaled_le J data.lambda_pos _
        _ ≤ (1 + ‖J‖ / data.lam) * (criteria.delta k * ‖alg.w k‖) :=
          mul_le_mul_of_nonneg_left (happ k).1 hK.le
        _ = criteria.delta k * (1 + ‖J‖ / data.lam) * ‖alg.w k‖ := by ring
    refine ⟨hunit, (1 + ‖J‖ / data.lam) / (1 - criteria.deltaBound), ?_, ?_⟩
    · apply div_pos hK
      linarith [criteria.delta_bound_lt]
    · filter_upwards with k
      intro htau
      have hden : 0 < 1 - criteria.deltaBound := by linarith [criteria.delta_bound_lt]
      have hw_le : ‖alg.w k‖ ≤ ‖data.D (alg.z k)‖ / (1 - criteria.deltaBound) := by
        apply (le_div_iff₀ hden).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right
          (sub_le_sub_left (criteria.delta_le_bound k) 1) (norm_nonneg _)).trans (happ k).2
      refine (hunit k htau).trans ?_
      calc
        criteria.delta k * (1 + ‖J‖ / data.lam) * ‖alg.w k‖ ≤
            criteria.delta k * (1 + ‖J‖ / data.lam) *
              (‖data.D (alg.z k)‖ / (1 - criteria.deltaBound)) :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg (hdelta_nonneg k) hK.le)
        _ = ((1 + ‖J‖ / data.lam) / (1 - criteria.deltaBound)) *
            (criteria.delta k * ‖data.D (alg.z k)‖) := by ring
end BurkeVariableMetric
