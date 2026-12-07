import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.prop_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.cor_1

namespace BurkeVariableMetric
open Filter
open scoped Topology InnerProductSpace

/-- Eventual unit steps and the Q-linear rate in Theorem 6, for a finite-valued
convex objective. -/
theorem eventual_unit_steps_and_linear_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (criteria : ChenFukushimaCriteria E data)
    (alg : ChenFukushimaAlgorithm E data) (zbar : E)
    (hfinite : ∀ x, data.f x < ⊤) (hconvex : Guler1991.ConvexFunction ℝ data.f)
    (hH : criteria.H = alg.H) (hrho : criteria.rho = alg.rho)
    (heps : 0 < criteria.epsilonBar)
    (hinverse_zero : (Guler1991.subdifferential data.f data.proper hconvex).inverse 0 = {zbar})
    (hderivative : ∀ eps : ℝ, 0 < eps → ∃ r > 0, ∀ u x,
      0 < ‖u‖ → ‖u‖ ≤ r →
      ((Guler1991.subdifferential data.f data.proper hconvex).inverse u).Nonempty ∧
      (x ∈ (Guler1991.subdifferential data.f data.proper hconvex).inverse u →
        ‖x - zbar - criteria.J u‖ ≤ eps * ‖u‖))
    (hnot : ∀ k, alg.z k ≠ zbar) (hδ : ∀ k, 0 ≤ criteria.delta k)
    (hparams : ∃ kbar > 0, criteria.deltaBound = criteria.delta kbar ∧ ∀ k ≥ kbar,
      criteria.epsilonBar + criteria.beta k + (1 + ‖criteria.J‖ / data.lam) *
        criteria.deltaBound ≤ alg.rho * (1 - criteria.deltaBound)) :
    ∃ k0, ∀ k ≥ k0, alg.tau k = 1 ∧
      ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ‖alg.z k - zbar‖ := by
  let T := Guler1991.subdifferential data.f data.proper hconvex
  let F (x : E) := (data.f x).toReal
  let d := criteria.deltaBound
  let eps := criteria.epsilonBar
  let L := ContinuousLinearMap.id ℝ E + data.lam⁻¹ • criteria.J
  let C := 1 + ‖criteria.J‖ / data.lam
  have hC₀ : 0 ≤ C := add_nonneg zero_le_one
    (div_nonneg (norm_nonneg _) data.lambda_pos.le)
  have hρ := alg.parameters.2.2
  have hd₀ : 0 ≤ d := (hδ 0).trans (criteria.delta_le_bound 0)
  have hd₁ : 0 < 1 - d := by dsimp [d]; linarith [criteria.delta_bound_lt]
  have hF (x : E) : (F x : EReal) = data.f x :=
    EReal.coe_toReal (hfinite x).ne (data.proper.1 x)
  have hconvexF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := hconvex x y a b ha hb hab
    rw [← hF, ← hF x, ← hF y, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hdom : ERealFunction.dom data.f = Set.univ := by
    ext x
    simpa [ERealFunction.dom] using hfinite x
  have hmin (x : E) : data.f x = sInf (Set.range data.f) ↔ x = zbar := by
    have hzero : (0 : E) ∈ T x ↔ x = zbar := by
      rw [← SetValuedOperator.mem_inverse_iff]
      change x ∈ T.inverse 0 ↔ _
      rw [hinverse_zero, Set.mem_singleton_iff]
    rw [← hzero]
    constructor
    · intro hx u
      simpa [hx] using data.infimum_le_value u
    · intro hx
      exact le_antisymm (le_sInf (by rintro _ ⟨u, rfl⟩; simpa using hx u))
        (data.infimum_le_value x)
  have hsol : {x | data.f x = sInf (Set.range data.f)} = {zbar} := by
    ext x
    exact (hmin x).trans Set.mem_singleton_iff.symm
  have hL (x : E) : ‖L x‖ ≤ C * ‖x‖ := by
    have hJ := ContinuousLinearMap.le_opNorm criteria.J x
    have ha : 0 ≤ data.lam⁻¹ := inv_nonneg.mpr data.lambda_pos.le
    change ‖x + data.lam⁻¹ • criteria.J x‖ ≤ _
    calc
      _ ≤ ‖x‖ + ‖data.lam⁻¹ • criteria.J x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + data.lam⁻¹ * (‖criteria.J‖ * ‖x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hJ ha) _
      _ = C * ‖x‖ := by dsimp [C]; rw [div_eq_mul_inv]; ring
  have hw (k : ℕ) : alg.w k = data.w k := by
    rw [alg.approximate_displacement, alg.approximate_proximal, alg.outer_point,
      data.approximate_displacement]
  have hβ (k : ℕ) :
      ‖(alg.H k - L) (alg.w k)‖ = criteria.beta k * ‖alg.w k‖ := by
    rw [criteria.beta_eq, hH, ← hw k]
    by_cases hk : alg.w k = 0
    · simp [hk]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk)]
  obtain ⟨kbar, hkbar, hd, hbudget⟩ := hparams
  have hmetric_bound (k : ℕ) (hk : kbar ≤ k) : ‖alg.H k (alg.w k)‖ ≤
      (C + alg.rho * (1 - d)) * ‖alg.w k‖ := by
    have hβle : criteria.beta k ≤ alg.rho * (1 - d) := by
      have h := hbudget k hk
      change eps + criteria.beta k + C * d ≤ _ at h
      linarith [mul_nonneg hC₀ hd₀]
    calc
      ‖alg.H k (alg.w k)‖ = ‖L (alg.w k) + (alg.H k - L) (alg.w k)‖ := by
        rw [ContinuousLinearMap.sub_apply, add_sub_cancel]
      _ ≤ ‖L (alg.w k)‖ + ‖(alg.H k - L) (alg.w k)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hβ, add_mul]; exact add_le_add (hL _) (mul_le_mul_of_nonneg_right hβle (norm_nonneg _))
  let rat (k : ℕ) := ‖alg.H k (alg.w k)‖ / ‖alg.w k‖
  have hrat₀ (k : ℕ) : 0 ≤ rat k := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrat (k : ℕ) : rat k ≤ max (C + alg.rho * (1 - d))
      (∑ j ∈ Finset.range kbar, rat j) := by
    by_cases hk : kbar ≤ k
    · apply le_trans _ (le_max_left _ _)
      by_cases hzero : alg.w k = 0
      · simpa [rat, hzero] using add_nonneg hC₀ (mul_nonneg hρ.1.le hd₁.le)
      · exact (div_le_iff₀ (norm_pos_iff.mpr hzero)).2 (hmetric_bound k hk)
    · exact (Finset.single_le_sum (fun j _ => hrat₀ j)
        (Finset.mem_range.mpr (lt_of_not_ge hk))).trans (le_max_right _ _)
  have hmetric : Bornology.IsBounded (Set.range rat) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max (C + alg.rho * (1 - d)) (∑ j ∈ Finset.range kbar, rat j), ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrat₀ k)] using hrat k
  have hdiff : SetValuedDifferentiableAt T.inverse 0 := by
    refine ⟨zbar, hinverse_zero, criteria.J, ?_⟩
    simpa only [sub_zero] using hderivative
  obtain ⟨z', hz', hz, hD, hw₀⟩ := chen_fukushima_converges_to_local_solution
    data alg hfinite (by rw [hsol]; exact ⟨Set.singleton_nonempty _, isCompact_singleton.isBounded⟩)
    hmetric hconvex hdiff
  have hzz : zbar = z' := (hz' zbar).1 ((hmin zbar).2 rfl)
  subst z'
  have hprox (z u : E) :
      data.lam * F (data.p z) + (1 / 2 : ℝ) * ‖data.p z - z‖ ^ 2 ≤
      data.lam * F u + (1 / 2 : ℝ) * ‖u - z‖ ^ 2 := by
    have h := data.proximal_minimizer z u
    rw [← hF (data.p z), ← hF u, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_pow, ← EReal.coe_pow, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hp_mem (z : E) : data.p z ∈ T.inverse (-data.lam⁻¹ • data.D z) := by
    rw [SetValuedOperator.mem_inverse_iff, data.displacement, neg_smul, ← smul_neg, neg_sub]
    let p := data.p z
    change ∀ u, data.f p + (⟪data.lam⁻¹ • (z - p), u - p⟫_ℝ : ℝ) ≤ data.f u
    intro u
    let v := u - p
    have hseg (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
        0 ≤ 2 * data.lam * (F u - F p) + 2 * ⟪p - z, v⟫_ℝ + t * ‖v‖ ^ 2 := by
      have hpoint : (1 - t) • p + t • u = p + t • v := by dsimp [v]; module
      have hJensen := hconvexF.2 (Set.mem_univ p) (Set.mem_univ u)
        (sub_nonneg.mpr ht₁) ht.le (show 1 - t + t = 1 by ring)
      rw [hpoint, smul_eq_mul, smul_eq_mul] at hJensen
      have h := hprox z (p + t • v)
      change data.lam * F p + (1 / 2 : ℝ) * ‖p - z‖ ^ 2 ≤ _ at h
      rw [show p + t • v - z = p - z + t • v by abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
      apply nonneg_of_mul_nonneg_left _ ht
      nlinarith only [h, mul_le_mul_of_nonneg_left hJensen data.lambda_pos.le]
    have hlim : 0 ≤ 2 * data.lam * (F u - F p) + 2 * ⟪p - z, v⟫_ℝ := by
      by_contra! hn
      obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (neg_pos.mpr hn) (‖v‖ ^ 2)
      have hs := hseg (min t 1) (lt_min ht zero_lt_one) (min_le_right _ _)
      have hb := mul_le_mul_of_nonneg_right (min_le_left t 1) (sq_nonneg ‖v‖)
      linarith only [hs, hb, hsmall]
    rw [← hF p, ← hF u, ← EReal.coe_add, EReal.coe_le_coe_iff,
      real_inner_smul_left, ← div_eq_inv_mul]
    rw [show p - z = -(z - p) by abel, inner_neg_left] at hlim
    have hquot : ⟪z - p, v⟫_ℝ / data.lam ≤ F u - F p :=
      (div_le_iff₀ data.lambda_pos).2 (by nlinarith only [hlim])
    linarith
  have hD_le (z : E) : ‖data.D z‖ ≤ ‖z - zbar‖ := by
    have hfmin : F zbar ≤ F (data.p z) := by
      have h := data.infimum_le_value (data.p z)
      rw [← (hmin zbar).2 rfl, ← hF, ← hF, EReal.coe_le_coe_iff] at h
      exact h
    rw [data.displacement, ← norm_sub_rev zbar z]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    linarith [hprox z zbar, mul_le_mul_of_nonneg_left hfmin data.lambda_pos.le]
  have happ (k : ℕ) :
      ‖alg.w k - data.D (alg.z k)‖ ≤ criteria.delta k * ‖alg.w k‖ ∧
      (1 - criteria.delta k) * ‖alg.w k‖ ≤ ‖data.D (alg.z k)‖ ∧
      ‖data.D (alg.z k)‖ ≤ (1 + criteria.delta k) * ‖alg.w k‖ := by
    have h := criteria.second_criterion k
    rw [criteria.inner_point_eq, criteria.outer_point_eq, ← data.approximate_proximal_eq,
      ← data.approximate_displacement] at h
    rw [hw, alg.outer_point]
    exact bundle_criteria_imply_local_approximation data (by rwa [hdom]) k _ (hδ k) h
  have hwpos (k : ℕ) : 0 < ‖alg.w k‖ := by
    apply norm_pos_iff.mpr
    intro hk
    have hDz : data.D (alg.z k) = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa [hk] using (happ k).2.2) (norm_nonneg _))
    have hp := hp_mem (alg.z k)
    rw [hDz, smul_zero, hinverse_zero, Set.mem_singleton_iff] at hp
    have he := data.displacement (alg.z k)
    rw [hDz, hp, eq_comm, sub_eq_zero] at he
    exact hnot k he.symm
  let trial (k : ℕ) := alg.pA k + (alg.H k (alg.w k) - alg.w k)
  have htrial (k : ℕ) : trial k = alg.z k + alg.H k (alg.w k) := by
    change alg.pA k + (alg.H k (alg.w k) - alg.w k) = _
    have hpA : alg.pA k = alg.z k + alg.w k := by rw [alg.approximate_displacement]; abel
    rw [hpA]
    abel
  have htest : ∀ᶠ k in atTop, data.f (trial k) ≤ (alg.M : EReal) := by
    have ht : Tendsto (fun k => alg.H k (alg.w k)) atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop kbar).mono fun k hk => hmetric_bound k hk)
        (by simpa using hw₀.norm.const_mul (C + alg.rho * (1 - d)))
    have htrial_tendsto : Tendsto trial atTop (nhds zbar) := by
      have heq : trial = fun k => alg.z k + alg.H k (alg.w k) := funext htrial
      rw [heq]
      simpa only [add_zero] using hz.add ht
    have hM : F zbar < alg.M := by
      have hs : data.f zbar < data.f (alg.z 0) := by
        apply lt_of_le_of_ne
        · rw [(hmin zbar).2 rfl]
          exact data.infimum_le_value _
        · exact fun h => hnot 0 ((hmin _).mp (h.symm.trans ((hmin zbar).2 rfl)))
      have hm := alg.M_large_enough
      rw [← hF, ← hF, EReal.coe_lt_coe_iff] at hs
      rw [← hF, EReal.coe_le_coe_iff] at hm
      exact hs.trans_le hm
    have hcont : Continuous F := continuousOn_univ.mp (hconvexF.continuousOn isOpen_univ)
    filter_upwards [(hcont.tendsto zbar).comp htrial_tendsto (Iio_mem_nhds hM)] with k hk
    rw [← hF, EReal.coe_le_coe_iff]
    exact le_of_lt hk
  have hrem : ∀ᶠ k in atTop,
      ‖data.p (alg.z k) - zbar - criteria.J (-data.lam⁻¹ • data.D (alg.z k))‖ ≤
        eps * ‖alg.w k‖ := by
    obtain ⟨r, hr, hder⟩ := hderivative (eps * data.lam / (1 + d))
      (div_pos (mul_pos heps data.lambda_pos) (by linarith))
    have hsmall := (Metric.tendsto_atTop.1 hD) (data.lam * r) (mul_pos data.lambda_pos hr)
    obtain ⟨N, hN⟩ := hsmall
    filter_upwards [eventually_ge_atTop N] with k hk
    let v := data.D (alg.z k)
    let u := -data.lam⁻¹ • v
    have hu : ‖u‖ = ‖v‖ / data.lam := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr data.lambda_pos)]
      ring
    have hur : ‖u‖ ≤ r := by
      rw [hu]
      exact (div_le_iff₀ data.lambda_pos).2 (by simpa [v, dist_zero_right, mul_comm] using (hN k hk).le)
    have hu₀ : 0 < ‖u‖ := by
      by_contra! hn
      have hu_zero := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      have hv_zero : v = 0 := by
        have hv : ‖v‖ / data.lam = 0 := by rw [← hu, hu_zero, norm_zero]
        exact norm_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right data.lambda_pos.ne')
      have hlower := (happ k).2.1
      change (1 - criteria.delta k) * ‖alg.w k‖ ≤ ‖v‖ at hlower
      rw [hv_zero, norm_zero] at hlower
      exact (not_lt_of_ge hlower) (mul_pos (hd₁.trans_le
        (sub_le_sub_left (criteria.delta_le_bound k) 1)) (hwpos k))
    have hb : ‖v‖ ≤ (1 + d) * ‖alg.w k‖ :=
      (happ k).2.2.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (criteria.delta_le_bound k) 1) (norm_nonneg _))
    calc
      _ ≤ (eps * data.lam / (1 + d)) * ‖u‖ :=
        (hder u (data.p (alg.z k)) hu₀ hur).2 (hp_mem _)
      _ ≤ (eps * data.lam / (1 + d)) * (((1 + d) * ‖alg.w k‖) / data.lam) := by
        rw [hu]
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right data.lambda_pos).2 hb)
          (div_nonneg (mul_nonneg heps.le data.lambda_pos.le) (by linarith))
      _ = _ := by field_simp [data.lambda_pos.ne', show 1 + d ≠ 0 by linarith]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htest.and hrem)
  let K := max N (max kbar 1)
  have hK₁ : 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcontract (k : ℕ) (hk : K ≤ k) :
      ‖trial k - zbar‖ ≤ alg.rho * ((1 - d) * ‖alg.w k‖) := by
    let v := data.D (alg.z k)
    let u := -data.lam⁻¹ • v
    let R := data.p (alg.z k) - zbar - criteria.J u
    have hsplit : trial k - zbar =
        R + (alg.H k - L) (alg.w k) + L (alg.w k - v) := by
      rw [htrial, ContinuousLinearMap.sub_apply, map_sub]
      dsimp [R, u, L]
      rw [map_smul, show v = data.p (alg.z k) - alg.z k from data.displacement _]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, neg_smul, map_sub, smul_sub]
      abel
    have he := (hN k ((le_max_left _ _).trans hk)).2
    have happrox := mul_le_mul_of_nonneg_left (happ k).1 hC₀
    have hbud := hbudget k ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hk)
    change eps + criteria.beta k + C * d ≤ alg.rho * (1 - d) at hbud
    rw [hsplit]
    calc
      _ ≤ ‖R‖ + ‖(alg.H k - L) (alg.w k)‖ + ‖L (alg.w k - v)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ eps * ‖alg.w k‖ + criteria.beta k * ‖alg.w k‖ +
          C * (d * ‖alg.w k‖) := by
        rw [hβ]
        exact add_le_add (add_le_add_left he _) ((hL _).trans (happrox.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (criteria.delta_le_bound k) (norm_nonneg _)) hC₀)))
      _ = (eps + criteria.beta k + C * d) * ‖alg.w k‖ := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbud (norm_nonneg (alg.w k))
  have heta : ∀ k ≥ 1, 0 < alg.eta k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [alg.eta_initial]; exact hwpos 0
    | succ k hk ih =>
      by_cases ht : ‖alg.w k‖ ≤ alg.rho * alg.eta k ∧ data.f (trial k) ≤ (alg.M : EReal)
      · rw [(alg.unit_step k hk ht.1 ht.2).2]
        exact hwpos k
      · rw [alg.failed_unit_step k hk ht]
        exact ih
  have hready : ∃ k ≥ K, ‖alg.w k‖ ≤ alg.rho * alg.eta k := by
    by_contra! hf
    have hconstant : ∀ k ≥ K, alg.eta k = alg.eta K := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [alg.failed_unit_step k (hK₁.trans hk) (fun h => (not_le_of_gt (hf k hk)) h.1), ih]
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hw₀ _ (mul_pos hρ.1 (heta K hK₁))
    have hn' := hn (max K n) (le_max_right _ _)
    rw [dist_zero_right, ← hconstant _ (le_max_left _ _)] at hn'
    exact (not_lt_of_ge (hf _ (le_max_left _ _)).le) hn'
  obtain ⟨k0, hk0, hstart⟩ := hready
  have hall : ∀ k ≥ k0, ‖alg.w k‖ ≤ alg.rho * alg.eta k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hstart
    | succ k hk ih =>
      have htail := hk0.trans hk
      have hstep := alg.unit_step k (hK₁.trans htail) ih (hN k ((le_max_left _ _).trans htail)).1
      have hztrial : alg.z (k + 1) = trial k := by rw [alg.update, hstep.1, one_smul]
      have hlow : (1 - d) * ‖alg.w (k + 1)‖ ≤ ‖data.D (alg.z (k + 1))‖ :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (criteria.delta_le_bound _) 1)
          (norm_nonneg _)).trans (happ (k + 1)).2.1
      have hzerr : ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ((1 - d) * ‖alg.w k‖) := by
        rw [hztrial]
        exact hcontract k htail
      have h := hlow.trans ((hD_le _).trans hzerr)
      rw [hstep.2]
      apply le_of_mul_le_mul_left _ hd₁
      simpa only [mul_left_comm] using h
  refine ⟨k0, fun k hk => ?_⟩
  have htail := hk0.trans hk
  have ht := (alg.unit_step k (hK₁.trans htail) (hall k hk)
    (hN k ((le_max_left _ _).trans htail)).1).1
  refine ⟨ht, ?_⟩
  have hztrial : alg.z (k + 1) = trial k := by rw [alg.update, ht, one_smul]
  rw [hztrial]
  exact (hcontract k htail).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left (criteria.delta_le_bound _) 1)
      (norm_nonneg _)).trans ((happ k).2.1.trans (hD_le _))) hρ.1.le)

end BurkeVariableMetric
