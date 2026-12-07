import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_4
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1
namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- Differentiability of the inverse subdifferential provides a supporting
point for every sufficiently small dual vector. -/
private theorem conjugate_interior_of_inverse_differentiable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (hp : ERealFunction.IsProper f) (hc : Guler1991.ConvexFunction ℝ f)
    (hF : ∀ x, f x = ((f x).toReal : EReal))
    (hdiff : SetValuedDifferentiableAt (Guler1991.subdifferential f hp hc).inverse 0) :
    (0 : E →L[ℝ] ℝ) ∈ interior (ERealFunction.dom
      (fun y : E →L[ℝ] ℝ => sSup {a | ∃ x, a = (↑(y x) : EReal) - f x})) := by
  rcases hdiff with ⟨zbar, hzero, J, hJ⟩
  rcases hJ 1 zero_lt_one with ⟨r, hr, hnear⟩
  let R := InnerProductSpace.toDual ℝ E
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hr) ?_
  intro y hy
  let g : E := R.symm y
  have hRg : R g = y := R.apply_symm_apply y
  have hg : ‖g‖ ≤ r := by
    have hn : ‖g‖ = ‖y‖ := (R.norm_map g).symm.trans (congrArg norm hRg)
    rw [hn]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r).le
  obtain ⟨x, hx⟩ : ((Guler1991.subdifferential f hp hc).inverse g).Nonempty := by
    by_cases hgz : g = 0
    · rw [hgz, hzero]
      exact Set.singleton_nonempty _
    · exact (hnear g 0 (by simpa using norm_pos_iff.mpr hgz) (by simpa using hg)).1
  rw [SetValuedOperator.mem_inverse_iff] at hx
  have hsupp (u : E) : (f x).toReal + y (u - x) ≤ (f u).toReal := by
    have h := hx u
    change f x + (↑⟪g, u - x⟫_ℝ : EReal) ≤ f u at h
    have heval : ⟪g, u - x⟫_ℝ = y (u - x) := DFunLike.congr_fun hRg _
    rw [heval, hF x, hF u, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  apply (ERealFunction.mem_dom_iff _ _).mpr
  refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_top (y x - (f x).toReal))
  rintro a ⟨u, rfl⟩
  rw [hF u, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h := hsupp u
  rw [map_sub] at h
  linarith

/-- The iterates converge to the unique global minimizer, and both
displacement sequences tend to zero. -/
theorem chen_fukushima_converges_to_local_solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data)
    (hfinite : ∀ x, data.f x < ⊤)
    (hmin : Set.Nonempty {x | data.f x = sInf (Set.range data.f)} ∧ Bornology.IsBounded {x | data.f x = sInf (Set.range data.f)})
    (hmetric : Bornology.IsBounded (Set.range fun k => ‖alg.H k (alg.w k)‖ / ‖alg.w k‖))
    (hconvex : Guler1991.ConvexFunction ℝ data.f)
    (hdiff : SetValuedDifferentiableAt
      (Guler1991.subdifferential data.f data.proper hconvex).inverse 0) :
    ∃ zbar, (∀ x, data.f x = sInf (Set.range data.f) ↔ x = zbar) ∧
      Filter.Tendsto alg.z Filter.atTop (nhds zbar) ∧
      Filter.Tendsto (fun k => data.D (alg.z k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto alg.w Filter.atTop (nhds 0) := by
  have hF (x : E) : data.f x = ((data.f x).toReal : EReal) :=
    (EReal.coe_toReal (hfinite x).ne (data.proper.1 x)).symm
  have hconvexReal : ConvexOn ℝ Set.univ (fun x => (data.f x).toReal) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := hconvex x y a b ha hb hab
    rw [hF (a • x + b • y), hF x, hF y, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  have hglobal := chen_fukushima_global_convergence data alg hfinite hconvexReal hmin hmetric
  let fConj (y : E →L[ℝ] ℝ) := sSup {a | ∃ x, a = (↑(y x) : EReal) - data.f x}
  have hsublevel := inf_compact_of_zero_in_interior_conjugate_domain data.f data.proper
    fConj (fun _ => rfl)
    (conjugate_interior_of_inverse_differentiable data.f data.proper hconvex hF hdiff) alg.M
  obtain ⟨zbar, hzbar, _⟩ := hdiff
  have hmin_iff (x : E) : data.f x = sInf (Set.range data.f) ↔ x = zbar := by
    have hxzero : x = zbar ↔ (0 : E) ∈ Guler1991.subdifferential data.f data.proper hconvex x := by
      rw [← SetValuedOperator.mem_inverse_iff, hzbar, Set.mem_singleton_iff]
    rw [hxzero]
    constructor
    · intro hx u
      simpa [hx] using data.infimum_le_value u
    · intro hx
      exact le_antisymm (le_sInf (by rintro _ ⟨u, rfl⟩; simpa using hx u))
        (data.infimum_le_value x)
  have hz_ceiling : ∀ k, data.f (alg.z k) ≤ (alg.M : EReal) := by
    intro k
    induction k with
    | zero => exact alg.M_large_enough
    | succ k ih =>
      by_cases hunit : 0 < k ∧ ‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
          data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)
      · rw [alg.update, (alg.unit_step k hunit.1 hunit.2.1 hunit.2.2).1, one_smul]
        exact hunit.2.2
      · have hbranch : k = 0 ∨ ¬ (‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
            data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)) := by
          exact (eq_or_ne k 0).imp_right (fun hk ht => hunit ⟨Nat.pos_of_ne_zero hk, ht⟩)
        have hdesc := alg.one_step_descent data k hbranch
        have htau : 0 ≤ alg.tau k := by
          rw [(alg.backtracking k hbranch).1]
          exact pow_nonneg alg.parameters.2.1.1.le _
        have hdec : 0 ≤ alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg htau alg.parameters.1.1.le) data.lambda_pos.le)
            (sq_nonneg _)
        have hmono : data.f (alg.z (k + 1)) ≤ data.f (alg.z k) := by
          refine hdesc.trans ?_
          rw [hF (alg.z k), ← EReal.coe_sub, EReal.coe_le_coe_iff]
          exact sub_le_self _ hdec
        exact hmono.trans ih
  have hpA_le (k : ℕ) : data.f (alg.pA k) ≤ data.f (alg.z k) := by
    let j := data.chosen_inner_index k
    let p := alg.pA k
    let b := data.bundleModel k j p
    have hj : 0 < j := data.chosen_inner_index_pos k
    have hmodel (u : E) : data.bundleModel k j u ≤ data.f u := by
      rw [data.bundle_model_eq k j hj]
      exact Finset.sup'_le _ _ (fun i _ => (data.bundle_subgradient k i).2 u)
    have hmodel_real (u : E) : data.bundleModel k j u = ((data.bundleModel k j u).toReal : EReal) := by
      have hfirst := Finset.le_sup' (fun i => data.f (data.innerMinimizer k i) +
        (↑⟪data.subgradient k i, u - data.innerMinimizer k i⟫_ℝ : EReal))
        (Finset.mem_range.mpr hj)
      rw [← data.bundle_model_eq k j hj u, hF (data.innerMinimizer k 0),
        ← EReal.coe_add] at hfirst
      exact (EReal.coe_toReal ((hmodel u).trans_lt (hfinite u)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hfirst).ne').symm
    have hb : b = (b.toReal : EReal) := hmodel_real p
    have hminimizes := data.inner_minimizes_bundle k j hj (alg.z k)
    rw [← data.approximate_proximal_eq k, ← alg.approximate_proximal k,
      ← alg.outer_point k, sub_self, norm_zero] at hminimizes
    have hb_le : b ≤ data.bundleModel k j (alg.z k) := by
      have hzreal := hmodel_real (alg.z k)
      change (data.lam : EReal) * b + (↑((1 / 2 : ℝ) * ‖p - alg.z k‖ ^ 2) : EReal) ≤
        (data.lam : EReal) * data.bundleModel k j (alg.z k) + (↑((1 / 2 : ℝ) * (0 : ℝ) ^ 2) : EReal)
        at hminimizes
      rw [hb, hzreal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hminimizes
      rw [hb, hzreal, EReal.coe_le_coe_iff]
      apply le_of_mul_le_mul_left _ data.lambda_pos
      nlinarith [sq_nonneg ‖p - alg.z k‖]
    have hbz : b.toReal ≤ (data.f (alg.z k)).toReal := by
      have h := hb_le.trans (hmodel (alg.z k))
      rw [hb, hF (alg.z k), EReal.coe_le_coe_iff] at h
      exact h
    have hstop := alg.inner_stopping k
    change data.f p ≤ data.f (alg.z k) -
      (alg.sigmaK k : EReal) * (data.f (alg.z k) - b) at hstop
    rw [hF p, hF (alg.z k), hb, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hstop
    rw [hF (alg.pA k), hF (alg.z k), EReal.coe_le_coe_iff]
    exact hstop.trans (sub_le_self _ (mul_nonneg
      (alg.parameters.1.1.le.trans (alg.sigma_bounds k).1.le) (sub_nonneg.mpr hbz)))
  have hz_bounded := hsublevel.subset (Set.range_subset_iff.mpr hz_ceiling)
  have hpA_bounded := hsublevel.subset (Set.range_subset_iff.mpr
    (fun k => (hpA_le k).trans (hz_ceiling k)))
  have hcompact_z : IsCompact (closure (Set.range alg.z)) := hz_bounded.isCompact_closure
  have hz : Filter.Tendsto alg.z Filter.atTop (nhds zbar) := by
    apply hcompact_z.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.of_forall fun k => subset_closure (Set.mem_range_self k)
    · intro x _ hx
      exact (hmin_iff x).mp (hglobal.1 x hx)
  have hpA : Filter.Tendsto alg.pA Filter.atTop (nhds zbar) := by
    apply hpA_bounded.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.of_forall fun k => subset_closure (Set.mem_range_self k)
    · intro x _ hx
      exact (hmin_iff x).mp (hglobal.2 x hx)
  have hw : Filter.Tendsto alg.w Filter.atTop (nhds 0) := by
    simpa only [← alg.approximate_displacement, sub_self] using hpA.sub hz
  have hD_bound (z : E) : ‖data.D z‖ ≤ ‖zbar - z‖ := by
    have hminp : (data.f zbar).toReal ≤ (data.f (data.p z)).toReal := by
      have h : data.f zbar ≤ data.f (data.p z) := by
        rw [(hmin_iff zbar).mpr rfl]
        exact data.infimum_le_value _
      rw [hF zbar, hF (data.p z), EReal.coe_le_coe_iff] at h
      exact h
    have h := data.proximal_minimizer z zbar
    change (data.lam : EReal) * data.f (data.p z) + (↑((1 / 2 : ℝ) * ‖data.p z - z‖ ^ 2) : EReal) ≤
      (data.lam : EReal) * data.f zbar + (↑((1 / 2 : ℝ) * ‖zbar - z‖ ^ 2) : EReal) at h
    rw [hF (data.p z), hF zbar, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [data.displacement]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [mul_le_mul_of_nonneg_left hminp data.lambda_pos.le]
  have hDz : Filter.Tendsto (fun k => data.D (alg.z k)) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz_norm : Filter.Tendsto (fun k => ‖zbar - alg.z k‖) Filter.atTop (nhds 0) := by
      have hc : Filter.Tendsto (fun _ : ℕ => zbar) Filter.atTop (nhds zbar) :=
        tendsto_const_nhds
      simpa using (hc.sub hz).norm
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hD_bound (alg.z k)) hz_norm
  exact ⟨zbar, hmin_iff, hz, hDz, hw⟩
end BurkeVariableMetric
