import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.thm_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_6

/-- Lemma 2: perturbing an affine-constrained exact inclusion yields an enlarged inclusion. -/
private theorem inverse_holder_localization {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (xbar u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ T xbar)
    (hrange : T.inverse.dom = Set.univ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hholder : ∀ r s a b, a ∈ T.inverse r → b ∈ T.inverse s →
      ‖a - b‖ ≤ c * ‖r - s‖ ^ α) :
    ∀ R > 0, ∃ θ > 0, ∀ r, ‖r - u‖ ≤ θ →
      ∃ z ∈ Metric.ball xbar R, r ∈ T z := by
  intro R hR
  let θ : ℝ := (R / (2 * c)) ^ (1 / α)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact Real.rpow_pos_of_pos (div_pos hR (by positivity)) _
  refine ⟨θ, hθ, ?_⟩
  intro r hru
  have hpow : ‖r - u‖ ^ α ≤ θ ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hru hα.le
  have hθpow : θ ^ α = R / (2 * c) := by
    dsimp [θ]
    rw [← Real.rpow_mul (div_nonneg hR.le (by positivity))]
    have hmul : (1 / α) * α = 1 := by field_simp [hα.ne']
    rw [hmul]
    rw [Real.rpow_one]
  have hbound : c * ‖r - u‖ ^ α < R := by
    calc
      c * ‖r - u‖ ^ α ≤ c * θ ^ α := mul_le_mul_of_nonneg_left hpow hc.le
      _ = R / 2 := by
        rw [hθpow]
        apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
        field_simp [hc.ne']
      _ < R := by linarith
  have hrdom : r ∈ T.inverse.dom := by rw [hrange]; exact Set.mem_univ _
  rcases (SetValuedOperator.mem_dom_iff T.inverse r).mp hrdom with ⟨z, hz⟩
  have hzinv : z ∈ T.inverse r := hz
  have huinv : xbar ∈ T.inverse u := by
    rw [SetValuedOperator.mem_inverse_iff]
    exact hu
  have hdist : ‖z - xbar‖ < R := lt_of_le_of_lt (hholder r u z xbar hzinv huinv) hbound
  refine ⟨z, ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_eq_norm_sub]
  · rwa [SetValuedOperator.mem_inverse_iff] at hz

theorem affine_perturbation_enlargement_lemma {m n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (U V W : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (AT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hmax : SetValuedOperator.IsMaximalMonotone T) (hU : IsOpen U) (hUdom : U ⊆ T.dom)
    (hV : V = {x | A x = b}) (hW : W = Set.range AT)
    (hAT : ∀ x y, inner ℝ (A x) y = inner ℝ x (AT y))
    (hcase : (IsUniformlyMonotone T ∧ T.dom = Set.univ) ∨
      (IsUniformlyMonotone T ∧ IsPointToPointOn T (interior T.dom)))
    (hH : ContinuousOn H U) (hxbar : xbar ∈ U) (hUV : (U ∩ V).Nonempty)
    (hsol : -H xbar ∈ operatorAdd T (fun _ ↦ W) xbar) :
    ∃ η > 0, ∀ x ∈ Metric.ball xbar η ∩ V,
      -H x ∈ operatorAdd (enlargement T ε hε.le) (fun _ ↦ W) x := by
  have hxU : xbar ∈ interior U := mem_interior_iff_mem_nhds.mpr (hU.mem_nhds hxbar)
  have hxbarint : xbar ∈ interior T.dom := interior_mono hUdom hxU
  rcases uniform_local_enlargement_inclusion T xbar ε hε hmax hxbarint (Or.inr hcase) with
    ⟨δ, hδ, hlocal⟩
  have huniform : IsUniformlyMonotone T := by
    rcases hcase with hfull | hpoint
    · exact hfull.1
    · exact hpoint.1
  rcases uniformly_monotone_inverse_properties_external T huniform with
    ⟨hrange, -, c, α, hc, hα, hholder⟩
  rcases hsol with ⟨u, hu, w, hw, hsum⟩
  rw [hW] at hw
  rcases hw with ⟨q, hq⟩
  have hsum' : -H xbar = u + AT q := by simpa [hq] using hsum
  have hWfinal : -(u + H xbar) ∈ W := by
    rw [hW]
    refine ⟨q, ?_⟩
    calc
      AT q = -H xbar - u := (eq_sub_iff_add_eq).mpr (by simpa [add_comm] using hsum'.symm)
      _ = -(u + H xbar) := by module
  obtain ⟨θ, hθ, hloc⟩ :=
    inverse_holder_localization T xbar u hu hrange hc hα hholder (δ / 2) (by linarith)
  have hH_at : ContinuousAt H xbar := hH.continuousAt (hU.mem_nhds hxbar)
  rcases (Metric.continuousAt_iff.mp hH_at θ hθ) with ⟨ρ, hρ, hHρ⟩
  refine ⟨min ρ (δ / 2), lt_min hρ (by linarith), ?_⟩
  intro x hx
  rcases hx with ⟨hxball, hxV⟩
  have hxρ : x ∈ Metric.ball xbar ρ := by
    rw [Metric.mem_ball] at hxball ⊢
    exact lt_of_lt_of_le hxball (min_le_left _ _)
  have hxhalf : ‖x - xbar‖ < δ / 2 := by
    rw [Metric.mem_ball, dist_eq_norm_sub] at hxball
    exact lt_of_lt_of_le hxball (min_le_right _ _)
  have hHclose : ‖H x - H xbar‖ < θ := by
    simpa [dist_eq_norm, norm_sub_rev] using
      hHρ (by simpa [Metric.mem_ball, dist_comm] using hxρ)
  let r : EuclideanSpace ℝ (Fin n) := u + H xbar - H x
  have hru : ‖r - u‖ ≤ θ := by
    have hrueq : r - u = H xbar - H x := by
      dsimp [r]
      module
    rw [hrueq, norm_sub_rev]
    exact hHclose.le
  rcases hloc r hru with ⟨z, hzball, hrz⟩
  have hzhalf : ‖z - xbar‖ < δ / 2 := by
    rwa [Metric.mem_ball, dist_eq_norm_sub] at hzball
  have hxδ : x ∈ Metric.ball xbar δ := by
    rw [Metric.mem_ball, dist_eq_norm_sub]
    linarith
  have hzx : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm_sub]
    calc
      ‖z - x‖ = ‖(z - xbar) + (xbar - x)‖ := by congr 1 <;> module
      _ ≤ ‖z - xbar‖ + ‖xbar - x‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := by
        apply add_lt_add
        · simpa only [norm_sub_rev] using hzhalf
        · simpa only [norm_sub_rev] using hxhalf
      _ = δ := by ring
  have hrunion : r ∈ ⋃ z ∈ Metric.ball x δ, T z :=
    Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hzx, hrz⟩⟩
  have hrenl : r ∈ enlargement T ε hε.le x := hlocal x hxδ hrunion
  refine ⟨r, hrenl, -(u + H xbar), hWfinal, ?_⟩
  dsimp [r]
  module
