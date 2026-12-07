/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under the Apache License, Version 2.0. See ../../LICENSES/Apache-2.0.txt.

Adapted from Google DeepMind PaperLib at 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/InnerProductSpace/LipschitzCurve.lean
This port retains the Hilbert-curve differentiability lemmas and adapts their
dependencies and proofs to this repository's Mathlib version.
-/
import Mathlib

open Filter MeasureTheory Set Topology Function IsUnifLocDoublingMeasure
open scoped ENNReal NNReal InnerProductSpace lp

namespace InnerProductSpace

section BochnerDifferentiation

/- The two private Bochner differentiation lemmas in this section are adapted
from Mathlib's MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean
(Copyright (c) 2025 Yizheng Zhu, Apache-2.0, commit
9194f400a4ef67d0c14c98e0cf300cc9f289048e). The pinned Mathlib has only the
real-valued statements. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The (global) interval version of the *Lebesgue Differentiation Theorem*: if `f : ℝ → E` is
locally integrable, then for almost every `x`, for any `c : ℝ`, the derivative of
`∫ (t : ℝ) in c..x, f t` at `x` is equal to `f x`. -/
private theorem bochner_ae_hasDerivAt_integral {f : ℝ → E} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ c, HasDerivAt (fun x => ∫ (t : ℝ) in c..x, f t) (f x) x := by
  have hg (x y : ℝ) : IntervalIntegrable f volume x y :=
    intervalIntegrable_iff.mpr <|
      (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have LDT := (vitaliFamily volume 1).ae_tendsto_average hf
  have h {a b : ℝ} : ∫ (t : ℝ) in Ioc a b, f t = ∫ (t : ℝ) in Icc a b, f t :=
    integral_Icc_eq_integral_Ioc (x := a) (y := b) (X := ℝ) |>.symm
  filter_upwards [LDT] with x hx
  intro c
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    replace hy : y ≤ x := hy.le
    suffices -((y - x)⁻¹ • ∫ (t : ℝ) in Icc y x, f t) = (x - y)⁻¹ • ∫ (t : ℝ) in Icc y x, f t by
      simpa [slope, average, intervalIntegral.integral_interval_sub_left, hg,
        intervalIntegral.integral_of_ge, hy, h]
    rw [← neg_smul, neg_inv, neg_sub]
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    replace hy : x ≤ y := hy.le
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hg,
        intervalIntegral.integral_of_le, hy, h]

/-- The (local) interval version of the *Lebesgue Differentiation Theorem*: if `f : ℝ → E` is
interval integrable on `a..b`, then for almost every `x ∈ uIcc a b`, for any `c ∈ uIcc a b`, the
derivative of `∫ (t : ℝ) in c..x, f t` at `x` is equal to `f x`. -/
private theorem bochner_interval_ae_hasDerivAt_integral {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∀ᵐ x, x ∈ uIcc a b → ∀ c ∈ uIcc a b, HasDerivAt (fun x => ∫ (t : ℝ) in c..x, f t) (f x) x := by
  wlog hab : a ≤ b
  · exact uIcc_comm b a ▸ this hf.symm (by linarith)
  rw [uIcc_of_le hab]
  have h₁ : ∀ᵐ x, x ≠ a := by simp [ae_iff, measure_singleton]
  have h₂ : ∀ᵐ x, x ≠ b := by simp [ae_iff, measure_singleton]
  let g (x : ℝ) := if x ∈ Ioc a b then f x else 0
  have hg : LocallyIntegrable g volume :=
    integrableOn_congr_fun (by grind [EqOn]) (by simp) |>.mpr hf.left
      |>.integrable_of_forall_notMem_eq_zero (by grind) |>.locallyIntegrable
  filter_upwards [bochner_ae_hasDerivAt_integral hg, h₁, h₂] with x hx _ _ _
  intro c hc
  refine HasDerivWithinAt.hasDerivAt (s := Ioo a b) ?_ <|
    Ioo_mem_nhds (by grind) (by grind)
  rw [show f x = g x by grind]
  refine (hx c).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
  all_goals apply intervalIntegral.integral_congr_ae' <;> filter_upwards <;> grind

end BochnerDifferentiation

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private lemma ae_Ioc_iff_ae_Ioo {P : ℝ → Prop} {a b : ℝ} :
    (∀ᵐ t ∂volume.restrict (Ioc a b), P t) ↔ (∀ᵐ t ∂volume.restrict (Ioo a b), P t) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Core separable Hilbert-basis reconstruction engine: for `a < b` and `γ : ℝ → H` `K`-Lipschitz
on `[a, b]`, constructs a Bochner-integrable velocity `v : ℝ → H` bounded a.e. by `K` such that
`γ t = γ a + ∫ s in a..t, v s` for all `t ∈ [a, b]` and `HasDerivAt γ (v t) t` a.e. on `(a, b)`.
-/
private lemma exists_intervalIntegrable_velocity_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a < b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ K) ∧
      (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (v t) t) := by
  let S : Submodule ℝ H := (Submodule.span ℝ (γ '' Icc a b)).topologicalClosure
  have hγS (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : TopologicalSpace.SeparableSpace S := by
    have hsep : TopologicalSpace.IsSeparable (S : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact (hγ.continuousOn.isSeparable_image (.of_separableSpace _)).span.closure
    exact hsep.separableSpace
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ S
  have : Countable w := countable_of_orthonormal e.orthonormal
  let f : w → ℝ → ℝ := fun i t ↦ ⟪((e i : S) : H), γ t⟫_ℝ
  have hf_lip (i : w) : LipschitzOnWith K (f i) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have he_norm : ‖((e i : S) : H)‖ = 1 := e.orthonormal.1 i
    calc dist (f i s) (f i t)
        = ‖⟪((e i : S) : H), γ s - γ t⟫_ℝ‖ := by simp only [f, dist_eq_norm, ← inner_sub_right]
      _ ≤ ‖((e i : S) : H)‖ * ‖γ s - γ t‖ := norm_inner_le_norm _ _
      _ = dist (γ s) (γ t) := by rw [he_norm, one_mul, dist_eq_norm]
      _ ≤ K * dist s t := hγ.dist_le_mul s hs t ht
  have hf_ac (i : w) : AbsolutelyContinuousOnInterval (f i) a b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
    rw [uIcc_of_le hab.le]; exact hf_lip i
  have hae_coord : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i : w,
      HasDerivAt (f i) (deriv (f i) t) t := by
    rw [ae_all_iff]; intro i; rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(hf_ac i).ae_differentiableAt] with t ht ht_mem
    refine (ht ?_).hasDerivAt
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_mem
  have hbessel : ∀ t ∈ Ioo a b, (∀ i : w, HasDerivAt (f i) (deriv (f i) t) t) →
      ∀ F : Finset w, ∑ i ∈ F, ‖deriv (f i) t‖ ^ (2 : ℝ≥0∞).toReal ≤ (K : ℝ) ^ 2 := by
    intro t ht hd F
    let u : S := ∑ i ∈ F, deriv (f i) t • e i
    have hu_sq : ‖u‖ ^ 2 = ∑ i ∈ F, ‖deriv (f i) t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs, sq]
    let g : ℝ → ℝ := fun s ↦ ⟪(u : H), γ s⟫_ℝ
    have hg_eq (s : ℝ) : g s = ∑ i ∈ F, deriv (f i) t * f i s := by
      simp [g, u, f, sum_inner, inner_smul_left]
    have hg_deriv : HasDerivAt g (‖u‖ ^ 2) t := by
      have hsum : HasDerivAt (fun s ↦ ∑ i ∈ F, deriv (f i) t * f i s)
          (∑ i ∈ F, deriv (f i) t * deriv (f i) t) t :=
        HasDerivAt.fun_sum fun i _ ↦ (hd i).const_mul (deriv (f i) t)
      have hval : ∑ i ∈ F, deriv (f i) t * deriv (f i) t = ‖u‖ ^ 2 := by
        rw [hu_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
      simpa only [← hg_eq, hval] using hsum
    have hg_lip : LipschitzOnWith (‖u‖₊ * K) g (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      calc dist (g s₁) (g s₂)
          = ‖⟪(u : H), γ s₁ - γ s₂⟫_ℝ‖ := by simp only [g, dist_eq_norm, ← inner_sub_right]
        _ ≤ ‖(u : H)‖ * ‖γ s₁ - γ s₂‖ := norm_inner_le_norm _ _
        _ = ‖u‖ * dist (γ s₁) (γ s₂) := by rw [Submodule.norm_coe, dist_eq_norm]
        _ ≤ ‖u‖ * (K * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left (hγ.dist_le_mul s₁ hs₁ s₂ hs₂) (norm_nonneg u)
        _ = ↑(‖u‖₊ * K) * dist s₁ s₂ := by simp [NNReal.coe_mul, mul_assoc]
    have hle_mul : ‖u‖ ^ 2 ≤ ‖u‖ * K := by
      simpa [Real.norm_of_nonneg (sq_nonneg ‖u‖), NNReal.coe_mul] using
        hg_deriv.le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hg_lip
    have hu_le : ‖u‖ ≤ K := by
      rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
      · rw [← h0]; exact K.coe_nonneg
      · exact le_of_mul_le_mul_left (by linarith [sq ‖u‖]) hpos
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← hu_sq]; exact pow_le_pow_left₀ (norm_nonneg u) hu_le 2
  let vS : ℝ → S := fun t ↦ ∑' i : w, deriv (f i) t • e i
  let v : ℝ → H := fun t ↦ (vS t : H)
  have hvS_good : ∀ t ∈ Ioo a b, (∀ i : w, HasDerivAt (f i) (deriv (f i) t) t) →
      ‖vS t‖ ≤ K ∧ (∀ i : w, ⟪e i, vS t⟫_ℝ = deriv (f i) t) ∧
      Tendsto (fun F : Finset w ↦ ∑ i ∈ F, deriv (f i) t • e i) atTop (𝓝 (vS t)) := by
    intro t ht hd
    have hmem : Memℓp (fun i : w ↦ deriv (f i) t) 2 := memℓp_gen' (hbessel t ht hd)
    let c : ℓ²(w, ℝ) := ⟨fun i ↦ deriv (f i) t, hmem⟩
    have hc_hasSum : HasSum (fun i : w ↦ deriv (f i) t • e i) (e.repr.symm c) :=
      e.hasSum_repr_symm c
    have hvS_eq : vS t = e.repr.symm c := hc_hasSum.tsum_eq
    have hc_norm_sq : ‖c‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hsum_c := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_c
      rw [← hsum_c.tsum_eq]
      exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ by
        simpa [Real.rpow_two] using hbessel t ht hd F
    have hc_norm : ‖c‖ ≤ K := by nlinarith [norm_nonneg c, K.coe_nonneg]
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [hvS_eq, LinearIsometryEquiv.norm_map]; exact hc_norm
    · rw [hvS_eq, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    · rw [hvS_eq]; exact hc_hasSum
  have hvS_meas : AEStronglyMeasurable vS (volume.restrict (Ioc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w)))
      (f := fun (F : Finset w) (t : ℝ) ↦ ∑ i ∈ F, deriv (f i) t • e i)
      (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun i _ ↦
        (aestronglyMeasurable_deriv (f i) _).smul_const (e i)) ?_
    rw [ae_Ioc_iff_ae_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_coord] with t ht hd
    exact (hvS_good t ht hd).2.2
  have hvS_bound_Ioo : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖vS t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_coord] with t ht hd
    exact (hvS_good t ht hd).1
  have hvS_int : IntervalIntegrable vS volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact (MemLp.of_bound hvS_meas K (ae_Ioc_iff_ae_Ioo.mpr hvS_bound_Ioo)).integrable one_le_two
  have hv_int : IntervalIntegrable v volume a b :=
    ⟨S.subtypeL.integrable_comp hvS_int.1, S.subtypeL.integrable_comp hvS_int.2⟩
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : γ t = γ a + ∫ s in a..t, v s := by
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2
    have hvS_int_t : IntervalIntegrable vS volume a t := hvS_int.mono_set hsub
    let diffS : S := ⟨γ t - γ a, S.sub_mem (hγS t ht) (hγS a (left_mem_Icc.mpr hab.le))⟩
    have heqS : ∫ s in a..t, vS s = diffS := by
      apply e.repr.injective; ext i
      rw [e.repr_apply_apply, e.repr_apply_apply]
      have hcomm : ⟪e i, ∫ s in a..t, vS s⟫_ℝ = ∫ s in a..t, ⟪e i, vS s⟫_ℝ :=
        ((innerSL ℝ (e i)).intervalIntegral_comp_comm hvS_int_t).symm
      have hcongr : ∫ s in a..t, ⟪e i, vS s⟫_ℝ = ∫ s in a..t, deriv (f i) s := by
        refine intervalIntegral.integral_congr_ae_restrict ?_
        rw [uIoc_of_le ht.1, Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
        have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub_oo hae_coord] with s hs hd
        exact (hvS_good s (hsub_oo hs) hd).2.1 i
      rw [hcomm, hcongr, ((hf_ac i).mono hsub).integral_deriv_eq_sub]
      simp only [f, diffS, Submodule.coe_inner, ← inner_sub_right]
    have hcoe : ∫ s in a..t, v s = ((∫ s in a..t, vS s : S) : H) :=
      S.subtypeL.intervalIntegral_comp_comm hvS_int_t
    rw [hcoe, heqS]
    simp [diffS]
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (v t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [bochner_interval_ae_hasDerivAt_integral hv_int] with t ht ht_oo
    have ht_cc : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_oo
    have hd_int : HasDerivAt (fun x ↦ γ a + ∫ s in a..x, v s) (v t) t := by
      simpa using (ht ht_cc a left_mem_uIcc).const_add (γ a)
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht_oo.1 ht_oo.2] with x hx
    exact hrep x hx
  exact ⟨v, hv_int, hvS_bound_Ioo, hrep, hae_deriv⟩

/-- **Kōmura differentiability for Lipschitz curves in a real Hilbert space.** Every curve
`γ : ℝ → H` into a real Hilbert space (not assumed finite-dimensional or separable) that is
`K`-Lipschitz on `[a, b]` has strong derivative `deriv γ t` at Lebesgue-almost every
`t ∈ (a, b)`. -/
theorem lipschitzOnWith_ae_hasDerivAt_Ioo {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (deriv γ t) t := by
  rcases lt_or_ge a b with hab | hba
  · obtain ⟨v, -, -, -, hae⟩ := exists_intervalIntegrable_velocity_of_lipschitzOnWith hab hγ
    filter_upwards [hae] with t ht
    rwa [ht.deriv]
  · simp [Ioo_eq_empty_of_le hba]

end InnerProductSpace
