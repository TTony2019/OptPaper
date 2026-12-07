import Mathlib
import Foundation.Convex.Subdifferential

namespace AttouchFadiliKungurtsevHessianDamping2023

open Filter
open MeasureTheory
open Set
open scoped Topology
open ERealFunction
open scoped InnerProductSpace

/-- A finite lower-semicontinuous convex function is locally bounded above. -/
theorem explicit_hessian_ereal_convex_finite_locally_bddAbove
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f : H → EReal)
    (hclosed : ∀ N : ℕ, IsClosed {x : H | f x ≤ ((N : ℝ) : EReal)})
    (hfinite : ∀ x : H, ∃ N : ℕ, f x ≤ ((N : ℝ) : EReal))
    (hconv : ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y)
    (z : H) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ x ∈ Metric.ball z δ, f x ≤ (M : EReal) := by
  classical
  let C : ℕ → Set H := fun N => {x : H | f x ≤ ((N : ℝ) : EReal)}
  have hcover : (⋃ N : ℕ, C N) = Set.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      rcases hfinite x with ⟨N, hN⟩
      exact Set.mem_iUnion.2 ⟨N, hN⟩
  rcases nonempty_interior_of_iUnion_of_closed (fun N => by simpa [C] using hclosed N)
      hcover with ⟨N, hNint⟩
  rcases hNint with ⟨c, hc⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc) with ⟨ε, hε, hε_subset⟩
  let p : H := (2 : ℝ) • z - c
  rcases hfinite p with ⟨K, hK⟩
  refine ⟨ε / 4, by positivity,
    ((1 / 2 : ℝ) * (N : ℝ) + (1 / 2 : ℝ) * (K : ℝ)), ?_⟩
  intro x hx
  let q : H := (2 : ℝ) • x - p
  have hq_ball : q ∈ Metric.ball c ε := by
    have hq_sub : q - c = (2 : ℝ) • (x - z) := by
      dsimp [q, p]
      module
    have hx_norm : ‖x - z‖ < ε / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [Metric.mem_ball, dist_eq_norm, hq_sub, norm_smul]
    have htwo : ‖(2 : ℝ)‖ = (2 : ℝ) := by norm_num
    rw [htwo]
    nlinarith [norm_nonneg (x - z)]
  have hqC : f q ≤ ((N : ℝ) : EReal) := hε_subset hq_ball
  have hx_combo : x = (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p := by
    dsimp [q]
    module
  have hfx := hconv q p (1 / 2) (1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [← hx_combo] at hfx
  calc
    f x ≤ (1 / 2 : EReal) * f q + (1 / 2 : EReal) * f p := hfx
    _ ≤ (1 / 2 : EReal) * ((N : ℝ) : EReal) +
          (1 / 2 : EReal) * ((K : ℝ) : EReal) := by gcongr
    _ = (((1 / 2 : ℝ) * (N : ℝ) + (1 / 2 : ℝ) * (K : ℝ) : ℝ) : EReal) := by
      have hhalf : ((1 / 2 : EReal) = ((1 / 2 : ℝ) : EReal)) := by
        change (((1 : ℝ) : EReal) / ((2 : ℝ) : EReal)) = ((1 / 2 : ℝ) : EReal)
        rw [← EReal.coe_div]
      rw [hhalf, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- A finite lower-semicontinuous convex function is locally Lipschitz. -/
theorem explicit_hessian_convex_finite_lsc_locallyLipschitz
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (hconvex : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) :
    LocallyLipschitz φ := by
  have hupper : ∀ z : H, (𝓝 z).IsBoundedUnder (· ≤ ·) φ := by
    intro z
    rcases explicit_hessian_ereal_convex_finite_locally_bddAbove (fun y ↦ (φ y : EReal))
        (fun N ↦ by
          simpa only [Set.preimage, Set.mem_setOf_eq, EReal.coe_le_coe_iff] using
            (hlsc.isClosed_preimage (N : ℝ)))
        (fun y ↦ by
          rcases exists_nat_ge (φ y) with ⟨N, hN⟩
          refine ⟨N, ?_⟩
          change (φ y : EReal) ≤ ((N : ℝ) : EReal)
          exact_mod_cast hN)
        (fun x y a b ha hb hab ↦ by
          have h := hconvex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
          exact EReal.coe_le_coe_iff.mpr h)
        z with ⟨r, hr, M, hM⟩
    refine ⟨M, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    exact_mod_cast hM y hy
  have htfae := hconvex.continuousOn_tfae isOpen_univ Set.univ_nonempty
  have hsome : ∃ z ∈ (Set.univ : Set H), (𝓝 z).IsBoundedUnder (· ≤ ·) φ :=
    ⟨0, Set.mem_univ _, hupper 0⟩
  have hLLOn : LocallyLipschitzOn (Set.univ : Set H) φ :=
    (htfae.out (3 : Fin 6) (0 : Fin 6)).mp hsome
  exact locallyLipschitzOn_univ.mp hLLOn

/-- Composition with a Lipschitz function preserves interval absolute continuity. -/
theorem explicit_hessian_absolutelyContinuousOnInterval_comp_of_lipschitzOn_image
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : E → ℝ}
    {a b : ℝ} {K : NNReal}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : LipschitzOnWith K g (f '' Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  rcases (absolutelyContinuousOnInterval_iff _ _ _).mp hf (ε / (K + 1))
      (by positivity) with ⟨δ, hδ, hδ_bound⟩
  refine ⟨δ, hδ, fun (n, I) hnI₁ hnI₂ ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist (g (f (I i).1)) (g (f (I i).2))
        ≤ ∑ i ∈ Finset.range n, K * dist (f (I i).1) (f (I i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hg ⟨(I i).1, (hnI₁.left i hi).left, rfl⟩
        ⟨(I i).2, (hnI₁.left i hi).right, rfl⟩
      apply ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _)) at h
      rwa [ENNReal.toReal_mul, ← dist_edist, ← dist_edist] at h
    _ = K * ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) := by
      symm
      exact Finset.mul_sum _ _ _
    _ ≤ K * (ε / (K + 1)) := by
      gcongr
      simpa using (hδ_bound (n, I) hnI₁ hnI₂).le
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field

/-- A local chain rule for the finite-valued convex functions used in the paper. -/
theorem explicit_hessian_damping_chain_rule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ T : ℝ) (hT : t₀ < T) (f : H → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f) (x dx ξ : ℝ → H)
    (hxAC : AbsolutelyContinuousOnInterval x t₀ T)
    (hdx : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)), HasDerivAt x (dx t) t)
    (hdx_sq : IntervalIntegrable (fun t => ‖dx t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hξ_sq : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hsubdiff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
      ξ t ∈ subdifferential f (x t)) :
    AbsolutelyContinuousOnInterval (fun t => f (x t)) t₀ T ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
        HasDerivAt (fun s => f (x s)) (inner ℝ (ξ t) (dx t)) t) := by
  let _ := hdx_sq
  let _ := hξ_sq
  have hab : t₀ ≤ T := hT.le
  have hcompact : IsCompact (x '' Set.Icc t₀ T) := by
    apply isCompact_Icc.image_of_continuousOn
    simpa [Set.uIcc_of_le hab] using hxAC.continuousOn
  obtain ⟨K, hK⟩ :=
    (explicit_hessian_convex_finite_lsc_locallyLipschitz f hconvex hlsc).locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact hcompact
  have hfxAC : AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) t₀ T := by
    apply explicit_hessian_absolutelyContinuousOnInterval_comp_of_lipschitzOn_image hxAC
    simpa [Set.uIcc_of_le hab] using hK
  refine ⟨hfxAC, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hsubdiff, hdx,
    ae_restrict_of_ae hfxAC.ae_differentiableAt] with t ht_mem ht_sub ht_x ht_f
  have ht_f := ht_f (by simpa [Set.uIcc_of_le hab] using
    ⟨ht_mem.1.le, ht_mem.2⟩)
  have htf : HasDerivAt (fun s ↦ f (x s)) (deriv (fun s ↦ f (x s)) t) t :=
    ht_f.hasDerivAt
  rw [subdifferential] at ht_sub
  have hright : inner ℝ (ξ t) (dx t) ≤ deriv (fun s ↦ f (x s)) t := by
    have h_event : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        inner ℝ (ξ t) (h⁻¹ • (x (t + h) - x t)) ≤
          h⁻¹ * (f (x (t + h)) - f (x t)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hsub := ht_sub (x (t + h))
      change (⟪x (t + h) - x t, ξ t⟫_ℝ : EReal) + (f (x t) : EReal) ≤
        (f (x (t + h)) : EReal) at hsub
      norm_cast at hsub
      have hinc : inner ℝ (ξ t) (x (t + h) - x t) ≤
          f (x (t + h)) - f (x t) := by
        rw [real_inner_comm] at hsub
        linarith
      rw [real_inner_smul_right]
      simpa [div_eq_inv_mul] using (div_le_div_iff_of_pos_right hh).2 hinc
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.inner ht_x.tendsto_slope_zero_right)
      htf.tendsto_slope_zero_right h_event
  have hleft : deriv (fun s ↦ f (x s)) t ≤ inner ℝ (ξ t) (dx t) := by
    have h_event : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Iio 0),
        h⁻¹ * (f (x (t + h)) - f (x t)) ≤
          inner ℝ (ξ t) (h⁻¹ • (x (t + h) - x t)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hsub := ht_sub (x (t + h))
      change (⟪x (t + h) - x t, ξ t⟫_ℝ : EReal) + (f (x t) : EReal) ≤
        (f (x (t + h)) : EReal) at hsub
      norm_cast at hsub
      have hinc : inner ℝ (ξ t) (x (t + h) - x t) ≤
          f (x (t + h)) - f (x t) := by
        rw [real_inner_comm] at hsub
        linarith
      rw [real_inner_smul_right]
      simpa [div_eq_inv_mul] using (div_le_div_right_of_neg hh).2 hinc
    exact le_of_tendsto_of_tendsto htf.tendsto_slope_zero_left
      (tendsto_const_nhds.inner ht_x.tendsto_slope_zero_left) h_event
  rw [show deriv (fun s ↦ f (x s)) t = inner ℝ (ξ t) (dx t) from
    le_antisymm hleft hright] at htf
  exact htf

/-- The finite-valued chain rule augments independent trajectory regularity data. -/
private theorem explicit_hessian_damping_conditional_regularity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ α β : ℝ) (f : H → ℝ) (e x y dx ξ : ℝ → H)
    (hlsc : LowerSemicontinuous f)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hxAC : ∀ T, t₀ < T → AbsolutelyContinuousOnInterval x t₀ T)
    (hdx : ∀ T, t₀ < T → ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
      HasDerivAt x (dx t) t)
    (hdx_sq : ∀ T, t₀ < T → IntervalIntegrable (fun t => ‖dx t‖ ^ 2)
      MeasureTheory.volume t₀ T)
    (hreg :
      (∀ t, t₀ < t → (subdifferential f (x t)).Nonempty) ∧
      (∀ T, t₀ < T → ∃ L : NNReal, LipschitzOnWith L x (Set.Icc t₀ T)) ∧
      (∀ t, t₀ < t → ξ t ∈ subdifferential f (x t)) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t₀)),
        dx t + β • (ξ t + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
      (∀ T, t₀ < T → IntervalIntegrable (fun t => ‖ξ t‖ ^ 2)
        MeasureTheory.volume t₀ T) ∧
      (∀ T, t₀ < T → ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
        ξ t ∈ subdifferential f (x t))) :
    (∀ t, t₀ < t → (subdifferential f (x t)).Nonempty) ∧
    (∀ T, t₀ < T → ∃ L : NNReal, LipschitzOnWith L x (Set.Icc t₀ T)) ∧
    (∀ T, t₀ < T → AbsolutelyContinuousOnInterval (fun t => f (x t)) t₀ T) ∧
    (∀ t, t₀ < t → ξ t ∈ subdifferential f (x t)) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t₀)),
      dx t + β • (ξ t + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
    (∀ T, t₀ < T → IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) MeasureTheory.volume t₀ T) ∧
    (∀ T, t₀ < T → ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)),
      HasDerivAt (fun s => f (x s)) (inner ℝ (ξ t) (dx t)) t) := by
  rcases hreg with ⟨hdom, hLip, hsub, hEq, hξsq, hsub_ae⟩
  refine ⟨hdom, hLip, ?_, hsub, hEq, hξsq, ?_⟩
  · intro T hT
    exact (explicit_hessian_damping_chain_rule t₀ T hT f hconvex hlsc x dx ξ
      (hxAC T hT) (hdx T hT) (hdx_sq T hT) (hξsq T hT) (hsub_ae T hT)).1
  · intro T hT
    exact (explicit_hessian_damping_chain_rule t₀ T hT f hconvex hlsc x dx ξ
      (hxAC T hT) (hdx T hT) (hdx_sq T hT) (hξsq T hT) (hsub_ae T hT)).2

/-- For the zero potential and `α = 0`, `β = 1`, square-integrable forcing can
rule out Lipschitz continuity even on the interior interval `[2, 3]` with `t₀ = 1`. -/
private theorem local_square_integrable_forcing_obstructs_lipschitz :
    ∃ e : ℝ → ℝ, Measurable e ∧
      (∀ T, T ≠ 2 → ContinuousAt e T) ∧
      (∀ T, IntervalIntegrable e volume 1 T) ∧
      (∀ T, IntervalIntegrable (fun t => ‖e t‖ ^ 2) volume 1 T) ∧
      ¬ ∃ (x y dx ξ : ℝ → ℝ) (L : NNReal),
        LipschitzOnWith L x (Icc 2 3) ∧ ContinuousOn y (Icc 2 3) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 2 3), HasDerivAt x (dx t) t ∧
          ξ t ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
          dx t + (ξ t + e t) - x t + y t = 0 := by
  classical
  let e : ℝ → ℝ := (Ioi 2).indicator (fun t : ℝ => (t - 2) ^ (-(1 / 4) : ℝ))
  have hpow : ContinuousOn (fun t : ℝ => (t - 2) ^ (-(1 / 4) : ℝ)) (Ioi 2) :=
    ((continuous_id.sub continuous_const).continuousOn).rpow_const fun t ht =>
      Or.inl (ne_of_gt (sub_pos.mpr ht))
  refine ⟨e, hpow.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hs' : s ∉ Ioi (2 : ℝ) := not_lt_of_ge (show s < 2 from hs).le
      exact indicator_of_notMem hs' _
    · apply (hpow.continuousAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact indicator_of_mem hs _
  · intro T
    have hint := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 4))
      (a := 1 - 2) (b := T - 2) (by norm_num)).comp_sub_right 2
    rw [sub_add_cancel, sub_add_cancel, intervalIntegrable_iff] at hint
    exact intervalIntegrable_iff.mpr (hint.indicator measurableSet_Ioi)
  · intro T
    have hint := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2))
      (a := 1 - 2) (b := T - 2) (by norm_num)).comp_sub_right 2
    rw [sub_add_cancel, sub_add_cancel] at hint
    rw [intervalIntegrable_iff] at hint ⊢
    have heq : (fun t => ‖e t‖ ^ 2) =
        (Ioi 2).indicator (fun t : ℝ => (t - 2) ^ (-(1 / 2) : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ioi (2 : ℝ)
      · have hpos : 0 ≤ t - 2 := sub_nonneg.mpr (le_of_lt ht)
        simp only [e, indicator_of_mem ht, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hpos _)]
        rw [← Real.rpow_mul_natCast hpos]
        norm_num
      · simp [e, indicator_of_notMem ht]
    rw [heq]
    exact hint.indicator measurableSet_Ioi
  · rintro ⟨x, y, dx, ξ, L, hx, hy, hsol⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn.sub hy)
    let B : ℝ := (L : ℝ) + max M 0
    have hB : 0 ≤ B := add_nonneg L.coe_nonneg (le_max_right _ _)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo 2 3), e t ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsol] with t ht h
      obtain ⟨hderiv, hsub, heq⟩ := h
      have hξ := hsub (x t + ξ t)
      change ((inner ℝ (x t + ξ t - x t) (ξ t) : ℝ) : EReal) + (0 : EReal) ≤ 0 at hξ
      have hcancel : x t + ξ t - x t = ξ t := by ring
      rw [hcancel, add_zero, real_inner_self_eq_norm_sq] at hξ
      have hξzero : ξ t = 0 := by
        have hsq : ‖ξ t‖ ^ 2 ≤ 0 := EReal.coe_le_coe_iff.mp hξ
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ t)])
      have hdx : ‖dx t‖ ≤ (L : ℝ) := by
        rw [← hderiv.deriv]
        exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hx
      have hxy := hM t ⟨ht.1.le, ht.2.le⟩
      have hdx' : -(L : ℝ) ≤ dx t := by
        rw [Real.norm_eq_abs, abs_le] at hdx
        exact hdx.1
      have hxy' : x t - y t ≤ max M 0 := by
        rw [Real.norm_eq_abs, abs_le] at hxy
        exact hxy.2.trans (le_max_left _ _)
      rw [hξzero, zero_add] at heq
      dsimp [B]
      linarith
    let r : ℝ := (B + 1) ^ (-4 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
    let s : ℝ := 2 + min 1 r
    have hs : 2 < s := by dsimp [s]; linarith [lt_min zero_lt_one hr]
    have hsubset : Ioo 2 s ⊆ Ioo (2 : ℝ) 3 := by
      apply Ioo_subset_Ioo le_rfl
      dsimp [s]
      linarith [min_le_left (1 : ℝ) r]
    have hlarge : ∀ t ∈ Ioo 2 s, B < e t := by
      intro t ht
      have htr : t - 2 < r := by
        have ht' := ht.2
        dsimp [s] at ht'
        linarith [min_le_right (1 : ℝ) r]
      have h := Real.rpow_lt_rpow_of_neg (sub_pos.mpr ht.1) htr
        (by norm_num : (-(1 / 4) : ℝ) < 0)
      have hrpow : r ^ (-(1 / 4) : ℝ) = B + 1 := by
        dsimp [r]
        rw [← Real.rpow_mul (by linarith : 0 ≤ B + 1)]
        norm_num
      rw [hrpow] at h
      have ht' : t ∈ Ioi (2 : ℝ) := ht.1
      simp only [e, indicator_of_mem ht']
      linarith
    have hnull : volume.restrict (Ioo 2 3) (Ioo 2 s) = 0 :=
      measure_mono_null (fun t ht => not_le.mpr (hlarge t ht)) (ae_iff.mp hbound)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsubset,
      Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith

/-- A global strong solution of (4) with zero initial data and zero potential,
for `t₀ = 1`, `α = 0`, and `β = 1`, can fail to be Lipschitz on `[2, 3]`. -/
theorem explicit_hessian_damping_regularity :
    ∃ e x y dx dy : ℝ → ℝ,
      (∀ T > 1, MemLp e 2 (volume.restrict (Ioc 1 T))) ∧
      x 1 = 0 ∧ y 1 = 0 ∧
      (∀ T > 1, AbsolutelyContinuousOnInterval x 1 T) ∧
      (∀ T > 1, MemLp dx 2 (volume.restrict (Ioc 1 T))) ∧ ContDiff ℝ 1 y ∧
      (∀ t, HasDerivAt y (dy t) t ∧ dy t - x t + y t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 1), HasDerivAt x (dx t) t ∧
        (0 : ℝ) ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
        dx t + (0 + e t) - x t + y t = 0) ∧
      ∀ L : NNReal, ¬ LipschitzOnWith L x (Icc 2 3) := by
  obtain ⟨e, he_meas, he_cont, he_int, he_sq, hbad⟩ :=
    local_square_integrable_forcing_obstructs_lipschitz
  have he_L2 (T : ℝ) (hT : 1 < T) : MemLp e 2 (volume.restrict (Ioc 1 T)) :=
    (memLp_two_iff_integrable_sq_norm he_meas.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (he_sq T))
  let q (t : ℝ) := ∫ s in (1 : ℝ)..t, e s
  have hq : Continuous q := intervalIntegral.continuous_primitive (fun a b =>
    (he_int a).symm.trans (he_int b)) 1
  let y (t : ℝ) := ∫ s in (1 : ℝ)..t, -q s
  let x (t : ℝ) := y t - q t
  let dx (t : ℝ) := -q t - e t
  have hy (t : ℝ) : HasDerivAt y (-q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.neg.intervalIntegrable 1 t)
      hq.neg.aestronglyMeasurable.stronglyMeasurableAtFilter hq.neg.continuousAt
  have hx_equation : ∀ᵐ t, HasDerivAt x (dx t) t ∧
      (0 : ℝ) ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
      dx t + (0 + e t) - x t + y t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ (2 : ℝ) := by simp [ae_iff]
    filter_upwards [hne] with t ht
    have hqt : HasDerivAt q (e t) t :=
      intervalIntegral.integral_hasDerivAt_right (he_int t)
        he_meas.aestronglyMeasurable.stronglyMeasurableAtFilter (he_cont t ht)
    refine ⟨(hy t).sub hqt, ?_, ?_⟩
    · intro z
      change ((inner ℝ (z - x t) (0 : ℝ) : ℝ) : EReal) + (0 : EReal) ≤ 0
      simp
    · dsimp [dx, x]
      ring
  refine ⟨e, x, y, dx, fun t => -q t, he_L2, by simp [x, y, q], by simp [y],
    ?_, ?_, ?_, ?_, ae_restrict_of_ae hx_equation, ?_⟩
  · intro T _
    have hmem : (1 : ℝ) ∈ uIcc 1 T := left_mem_uIcc
    exact ((hq.neg.intervalIntegrable 1 T).absolutelyContinuousOnInterval_intervalIntegral
      hmem).sub ((he_int T).absolutelyContinuousOnInterval_intervalIntegral hmem)
  · intro T hT
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.neg.continuousOn : ContinuousOn (fun t => -q t) (Icc 1 T))
    have hq_L2 : MemLp (fun t => -q t) 2 (volume.restrict (Ioc 1 T)) := by
      apply MemLp.of_bound hq.neg.aestronglyMeasurable B
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hB t ⟨ht.1.le, ht.2⟩
    exact hq_L2.sub (he_L2 T hT)
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hy t).differentiableAt, (funext fun t => (hy t).deriv) ▸ hq.neg⟩
  · intro t
    refine ⟨hy t, ?_⟩
    dsimp [x]
    ring
  · intro L hL
    exact hbad ⟨x, y, dx, fun _ => 0, L, hL,
      fun t _ => (hy t).continuousAt.continuousWithinAt, ae_restrict_of_ae hx_equation⟩

end AttouchFadiliKungurtsevHessianDamping2023
