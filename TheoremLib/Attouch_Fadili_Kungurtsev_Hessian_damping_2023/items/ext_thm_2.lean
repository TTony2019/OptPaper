import Mathlib
import Foundation.Convex.Subdifferential

namespace AttouchFadiliKungurtsevHessianDamping2023

open Filter
open ERealFunction
open MeasureTheory
open scoped Topology
open scoped InnerProductSpace

private theorem ereal_convex_finite_locally_bddAbove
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
  have hnhds : C N ∈ nhds c := mem_interior_iff_mem_nhds.mp hc
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hε_subset⟩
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

private theorem convex_finite_lsc_locallyLipschitz
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (hconvex : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) :
    LocallyLipschitz φ := by
  have hupper : ∀ z : H, (𝓝 z).IsBoundedUnder (· ≤ ·) φ := by
    intro z
    rcases ereal_convex_finite_locally_bddAbove (fun y ↦ (φ y : EReal))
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

private theorem absolutelyContinuousOnInterval_comp_of_lipschitzOn_image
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

theorem brezis_convex_subdifferential_chain_rule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ T : ℝ) (hT : t₀ < T) (f : H → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f) (x dx ξ : ℝ → H)
    (hxAC : AbsolutelyContinuousOnInterval x t₀ T)
    (hdx : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)), HasDerivAt x (dx t) t)
    (hdx_sq : IntervalIntegrable (fun t => ‖dx t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hξ_sq : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hsubdiff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)), ξ t ∈ subdifferential f (x t)) :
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
    (convex_finite_lsc_locallyLipschitz f hconvex hlsc).locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact hcompact
  have hfxAC : AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) t₀ T := by
    apply absolutelyContinuousOnInterval_comp_of_lipschitzOn_image hxAC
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
    have h_event : ∀ᶠ h in 𝓝[>] (0 : ℝ),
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
      simpa [real_inner_smul_right, div_eq_inv_mul] using
        (div_le_div_iff_of_pos_right hh).2 hinc
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.inner ht_x.tendsto_slope_zero_right)
      htf.tendsto_slope_zero_right h_event
  have hleft : deriv (fun s ↦ f (x s)) t ≤ inner ℝ (ξ t) (dx t) := by
    have h_event : ∀ᶠ h in 𝓝[<] (0 : ℝ),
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
      simpa [real_inner_smul_right, div_eq_inv_mul] using
        (div_le_div_right_of_neg hh).2 hinc
    exact le_of_tendsto_of_tendsto htf.tendsto_slope_zero_left
      (tendsto_const_nhds.inner ht_x.tendsto_slope_zero_left) h_event
  rw [show deriv (fun s ↦ f (x s)) t = inner ℝ (ξ t) (dx t) from
    le_antisymm hleft hright] at htf
  exact htf

end AttouchFadiliKungurtsevHessianDamping2023
