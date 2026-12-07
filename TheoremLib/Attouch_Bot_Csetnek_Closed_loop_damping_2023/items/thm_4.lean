import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_9

open ERealFunction
open Filter MeasureTheory Set
open scoped Interval

/-- A damping potential attains its minimum at the origin, hence has zero as a subgradient there. -/
theorem zero_mem_subdifferential_of_damping_potential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hφ : IsDampingPotential φ) :
    0 ∈ subdifferential (fun x => (φ x : EReal)) 0 := by
  rw [ERealFunction.mem_subdifferential_iff]
  intro y
  simpa only [inner_zero_right, sub_zero, EReal.coe_zero, zero_add, hφ.2.2.2.1] using
    EReal.coe_nonneg.mpr (hφ.2.2.1 y)

/-- The supplied wave equation is the corresponding product differential inclusion. -/
theorem damped_wave_product_inclusion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x v a : ℝ → H) (φ : H → ℝ) (A : H →L[ℝ] H)
    (hflow : ∀ t, 0 ≤ t →
      HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
      ∃ w ∈ subdifferential (fun x => (φ x : EReal)) (v t), a t + w + A (x t) = 0) :
    ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (x s, v s)) (v t, a t) t ∧
      ∃ w ∈ subdifferential (fun u => (φ u : EReal)) (v t),
        -(v t, a t) = (0, w) + (-v t, A (x t)) := by
  intro t ht
  rcases hflow t ht with ⟨hx, hv, w, hw, heq⟩
  refine ⟨hx.prodMk hv, w, hw, ?_⟩
  apply Prod.ext
  · simp
  · change -a t = w + A (x t)
    rw [neg_eq_iff_add_eq_zero]
    simpa only [add_assoc] using heq

private theorem damping_subgradient_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hφ : IsDampingPotential φ) (R : ℝ) :
    ∃ M ≥ 0, ∀ u, ‖u‖ ≤ R → ∀ w ∈ subdifferential φ u, ‖w‖ ≤ M := by
  obtain ⟨M, hM⟩ := hφ.2.2.2.2 (max 0 R + 1) (by positivity)
  refine ⟨max 0 M, le_max_left _ _, fun u hu w hw ↦ ?_⟩
  by_cases hw₀ : w = 0
  · simp [hw₀]
  let y := u + ‖w‖⁻¹ • w
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  have hy : ‖y‖ ≤ max 0 R + 1 := by
    calc
      ‖y‖ ≤ ‖u‖ + ‖‖w‖⁻¹ • w‖ := norm_add_le _ _
      _ = ‖u‖ + 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ hn]
      _ ≤ _ := add_le_add (hu.trans (le_max_right _ _)) le_rfl
  obtain ⟨m, hm, _, hmb⟩ := hM y hy
  have hmono := isMonotone_subdifferential (fun x ↦ (φ x : EReal))
    ⟨by simp, ⟨0, by simp⟩⟩ m hm w hw
  rw [show y - u = ‖w‖⁻¹ • w by dsimp [y]; abel, real_inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  have hinner : ‖w‖ ^ 2 ≤ inner ℝ m w :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hmono (inv_pos.mpr (norm_pos_iff.mpr hw₀)))
  have hle : ‖w‖ ≤ ‖m‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw₀)
    simpa only [pow_two] using hinner.trans (real_inner_le_norm m w)
  exact hle.trans (hmb.trans (le_max_right _ _))

private theorem damped_wave_gammaZero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {φ : H → ℝ} (hc : Continuous φ)
    (hv : ConvexOn ℝ Set.univ φ) : φ.toEReal ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨(continuous_coe_real_ereal.comp hc).lowerSemicontinuous, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.effectiveDomain_toEReal]
    exact Set.univ_nonempty
  · rw [Function.effectiveDomain_toEReal]
  · intro x _ y _ a ha₀ ha₁
    have h : φ (a • x + (1 - a) • y) ≤ a * φ x + (1 - a) * φ y := by
      simpa [smul_eq_mul] using hv.2 (Set.mem_univ x) (Set.mem_univ y) ha₀.le
        (sub_nonneg.mpr ha₁.le) (show a + (1 - a) = 1 by ring)
    have he : ((φ (a • x + (1 - a) • y) : ℝ) : EReal) ≤
        ((a * φ x + (1 - a) * φ y : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h
    simpa [Function.toEReal_apply, EReal.coe_mul, EReal.coe_add] using he

private def DampedWaveProduct (H : Type*) := H × H

private instance {H : Type*} [AddCommGroup H] : AddCommGroup (DampedWaveProduct H) :=
  inferInstanceAs (AddCommGroup (H × H))

private instance {H : Type*} [AddCommGroup H] [Module ℝ H] :
    Module ℝ (DampedWaveProduct H) :=
  inferInstanceAs (Module ℝ (H × H))

@[reducible] private def dampedWaveInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ y, α * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (hsym : ∀ u w, inner ℝ (A u) w = inner ℝ u (A w)) :
    InnerProductSpace.Core ℝ (DampedWaveProduct H) where
  inner p q := inner ℝ (A p.1) q.1 + inner ℝ p.2 q.2
  conj_inner_symm p q := by
    change inner ℝ (A q.1) p.1 + inner ℝ q.2 p.2 = _
    rw [hsym q.1 p.1, real_inner_comm q.1, real_inner_comm q.2]
  re_inner_nonneg p := by
    change 0 ≤ inner ℝ (A p.1) p.1 + inner ℝ p.2 p.2
    exact add_nonneg ((mul_nonneg hα.le (sq_nonneg _)).trans (hcoer _)) real_inner_self_nonneg
  add_left p q r := by
    change inner ℝ (A (p.1 + q.1)) r.1 + inner ℝ (p.2 + q.2) r.2 = _
    rw [map_add, inner_add_left, inner_add_left]
    abel
  smul_left p q r := by
    change inner ℝ (A (r • p.1)) q.1 + inner ℝ (r • p.2) q.2 =
      r * (inner ℝ (A p.1) q.1 + inner ℝ p.2 q.2)
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, mul_add]
  definite p hp := by
    change inner ℝ (A p.1) p.1 + inner ℝ p.2 p.2 = 0 at hp
    have h₁ := hcoer p.1
    have h₂ := real_inner_self_nonneg (x := p.2)
    have h₃ : 0 ≤ α * ‖p.1‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
    have h₄ : ‖p.1‖ = 0 := by
      by_contra hn
      have hpos := mul_pos hα (sq_pos_of_ne_zero hn)
      linarith
    have h₅ : inner ℝ p.2 p.2 = 0 := by linarith
    exact Prod.ext (norm_eq_zero.mp h₄) (inner_self_eq_zero.mp h₅)

/-- Weak ergodic convergence of the damped linear wave system. -/
theorem damped_wave_ergodic_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x v a : ℝ → H) (φ : H → ℝ) (A : H →L[ℝ] H) {α : ℝ}
    (hφ : IsDampingPotential φ)
    (hAcoercive : 0 < α ∧ ∀ y, α * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (hAselfadjoint : ∀ u w, inner ℝ (A u) w = inner ℝ u (A w))
    (hflow : ∀ t, 0 ≤ t →
      HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
      ∃ w ∈ subdifferential (fun x => (φ x : EReal)) (v t), a t + w + A (x t) = 0) : ∃ xLimit,
    (∀ y, Filter.Tendsto (fun t ↦ inner ℝ ((t⁻¹) • ∫ s in Set.Icc 0 t, x s) y) Filter.atTop (nhds (inner ℝ xLimit y))) ∧
    0 ∈ {w + A xLimit | w ∈ subdifferential (fun x => (φ x : EReal)) 0} := by
  have hzero : 0 ∈ subdifferential (fun u => (φ u : EReal)) 0 :=
    zero_mem_subdifferential_of_damping_potential hφ
  let P := DampedWaveProduct H
  letI core : InnerProductSpace.Core ℝ P :=
    dampedWaveInner A hAcoercive.1 hAcoercive.2 hAselfadjoint
  letI : NormedAddCommGroup P := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ P := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ P)
  have hnorm (p : P) : ‖p‖ ^ 2 = inner ℝ (A p.1) p.1 + ‖p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (A p.1) p.1 + inner ℝ p.2 p.2 = _
    rw [real_inner_self_eq_norm_sq]
  let e₀ : P ≃ₗ[ℝ] H × H := LinearEquiv.refl ℝ (H × H)
  have he₀ (p : P) : e₀ p = (p.1, p.2) := rfl
  have hi₀ (q : H × H) : e₀.symm q = q := rfl
  have hlo (p : P) : ‖e₀ p‖ ≤ max (Real.sqrt α)⁻¹ 1 * ‖p‖ := by
    have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hAcoercive.1
    have h₁ : (Real.sqrt α * ‖p.1‖) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hAcoercive.1.le, hnorm]
      linarith [hAcoercive.2 p.1, sq_nonneg ‖p.2‖]
    have h₂ : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [hnorm]
      linarith [(mul_nonneg hAcoercive.1.le (sq_nonneg ‖p.1‖)).trans (hAcoercive.2 p.1)]
    have h₁' : ‖p.1‖ ≤ (Real.sqrt α)⁻¹ * ‖p‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h₁)
    have h₂' : ‖p.2‖ ≤ ‖p‖ :=
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h₂)
    rw [he₀, Prod.norm_def, max_le_iff, max_mul_of_nonneg _ _ (norm_nonneg p), one_mul]
    exact ⟨h₁'.trans (le_max_left _ _), h₂'.trans (le_max_right _ _)⟩
  have hhi (q : H × H) : ‖e₀.symm q‖ ≤ Real.sqrt (‖A‖ + 1) * ‖q‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    simp only [← pow_two]
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    change inner ℝ (A q.1) q.1 + ‖q.2‖ ^ 2 ≤ _
    have hq₁ : ‖q.1‖ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hq₂ : ‖q.2‖ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hq₁' : ‖q.1‖ ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q.1]
    have hq₂' : ‖q.2‖ ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q.2]
    have hAq : inner ℝ (A q.1) q.1 ≤ ‖A‖ * ‖q.1‖ ^ 2 := calc
      _ ≤ ‖A q.1‖ * ‖q.1‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖q.1‖) * ‖q.1‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
    calc
      _ ≤ ‖A‖ * ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := add_le_add hAq le_rfl
      _ ≤ ‖A‖ * ‖q‖ ^ 2 + ‖q‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁' (norm_nonneg A)) hq₂'
      _ = _ := by ring
  let e : P ≃L[ℝ] H × H :=
    { toLinearEquiv := e₀
      continuous_toFun := (e₀.toLinearMap.mkContinuous _ hlo).continuous
      continuous_invFun := (e₀.symm.toLinearMap.mkContinuous _ hhi).continuous }
  letI : CompleteSpace P :=
    ((e.antilipschitz.isUniformEmbedding e.lipschitz.uniformContinuous).completeSpace_congr
      e.surjective).mpr inferInstance
  let fst := (ContinuousLinearMap.fst ℝ H H).comp e.toContinuousLinearMap
  let snd := (ContinuousLinearMap.snd ℝ H H).comp e.toContinuousLinearMap
  let B : P →L[ℝ] P := e.symm.toContinuousLinearMap.comp
    ((-snd).prod (A.comp fst))
  have hB (p : P) : B p = e.symm (-snd p, A (fst p)) := rfl
  have hsnd (p : H × H) : snd (e.symm p) = p.2 := by simp [snd]
  have hfst (p : H × H) : fst (e.symm p) = p.1 := by simp [fst]
  have hinner (p q : P) : inner ℝ p q =
      inner ℝ (A (fst p)) (fst q) + inner ℝ (snd p) (snd q) := rfl
  have hskew (p : P) : inner ℝ (B p) p = 0 := by
    rw [hinner, hB, hfst, hsnd, A.map_neg, inner_neg_left, hAselfadjoint, real_inner_comm (snd p)]
    ring
  let Φ : P → ℝ := φ ∘ snd
  have hΦ : Φ.toEReal ∈ Γ₀(P) :=
    damped_wave_gammaZero (hφ.1.comp snd.continuous)
      (by simpa [Φ] using hφ.2.1.comp_linearMap snd.toLinearMap)
  let M : SetValuedOperator P P := fun p ↦
    {b | ∃ w ∈ subdifferential Φ.toEReal p, b = w + B p}
  have hM : M.IsMaximalMonotone := subdifferential_add_skew_isMaximalMonotone _ hΦ B hskew
  have hsub (p : P) (w : H) : w ∈ subdifferential φ (snd p) →
      e.symm (0, w) ∈ subdifferential Φ.toEReal p := by
    intro hw
    rw [mem_subdifferential_iff] at hw ⊢
    intro q
    have hh : inner ℝ (q - p) (e.symm (0, w)) = inner ℝ (snd q - snd p) w := by
      rw [hinner, hfst, hsnd, inner_zero_right, zero_add, map_sub]
    simpa only [hh, Function.toEReal_apply, Φ, Function.comp_apply] using hw (snd q)
  have hz₀ : 0 ∈ M 0 := by
    have h := hsub 0 0 (by simpa only [map_zero] using hzero)
    rw [show ((0, 0) : H × H) = 0 from rfl, map_zero] at h
    exact ⟨0, h, by simp⟩
  let z : ℝ → P := fun t ↦ e.symm (x t, v t)
  let dz : ℝ → P := fun t ↦ e.symm (v t, a t)
  have hz (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (dz t) t := by
    obtain ⟨hx, hv, -⟩ := hflow t ht
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hv)
  have hAC (T : ℝ) (hT : 0 < T) : AbsolutelyContinuousOnInterval z 0 T := by
    have hxcont : ContinuousOn x (Icc 0 T) := fun t ht ↦
      (hflow t ht.1).1.continuousAt.continuousWithinAt
    have hvcont : ContinuousOn v (Icc 0 T) := fun t ht ↦
      (hflow t ht.1).2.1.continuousAt.continuousWithinAt
    obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (A.continuous.comp_continuousOn hxcont)
    obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hvcont
    obtain ⟨W, hW₀, hW⟩ := damping_subgradient_bound hφ V
    let K : NNReal := Real.toNNReal (‖e.symm.toContinuousLinearMap‖ *
      max V (W + X))
    have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖dz t‖ ≤ K := by
      obtain ⟨-, -, w, hw, heq⟩ := hflow t ht.1
      have ha : a t = -(w + A (x t)) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa only [add_assoc] using heq
      have hba : ‖a t‖ ≤ W + X := by
        rw [ha, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add (hW _ (hV _ ht) _ hw) (hX _ ht))
      calc
        ‖dz t‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(v t, a t)‖ :=
          e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * max V (W + X) := by
          rw [Prod.norm_def]
          exact mul_le_mul_of_nonneg_left (max_le_max (hV _ ht) hba)
            (norm_nonneg e.symm.toContinuousLinearMap)
        _ ≤ K := Real.le_coe_toNNReal _
    have hlip : LipschitzOnWith K z (Icc 0 T) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      rw [dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hz r hr.1).hasDerivWithinAt) hbound (convex_Icc 0 T) ht hs
    rw [← uIcc_of_le hT.le] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hflow' : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ b ∈ M (z t), HasDerivAt z (-b) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨-, -, w, hw, heq⟩ := hflow t ht.le
    have hshape : -dz t = e.symm (0, w) + B (z t) := by
      apply e.injective
      rw [map_neg, map_add, hB]
      simp only [z, dz, e.apply_symm_apply, hfst, hsnd]
      apply Prod.ext
      · simp
      · change -a t = w + A (x t)
        rw [neg_eq_iff_add_eq_zero]
        simpa only [add_assoc] using heq
    exact ⟨-dz t, ⟨e.symm (0, w), hsub (z t) w (by simpa [z, hsnd] using hw), hshape⟩,
      by rw [neg_neg]; exact hz t ht.le⟩
  obtain ⟨p, hp, hlim⟩ := maximal_monotone_orbit_ergodic_converges M hM z hAC hflow' ⟨0, hz₀⟩
  let xLimit := fst p
  refine ⟨xLimit, ?_, ?_⟩
  · intro y
    let l := (innerSL ℝ y).comp fst
    let pTest := (InnerProductSpace.toDual ℝ P).symm l
    have h := hlim pTest
    have htest (q : P) : inner ℝ q pTest = inner ℝ (fst q) y := by
      have he := (InnerProductSpace.toDual ℝ P).apply_symm_apply l
      have he' : inner ℝ pTest q = inner ℝ y (fst q) :=
        congrArg (fun L : P →L[ℝ] ℝ ↦ L q) he
      calc
        inner ℝ q pTest = inner ℝ pTest q := real_inner_comm _ _
        _ = inner ℝ y (fst q) := he'
        _ = inner ℝ (fst q) y := real_inner_comm _ _
    simp only [htest, xLimit] at h ⊢
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hL (s : ℝ) : fst (z s) = x s := hfst _
    have hcont : ContinuousOn z (Icc 0 t) := fun s hs ↦
      (hz s hs.1).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable z volume 0 t := hcont.intervalIntegrable_of_Icc ht
    change inner ℝ (fst (t⁻¹ • ∫ s in 0..t, z s)) y = _
    rw [map_smul, ← fst.intervalIntegral_comp_comm hi]
    simp_rw [hL]
    rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
  · obtain ⟨w, hw, heq⟩ := hp
    have hfstw : fst w = 0 := by
      have hh := (mem_subdifferential_iff _ _ _).1 hw (p + e.symm (fst w, 0))
      change (inner ℝ (p + e.symm (fst w, 0) - p) w : EReal) +
        (φ (snd p) : EReal) ≤ (φ (snd (p + e.symm (fst w, 0))) : EReal) at hh
      rw [show p + e.symm (fst w, 0) - p = e.symm (fst w, 0) by abel,
        hinner, hfst, hsnd, inner_zero_left, add_zero,
        map_add, hsnd, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
      have hle : α * ‖fst w‖ ^ 2 ≤ 0 := (hAcoercive.2 _).trans (by linarith)
      by_contra hn
      exact (not_lt_of_ge hle) (mul_pos hAcoercive.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))
    have hsndp : snd p = 0 := by
      have he := congrArg fst heq
      simp only [map_zero, map_add, hB, hfst, hfstw, zero_add] at he
      exact neg_eq_zero.mp he.symm
    have hsw : snd w ∈ subdifferential φ (0 : H) := by
      rw [mem_subdifferential_iff]
      intro u
      have hh := (mem_subdifferential_iff _ _ _).1 hw (e.symm (fst p, u))
      change (inner ℝ (e.symm (fst p, u) - p) w : EReal) + (φ (snd p) : EReal) ≤
        (φ (snd (e.symm (fst p, u))) : EReal) at hh
      simpa [hinner, map_sub, hfst, hsnd, hsndp] using hh
    refine ⟨snd w, hsw, ?_⟩
    have he := congrArg snd heq
    simp only [map_zero, map_add, hB, hsnd] at he
    exact he.symm

/-- The two special cases for the equilibrium selected by weak ergodic convergence. -/
theorem damped_wave_ergodic_convergence_with_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x v a : ℝ → H) (φ : H → ℝ)
    (A : H →L[ℝ] H) {α : ℝ} (hφ : IsDampingPotential φ)
    (hAcoercive : 0 < α ∧ ∀ y, α * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (hAselfadjoint : ∀ u w, inner ℝ (A u) w = inner ℝ u (A w))
    (hflow : ∀ t, 0 ≤ t →
      HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
      ∃ w ∈ subdifferential (fun u => (φ u : EReal)) (v t), a t + w + A (x t) = 0) :
    ∃ xLimit,
      (∀ y, Tendsto (fun t ↦ inner ℝ (t⁻¹ • ∫ s in Icc 0 t, x s) y)
        atTop (nhds (inner ℝ xLimit y))) ∧
      (0 ∈ {w + A xLimit | w ∈ subdifferential (fun u => (φ u : EReal)) 0}) ∧
      (DifferentiableAt ℝ φ 0 → A xLimit = 0 ∧ xLimit = 0) ∧
      (∀ r : ℝ, 0 ≤ r → (∀ u, φ u = r * ‖u‖) → ‖A xLimit‖ ≤ r) := by
  obtain ⟨xLimit, hlim, heq⟩ :=
    damped_wave_ergodic_convergence x v a φ A hφ hAcoercive hAselfadjoint hflow
  obtain ⟨w, hw, hwA⟩ := heq
  have hzero : w + A xLimit = 0 := hwA
  have hsupp (u : H) : inner ℝ u w + φ 0 ≤ φ u := by
    have h := (mem_subdifferential_iff _ _ _).mp hw u
    change (inner ℝ (u - 0) w : EReal) + (φ 0 : EReal) ≤ (φ u : EReal) at h
    rwa [sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  refine ⟨xLimit, hlim, ⟨w, hw, hwA⟩, ?_, ?_⟩
  · intro hd
    have hmin : IsLocalMin φ 0 := Eventually.of_forall fun u ↦ by
      rw [hφ.2.2.2.1]
      exact hφ.2.2.1 u
    have htilt : IsLocalMin (fun u ↦ φ u - innerSL ℝ w u) 0 := Eventually.of_forall fun u ↦ by
      have h := hsupp u
      change φ 0 - inner ℝ w (0 : H) ≤ φ u - inner ℝ w u
      rw [inner_zero_right, sub_zero, ← real_inner_comm w u]
      linarith only [h]
    have hg := hmin.hasFDerivAt_eq_zero hd.hasFDerivAt
    have hgw := htilt.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (innerSL ℝ w).hasFDerivAt)
    rw [hg, zero_sub, neg_eq_zero] at hgw
    have hw0 : w = 0 := by
      have hww : inner ℝ w w = 0 := congrArg (fun L : H →L[ℝ] ℝ ↦ L w) hgw
      exact inner_self_eq_zero.mp hww
    have hAx : A xLimit = 0 := by simpa [hw0] using hzero
    refine ⟨hAx, ?_⟩
    by_contra hx
    have h := hAcoercive.2 xLimit
    rw [hAx, inner_zero_left] at h
    exact (not_lt_of_ge h) (mul_pos hAcoercive.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)))
  · intro r hr₀ hr
    have hA : A xLimit = -w := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hzero
    rw [hA, norm_neg]
    by_cases hw0 : w = 0
    · simpa [hw0] using hr₀
    · have h := hsupp w
      rw [hφ.2.2.2.1, add_zero, real_inner_self_eq_norm_sq, hr, pow_two] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hw0)
