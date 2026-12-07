import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_3
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_5
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_3

open ERealFunction
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem rem2_objective_gamma (F : H → EReal) (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) : properIoi F hproper ∈ Γ₀(H) := by
  have hFconv := isConvex_of_convex_epigraph hproper hconvex
  rw [mem_gammaZero_iff]
  obtain ⟨z, hz⟩ := hproper.2
  refine ⟨hlsc, ⟨z, mem_effectiveDomain_iff.mpr ((mem_dom_iff F z).mp hz)⟩, subset_rfl, ?_⟩
  intro x hx y hy a ha ha'
  exact hFconv ha.le ha'.le

private theorem rem2_friction_gamma [CompleteSpace H] (phi : H → ℝ) (hDF : HasDryFriction phi) :
    phi.toEReal ∈ Γ₀(H) := by
  apply rem2_objective_gamma (fun z => (phi z : EReal)) (isProper_coe_real phi)
  · intro p hp q hq a b ha hb hab
    change (phi (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    have hp' : phi p.1 ≤ p.2 := by exact_mod_cast hp
    have hq' : phi q.1 ≤ q.2 := by exact_mod_cast hq
    exact_mod_cast (hDF.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb))
  · exact (continuous_coe_real_ereal.comp hDF.continuous).lowerSemicontinuous

/-- The proximal images of an IPP-DF trajectory have finite length and a stationary limit. -/
theorem proximal_images_have_finite_length [CompleteSpace H]
    (x : ℕ → H) (r h gamma lam : ℝ) (phi : H → ℝ) (F : H → EReal)
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r)
    (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) (hlower : ∃ c : ℝ, ∀ z, (c : EReal) ≤ F z)
    (hh : 0 < h) (hgamma : 0 < gamma) (hlam : 0 < lam) (hstep : h ≤ 2 * gamma * lam) :
    let lambda : PosReal := ⟨lam, hlam⟩
    let Fproper := properIoi F hproper
    let proxF := Prox[lambda, Fproper, rem2_objective_gamma F hproper hconvex hlsc]
    let grad := fun z => lam⁻¹ • (z - proxF z)
    let tau : PosReal := ⟨h / (1 + h * gamma), div_pos hh (by positivity)⟩
    let p := proxF ∘ x
    (∀ k : ℕ, 1 ≤ k → x (k + 1) = x k +
      h • Prox[tau, phi.toEReal, rem2_friction_gamma phi hDF.toHasDryFriction]
        ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - (tau : ℝ) • grad (x k))) →
    Summable (fun k => ‖p (k + 1) - p k‖) ∧
    (∑' k, ‖p (k + 1) - p k‖) ≤ (∑' k, ‖x (k + 1) - x k‖) ∧
    Summable (fun k => ‖x (k + 1) - x k‖) ∧
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      Filter.Tendsto p Filter.atTop (nhds (proxF xInf)) ∧
      (0 : H) ∈ subdifferential F (proxF xInf) + subdifferential (fun z => (phi z : EReal)) 0 := by
  intro lambda Fproper proxF grad tau p hupdate
  obtain ⟨hs, _, xInf, hx, _, hfriction, _, _⟩ :=
    ipp_df_converges x r h gamma lam phi F hDF hr hproper hconvex hlsc hlower
      hh hgamma hlam hstep hupdate
  have hfF := rem2_objective_gamma F hproper hconvex hlsc
  have hprox (z : H) : proxF z ∈ proximalPoints (lambda • Fproper) z :=
    proximityOperator_isProxPoint _ (hasUniqueProxPoint_of_mem_gammaZero
      (smul_mem_gammaZero Fproper hfF lambda)) z
  have hnonexpansive := (proximal_mapping_moreau_facts F lam hlam hproper hconvex hlsc).2.1
  have hprox_nonexpansive (z w : H) : ‖proxF z - proxF w‖ ≤ ‖z - w‖ :=
    hnonexpansive z w (proxF z) (proxF w) (hprox z) (hprox w)
  have hp_step : ∀ k, ‖p (k + 1) - p k‖ ≤ ‖x (k + 1) - x k‖ := by
    intro k
    exact hprox_nonexpansive (x (k + 1)) (x k)
  have hs_p : Summable (fun k => ‖p (k + 1) - p k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hp_step hs
  have hprox_lip : LipschitzWith (1 : NNReal) proxF := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hprox_nonexpansive z w
  have hp_lim : Filter.Tendsto p Filter.atTop (nhds (proxF xInf)) :=
    (hprox_lip.continuous.tendsto xInf).comp hx
  have hmoreau : grad xInf ∈ subdifferential F (proxF xInf) :=
    scaledProximityOperator_residual_mem hfF lambda xInf
  have hfriction' : -grad xInf ∈ subdifferential (fun z => (phi z : EReal)) 0 := hfriction
  refine ⟨hs_p, hs_p.tsum_le_tsum hp_step hs, hs, xInf, hx, hp_lim, ?_⟩
  simpa only [add_neg_cancel] using Set.add_mem_add hmoreau hfriction'
