import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import Foundation.Convex.ProximalOperator
import Foundation.Differentiation.MoreauGradient

open ERealFunction
open scoped InnerProductSpace

/-! The scaled proximal points are supplied canonically by Foundation: for a positive index
`λ`, the set `{p | ∀ y, F p + (2λ)⁻¹ ‖x - p‖² ≤ F y + (2λ)⁻¹ ‖x - y‖²}` of Definition 2 is
`proximalPoints (⟨λ, hλ⟩ • properIoi F hproper)`, and the Moreau envelope of Definition 3 is
`{}^[⟨λ, hλ⟩] F`. The monotonicity of the subdifferential (`0 ≤ ⟪u - v, x - y⟫` for
`u ∈ ∂F x`, `v ∈ ∂F y`) is supplied canonically by Foundation as
`isMonotone_subdifferential`. All statements below use those definitions directly. -/

/-- A nonexpansive residual yields the expected Lipschitz bound after positive scaling. -/
theorem residual_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (hlam : 0 < lam) (prox : H → H)
    (hfirm : ∀ x y, ‖(x - prox x) - (y - prox y)‖ ≤ ‖x - y‖) :
    LipschitzWith ⟨lam⁻¹, by positivity⟩ (fun x => lam⁻¹ • (x - prox x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  change ‖lam⁻¹ • (x - prox x) - lam⁻¹ • (y - prox y)‖ ≤ lam⁻¹ * ‖x - y‖
  calc
    ‖lam⁻¹ • (x - prox x) - lam⁻¹ • (y - prox y)‖ =
        lam⁻¹ * ‖(x - prox x) - (y - prox y)‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlam.le)]
    _ ≤ lam⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (hfirm x y) (inv_nonneg.mpr hlam.le)

/-- The direct-method core of the Moreau--Yosida construction. -/
private theorem moreau_yosida_core {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → EReal) (lam : ℝ)
    (hlam : 0 < lam) (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) :
    ∃ prox : H → H,
      (∀ x, prox x ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x) ∧
      (∀ x, lam⁻¹ • (x - prox x) ∈ subdifferential F (prox x)) ∧
      (∀ x p, p ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x → p = prox x) ∧
      (∀ x y, ‖prox x - prox y‖ ≤ ‖x - y‖) ∧
      (∀ x y, ‖(x - prox x) - (y - prox y)‖ ≤ ‖x - y‖) ∧
      (∀ x, ({}^[⟨lam, hlam⟩] F) x = F (prox x) + ((2 * lam)⁻¹ * ‖x - prox x‖ ^ 2 : ℝ)) ∧
      (∀ x, HasGradientAt (fun z => (({}^[⟨lam, hlam⟩] F) z).toReal)
        (lam⁻¹ • (x - prox x)) x) := by
  let f := properIoi F hproper
  let γ : PosReal := ⟨lam, hlam⟩
  have hFconv : IsConvex F := isConvex_of_convex_epigraph hproper hconvex
  have hf : f ∈ Γ₀(H) := by
    rw [mem_gammaZero_iff]
    obtain ⟨z, hz⟩ := hproper.2
    refine ⟨hlsc, ⟨z, mem_effectiveDomain_iff.mpr ((mem_dom_iff F z).mp hz)⟩, subset_rfl, ?_⟩
    intro x hx y hy a ha ha'
    exact hFconv ha.le ha'.le
  have hscaled := smul_mem_gammaZero f hf γ
  let prox := scaledProximityOperator f hf γ
  have huniq := hasUniqueProxPoint_of_mem_gammaZero hscaled
  have hprox (x : H) : prox x ∈ proximalPoints (γ • f) x :=
    proximityOperator_isProxPoint (f := γ • f) huniq x
  have hsub (x : H) : lam⁻¹ • (x - prox x) ∈ subdifferential F (prox x) :=
    scaledProximityOperator_residual_mem hf γ x
  have hnonexpansive (T : H → H) (hT : FirmlyNonexpansive T) (x y : H) :
      ‖T x - T y‖ ≤ ‖x - y‖ := by
    have ha := firmlyNonexpansive_iff_norm_sq_le_inner.mp hT x y
    have hb := real_inner_le_norm (T x - T y) (x - y)
    by_contra! hn
    have hc := mul_lt_mul_of_pos_left hn (lt_of_le_of_lt (norm_nonneg _) hn)
    rw [← pow_two] at hc
    exact ((ha.trans hb).not_gt) hc
  have hpf : FirmlyNonexpansive prox :=
    proximityOperator_firmlyNonexpansive_of_mem_gammaZero hscaled
  have hrf : FirmlyNonexpansive (fun x => x - prox x) :=
    id_sub_proximityOperator_firmlyNonexpansive_of_mem_gammaZero hscaled
  refine ⟨prox, hprox, hsub, ?_, hnonexpansive prox hpf,
    hnonexpansive (fun x => x - prox x) hrf, ?_, ?_⟩
  · intro x p hp
    exact eq_proximityOperator_of_isProxPoint (γ • f) huniq hp
  · intro x
    have h := moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero f γ hf x
    change ({}^[γ] F) x = F (prox x) + ((2 * lam)⁻¹ * ‖x - prox x‖ ^ 2 : ℝ)
    exact h.trans (by rw [div_eq_mul_inv, mul_comm])
  · intro x
    exact moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero f γ hf x

/-- The standard proximal mapping and Moreau-envelope facts. -/
theorem proximal_mapping_moreau_facts {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → EReal) (lam : ℝ) (hlam : 0 < lam)
    (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) :
    (∀ x, ∃! p, p ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x ∧
      0 ∈ (fun u => lam • u + p - x) '' subdifferential F p) ∧
    (∀ x y p q, p ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x →
      q ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) y → ‖p - q‖ ≤ ‖x - y‖) ∧
    ∃ prox : H → H, ∃ envelope : H → EReal,
      (∀ x, prox x ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x ∧
        0 ∈ (fun u => lam • u + prox x - x) '' subdifferential F (prox x)) ∧
      (∀ x, envelope x = ({}^[⟨lam, hlam⟩] F) x) ∧
      (∀ x, HasGradientAt (fun z => (envelope z).toReal) (lam⁻¹ • (x - prox x)) x) ∧
      LipschitzWith ⟨lam⁻¹, by positivity⟩ (fun x => lam⁻¹ • (x - prox x)) := by
  rcases moreau_yosida_core F lam hlam hproper hconvex hlsc with
    ⟨prox, hprox, hsub, hunique, hprox_nonexpansive, hfirm, hinf, hgrad⟩
  have hstationary : ∀ x, 0 ∈
      (fun u => lam • u + prox x - x) '' subdifferential F (prox x) := by
    intro x
    refine ⟨lam⁻¹ • (x - prox x), hsub x, ?_⟩
    change lam • (lam⁻¹ • (x - prox x)) + prox x - x = 0
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    abel
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨prox x, ⟨hprox x, hstationary x⟩, ?_⟩
    intro p hp
    exact hunique x p hp.1
  · intro x y p q hp hq
    rw [hunique x p hp, hunique y q hq]
    exact hprox_nonexpansive x y
  · let envelope : H → EReal := fun x => ({}^[⟨lam, hlam⟩] F) x
    refine ⟨prox, envelope, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨hprox x, hstationary x⟩
    · intro x
      rfl
    · intro x
      simpa [envelope] using hgrad x
    · exact residual_lipschitz lam hlam prox hfirm
