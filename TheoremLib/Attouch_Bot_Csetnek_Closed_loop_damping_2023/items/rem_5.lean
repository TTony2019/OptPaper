import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_5

/-- The field comparison in (57), given the preceding squared-gradient bound. -/
theorem nonlinear_damping_phase_field_comparison {N : ℕ}
    (f φ : EuclideanSpace ℝ (Fin N) → ℝ) (lam γ δ ε C₁ : ℝ)
    (_hf : ContDiff ℝ 2 f) (_hφ : IsDampingPotential φ) (_hdφ : Differentiable ℝ φ)
    (_hγ : 0 < γ) (hδ : 0 < δ) (_hε : 0 < ε) (hC₁ : 0 < C₁)
    (Γ : Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))))
    (hregion : ∀ q ∈ Γ, ‖q.snd‖ ≤ ε)
    (hlocal : ∀ u, ‖u‖ ≤ ε → γ * ‖u‖ ^ 2 ≤ φ u ∧ ‖gradient φ u‖ ≤ δ * ‖u‖)
    (hupper : ∀ q ∈ Γ,
      ‖gradient (fun z => ‖z.snd‖ ^ 2 / 2 + f z.fst +
        lam * inner ℝ (gradient f z.fst) z.snd) q‖ ^ 2 ≤
      C₁ * (‖q.snd‖ ^ 2 + ‖gradient f q.fst‖ ^ 2)) :
    ∃ C₃ > 0, ∀ q ∈ Γ,
      let F := (WithLp.toLp 2 (-q.snd, gradient φ q.snd + gradient f q.fst))
      C₃ * (‖q.snd‖ ^ 2 + ‖gradient f q.fst‖ ^ 2) ≤ ‖F‖ ^ 2 ∧
      ‖gradient (fun z => ‖z.snd‖ ^ 2 / 2 + f z.fst +
        lam * inner ℝ (gradient f z.fst) z.snd) q‖ ≤ Real.sqrt (C₁ / C₃) * ‖F‖ := by
  let K := max (1 + 2 * δ ^ 2) 2
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro q hq
  let u := q.snd
  let g := gradient f q.fst
  let d := gradient φ u
  let F := WithLp.toLp 2 (-u, d + g)
  have hd : ‖d‖ ≤ δ * ‖u‖ := (hlocal u (hregion q hq)).2
  have hd_sq : ‖d‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg d) (mul_nonneg hδ.le (norm_nonneg u))).mpr hd
    nlinarith only [h]
  have hg : ‖g‖ ≤ ‖d + g‖ + ‖d‖ := by
    calc
      ‖g‖ = ‖d + g - d‖ := congrArg norm (by abel)
      _ ≤ ‖d + g‖ + ‖d‖ := norm_sub_le (d + g) d
  have hg_sq : ‖g‖ ^ 2 ≤ 2 * ‖d + g‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg g) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hg
    nlinarith only [h, sq_nonneg (‖d + g‖ - ‖d‖)]
  have hField : ‖F‖ ^ 2 = ‖u‖ ^ 2 + ‖d + g‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖-u‖ ^ 2 + ‖d + g‖ ^ 2 = _
    rw [norm_neg]
  have hlower : K⁻¹ * (‖u‖ ^ 2 + ‖g‖ ^ 2) ≤ ‖F‖ ^ 2 := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hK).mpr
    rw [hField]
    have hu := mul_le_mul_of_nonneg_right (le_max_left (1 + 2 * δ ^ 2) 2) (sq_nonneg ‖u‖)
    have hw := mul_le_mul_of_nonneg_right (le_max_right (1 + 2 * δ ^ 2) 2)
      (sq_nonneg ‖d + g‖)
    dsimp [K]
    nlinarith only [hd_sq, hg_sq, hu, hw]
  refine ⟨hlower, ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hratio : 0 ≤ C₁ / K⁻¹ := div_nonneg hC₁.le (inv_nonneg.mpr hK.le)
  rw [mul_pow, Real.sq_sqrt hratio]
  refine (hupper q hq).trans ?_
  have h := mul_le_mul_of_nonneg_left hlower hratio
  rwa [← mul_assoc, div_mul_cancel₀ _ (inv_ne_zero hK.ne')] at h

/-- Provisional interface for the KL transfer. The cited common desingularizer is unresolved. -/
theorem nonlinear_damping_kl_remark (φ : ℝ → ℝ) (γ δ ε : ℝ)
    (_hγ : 0 < γ) (_hδ : 0 < δ) (_hε : 0 < ε)
    (hlocalLower : ∀ u : ℝ, |u| ≤ ε → γ * u ^ 2 ≤ φ u)
    (hlocalDeriv : ∀ u : ℝ, |u| ≤ ε → |deriv φ u| ≤ δ * |u|)
    (hKLTransfer : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      HasKurdykaLojasiewiczProperty f (fun x ↦ deriv f x) →
      ∃ lambdaOne : ℝ, 0 ≤ lambdaOne ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lambdaOne →
        HasKurdykaLojasiewiczProperty
          (fun z : WithLp 2 (ℝ × ℝ) ↦
            let q := WithLp.ofLp z
            q.2 ^ 2 / 2 + f q.1 + lam * deriv f q.1 * q.2)
          (fun z ↦
            let q := WithLp.ofLp z
            WithLp.toLp 2 (deriv f q.1 + lam * deriv (deriv f) q.1 * q.2,
              q.2 + lam * deriv f q.1))) :
    (∀ u : ℝ, |u| ≤ ε → γ * u ^ 2 ≤ φ u) ∧
      (∀ u : ℝ, |u| ≤ ε → |deriv φ u| ≤ δ * |u|) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
        HasKurdykaLojasiewiczProperty f (fun x ↦ deriv f x) →
        ∃ lambdaOne : ℝ, 0 ≤ lambdaOne ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ lambdaOne →
          HasKurdykaLojasiewiczProperty
            (fun z : WithLp 2 (ℝ × ℝ) ↦
              let q := WithLp.ofLp z
              q.2 ^ 2 / 2 + f q.1 + lam * deriv f q.1 * q.2)
            (fun z ↦
              let q := WithLp.ofLp z
              WithLp.toLp 2 (deriv f q.1 + lam * deriv (deriv f) q.1 * q.2,
                q.2 + lam * deriv f q.1)) := ⟨hlocalLower, hlocalDeriv, hKLTransfer⟩
