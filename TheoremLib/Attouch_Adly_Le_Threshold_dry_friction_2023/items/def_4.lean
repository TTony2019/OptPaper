import Foundation.Differentiation.MoreauGradient
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_3
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6

open scoped Gradient

/-- The difference of the real-valued Moreau envelopes of the two convex functions. -/
noncomputable def def_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g h : H → Set.Ioi (⊥ : EReal)) (lam : ERealFunction.PosReal) (x : H) : ℝ :=
  (ERealFunction.moreauEnvelope g lam x).toReal - (ERealFunction.moreauEnvelope h lam x).toReal

/-- The regularized d.c. function is differentiable, with a `2 / lam`-Lipschitz gradient.
At a critical point the gradient equals both the difference of the envelope gradients
and the negative scaled difference of the proximal points, and all three are zero. -/
theorem def_4_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g h : H → Set.Ioi (⊥ : EReal)) (lam : ERealFunction.PosReal)
    (hg : g ∈ Γ₀(H)) (hh : h ∈ Γ₀(H)) :
    let gLam := fun x : H => (ERealFunction.moreauEnvelope g lam x).toReal
    let hLam := fun x : H => (ERealFunction.moreauEnvelope h lam x).toReal
    let proxG := ERealFunction.scaledProximityOperator g hg lam
    let proxH := ERealFunction.scaledProximityOperator h hh lam
    Differentiable ℝ (def_4 g h lam) ∧
    LipschitzWith (Real.toNNReal (2 / (lam : ℝ))) (∇ (def_4 g h lam)) ∧
    ∀ x : H, (∇ (def_4 g h lam)) x = 0 →
      (∇ (def_4 g h lam)) x = (∇ gLam) x - (∇ hLam) x ∧
      (∇ gLam) x - (∇ hLam) x = (-((lam : ℝ)⁻¹)) • (proxG x - proxH x) ∧
      (-((lam : ℝ)⁻¹)) • (proxG x - proxH x) = 0 := by
  dsimp only
  let gLam : H → ℝ := fun x => (ERealFunction.moreauEnvelope g lam x).toReal
  let hLam : H → ℝ := fun x => (ERealFunction.moreauEnvelope h lam x).toReal
  have hG x := ERealFunction.moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero g lam hg x
  have hH x := ERealFunction.moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero h lam hh x
  have hDiff : ∀ x, HasGradientAt (def_4 g h lam) ((∇ gLam) x - (∇ hLam) x) x := by
    intro x
    rw [(hG x).gradient, (hH x).gradient, hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hG x).hasFDerivAt.sub (hH x).hasFDerivAt
  have hgradient : (∇ (def_4 g h lam)) = (∇ gLam) - (∇ hLam) := by
    funext x
    exact (hDiff x).gradient
  refine ⟨fun x => (hDiff x).differentiableAt, ?_, ?_⟩
  · rw [hgradient]
    have hLipG := ERealFunction.lipschitzWith_inv_of_gradient_moreauEnvelope_toReal_of_mem_gammaZero
      g lam hg
    have hLipH := ERealFunction.lipschitzWith_inv_of_gradient_moreauEnvelope_toReal_of_mem_gammaZero
      h lam hh
    have hcoef : Real.toNNReal (2 / (lam : ℝ)) =
        Real.toNNReal (lam : ℝ)⁻¹ + Real.toNNReal (lam : ℝ)⁻¹ := by
      apply NNReal.eq
      rw [NNReal.coe_add,
        Real.coe_toNNReal (2 / (lam : ℝ)) (div_nonneg (by norm_num) lam.2.le),
        Real.coe_toNNReal ((lam : ℝ)⁻¹) (inv_nonneg.mpr lam.2.le)]
      ring
    rw [hcoef]
    exact hLipG.sub hLipH
  · intro x hcritical
    have hprox : (∇ gLam) x - (∇ hLam) x =
        (-((lam : ℝ)⁻¹)) •
          (ERealFunction.scaledProximityOperator g hg lam x -
            ERealFunction.scaledProximityOperator h hh lam x) := by
      rw [(hG x).gradient, (hH x).gradient]
      simp only [smul_sub, neg_smul]
      abel
    exact ⟨(hDiff x).gradient, hprox, hprox.symm.trans ((hDiff x).gradient.symm.trans hcritical)⟩
