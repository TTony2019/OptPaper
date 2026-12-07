import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.analytic_differences


open Filter Asymptotics
open scoped Topology
namespace ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def Realizes (F : ℝ → H) (v : Jet2 H) : Prop :=
  (fun h => F h-evaluate h v) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2)

theorem realizes_add {F G : ℝ → H} {v w : Jet2 H}
    (hF : Realizes F v) (hG : Realizes G w) : Realizes (fun h => F h+G h) (v+w) := by
  apply (hF.add hG).congr_left
  intro h
  simp only [evaluate,Pi.add_apply,smul_add]
  module

theorem realizes_const (v : H) : Realizes (fun _ => v) (vector v 0 0) := by
  unfold Realizes
  simpa [evaluate,vector] using (isLittleO_zero (fun h : ℝ => h^2) (𝓝[≠] (0 : ℝ)) :
    (fun _ => (0 : H)) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2))

theorem realizes_const_smul (c : ℝ) {F : ℝ → H} {v : Jet2 H} (hF : Realizes F v) :
    Realizes (fun h => c • F h) (scale (scalar c 0 0) v) := by
  apply (hF.const_smul_left c).congr_left
  intro h
  simp [evaluate,scale,scalar]
  module

theorem realizes_scale (a : Jet2 ℝ) {F : ℝ → H} {v : Jet2 H}
    (hF : Realizes F v) :
    Realizes (fun h => (a 0+h*a 1+h^2*a 2) • F h) (scale a v) := by
  let coeff : ℝ → ℝ := fun h => a 0+h*a 1+h^2*a 2
  have hc : coeff =O[𝓝[≠] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    have hcont : Continuous coeff := by dsimp [coeff]; fun_prop
    exact hcont.continuousAt.isBigO_one ℝ |>.mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have herr := hc.smul_isLittleO hF
  simp only [smul_eq_mul,one_mul] at herr
  have h3 : (fun h : ℝ => h^3 • (a 1 • v 2+a 2 • v 1))
      =o[𝓝[≠] (0 : ℝ)] (fun h => h^2) := by
    simpa using ((isLittleO_pow_pow (𝕜 := ℝ) (show 2<3 by omega)).mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)).smul_isBigO
      (isBigO_const_const (a 1 • v 2+a 2 • v 1) (show (1 : ℝ) ≠ 0 by norm_num) (𝓝[≠] (0 : ℝ)))
  have h4 : (fun h : ℝ => h^4 • (a 2 • v 2))
      =o[𝓝[≠] (0 : ℝ)] (fun h => h^2) := by
    simpa using ((isLittleO_pow_pow (𝕜 := ℝ) (show 2<4 by omega)).mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)).smul_isBigO
      (isBigO_const_const (a 2 • v 2) (show (1 : ℝ) ≠ 0 by norm_num) (𝓝[≠] (0 : ℝ)))
  apply ((herr.add h3).add h4).congr_left
  intro h
  change coeff h • (F h-evaluate h v)+_+_ = _
  rw [scale_remainder]
  dsimp [coeff]
  module
end ComparativeTaylor

namespace Comparative2024
open ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The formal difference jets are realized by actual C⁴ trajectories. -/
theorem realizes_difference_jets (X : ℝ → H) (t : ℝ) (hX : ContDiff ℝ 4 X) :
    Realizes (centeredDifference X t) (centeredJet (deriv (deriv X) t) (iteratedDeriv 4 X t)) ∧
    Realizes (backwardDifference X t) (backwardJet (deriv X t) (deriv (deriv X) t) (iteratedDeriv 3 X t)) := by
  obtain ⟨hc,hb⟩ := difference_expansions X t hX
  constructor
  · apply hc.congr_left
    intro h
    simp [evaluate,centeredJet,vector]
    module
  · apply hb.congr_left
    intro h
    simp [evaluate,backwardJet,vector]
    module

/-- Actual Taylor composition of the gradient with the rational NAG lookahead. -/
theorem realizes_nag_gradient (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (alpha t : ℝ) (ht : t ≠ 0) (X : ℝ → H) (hX : ContDiff ℝ 2 X) :
    Realizes (fun h => g (lookahead alpha X t h))
      (nagLookaheadGradientJet alpha t (g (X t)) (A (X t) (deriv X t))
        (A (X t) (deriv (deriv X) t)) (B (X t) (deriv X t) (deriv X t))) := by
  obtain ⟨hq,hq0,hqv,hqa⟩ := lookahead_derivatives alpha t ht X hX
  have hr := (gradient_second_taylor f g A B hf (lookahead alpha X t) hq).mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  rw [hq0,hqv,hqa] at hr
  have hA : A (X t) (-deriv (deriv X) t-(2*alpha/t) • deriv X t) =
      -A (X t) (deriv (deriv X) t)-(2*alpha/t) • A (X t) (deriv X t) := by
    simp only [← hf.2.2.1,map_sub,map_neg,map_smul]
  rw [hA] at hr
  apply hr.congr_left
  intro h
  simp [evaluate,nagLookaheadGradientJet,vector]
  module

noncomputable def nagActualResidual (alpha : ℝ) (g : H → H) (X : ℝ → H) (t h : ℝ) : H :=
  (1+alpha*h/(2*t)) • centeredDifference X t h+
    (alpha/t) • backwardDifference X t h+
    (1+alpha*h/(2*t)) • g (lookahead alpha X t h)

/-- The super-resolution polynomial is the genuine expansion of the normalized
NAG residual with Peano remainder o(h²). It does not assert that a sampled
solution satisfies the truncated ODE exactly. -/
theorem nag_actual_super_resolution (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (alpha t : ℝ) (ht : 0 < t) (X : ℝ → H) (hX : ContDiff ℝ 4 X) :
    (fun h => nagActualResidual alpha g X t h-
      nagSuperResolutionResidual alpha h t (deriv X t) (deriv (deriv X) t)
        (iteratedDeriv 3 X t) (iteratedDeriv 4 X t) (g (X t))
        (A (X t) (deriv X t)) (A (X t) (deriv (deriv X) t))
        (B (X t) (deriv X t) (deriv X t))) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2) := by
  obtain ⟨hc,hb⟩ := realizes_difference_jets X t hX
  have hg := realizes_nag_gradient f g A B hf alpha t (ne_of_gt ht) X
    (hX.of_le (by norm_num))
  have hres := realizes_add
    (realizes_add (realizes_scale (scalar 1 (alpha/(2*t)) 0) hc)
      (realizes_const_smul (alpha/t) hb))
    (realizes_scale (scalar 1 (alpha/(2*t)) 0) hg)
  apply hres.congr_left
  intro h
  simp [evaluate,scale,scalar,vector,centeredJet,backwardJet,nagLookaheadGradientJet,
    nagSuperResolutionResidual,nagActualResidual]
  module

/-- Realization of the backward gradient difference with its second-order
chain-rule coefficient. -/
theorem realizes_gradient_difference (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (t : ℝ) (X : ℝ → H) (hX : ContDiff ℝ 2 X) :
    Realizes (fun h => g (X t)-g (X (t-h)))
      (gradientDifferenceJet (A (X t) (deriv X t))
        (A (X t) (deriv (deriv X) t)) (B (X t) (deriv X t) (deriv X t))) := by
  let q : ℝ → H := fun h => X (t-h)
  have hq : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
  have hqderiv : deriv q = fun h => -deriv X (t-h) := by
    funext h
    have hd := ((hX.differentiable (by norm_num)) (t-h)).hasDerivAt.scomp h
      ((hasDerivAt_const h t).sub (hasDerivAt_id h))
    simpa [q] using hd.deriv
  have hqacc : deriv (deriv q) 0 = deriv (deriv X) t := by
    rw [hqderiv]
    have hd := (hX.differentiable_deriv_two t).hasDerivAt.scomp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ))) (by simp)
    simpa using hd.neg.deriv
  have hr := (gradient_second_taylor f g A B hf q hq.contDiffAt).neg_left.mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hA : A (X t) (-deriv X t) = -A (X t) (deriv X t) := by
    simp only [← hf.2.2.1,map_neg]
  have hg := contDiff_two_of_hasGradientAt f g hf.1 hf.2.1
  obtain ⟨_,hB⟩ := contDiff_hessian_and_fderiv_hessian_apply g A B hg hf.2.2.1 hf.2.2.2
  have hBneg : B (X t) (-deriv X t) (-deriv X t) = B (X t) (deriv X t) (deriv X t) := by
    simp only [← hB,map_neg,ContinuousLinearMap.neg_apply,neg_neg]
  have hv0 : deriv q 0 = -deriv X t := by rw [hqderiv]; simp
  have hq0 : q 0 = X t := by simp [q]
  rw [hq0,hv0,hqacc,hA,hBneg] at hr
  apply hr.congr_left
  intro h
  dsimp [q,evaluate,gradientDifferenceJet,vector]
  module

noncomputable def ragActualResidual (alpha : ℝ) (g : H → H) (X : ℝ → H) (t h : ℝ) : H :=
  (1+alpha*h/(2*t)) • centeredDifference X t h+
    (alpha/t) • backwardDifference X t h+
    (1+alpha*h/(2*t)) • g (X t)+
    (1-alpha*h/(2*t)) • (g (X t)-g (X (t-h)))

/-- The actual RAG residual has the claimed quadratic expansion, with the
negative third-derivative contraction verified by the chain rule. -/
theorem rag_actual_super_resolution (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (alpha t : ℝ) (X : ℝ → H) (hX : ContDiff ℝ 4 X) :
    (fun h => ragActualResidual alpha g X t h-
      ragSuperResolutionResidual alpha h t (deriv X t) (deriv (deriv X) t)
        (iteratedDeriv 3 X t) (iteratedDeriv 4 X t) (g (X t))
        (A (X t) (deriv X t)) (A (X t) (deriv (deriv X) t))
        (B (X t) (deriv X t) (deriv X t))) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2) := by
  obtain ⟨hc,hb⟩ := realizes_difference_jets X t hX
  have hd := realizes_gradient_difference f g A B hf t X (hX.of_le (by norm_num))
  have hres := realizes_add (realizes_add
    (realizes_add (realizes_scale (scalar 1 (alpha/(2*t)) 0) hc)
      (realizes_const_smul (alpha/t) hb))
    (realizes_scale (scalar 1 (alpha/(2*t)) 0) (realizes_const (g (X t)))))
    (realizes_scale (scalar 1 (-(alpha/(2*t))) 0) hd)
  apply hres.congr_left
  intro h
  simp [evaluate,scale,scalar,vector,centeredJet,backwardJet,gradientDifferenceJet,
    ragSuperResolutionResidual,ragActualResidual]
  module
end Comparative2024
