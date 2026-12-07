import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.analytic_jets
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_5


open Filter Asymptotics
open scoped Topology
namespace Comparative2024
open ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def igahdLookahead (alpha beta : ℝ) (g : H → H) (X : ℝ → H) (t h : ℝ) : H :=
  lookahead alpha X t h-
    (beta*h*(1-h/(t+alpha*h/2))) • (g (X t)-g (X (t-h)))-
    (beta*h^2/(t+alpha*h/2)) • g (X t)

theorem igahdLookahead_derivatives (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (alpha beta t : ℝ) (ht : t ≠ 0) (X : ℝ → H) (hX : ContDiff ℝ 2 X) :
    ContDiffAt ℝ 2 (igahdLookahead alpha beta g X t) 0 ∧
    igahdLookahead alpha beta g X t 0 = X t ∧
    deriv (igahdLookahead alpha beta g X t) 0 = deriv X t := by
  obtain ⟨hq,hq0,hqv,_⟩ := lookahead_derivatives alpha t ht X hX
  have hg := contDiff_two_of_hasGradientAt f g hf.1 hf.2.1
  let c : ℝ → ℝ := fun h => beta*h*(1-h/(t+alpha*h/2))
  let d : ℝ → H := fun h => g (X t)-g (X (t-h))
  let e : ℝ → ℝ := fun h => beta*h^2/(t+alpha*h/2)
  have hc : ContDiffAt ℝ 2 c 0 := by dsimp [c]; fun_prop (disch := simpa using ht)
  have hd : ContDiffAt ℝ 2 d 0 := by dsimp [d]; fun_prop
  have he : ContDiffAt ℝ 2 e 0 := by dsimp [e]; fun_prop (disch := simpa using ht)
  have hcd := (hc.differentiableAt (by norm_num)).hasDerivAt.smul
    (hd.differentiableAt (by norm_num)).hasDerivAt
  have hde : HasDerivAt e 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul beta).div
      ((hasDerivAt_const (0 : ℝ) t).add (((hasDerivAt_id (0 : ℝ)).const_mul alpha).div_const 2))
      (by simpa using ht)
    simpa [e] using h
  refine ⟨hq.sub (hc.smul hd) |>.sub (he.smul contDiffAt_const),by simp [igahdLookahead,lookahead],?_⟩
  have hq' : HasDerivAt (lookahead alpha X t) (deriv X t) 0 := by
    simpa [hqv] using (hq.differentiableAt (by norm_num)).hasDerivAt
  have hfull := (hq'.sub hcd).sub (hde.smul_const (g (X t)))
  simpa [igahdLookahead,c,d,e] using hfull.deriv

/-- A weighted form of the actual normalized residual, before division by h.
Unlike the residual itself it has a regular degree-two Taylor expansion. -/
noncomputable def igahdWeightedResidual (alpha beta : ℝ) (g : H → H) (X : ℝ → H) (t h : ℝ) : H :=
  (h+alpha*h^2/(2*t)) • centeredDifference X t h+
    (alpha*h/t) • backwardDifference X t h+
    (beta+beta*(alpha-2)*h/(2*t)) • (g (X t)-g (X (t-h)))+
    (beta*h/t) • g (X t)+
    (h+alpha*h^2/(2*t)) • g (igahdLookahead alpha beta g X t h)

noncomputable def igahdActualResidual (alpha beta : ℝ) (g : H → H) (X : ℝ → H) (t h : ℝ) : H :=
  h⁻¹ • igahdWeightedResidual alpha beta g X t h

/-- The corrected IGAHD high-resolution residual is an actual first-order
expansion of its discrete residual, with o(h) remainder. -/
theorem igahd_actual_high_resolution (f : H → ℝ) (g : H → H) (A : H → H → H)
    (B : H → H → H → H) (hf : IsC3Objective f g A B)
    (alpha beta t : ℝ) (ht : 0 < t) (X : ℝ → H) (hX : ContDiff ℝ 4 X) :
    (fun h => igahdActualResidual alpha beta g X t h-
      igahdHighResolutionResidual alpha beta h t (deriv X t) (deriv (deriv X) t)
        (g (X t)) (A (X t) (deriv X t)) (A (X t) (deriv (deriv X) t))
        (B (X t) (deriv X t) (deriv X t))) =o[𝓝[≠] (0 : ℝ)] (fun h => h) := by
  obtain ⟨hc,hb⟩ := realizes_difference_jets X t hX
  have hd := realizes_gradient_difference f g A B hf t X (hX.of_le (by norm_num))
  let q := igahdLookahead alpha beta g X t
  obtain ⟨hq,hq0,hqv⟩ := igahdLookahead_derivatives f g A B hf alpha beta t (ne_of_gt ht) X
    (hX.of_le (by norm_num))
  let v := vector (g (q 0)) (A (q 0) (deriv q 0))
    ((1/2 : ℝ) • (B (q 0) (deriv q 0) (deriv q 0)+A (q 0) (deriv (deriv q) 0)))
  have hg : Realizes (fun h => g (q h)) v := by
    have h := (gradient_second_taylor f g A B hf q hq).mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    apply h.congr_left
    intro h
    simp [evaluate,v,vector]
    module
  let a := scalar 0 1 (alpha/(2*t))
  have hres := realizes_add (realizes_add (realizes_add (realizes_add
    (realizes_scale a hc) (realizes_scale (scalar 0 (alpha/t) 0) hb))
    (realizes_scale (scalar beta (beta*(alpha-2)/(2*t)) 0) hd))
    (realizes_scale (scalar 0 (beta/t) 0) (realizes_const (g (X t)))))
    (realizes_scale a hg)
  have hdiv := (isBigO_refl (fun h : ℝ => h⁻¹) (𝓝[≠] 0)).smul_isLittleO hres
  apply hdiv.congr'
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hpoly : evaluate h (scale a (centeredJet (deriv (deriv X) t) (iteratedDeriv 4 X t))+
        scale (scalar 0 (alpha/t) 0) (backwardJet (deriv X t) (deriv (deriv X) t) (iteratedDeriv 3 X t))+
        scale (scalar beta (beta*(alpha-2)/(2*t)) 0)
          (gradientDifferenceJet (A (X t) (deriv X t)) (A (X t) (deriv (deriv X) t))
            (B (X t) (deriv X t) (deriv X t)))+
        scale (scalar 0 (beta/t) 0) (vector (g (X t)) 0 0)+scale a v) =
        h • igahdHighResolutionResidual alpha beta h t (deriv X t) (deriv (deriv X) t)
          (g (X t)) (A (X t) (deriv X t)) (A (X t) (deriv (deriv X) t))
          (B (X t) (deriv X t) (deriv X t)) := by
      simp [evaluate,scale,a,scalar,v,vector,centeredJet,backwardJet,gradientDifferenceJet,
        igahdHighResolutionResidual,hq0,hqv,q]
      module
    change h⁻¹ • (_-_) = _
    rw [hpoly,smul_sub,smul_smul,inv_mul_cancel₀ hh,one_smul]
    congr 1
    simp [scalar,a]
    dsimp [igahdActualResidual,igahdWeightedResidual,q]
    congr 1 <;> module
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    change h⁻¹*h^2=h
    field_simp


/-- The normalized residual really is the IGAHD update after division by h².
The Hessian-gradient difference coefficient is simplified exactly. -/
theorem igahd_residual_normalization (alpha beta h t : ℝ) (hh : h ≠ 0) (ht : t ≠ 0)
    (hd : t+alpha*h/2 ≠ 0) (g : H → H) (X : ℝ → H) :
    igahdActualResidual alpha beta g X t h =
      ((1+alpha*h/(2*t))/h^2) •
        (X (t+h)-igahdLookahead alpha beta g X t h+
          h^2 • g (igahdLookahead alpha beta g X t h)) := by
  have hd2 : 2*t+alpha*h ≠ 0 := by intro he; apply hd; linarith
  have hd3 : t*2+h*alpha ≠ 0 := by intro he; apply hd; linarith
  have hd4 : t*2+alpha*h ≠ 0 := by intro he; apply hd; linarith
  unfold igahdActualResidual igahdWeightedResidual centeredDifference backwardDifference
  unfold igahdLookahead lookahead
  simp only [smul_add,smul_sub,smul_smul]
  match_scalars <;> field_simp [hh,ht,hd] <;> ring_nf <;> field_simp [hd2,hd3,hd4] <;> ring

/-- On the actual shifted sample grid, every IGAHD solution has zero normalized
residual. This is independent of and precedes any Taylor truncation. -/
theorem igahd_actual_sampled_residual_zero (alpha beta h : ℝ) (g : H → H)
    (X : ℝ → H) (x y : ℕ → H) (hh : 0 < h)
    (hx : IsIGAHD alpha beta (h^2) g x y)
    (hsample : ∀ j : ℕ, x j = X (h*((j : ℝ)-alpha/2)))
    (k : ℕ) (hk : 1 ≤ k) (ht : 0 < h*((k : ℝ)-alpha/2)) :
    igahdActualResidual alpha beta g X (h*((k : ℝ)-alpha/2)) h = 0 := by
  let t := h*((k : ℝ)-alpha/2)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hden : t+alpha*h/2=h*(k : ℝ) := by dsimp [t]; ring
  have hd : t+alpha*h/2 ≠ 0 := by rw [hden]; exact mul_ne_zero hh0 hk0
  have hprev : X (t-h)=x (k-1) := by
    rw [hsample (k-1),Nat.cast_sub hk,Nat.cast_one]
    congr 1; dsimp [t]; ring
  have hnext : X (t+h)=x (k+1) := by
    rw [hsample (k+1),Nat.cast_add,Nat.cast_one]
    congr 1; dsimp [t]; ring
  have halpha : alpha*h/(t+alpha*h/2)=alpha/(k : ℝ) := by rw [hden]; field_simp
  have hbeta : beta*h^2/(t+alpha*h/2)=beta*h/(k : ℝ) := by rw [hden]; field_simp
  have hdiff : beta*h*(1-h/(t+alpha*h/2))=beta*h-beta*h/(k : ℝ) := by
    rw [hden]; field_simp <;> ring
  have hlook : igahdLookahead alpha beta g X t h=y k := by
    rw [igahdLookahead,lookahead,halpha,hbeta,hdiff,hprev,← hsample k]
    have he := (hx k hk).1
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hh] at he
    rw [he]
    module
  change igahdActualResidual alpha beta g X t h=0
  rw [igahd_residual_normalization alpha beta h t hh0 ht0 hd,hnext,hlook,(hx k hk).2]
  simp
end Comparative2024
