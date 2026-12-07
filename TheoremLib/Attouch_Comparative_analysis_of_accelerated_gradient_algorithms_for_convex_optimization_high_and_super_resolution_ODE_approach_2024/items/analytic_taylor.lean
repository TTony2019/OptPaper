import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_chain


open Filter Asymptotics
open scoped Topology
namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local Peano expansion; only smoothness near the expansion point is needed. -/
theorem local_second_taylor (F : ℝ → H) (hF : ContDiffAt ℝ 2 F 0) :
    (fun h => F h-(F 0+h • deriv F 0+(h^2/2) • deriv (deriv F) 0))
      =o[𝓝 (0 : ℝ)] (fun h => h^2) := by
  obtain ⟨u,hu,hFu⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hu
  let I := Set.Ioo (-r) r
  have hI : I ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
  have hIsub : I ⊆ u := by
    intro x hx
    apply hrsub
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt,I] using hx
  have hdiff := hFu.mono hIsub
  have hmem : (0 : ℝ) ∈ I := by constructor <;> linarith
  have ht := taylor_isLittleO (convex_Ioo (-r) r) hmem hdiff
  rw [nhdsWithin_eq_nhds.mpr hI] at ht
  simp only [sub_zero] at ht
  apply ht.congr_left
  intro h
  have he1 : iteratedDerivWithin 1 F I 0 = deriv F 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _)
      (hF.of_le (by norm_num)) hmem,iteratedDeriv_one]
  have he2 : iteratedDerivWithin 2 F I 0 = deriv (deriv F) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _) hF
      hmem]
    change iteratedDeriv (1+1) F 0 = _
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  change F h-taylorWithinEval F 2 I 0 h = _
  rw [taylorWithinEval_succ F 1,taylorWithinEval_succ F 0,taylor_within_zero_eval]
  rw [he1,he2]
  norm_num [Nat.factorial]
  module


/-- The actual second derivative of the composed gradient at a local C² curve. -/
theorem gradient_second_taylor
    (f : H → ℝ) (g : H → H) (A : H → H → H) (B : H → H → H → H)
    (hf : IsC3Objective f g A B) (q : ℝ → H) (hq : ContDiffAt ℝ 2 q 0) :
    (fun h => g (q h)-(g (q 0)+h • A (q 0) (deriv q 0)+
      (h^2/2) • (B (q 0) (deriv q 0) (deriv q 0)+A (q 0) (deriv (deriv q) 0))))
      =o[𝓝 (0 : ℝ)] (fun h => h^2) := by
  obtain ⟨hf,hg,hA,hB⟩ := hf
  have hgg := contDiff_two_of_hasGradientAt f g hf hg
  obtain ⟨hDA,hDB⟩ := contDiff_hessian_and_fderiv_hessian_apply g A B hgg hA hB
  have hdg := hgg.differentiable (by norm_num)
  have hdA := hDA.differentiable (by norm_num)
  have hdq := hq.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (deriv q) 0 :=
    (hq.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hevent : deriv (fun h => g (q h)) =ᶠ[𝓝 (0 : ℝ)]
      (fun h => fderiv ℝ g (q h) (deriv q h)) := by
    filter_upwards [hq.eventually (by simp)] with h hh
    exact ((hdg (q h)).hasFDerivAt.comp_hasDerivAt h
      (hh.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hfirst := ((hdg (q 0)).hasFDerivAt.comp_hasDerivAt 0 hdq.hasDerivAt).deriv
  change deriv (fun h => g (q h)) 0 = _ at hfirst
  have hsecond := ((hdA (q 0)).hasFDerivAt.comp_hasDerivAt 0 hdq.hasDerivAt).clm_apply hdv.hasDerivAt
  have hsecond' := (hsecond.congr_of_eventuallyEq hevent).deriv
  have ht := local_second_taylor (fun h => g (q h)) (hgg.contDiffAt.comp 0 hq)
  rw [hfirst,hsecond'] at ht
  simpa only [Function.comp_apply,hDB,hA] using ht

/-- General local differentiation rule used for the NAG lookahead. -/
theorem second_product_zero (a : ℝ → ℝ) (b : ℝ → H)
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) (hb0 : b 0 = 0) :
    deriv (fun h => a h • b h) 0 = a 0 • deriv b 0 ∧
    deriv (deriv (fun h => a h • b h)) 0 =
      (2*deriv a 0) • deriv b 0+a 0 • deriv (deriv b) 0 := by
  have hd := (ha.differentiableAt (by norm_num)).hasDerivAt.smul
    (hb.differentiableAt (by norm_num)).hasDerivAt
  have he : deriv (fun h => a h • b h) =ᶠ[𝓝 (0 : ℝ)]
      (fun h => deriv a h • b h+a h • deriv b h) := by
    filter_upwards [ha.eventually (by simp),hb.eventually (by simp)] with h hha hhb
    simpa only [add_comm] using ((hha.differentiableAt (by norm_num)).hasDerivAt.smul
      (hhb.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hav := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hbv := (hb.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hdd := (hav.smul (hb.differentiableAt (by norm_num)).hasDerivAt).add
    ((ha.differentiableAt (by norm_num)).hasDerivAt.smul hbv)
  refine ⟨by simpa [hb0] using hd.deriv,?_⟩
  have hh := (hdd.congr_of_eventuallyEq he).deriv
  simp only [hh,hb0,smul_zero,add_zero]
  module

noncomputable def lookahead (alpha : ℝ) (X : ℝ → H) (t h : ℝ) : H :=
  X t+(1-alpha*h/(t+alpha*h/2)) • (X t-X (t-h))

/-- Derivatives of the actual rational lookahead, not assumed coefficient data. -/
theorem lookahead_derivatives (alpha t : ℝ) (ht : t ≠ 0)
    (X : ℝ → H) (hX : ContDiff ℝ 2 X) :
    ContDiffAt ℝ 2 (lookahead alpha X t) 0 ∧
    lookahead alpha X t 0 = X t ∧
    deriv (lookahead alpha X t) 0 = deriv X t ∧
    deriv (deriv (lookahead alpha X t)) 0 =
      -deriv (deriv X) t-(2*alpha/t) • deriv X t := by
  let a : ℝ → ℝ := fun h => 1-alpha*h/(t+alpha*h/2)
  let b : ℝ → H := fun h => X t-X (t-h)
  have ha : ContDiffAt ℝ 2 a 0 := by dsimp [a]; fun_prop (disch := simpa using ht)
  have hb : ContDiff ℝ 2 b := by dsimp [b]; fun_prop
  have hb0 : b 0 = 0 := by simp [b]
  have ha0 : a 0 = 1 := by simp [a]
  have hda : deriv a 0 = -alpha/t := by
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul alpha).div
        ((hasDerivAt_const (0 : ℝ) t).add (((hasDerivAt_id (0 : ℝ)).const_mul alpha).div_const 2))
        (by simpa using ht))
    calc
      deriv a 0 = -(alpha*t/t^2) := by simpa [a] using hd.deriv
      _ = -alpha/t := by field_simp [ht]
  have hdb : deriv b = fun h => deriv X (t-h) := by
    funext h
    have hd := (hasDerivAt_const h (X t)).sub
      (((hX.differentiable (by norm_num)) (t-h)).hasDerivAt.scomp h
        ((hasDerivAt_const h t).sub (hasDerivAt_id h)))
    simpa [b] using hd.deriv
  have hddb : deriv (deriv b) 0 = -deriv (deriv X) t := by
    rw [hdb]
    have hd := (hX.differentiable_deriv_two t).hasDerivAt.scomp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ))) (by simp)
    simpa using hd.deriv
  obtain ⟨h1,h2⟩ := second_product_zero a b ha hb.contDiffAt hb0
  have hq : ContDiffAt ℝ 2 (lookahead alpha X t) 0 := by
    exact contDiffAt_const.add (ha.smul hb.contDiffAt)
  have hqderiv : deriv (lookahead alpha X t) =
      deriv (fun h => a h • b h) := by
    funext h
    change deriv (fun h => X t+a h • b h) h = _
    exact deriv_const_add (X t)
  refine ⟨hq,by simp [lookahead],?_,?_⟩
  · rw [hqderiv,h1,ha0,hdb]; simp
  · rw [hqderiv,h2,ha0,hda,hddb,hdb]
    simp only [zero_sub,one_smul,sub_zero]
    module

end Comparative2024
