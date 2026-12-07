import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_1
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_thm_2

import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.existence_support

set_option maxHeartbeats 4000000

namespace AttouchContinuousNewton

/-- The directional derivative characterization of `grad` identifies it with
the Riesz representative of the Fréchet derivative. -/
private theorem grad_eq_riesz_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (hC : ContDiff ℝ 2 f)
    (hgrad : ∀ x v : E,
      HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (grad x) v) 0)
    (x : E) :
    grad x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  have hf' : HasFDerivAt f (fderiv ℝ f x) x :=
    (hC.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x)).add
      ((hasDerivAt_id (x := (0 : ℝ)).smul_const v))) using 1
    all_goals simp
  have hfd : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hfzero : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hf'
    simpa using hfzero.comp_hasDerivAt 0 hline
  simpa only [InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_symm_apply] using (hgrad x v).unique hfd

/-- Momentum reformulation of VM-DIN-AVD. All coefficient derivatives at zero
are taken from the physical half-line. Here `q = (x, ε x' + β grad(x))`. -/
def NewtonMomentumEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad : E → E) (ε α : ℝ → ℝ) (β : ℝ) (q : ℝ → E × E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt q
    ((ε t)⁻¹ • ((q t).2 - β • grad (q t).1),
      ((derivWithin ε (Set.Ici 0) t - α t) / ε t) •
        ((q t).2 - β • grad (q t).1) - grad (q t).1) t

/-- Theorem 2.1: a unique global classical solution of the first-order
momentum reformulation. Uniqueness concerns nonnegative times; no arbitrary
negative-time extension is included in the uniqueness assertion. -/
theorem theorem_2_1_global_solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ) (x₀ v₀ : E)
    (hA : Assumption1 f grad α ε) (hβ : 0 < β) :
    ∃ q : ℝ → E × E,
      q 0 = (x₀, ε 0 • v₀ + β • grad x₀) ∧
      deriv (fun t => (q t).1) 0 = v₀ ∧ NewtonMomentumEquation grad ε α β q ∧
      ∀ w : ℝ → E × E, w 0 = (x₀, ε 0 • v₀ + β • grad x₀) →
        NewtonMomentumEquation grad ε α β w → ∀ t, 0 ≤ t → w t = q t := by
  have hgradient : ∀ y, HasGradientAt f (grad y) y := by
    intro y
    rw [grad_eq_riesz_fderiv f grad hA.twice_continuously_differentiable hA.grad_is_gradient y]
    exact ((hA.twice_continuously_differentiable.differentiable (by norm_num) y).hasFDerivAt).hasGradientAt
  have hgc := comparison_grad_contDiff f grad hA.twice_continuously_differentiable hgradient
  have hecont := hA.epsilon_twice_continuously_differentiable.continuousOn
  have hedcont := hA.epsilon_twice_continuously_differentiable.continuousOn_derivWithin
    (uniqueDiffOn_Ici 0) (by norm_num)
  have hacont := hA.alpha_differentiable.continuousOn
  have hmaxc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hmaxmem : ∀ t : ℝ, max t 0 ∈ Set.Ici (0:ℝ) := fun t => le_max_right t 0
  let e := fun t => ε (max t 0)
  let η := fun t => derivWithin ε (Set.Ici 0) (max t 0)
  let αe := fun t => α (max t 0)
  have hec : Continuous e := hecont.comp_continuous hmaxc hmaxmem
  have hηc : Continuous η := hedcont.comp_continuous hmaxc hmaxmem
  have hαc : Continuous αe := hacont.comp_continuous hmaxc hmaxmem
  have hen : ∀ t, e t ≠ 0 := fun t => (hA.epsilon_positive (max t 0) (le_max_right t 0)).ne'
  let a := fun t => (e t)⁻¹
  let b := fun t => -β * a t
  let c := fun t => (η t - αe t) / e t
  let d := fun t => -(1 + β * c t)
  have hac : Continuous a := hec.inv₀ hen
  have hbc : Continuous b := continuous_const.mul hac
  have hcc : Continuous c := (hηc.sub hαc).div hec hen
  have hdc : Continuous d := (continuous_const.add (continuous_const.mul hcc)).neg
  let F := NewtonMomentumField grad a b c d
  have hFc : Continuous (fun p : ℝ × (E × E) => F p.1 p.2) := by
    exact (((hac.comp continuous_fst).smul (continuous_snd.snd)).add
      ((hbc.comp continuous_fst).smul (hgc.continuous.comp continuous_snd.fst))).prodMk
      (((hcc.comp continuous_fst).smul continuous_snd.snd).add
      ((hdc.comp continuous_fst).smul (hgc.continuous.comp continuous_snd.fst)))
  have hFl := newton_momentum_uniform_local_lipschitz grad hgc a b c d hac hbc hcc hdc
  have hFeq : ∀ t, 0 ≤ t → ∀ Q : E × E, F t Q =
      ((ε t)⁻¹ • (Q.2 - β • grad Q.1),
        ((derivWithin ε (Set.Ici 0) t - α t) / ε t) •
          (Q.2 - β • grad Q.1) - grad Q.1) := by
    intro t ht Q
    dsimp [F, NewtonMomentumField, a, b, c, d, e, η, αe]
    rw [max_eq_left ht]
    ext <;> module
  obtain ⟨xmin, hmin⟩ := comparison_exists_minimizer f grad α ε hA
  let M := ε 0 / 2 * ‖v₀‖ ^ 2 + f x₀
  let S := {y : E | f y ≤ M}
  have hS : IsCompact S := Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_le hA.twice_continuously_differentiable.continuous continuous_const, hA.coercive M⟩
  obtain ⟨R, hR, hRb⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨G, hG, hGb⟩ := (hS.image hgc.continuous).isBounded.exists_pos_norm_le
  let V := Real.sqrt (2 * (M - f xmin))
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hb : ∀ T : ℝ, 0 < T → ∀ q : ℝ → E × E,
      q 0 = (x₀, ε 0 • v₀ + β • grad x₀) →
      (∀ t, 0 ≤ t → t < T → HasDerivAt q (F t (q t)) t) →
      ∃ R : ℝ, 0 < R ∧ ∀ t, 0 ≤ t → t < T → ‖q t‖ ≤ R := by
    intro T hT q hq0 hq
    let x := fun t => (q t).1
    let z := fun t => (q t).2
    let v := fun t => (ε t)⁻¹ • (z t - β • grad (x t))
    have hqc : ContinuousOn q (Set.Ico 0 T) := fun t ht =>
      (hq t ht.1 ht.2).continuousAt.continuousWithinAt
    have hxc : ContinuousOn x (Set.Ico 0 T) := continuous_fst.comp_continuousOn hqc
    have hzc : ContinuousOn z (Set.Ico 0 T) := continuous_snd.comp_continuousOn hqc
    have hv : ContinuousOn v (Set.Ico 0 T) :=
      ((hecont.mono Set.Ico_subset_Ici_self).inv₀
        (fun t ht => (hA.epsilon_positive t ht.1).ne')).smul
        (hzc.sub ((hgc.continuous.comp_continuousOn hxc).const_smul β))
    have hx : ∀ t ∈ Set.Ico 0 T, HasDerivAt x (v t) t := by
      intro t ht
      have hh : HasDerivAt x (F t (q t)).1 t :=
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t ht.1 ht.2)
      rw [hFeq t ht.1] at hh
      exact hh
    have hzd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z
        ((deriv ε t - α t) • v t - grad (x t)) t := by
      intro t ht
      have hh : HasDerivAt z (F t (q t)).2 t :=
        (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t ht.1.le ht.2)
      rw [hFeq t ht.1.le, derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hh
      convert hh using 1
      dsimp [v, x, z]
      simp only [div_eq_mul_inv, mul_smul]
    have hvd : DifferentiableOn ℝ v (Set.Ioo 0 T) := by
      intro t ht
      have he' := (hA.epsilon_twice_continuously_differentiable.differentiableOn
        (by norm_num)).differentiableAt (Ici_mem_nhds ht.1)
      have hz' := (hq t ht.1.le ht.2).differentiableAt.snd
      have hx' := (hx t ⟨ht.1.le, ht.2⟩).differentiableAt
      exact ((he'.inv (hA.epsilon_positive t ht.1.le).ne').smul
        (hz'.sub ((hgc.differentiable (by norm_num) (x t)).comp t hx' |>.const_smul β))).differentiableWithinAt
    have hrel : ∀ t ∈ Set.Ico 0 T, z t = ε t • v t + β • grad (x t) := by
      intro t ht
      dsimp [v]
      rw [smul_inv_smul₀ (hA.epsilon_positive t ht.1).ne']
      abel
    have hv0 : v 0 = v₀ := by
      dsimp [v, x, z]
      rw [hq0]
      simp only [add_sub_cancel_right]
      exact inv_smul_smul₀ (hA.epsilon_positive 0 le_rfl).ne' v₀
    have hx0 : x 0 = x₀ := congrArg Prod.fst hq0
    have hE := newton_finite_time_energy f grad α ε β T hT hA hβ.le hgradient
      x z v hx hv hvd hzd hrel
    have hraw : ∀ t ∈ Set.Ico 0 T, ε t / 2 * ‖v t‖ ^ 2 + f (x t) ≤ M := by
      intro t ht
      simpa only [hv0, hx0] using hE t ht
    have hxS : ∀ t ∈ Set.Ico 0 T, x t ∈ S := by
      intro t ht
      have hh := hraw t ht
      have hk := mul_nonneg (div_nonneg (hA.epsilon_positive t ht.1).le (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg ‖v t‖)
      change f (x t) ≤ M
      linarith
    have hvel : ∀ t ∈ Set.Ico 0 T, ε t * ‖v t‖ ≤ V * Real.sqrt (ε t) := by
      intro t ht
      have hepos := hA.epsilon_positive t ht.1
      have hk : ε t / 2 * ‖v t‖ ^ 2 ≤ M - f xmin := by
        have hh := hraw t ht
        have hh' := hmin (x t)
        linarith
      have hM : 0 ≤ M - f xmin := by nlinarith [sq_nonneg ‖v t‖]
      have hs := mul_le_mul_of_nonneg_left hk hepos.le
      have hVsq : V ^ 2 = 2 * (M - f xmin) := Real.sq_sqrt (by linarith)
      have hEsq := Real.sq_sqrt hepos.le
      apply le_of_sq_le_sq _ (mul_nonneg hV (Real.sqrt_nonneg _))
      rw [mul_pow, mul_pow, hVsq, hEsq]
      nlinarith
    refine ⟨R + V * Real.sqrt (ε 0) + β * G + 1, by positivity, ?_⟩
    intro t ht htT
    have hxt := hxS t ⟨ht, htT⟩
    have hxb := hRb (x t) hxt
    have hgb := hGb (grad (x t)) ⟨x t, hxt, rfl⟩
    have hzb : ‖z t‖ ≤ V * Real.sqrt (ε 0) + β * G := by
      rw [hrel t ⟨ht, htT⟩]
      calc
        ‖ε t • v t + β • grad (x t)‖ ≤ ε t * ‖v t‖ + β * ‖grad (x t)‖ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hA.epsilon_positive t ht),
            abs_of_pos hβ] using norm_add_le (ε t • v t) (β • grad (x t))
        _ ≤ V * Real.sqrt (ε t) + β * G := add_le_add (hvel t ⟨ht, htT⟩)
          (mul_le_mul_of_nonneg_left hgb hβ.le)
        _ ≤ V * Real.sqrt (ε 0) + β * G := by
          have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (hA.epsilon_antitone (by simp) ht ht)) hV
          linarith
    rw [Prod.norm_def]
    exact max_le (by change ‖x t‖ ≤ _; nlinarith [mul_nonneg hV (Real.sqrt_nonneg (ε 0)), mul_pos hβ hG])
      (by change ‖z t‖ ≤ _; linarith)
  obtain ⟨q, hq0, hq, huniq⟩ := cauchy_lipschitz_global_of_apriori_bound F
    (x₀, ε 0 • v₀ + β • grad x₀) hFc hFl hb
  have heq : NewtonMomentumEquation grad ε α β q := by
    intro t ht
    simpa only [hFeq t ht] using hq t ht
  refine ⟨q, hq0, ?_, heq, ?_⟩
  · have hh : HasDerivAt (fun t => (q t).1)
        ((ε 0)⁻¹ • ((q 0).2 - β • grad (q 0).1)) 0 :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 (heq 0 le_rfl)
    rw [hq0] at hh
    simpa only [add_sub_cancel_right, inv_smul_smul₀ (hA.epsilon_positive 0 le_rfl).ne'] using hh.deriv
  · intro w hw0 hw t ht
    apply huniq w hw0 (fun s hs => ?_) t ht
    simpa only [hFeq s hs] using hw s hs
/-- The global momentum solution satisfies the original second-order equation
at every positive time. Thus the existence result concerns the paper's dynamics,
not merely an unrelated auxiliary system. -/
theorem momentum_solution_satisfies_vm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (hA : Assumption1 f grad α ε) (q : ℝ → E × E)
    (hq : NewtonMomentumEquation grad ε α β q) :
    let x := fun t => (q t).1
    ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t ∧
      ε t • deriv (deriv x) t + α t • deriv x t +
        β • deriv (fun s => grad (x s)) t + grad (x t) = 0 := by
  intro x
  have hgradient : ∀ y, HasGradientAt f (grad y) y := by
    intro y
    rw [grad_eq_riesz_fderiv f grad hA.twice_continuously_differentiable hA.grad_is_gradient y]
    exact ((hA.twice_continuously_differentiable.differentiable (by norm_num) y).hasFDerivAt).hasGradientAt
  have hgc := comparison_grad_contDiff f grad hA.twice_continuously_differentiable hgradient
  let z := fun t => (q t).2
  let v := fun t => (ε t)⁻¹ • (z t - β • grad (x t))
  have hx : ∀ t, 0 ≤ t → HasDerivAt x (v t) t := fun t ht =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t ht)
  have hxv : ∀ t, 0 ≤ t → deriv x t = v t := fun t ht => (hx t ht).deriv
  have hrel : ∀ t, 0 ≤ t → z t = ε t • v t + β • grad (x t) := by
    intro t ht
    dsimp [v]
    rw [smul_inv_smul₀ (hA.epsilon_positive t ht).ne']
    abel
  intro t ht
  have he := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
    (by norm_num)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  have hz : HasDerivAt z ((deriv ε t - α t) • v t - grad (x t)) t := by
    have hh : HasDerivAt z
        (((derivWithin ε (Set.Ici 0) t - α t) / ε t) •
          ((q t).2 - β • grad (q t).1) - grad (q t).1) t :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hq t ht.le)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hh
    simpa only [v, z, x, div_eq_mul_inv, mul_smul] using hh
  have hg := ((hgc.differentiable (by norm_num) (x t)).hasFDerivAt).comp_hasDerivAt t (hx t ht.le)
  have hv : HasDerivAt v (deriv v t) t :=
    (((he.inv (hA.epsilon_positive t ht.le).ne').smul (hz.sub (hg.const_smul β))).differentiableAt).hasDerivAt
  have hdv : HasDerivAt (deriv x) (deriv v t) t := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hxv s hs.le
  have hd : deriv (deriv x) t = deriv v t := hdv.deriv
  refine ⟨hd ▸ hdv, ?_⟩
  have hp := (he.smul hv).add (hg.const_smul β)
  have hzp : HasDerivAt z
      (ε t • deriv v t + deriv ε t • v t + β • (fderiv ℝ grad (x t)) (v t)) t := by
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hrel s hs.le
  have huniq := hzp.unique hz
  have hdg : deriv (fun s => grad (x s)) t = (fderiv ℝ grad (x t)) (v t) := hg.deriv
  rw [hd, hxv t ht.le, hdg]
  calc
    _ = (ε t • deriv v t + deriv ε t • v t + β • (fderiv ℝ grad (x t)) (v t)) -
      ((deriv ε t - α t) • v t - grad (x t)) := by module
    _ = 0 := sub_eq_zero.mpr huniq

end AttouchContinuousNewton
