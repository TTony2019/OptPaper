import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.proof_support
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_thm_2

set_option maxHeartbeats 2000000
namespace AttouchContinuousNewton

/-- A time-dependent linear combination of position gradient and momentum. -/
def NewtonMomentumField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad : E → E) (a b c d : ℝ → ℝ) (t : ℝ) (q : E × E) : E × E :=
  (a t • q.2 + b t • grad q.1, c t • q.2 + d t • grad q.1)

/-- The momentum field meets the locally uniform state Lipschitz condition.
Only continuity in time is used. -/
theorem newton_momentum_uniform_local_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad : E → E) (hg : ContDiff ℝ 1 grad) (a b c d : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    IsUniformLocallyLipschitzInState_nonautonomous (NewtonMomentumField grad a b c d) := by
  intro t q
  obtain ⟨K, U, hU, hLip⟩ := hg.contDiffAt.exists_lipschitzOnWith (x := q.1)
  let B := fun s => |a s| + |b s| + |c s| + |d s|
  have hB : Continuous B := ((ha.abs.add hb.abs).add hc.abs).add hd.abs
  let M := B t + 1
  have hM : 0 ≤ M := by dsimp [M, B]; positivity
  have he : ∀ᶠ s in nhds t, B s < M :=
    hB.continuousAt.eventually_lt_const (by dsimp [M]; linarith)
  refine ⟨{s | B s < M}, he, Prod.fst ⁻¹' U, continuous_fst.continuousAt hU,
    M * (1 + K), by positivity, ?_⟩
  intro s hs y hy z hz
  have hBs : B s ≤ M := hs.le
  have ha' : |a s| ≤ M := by dsimp [B] at hBs; linarith [abs_nonneg (b s), abs_nonneg (c s), abs_nonneg (d s)]
  have hb' : |b s| ≤ M := by dsimp [B] at hBs; linarith [abs_nonneg (a s), abs_nonneg (c s), abs_nonneg (d s)]
  have hc' : |c s| ≤ M := by dsimp [B] at hBs; linarith [abs_nonneg (a s), abs_nonneg (b s), abs_nonneg (d s)]
  have hd' : |d s| ≤ M := by dsimp [B] at hBs; linarith [abs_nonneg (a s), abs_nonneg (b s), abs_nonneg (c s)]
  have hxy : ‖y.1 - z.1‖ ≤ ‖y - z‖ := norm_fst_le (y - z)
  have hyz : ‖y.2 - z.2‖ ≤ ‖y - z‖ := norm_snd_le (y - z)
  have hg' : ‖grad y.1 - grad z.1‖ ≤ K * ‖y - z‖ :=
    (hLip.norm_sub_le hy hz).trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
  have hpair : ∀ (A B : ℝ), |A| ≤ M → |B| ≤ M →
      ‖A • (y.2 - z.2) + B • (grad y.1 - grad z.1)‖ ≤
        M * (1 + K) * ‖y - z‖ := by
    intro A B hA hB
    have h1 := mul_le_mul hA hyz (norm_nonneg _) hM
    have h2 := mul_le_mul hB hg' (norm_nonneg _) hM
    calc
      ‖A • (y.2 - z.2) + B • (grad y.1 - grad z.1)‖ ≤
          |A| * ‖y.2 - z.2‖ + |B| * ‖grad y.1 - grad z.1‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
          (A • (y.2 - z.2)) (B • (grad y.1 - grad z.1))
      _ ≤ M * (1 + K) * ‖y - z‖ := by nlinarith only [h1, h2]
  change ‖(a s • y.2 + b s • grad y.1 - (a s • z.2 + b s • grad z.1),
    c s • y.2 + d s • grad y.1 - (c s • z.2 + d s • grad z.1))‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · convert hpair (a s) (b s) ha' hb' using 1 <;> congr 1 <;> module
  · convert hpair (c s) (d s) hc' hd' using 1 <;> congr 1 <;> module
/-- Energy estimate for a finite-time momentum solution. It is used before
any global solution has been constructed. -/
theorem newton_finite_time_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β T : ℝ)
    (hT : 0 < T) (hA : Assumption1 f grad α ε) (hβ : 0 ≤ β)
    (hgrad : ∀ y, HasGradientAt f (grad y) y)
    (x z v : ℝ → E)
    (hx : ∀ t ∈ Set.Ico 0 T, HasDerivAt x (v t) t)
    (hv : ContinuousOn v (Set.Ico 0 T))
    (hvd : DifferentiableOn ℝ v (Set.Ioo 0 T))
    (hz : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z
      ((deriv ε t - α t) • v t - grad (x t)) t)
    (hrel : ∀ t ∈ Set.Ico 0 T, z t = ε t • v t + β • grad (x t)) :
    ∀ t ∈ Set.Ico 0 T, ε t / 2 * ‖v t‖ ^ 2 + f (x t) ≤
      ε 0 / 2 * ‖v 0‖ ^ 2 + f (x 0) := by
  have hgc : ContDiff ℝ 1 grad := comparison_grad_contDiff f grad
    hA.twice_continuously_differentiable hgrad
  have hxc : ContinuousOn x (Set.Ico 0 T) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  have hE : ContinuousOn (fun t => ε t / 2 * ‖v t‖ ^ 2 + f (x t)) (Set.Ico 0 T) :=
    (((hA.epsilon_twice_continuously_differentiable.continuousOn.mono
      Set.Ico_subset_Ici_self).div_const 2).mul (hv.norm.pow 2)).add
      (hA.twice_continuously_differentiable.continuous.comp_continuousOn hxc)
  have hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt
      (fun t => ε t / 2 * ‖v t‖ ^ 2 + f (x t))
      (deriv ε t / 2 * ‖v t‖ ^ 2 - α t * ‖v t‖ ^ 2 -
        β * inner ℝ ((fderiv ℝ grad (x t)) (v t)) (v t)) t := by
    intro t ht
    have he := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
      (by norm_num)).differentiableAt (Ici_mem_nhds ht.1)).hasDerivAt
    have hv' := (hvd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hx' := hx t ⟨ht.1.le, ht.2⟩
    have hg' := ((hgc.differentiable (by norm_num) (x t)).hasFDerivAt).comp_hasDerivAt t hx'
    have hp := (he.smul hv').add (hg'.const_smul β)
    have hzd : HasDerivAt z
        (ε t • deriv v t + deriv ε t • v t + β • (fderiv ℝ grad (x t)) (v t)) t := by
      apply hp.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hrel s ⟨hs.1.le, hs.2⟩
    have heq := hzd.unique (hz t ht)
    have hode : ε t • deriv v t + α t • v t +
        β • (fderiv ℝ grad (x t)) (v t) + grad (x t) = 0 := by
      calc
        _ = (ε t • deriv v t + deriv ε t • v t + β • (fderiv ℝ grad (x t)) (v t)) -
          ((deriv ε t - α t) • v t - grad (x t)) := by module
        _ = 0 := sub_eq_zero.mpr heq
    have hinner := congrArg (fun y : E => inner ℝ y (v t)) hode
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at hinner
    rw [← real_inner_comm (deriv v t) (v t)] at hinner
    have hf := (hgrad (x t)).hasFDerivAt.comp_hasDerivAt t hx'
    have hcalc := ((he.div_const 2).mul hv'.norm_sq).add hf
    convert hcalc using 1
    simp only [InnerProductSpace.toDual_apply_apply]
    nlinarith only [hinner]
  have hanti : AntitoneOn (fun t => ε t / 2 * ‖v t‖ ^ 2 + f (x t)) (Set.Ico 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 T) hE
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 T := by simpa only [interior_Ico] using ht
      exact (hd t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 T := by simpa only [interior_Ico] using ht
      rw [(hd t ht').deriv]
      have he : deriv ε t ≤ 0 := by
        rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht'.1)]
        exact hA.epsilon_antitone.derivWithin_nonpos
      have hp := comparison_hessian_nonnegative f grad α ε hA hgrad (x t) (v t)
      have h1 := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg he (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖v t‖)
      have h2 := mul_nonneg (hA.alpha_nonnegative t ht'.1.le) (sq_nonneg ‖v t‖)
      have h3 := mul_nonneg hβ hp
      linarith
  exact fun t ht => hanti ⟨le_rfl, hT⟩ ht ht.1

end AttouchContinuousNewton
