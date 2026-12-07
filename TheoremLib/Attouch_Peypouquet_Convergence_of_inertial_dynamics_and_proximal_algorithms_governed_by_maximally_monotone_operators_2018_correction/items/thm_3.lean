import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_9
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_lem_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_3
open MeasureTheory
open scoped Pointwise Topology

private theorem perturbed_yosida_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (r : ℝ → ℝ) (hr : ∀ t, 0 < r t) (hrc : Continuous r)
    (x : ℝ → H) (hxc : Continuous x) :
    Continuous (fun t => A.yosidaRegularization hA (r t) (hr t) (x t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let Y (u : ℝ) := A.yosidaRegularization hA (r u) (hr u)
  let b := Y t (x t)
  let p := x t - r t • b
  have hb : b ∈ A p := SetValuedOperator.yosida_selection_mem_original_rem6 A hA _ _ _
  have hshift (u : ℝ) : Y u (p + r u • b) = b := by
    have hp : p ∈ (r u • A).resolvent (p + r u • b) := by
      rw [SetValuedOperator.mem_resolvent_smul_iff, SetValuedOperator.identityAddScaled]
      exact ⟨b, hb, rfl⟩
    have hmem : b ∈ paperYosidaApproximation A (r u) (hr u) (p + r u • b) :=
      ⟨p, hp, by abel⟩
    rw [paperYosidaApproximation_eq_foundation A hA] at hmem
    simp only [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hbound (u : ℝ) : ‖Y u (x u) - b‖ ≤ (1 / r u) * ‖x u - (p + r u • b)‖ := by
    calc
      ‖Y u (x u) - b‖ = ‖Y u (x u) - Y u (p + r u • b)‖ := by rw [hshift]
      _ ≤ (1 / r u) * ‖x u - (p + r u • b)‖ :=
        (SetValuedOperator.yosidaRegularization_properties A hA (r u) (hr u)).2.1 _ _
  have hc : ContinuousAt (fun u => (1 / r u) * ‖x u - (p + r u • b)‖) t := by
    exact (continuousAt_const.div hrc.continuousAt (hr t).ne').mul
      (hxc.continuousAt.sub (continuousAt_const.add (hrc.continuousAt.smul
        continuousAt_const))).norm
  have hzero : x t - (p + r t • b) = 0 := by dsimp [p]; abel
  change Filter.Tendsto (fun u => Y u (x u)) (𝓝 t) (𝓝 b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun u => norm_nonneg _) hbound
  simpa only [hzero, norm_zero, mul_zero] using hc.tendsto

/-! The forced version of Lemma 2.2 / paper equation (65).  Keeping this
calculation separate makes explicit the only new term introduced by the
perturbation. -/
private theorem perturbed_anchor_energy_inequality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (Y : ℝ → H → H)
    (x f : ℝ → H) (lambda : ℝ → ℝ) (alpha t0 : ℝ) (z : H) (hz : z ∈ zeroSet A)
    (hx : ContDiff ℝ 2 x) (hlambda : ∀ t > t0, 0 < lambda t)
    (yosida_selection : ∀ rho (_hrho : 0 < rho) (u : H),
      Y rho u ∈ paperYosidaApproximation A rho _hrho u)
    (equation64 : ∀ t > t0, deriv (deriv x) t + (alpha / t) • deriv x t +
      Y (lambda t) (x t) = f t) :
    ∀ t > t0, deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t +
      (alpha / t) * deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t +
      lambda t * ‖Y (lambda t) (x t)‖ ^ 2 ≤
        ‖deriv x t‖ ^ 2 + ‖x t - z‖ * ‖f t‖ := by
  intro t ht
  have hrho : 0 < lambda t := hlambda t ht
  have hfirst :
      deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t =
        inner ℝ (x t - z) (deriv x t) := by
    have hxt : HasDerivAt x (deriv x t) t :=
      (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    convert ((hxt.sub_const z).norm_sq.const_mul (1 / 2 : ℝ)).deriv using 1 <;> ring
  have hsecond :
      deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t =
        inner ℝ (x t - z) (deriv (deriv x) t) + ‖deriv x t‖ ^ 2 := by
    have hfun : deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) =
        fun s => inner ℝ (x s - z) (deriv x s) := by
      funext s
      have hxs : HasDerivAt x (deriv x s) s :=
        (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
      convert ((hxs.sub_const z).norm_sq.const_mul (1 / 2 : ℝ)).deriv using 1 <;> ring
    rw [hfun]
    have hxt : HasDerivAt x (deriv x t) t :=
      (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hxxt : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    convert (HasDerivAt.inner (𝕜 := ℝ) (hxt.sub_const z) hxxt).deriv using 1 <;> simp
  have hode := congrArg (fun w : H => inner ℝ (x t - z) w) (equation64 t ht)
  have henergy : deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t +
      (alpha / t) * deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t +
      inner ℝ (Y (lambda t) (x t)) (x t - z) =
        ‖deriv x t‖ ^ 2 + inner ℝ (f t) (x t - z) := by
    rw [hfirst, hsecond]
    have hode' : inner ℝ (x t - z) (deriv (deriv x) t) +
        (alpha / t) * inner ℝ (x t - z) (deriv x t) +
        inner ℝ (x t - z) (Y (lambda t) (x t)) = inner ℝ (x t - z) (f t) := by
      simpa only [inner_add_right, inner_smul_right] using hode
    linarith [real_inner_comm (Y (lambda t) (x t)) (x t - z),
      real_inner_comm (f t) (x t - z)]
  rcases yosida_regularization_properties A hA (lambda t) 1 hrho (by norm_num) with
    ⟨_, _, hcoco, _, _, hzeroSet⟩
  have hYx : Y (lambda t) (x t) ∈ paperYosidaApproximation A (lambda t) hrho (x t) :=
    yosida_selection (lambda t) hrho (x t)
  have hYz0 : (0 : H) ∈ paperYosidaApproximation A (lambda t) hrho z := by
    change z ∈ {u | 0 ∈ paperYosidaApproximation A (lambda t) hrho u}
    rwa [← hzeroSet]
  have hlower : lambda t * ‖Y (lambda t) (x t)‖ ^ 2 ≤
      inner ℝ (Y (lambda t) (x t)) (x t - z) := by
    simpa using hcoco (x t) z (Y (lambda t) (x t)) 0 hYx hYz0
  have hforce : inner ℝ (f t) (x t - z) ≤ ‖x t - z‖ * ‖f t‖ := by
    calc
      inner ℝ (f t) (x t - z) ≤ |inner ℝ (f t) (x t - z)| := le_abs_self _
      _ ≤ ‖f t‖ * ‖x t - z‖ := abs_real_inner_le_norm _ _
      _ = ‖x t - z‖ * ‖f t‖ := by ring
  linarith

/-! The numerical margin used when absorbing the forced velocity term in
equation (66). -/
private theorem epsilon_gt_twice_forced_beta {alpha epsilon : ℝ}
    (halpha : 2 < alpha) (hepsilon : 2 / (alpha - 2) < epsilon) :
    2 * ((1 + epsilon) / alpha) < epsilon := by
  have ha : 0 < alpha := by linarith
  have hd : 0 < alpha - 2 := by linarith
  have hmul : 2 < epsilon * (alpha - 2) := (div_lt_iff₀ hd).mp hepsilon
  calc
    2 * ((1 + epsilon) / alpha) = (2 * (1 + epsilon)) / alpha := by ring
    _ < epsilon := (div_lt_iff₀ ha).mpr (by nlinarith)

/-! The forced version of paper (66).  The Yosida term is handled by Young's
inequality; it is not eliminated by a purported algebraic identity. -/
private theorem forced_g_differential_inequality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (Y : ℝ → H → H)
    (x f : ℝ → H) (alpha epsilon t0 : ℝ) (z : H) (hz : z ∈ zeroSet A)
    (hx : ContDiff ℝ 2 x) (ht0 : 0 < t0) (halpha : 0 < alpha) (hepsilon : 0 < epsilon)
    (hlambda : ∀ t > t0, 0 < (1 + epsilon) * t ^ 2 / alpha ^ 2)
    (yosida_selection : ∀ rho (_hrho : 0 < rho) (u : H),
      Y rho u ∈ paperYosidaApproximation A rho _hrho u)
    (equation64 : ∀ t > t0, deriv (deriv x) t + (alpha / t) • deriv x t +
      Y ((1 + epsilon) * t ^ 2 / alpha ^ 2) (x t) = f t) :
    ∀ t > t0,
      deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t +
          (alpha / t) * deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t +
          epsilon * ‖deriv x t‖ ^ 2 + ((1 + epsilon) / alpha) * t *
            deriv (fun s => ‖deriv x s‖ ^ 2) t ≤
        ‖x t - z‖ * ‖f t‖ + 2 * ((1 + epsilon) / alpha) * t *
          ‖deriv x t‖ * ‖f t‖ := by
  intro t ht
  let lam : ℝ := (1 + epsilon) * t ^ 2 / alpha ^ 2
  let beta : ℝ := (1 + epsilon) / alpha
  have h65 := perturbed_anchor_energy_inequality A hA Y x f
    (fun s => (1 + epsilon) * s ^ 2 / alpha ^ 2) alpha t0 z hz hx hlambda
    yosida_selection equation64 t ht
  have htpos : 0 < t := by
    exact lt_trans ht0 ht
  have hbeta : 0 < beta := by
    dsimp [beta]
    positivity
  have hab : alpha * beta = 1 + epsilon := by
    dsimp [beta]
    field_simp [ne_of_gt halpha]
  have hg : deriv (fun s => ‖deriv x s‖ ^ 2) t =
      2 * inner ℝ (deriv x t) (deriv (deriv x) t) := by
    have hdx : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    simpa using hdx.norm_sq.deriv
  have hode := congrArg (fun q : H => inner ℝ (deriv x t) q) (equation64 t ht)
  have hode' : inner ℝ (deriv x t) (deriv (deriv x) t) +
      (alpha / t) * ‖deriv x t‖ ^ 2 +
      inner ℝ (deriv x t) (Y lam (x t)) = inner ℝ (deriv x t) (f t) := by
    dsimp [lam]
    simpa only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] using hode
  have hyoung : 2 * beta * t * ‖deriv x t‖ * ‖Y lam (x t)‖ ≤
      lam * ‖Y lam (x t)‖ ^ 2 + (1 + epsilon) * ‖deriv x t‖ ^ 2 := by
    have hfac : 0 ≤ (1 + epsilon) / alpha ^ 2 := by positivity
    have hs : 0 ≤ (1 + epsilon) / alpha ^ 2 *
        (t * ‖Y lam (x t)‖ - alpha * ‖deriv x t‖) ^ 2 := mul_nonneg hfac (sq_nonneg _)
    have hid : lam * ‖Y lam (x t)‖ ^ 2 + (1 + epsilon) * ‖deriv x t‖ ^ 2 -
        2 * beta * t * ‖deriv x t‖ * ‖Y lam (x t)‖ =
        (1 + epsilon) / alpha ^ 2 *
          (t * ‖Y lam (x t)‖ - alpha * ‖deriv x t‖) ^ 2 := by
      dsimp [lam, beta]
      field_simp [ne_of_gt halpha]
      ring
    linarith
  have hYlower : -‖deriv x t‖ * ‖Y lam (x t)‖ ≤
      inner ℝ (deriv x t) (Y lam (x t)) := by
    nlinarith [neg_le_abs (inner ℝ (deriv x t) (Y lam (x t))),
      abs_real_inner_le_norm (deriv x t) (Y lam (x t))]
  have hforce : inner ℝ (deriv x t) (f t) ≤ ‖deriv x t‖ * ‖f t‖ := by
    exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
  have hmain : epsilon * ‖deriv x t‖ ^ 2 + beta * t *
      deriv (fun s => ‖deriv x s‖ ^ 2) t ≤
      lam * ‖Y lam (x t)‖ ^ 2 - ‖deriv x t‖ ^ 2 +
        2 * beta * t * ‖deriv x t‖ * ‖f t‖ := by
    rw [hg]
    have hode_mult := congrArg (fun r : ℝ => 2 * beta * t * r) hode'
    have hdiv : t * (alpha / t) = alpha := by
      field_simp [htpos.ne']
    have hode_mult' :
        2 * beta * t * inner ℝ (deriv x t) (deriv (deriv x) t) +
          2 * beta * alpha * ‖deriv x t‖ ^ 2 +
          2 * beta * t * inner ℝ (deriv x t) (Y lam (x t)) =
          2 * beta * t * inner ℝ (deriv x t) (f t) := by
      calc
        _ = 2 * beta * t * (inner ℝ (deriv x t) (deriv (deriv x) t) +
            (alpha / t) * ‖deriv x t‖ ^ 2 +
            inner ℝ (deriv x t) (Y lam (x t))) := by
              field_simp [htpos.ne']
        _ = _ := hode_mult
    nlinarith [mul_le_mul_of_nonneg_left hYlower (by positivity : 0 ≤ 2 * beta * t),
      mul_le_mul_of_nonneg_left hforce (by positivity : 0 ≤ 2 * beta * t), hyoung, hode_mult']
  dsimp [lam] at hmain
  dsimp [beta] at hmain ⊢
  linarith

/-! The scalar Young absorption used to pass from (66) to its weighted
form.  Keeping the algebra independent of the Hilbert-space calculation makes
the coefficient bookkeeping in (68) explicit. -/
private theorem forced_young_absorption
    {beta epsilon theta t v q : ℝ}
    (hepsilon : 0 < epsilon) (htheta : 0 < theta) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hq : 0 ≤ q) :
    2 * beta * t * v * q ≤ epsilon * theta * v ^ 2 +
      (beta ^ 2 / (epsilon * theta)) * t ^ 2 * q ^ 2 := by
  have hden : 0 < epsilon * theta := mul_pos hepsilon htheta
  have hsqrt : (Real.sqrt (epsilon * theta)) ^ 2 = epsilon * theta :=
    Real.sq_sqrt hden.le
  have hsqrt_ne : Real.sqrt (epsilon * theta) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hden)
  calc
    2 * beta * t * v * q =
        2 * (Real.sqrt (epsilon * theta) * v) *
          (beta * t * q / Real.sqrt (epsilon * theta)) := by
            field_simp [hsqrt_ne]
    _ ≤ (Real.sqrt (epsilon * theta) * v) ^ 2 +
          (beta * t * q / Real.sqrt (epsilon * theta)) ^ 2 :=
      two_mul_le_add_sq _ _
    _ = epsilon * theta * v ^ 2 +
          (beta ^ 2 / (epsilon * theta)) * t ^ 2 * q ^ 2 := by
      rw [div_pow, hsqrt]
      field_simp [hden.ne']
      rw [hsqrt]
      ring

/-! Product rules used in the finite-horizon integration of the forced
energy inequality (68).  They are kept separate so the interval calculation
can rewrite its derivative terms without any pointwise differentiability
bookkeeping. -/
private theorem deriv_time_mul_deriv
    (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (s : ℝ) :
    deriv (fun r => r * deriv h r) s = s * deriv (deriv h) s + deriv h s := by
  have hd : HasDerivAt (deriv h) (deriv (deriv h) s) s :=
    (hh.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hp := (hasDerivAt_id s).mul hd
  simpa [id, add_comm] using hp.deriv

private theorem deriv_beta_time_sq_mul
    (beta : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (s : ℝ) :
    deriv (fun r => beta * r ^ 2 * g r) s =
      2 * beta * s * g s + beta * s ^ 2 * deriv g s := by
  have hg' : HasDerivAt g (deriv g s) s :=
    hg.contDiffAt.differentiableAt_one.hasDerivAt
  have hsquare : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa [id] using (hasDerivAt_id s).pow 2
  have hp : HasDerivAt (fun r : ℝ => beta * (r ^ 2 * g r))
      (beta * (2 * s * g s + s ^ 2 * deriv g s)) s := by
    simpa [id] using ((hsquare.mul hg').const_mul beta)
  convert hp.deriv using 1 <;> ring

/-! A finite-horizon integration wrapper for the forced energy inequality.
It deliberately keeps the dissipative term as an arbitrary integrable
function, so that the pointwise algebra and the FTC step stay independent. -/
private theorem forced_energy_interval_estimate
    (P G F Q : ℝ → ℝ) (t0 T : ℝ) (hT : t0 ≤ T)
    (hP_ac : AbsolutelyContinuousOnInterval P t0 T)
    (hG : IntervalIntegrable G volume t0 T)
    (hF : IntervalIntegrable F volume t0 T)
    (hQ : IntervalIntegrable Q volume t0 T)
    (hpoint : deriv P + G ≤ᵐ[volume.restrict (Set.Icc t0 T)] F + Q) :
    P T + (∫ s in t0..T, G s) ≤
      P t0 + (∫ s in t0..T, F s) + (∫ s in t0..T, Q s) := by
  have hleft : IntervalIntegrable (deriv P + G) volume t0 T :=
    hP_ac.intervalIntegrable_deriv.add hG
  have hright : IntervalIntegrable (F + Q) volume t0 T := hF.add hQ
  have hint := intervalIntegral.integral_mono_ae_restrict hT hleft hright hpoint
  change (∫ s in t0..T, deriv P s + G s) ≤
    (∫ s in t0..T, F s + Q s) at hint
  rw [intervalIntegral.integral_add hP_ac.intervalIntegrable_deriv hG,
    hP_ac.integral_deriv_eq_sub,
    intervalIntegral.integral_add hF hQ] at hint
  linarith

/-! Theorem 4.1: weak convergence under continuous perturbations. -/
set_option maxHeartbeats 1000000 in
theorem perturbed_continuous_inertial_weak_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (Y : ℝ → H → H) (x f : ℝ → H) (t0 alpha epsilon : ℝ)
    (hS : (zeroSet A).Nonempty) (ht0 : 0 < t0) (halpha : 2 < alpha) (hepsilon : 2/(alpha-2) < epsilon)
    (hf2 : IntegrableOn (fun t => t^3 * ‖f t‖^2) (Set.Ici t0))
    (hf1 : IntegrableOn (fun t => t * ‖f t‖) (Set.Ici t0))
    (yosida_selection : ∀ rho (_hrho : 0 < rho) u,
      Y rho u ∈ paperYosidaApproximation A rho _hrho u)
    (hx : ContDiff ℝ 2 x)
    (equation64 : ∀ t > t0, deriv (deriv x) t + (alpha / t) • deriv x t +
      Y ((1 + epsilon) * t^2 / alpha^2) (x t) = f t) :
    (∃ z ∈ zeroSet A, Filter.Tendsto (fun t => toWeakSpace ℝ H (x t)) Filter.atTop (nhds (toWeakSpace ℝ H z))) ∧
      (∃ C, ∀ t ≥ t0, ‖deriv x t‖ ≤ C/t) := by
  have halpha0 : 0 < alpha := by linarith
  have halpha2 : 0 < alpha ^ 2 := sq_pos_of_pos halpha0
  have hepsilon0 : 0 < epsilon := by
    have hden : 0 < alpha - 2 := by linarith
    have hquot : 0 < 2 / (alpha - 2) := div_pos (by norm_num) hden
    linarith
  have hbeta_margin : 2 * ((1 + epsilon) / alpha) < epsilon :=
    epsilon_gt_twice_forced_beta halpha hepsilon
  have hlambda : ∀ t > t0, 0 < (1 + epsilon) * t ^ 2 / alpha ^ 2 := by
    intro t ht
    have htpos : 0 < t := lt_trans ht0 ht
    have hone : 0 < 1 + epsilon := by linarith
    exact div_pos (mul_pos hone (sq_pos_of_pos htpos)) halpha2
  rcases hS with ⟨z, hz⟩
  have h65 := perturbed_anchor_energy_inequality A hA Y x f
    (fun t => (1 + epsilon) * t ^ 2 / alpha ^ 2) alpha t0 z hz hx hlambda
    yosida_selection equation64
  have h66 := forced_g_differential_inequality A hA Y x f alpha epsilon t0 z hz hx ht0
    halpha0 hepsilon0 hlambda yosida_selection equation64
  let beta : ℝ := (1 + epsilon) / alpha
  let theta : ℝ := (epsilon - 2 * beta) / (2 * epsilon)
  have hbeta_pos : 0 < beta := by
    dsimp [beta]
    positivity
  have hmargin : 0 < epsilon - 2 * beta := by
    dsimp [beta]
    linarith [hbeta_margin]
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact div_pos hmargin (mul_pos (by norm_num) hepsilon0)
  have htheta_lt_one : theta < 1 := by
    have hden : 0 < 2 * epsilon := mul_pos (by norm_num) hepsilon0
    apply (div_lt_iff₀ hden).mpr
    dsimp [theta]
    nlinarith [hbeta_pos]
  have hremaining_margin : 0 < epsilon * (1 - theta) - 2 * beta := by
    have hden : 2 * epsilon ≠ 0 := ne_of_gt (mul_pos (by norm_num) hepsilon0)
    dsimp [theta]
    field_simp [hden]
    nlinarith [hmargin]
  have h66_young : ∀ t > t0,
      deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t +
          (alpha / t) * deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t +
          epsilon * (1 - theta) * ‖deriv x t‖ ^ 2 + beta * t *
            deriv (fun s => ‖deriv x s‖ ^ 2) t ≤
        ‖x t - z‖ * ‖f t‖ +
          (beta ^ 2 / (epsilon * theta)) * t ^ 2 * ‖f t‖ ^ 2 := by
    intro t ht
    have ht_nonneg : 0 ≤ t := (le_of_lt (lt_trans ht0 ht))
    have hYoung := forced_young_absorption (beta := beta) (epsilon := epsilon)
      (theta := theta) (t := t) (v := ‖deriv x t‖) (q := ‖f t‖)
      hepsilon0 htheta_pos ht_nonneg (norm_nonneg (deriv x t)) (norm_nonneg (f t))
    have h66t := h66 t ht
    nlinarith
  let h (t : ℝ) := (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
  let g (t : ℝ) := ‖deriv x t‖ ^ 2
  let P (t : ℝ) := t * deriv h t + (alpha - 1) * h t + beta * t ^ 2 * g t
  let G (t : ℝ) := (epsilon * (1 - theta) - 2 * beta) * t * g t
  let b (t : ℝ) := t * ‖f t‖
  let F (t : ℝ) := b t * ‖x t - z‖
  let Q (t : ℝ) := (beta ^ 2 / (epsilon * theta)) * (t ^ 3 * ‖f t‖ ^ 2)
  have hh : ContDiff ℝ 2 h :=
    contDiff_const.mul (ContDiff.norm_sq ℝ (hx.sub contDiff_const))
  have hdh : ContDiff ℝ 1 (deriv h) :=
    contDiff_iff_contDiffAt.mpr (fun _ => hh.contDiffAt.derivWithin (m := 1) (by norm_num))
  have hv : ContDiff ℝ 1 (deriv x) :=
    contDiff_iff_contDiffAt.mpr (fun _ => hx.contDiffAt.derivWithin (m := 1) (by norm_num))
  have hg : ContDiff ℝ 1 g := ContDiff.norm_sq ℝ hv
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hid : ContDiff ℝ 1 (fun t : ℝ => t) := contDiff_id
  have hPd1 : ContDiff ℝ 1 (fun t => t * deriv h t) := hid.mul hdh
  have hPd3 : ContDiff ℝ 1 (fun t => beta * t ^ 2 * g t) :=
    (ContDiff.mul contDiff_const (hid.pow 2)).mul hg
  have hP : ContDiff ℝ 1 P :=
    (hPd1.add (ContDiff.mul contDiff_const hh1)).add hPd3
  have hG : Continuous G := (continuous_const.mul continuous_id).mul hg.continuous
  have hb_nonneg (t : ℝ) (ht : t0 ≤ t) : 0 ≤ b t :=
    mul_nonneg (ht0.trans_le ht).le (norm_nonneg _)
  have hb_local (T : ℝ) (hT : t0 ≤ T) : IntervalIntegrable b volume t0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf1.mono_set Set.Icc_subset_Ici_self)
  have hQi : IntegrableOn Q (Set.Ici t0) := hf2.const_mul _
  have hQ_nonneg (t : ℝ) (ht : t0 ≤ t) : 0 ≤ Q t := by
    have ht' := ht0.trans_le ht
    dsimp [Q]
    positivity
  have h68 (T : ℝ) (hT : t0 ≤ T) :
      P T + (∫ t in t0..T, G t) ≤ P t0 + (∫ t in t0..T, F t) + (∫ t in t0..T, Q t) := by
    apply forced_energy_interval_estimate P G F Q t0 T hT
      hP.contDiffOn.absolutelyContinuousOnInterval (hG.intervalIntegrable _ _)
    · exact (hb_local T hT).mul_continuousOn (hx.continuous.sub continuous_const).norm.continuousOn
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hQi.mono_set Set.Icc_subset_Ici_self)
    · apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [volume.ae_ne t0] with t htne ht
      have ht' : t0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have htpos : 0 < t := ht0.trans ht'
      have hdP : deriv P t = t * deriv (deriv h) t + alpha * deriv h t +
          2 * beta * t * g t + beta * t ^ 2 * deriv g t := by
        have hd1 := (hh.differentiable (by norm_num) t).hasDerivAt
        have hd2 := (hPd1.differentiable (by norm_num) t).hasDerivAt
        rw [deriv_time_mul_deriv h hh t] at hd2
        have hd3 := (hPd3.differentiable (by norm_num) t).hasDerivAt
        rw [deriv_beta_time_sq_mul beta g hg t] at hd3
        convert ((hd2.add (hd1.const_mul (alpha - 1))).add hd3).deriv using 1 <;> ring
      have htalpha : t * (alpha / t) = alpha := by field_simp [htpos.ne']
      have hlocal := mul_le_mul_of_nonneg_left (h66_young t ht') htpos.le
      change t * (deriv (deriv h) t + (alpha / t) * deriv h t +
          epsilon * (1 - theta) * g t + beta * t * deriv g t) ≤ _ at hlocal
      rw [mul_add, mul_add, mul_add, ← mul_assoc t (alpha / t), htalpha] at hlocal
      change deriv P t + G t ≤ F t + Q t
      rw [hdP]
      dsimp [G, F, Q, b]
      nlinarith only [hlocal]
  have hab : alpha * beta = 1 + epsilon := by
    dsimp [beta]
    field_simp [halpha0.ne']
  have hco : 0 < (alpha - 1) / 2 - 1 / (2 * beta) := by
    have hab' : (alpha - 1) * beta = 1 + epsilon - beta := by linarith [hab]
    have hlt : 1 / (2 * beta) < (alpha - 1) / 2 :=
      (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hab', hmargin, hbeta_pos])
    exact sub_pos.mpr hlt
  let c : ℝ := min (beta / 2) ((alpha - 1) / 2 - 1 / (2 * beta))
  have hc : 0 < c := lt_min (by positivity) hco
  have hcoercive (t : ℝ) (ht : t0 ≤ t) :
      c * ‖x t - z‖ ^ 2 + c * (t * ‖deriv x t‖) ^ 2 ≤ P t := by
    let r := ‖x t - z‖
    let w := t * ‖deriv x t‖
    have htpos := ht0.trans_le ht
    have hfirst : deriv h t = inner ℝ (x t - z) (deriv x t) := by
      have hd := (hx.differentiable (by norm_num) t).hasDerivAt
      convert ((hd.sub_const z).norm_sq.const_mul (1 / 2 : ℝ)).deriv using 1 <;> ring
    have hw : ‖t • deriv x t‖ = w := by simp [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg htpos.le]
    have hinner : -(r * w) ≤ t * deriv h t := by
      rw [hfirst, ← real_inner_smul_right, ← hw]
      have hi := abs_real_inner_le_norm (x t - z) (t • deriv x t)
      have hn := neg_le_abs (inner ℝ (x t - z) (t • deriv x t))
      linarith only [hi, hn]
    have hyoung : r * w ≤ r ^ 2 / (2 * beta) + (beta / 2) * w ^ 2 := by
      have hsq := sq_nonneg (r - beta * w)
      have hb2 : 0 < 2 * beta := by positivity
      refine ((le_div_iff₀ hb2).mpr (show r * w * (2 * beta) ≤ r ^ 2 + beta ^ 2 * w ^ 2 by
        nlinarith only [hsq])).trans_eq ?_
      field_simp [hbeta_pos.ne']
    have hcr := mul_le_mul_of_nonneg_right
      (min_le_right (beta / 2) ((alpha - 1) / 2 - 1 / (2 * beta))) (sq_nonneg r)
    have hcw := mul_le_mul_of_nonneg_right
      (min_le_left (beta / 2) ((alpha - 1) / 2 - 1 / (2 * beta))) (sq_nonneg w)
    change c * r ^ 2 ≤ _ at hcr
    change c * w ^ 2 ≤ _ at hcw
    change c * r ^ 2 + c * w ^ 2 ≤ t * deriv h t + (alpha - 1) * ((1 / 2 : ℝ) * r ^ 2) +
      beta * t ^ 2 * ‖deriv x t‖ ^ 2
    have hw2 : beta * t ^ 2 * ‖deriv x t‖ ^ 2 = beta * w ^ 2 := by dsimp [w]; ring
    rw [hw2]
    calc
      c * r ^ 2 + c * w ^ 2 ≤
          ((alpha - 1) / 2 - 1 / (2 * beta)) * r ^ 2 + (beta / 2) * w ^ 2 :=
        add_le_add hcr hcw
      _ = -(r ^ 2 / (2 * beta) + (beta / 2) * w ^ 2) +
          (alpha - 1) * (1 / 2 * r ^ 2) + beta * w ^ 2 := by ring
      _ ≤ _ := add_le_add_left (add_le_add_left ((neg_le_neg hyoung).trans hinner) _) _
  have hP_nonneg (t : ℝ) (ht : t0 ≤ t) : 0 ≤ P t :=
    (by positivity : 0 ≤ c * ‖x t - z‖ ^ 2 + c * (t * ‖deriv x t‖) ^ 2).trans
      (hcoercive t ht)
  have htail_bound {q : ℝ → ℝ} (hqi : IntegrableOn q (Set.Ici t0))
      (hqn : ∀ t ≥ t0, 0 ≤ q t) (T : ℝ) (hT : t0 ≤ T) :
      (∫ t in t0..T, q t) ≤ ∫ t in Set.Ici t0, q t := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hqi
      ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall hqn))
      (Filter.Eventually.of_forall (fun _ ht => ht.1.le))
  let C₀ := P t0 + (∫ t in Set.Ici t0, Q t) + (∫ t in Set.Ici t0, b t)
  let u (t : ℝ) := max (P t) 0
  let B (t : ℝ) := (1 / c) * b t
  have hu (t : ℝ) (ht : t0 ≤ t) : u t = P t := max_eq_left (hP_nonneg t ht)
  have hBi : IntegrableOn B (Set.Ici t0) := hf1.const_mul _
  have hBn (t : ℝ) (ht : t0 ≤ t) : 0 ≤ B t :=
    mul_nonneg (by positivity) (hb_nonneg t ht)
  have hC₀ : 0 ≤ C₀ := by
    have hQ := setIntegral_nonneg (μ := volume) measurableSet_Ici hQ_nonneg
    have hb := setIntegral_nonneg (μ := volume) measurableSet_Ici hb_nonneg
    exact add_nonneg (add_nonneg (hP_nonneg t0 le_rfl) hQ) hb
  have hgronwall (T : ℝ) (hT : t0 ≤ T) :
      u T ≤ C₀ + ∫ t in t0..T, B t * u t := by
    have hF : ∀ t ∈ Set.Icc t0 T, F t ≤ b t + B t * u t := by
      intro t ht
      have hr := hcoercive t ht.1
      have hw : 0 ≤ c * (t * ‖deriv x t‖) ^ 2 := by positivity
      have hr' : ‖x t - z‖ ^ 2 ≤ P t / c := (le_div_iff₀ hc).mpr (by nlinarith only [hr, hw])
      have hr'' : ‖x t - z‖ ≤ 1 + P t / c := by nlinarith only [hr', sq_nonneg (‖x t - z‖ - 1)]
      have hm := mul_le_mul_of_nonneg_left hr'' (hb_nonneg t ht.1)
      rw [hu t ht.1]
      dsimp [F, B]
      convert hm using 1 <;> ring
    have hBu : IntervalIntegrable (fun t => B t * u t) volume t0 T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hBi.mono_set Set.Icc_subset_Ici_self)).mul_continuousOn
        (hP.continuous.max continuous_const).continuousOn
    have hF_i : IntervalIntegrable F volume t0 T := (hb_local T hT).mul_continuousOn
      (hx.continuous.sub continuous_const).norm.continuousOn
    have hFm := intervalIntegral.integral_mono_on hT hF_i ((hb_local T hT).add hBu) hF
    change (∫ t in t0..T, F t) ≤ ∫ t in t0..T, b t + B t * u t at hFm
    rw [intervalIntegral.integral_add (hb_local T hT) hBu] at hFm
    have hGn := intervalIntegral.integral_nonneg hT (μ := volume) (f := G) (fun t ht =>
      mul_nonneg (mul_nonneg hremaining_margin.le (ht0.trans_le ht.1).le) (sq_nonneg _))
    have hQ := htail_bound hQi hQ_nonneg T hT
    have hb := htail_bound hf1 hb_nonneg T hT
    rw [hu T hT]
    dsimp [C₀]
    linarith only [h68 T hT, hFm, hGn, hQ, hb]
  have hgr := integral_gronwall_nonnegative_coefficient u B C₀ t0 (fun _ => le_max_right _ _)
    (hP.continuous.max continuous_const) hBi
    ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall hBn)) hgronwall
  let M := C₀ * Real.exp (∫ t in Set.Ici t0, B t)
  have hM : 0 ≤ M := mul_nonneg hC₀ (Real.exp_pos _).le
  have hPu (t : ℝ) (ht : t0 ≤ t) : P t ≤ M := by
    rw [← hu t ht]
    exact (hgr t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (htail_bound hBi hBn t ht)) hC₀)
  let R := Real.sqrt (M / c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = M / c := Real.sq_sqrt (div_nonneg hM hc.le)
  have hbounds (t : ℝ) (ht : t0 ≤ t) :
      ‖x t - z‖ ≤ R ∧ t * ‖deriv x t‖ ≤ R := by
    have hsum := (hcoercive t ht).trans (hPu t ht)
    have hx2 : ‖x t - z‖ ^ 2 ≤ M / c := (le_div_iff₀ hc).mpr (by
      nlinarith only [hsum, mul_nonneg hc.le (sq_nonneg (t * ‖deriv x t‖))])
    have hv2 : (t * ‖deriv x t‖) ^ 2 ≤ M / c := (le_div_iff₀ hc).mpr (by
      nlinarith only [hsum, mul_nonneg hc.le (sq_nonneg ‖x t - z‖)])
    rw [← hRsq] at hx2 hv2
    exact ⟨le_of_sq_le_sq hx2 hR, le_of_sq_le_sq hv2 hR⟩
  refine ⟨?_, ⟨R, fun t ht => (le_div_iff₀ (ht0.trans_le ht)).mpr (by
    simpa only [mul_comm] using (hbounds t ht).2)⟩⟩
  have hFi_le (T : ℝ) (hT : t0 ≤ T) :
      (∫ t in t0..T, F t) ≤ R * ∫ t in Set.Ici t0, b t := by
    have hF_i : IntervalIntegrable F volume t0 T := (hb_local T hT).mul_continuousOn
      (hx.continuous.sub continuous_const).norm.continuousOn
    calc
      (∫ t in t0..T, F t) ≤ ∫ t in t0..T, R * b t := by
        apply intervalIntegral.integral_mono_on hT hF_i ((hb_local T hT).const_mul R)
        intro t ht
        simpa [F, mul_comm] using mul_le_mul_of_nonneg_left (hbounds t ht.1).1 (hb_nonneg t ht.1)
      _ ≤ R * ∫ t in Set.Ici t0, b t := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (htail_bound hf1 hb_nonneg T hT) hR
  let C₁ := P t0 + R * (∫ t in Set.Ici t0, b t) + (∫ t in Set.Ici t0, Q t)
  have hGi : IntegrableOn G (Set.Ici t0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded C₁ t0
      (fun T => (hG.intervalIntegrable t0 T).1) Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop t0] with T hT
    have hnorm : (∫ t in t0..T, ‖G t‖) = ∫ t in t0..T, G t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have hn := mul_nonneg (mul_nonneg hremaining_margin.le (ht0.trans_le ht.1).le)
        (sq_nonneg ‖deriv x t‖)
      exact Real.norm_of_nonneg hn
    rw [hnorm]
    dsimp [C₁]
    linarith only [h68 T hT, hP_nonneg T hT, hFi_le T hT, htail_bound hQi hQ_nonneg T hT]
  have hgi : IntegrableOn (fun t => t * g t) (Set.Ici t0) := by
    have heq : (fun t => (epsilon * (1 - theta) - 2 * beta)⁻¹ * G t) =
        (fun t => t * g t) := by
      funext t
      dsimp [G]
      field_simp [hremaining_margin.ne']
    rw [← heq]
    exact hGi.const_mul _
  let lam (t : ℝ) := (1 + epsilon) * t ^ 2 / alpha ^ 2
  let res (t : ℝ) := lam t • Y (lam t) (x t)
  let diss (t : ℝ) := t * lam t * ‖Y (lam t) (x t)‖ ^ 2
  have hlam (t : ℝ) (ht : t0 ≤ t) : 0 < lam t := by
    dsimp [lam]
    exact div_pos (mul_pos (by linarith) (sq_pos_of_pos (ht0.trans_le ht))) halpha2
  have hlamcont : Continuous lam := by dsimp [lam]; fun_prop
  have hYcont : ContinuousOn (fun t => Y (lam t) (x t)) (Set.Ici t0) := by
    let clamp (t : ℝ) := max t0 t
    have hclamp : Continuous clamp := continuous_const.max continuous_id
    let r (t : ℝ) := lam (clamp t)
    let xt (t : ℝ) := x (clamp t)
    have hr (t : ℝ) : 0 < r t := hlam _ (le_max_left _ _)
    have hcont := perturbed_yosida_continuous A hA r hr
      (hlamcont.comp hclamp) xt (hx.continuous.comp hclamp)
    refine hcont.continuousOn.congr ?_
    intro t ht
    have hp := yosida_selection (lam t) (hlam t ht) (x t)
    rw [paperYosidaApproximation_eq_foundation A hA,
      Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hp
    refine hp.trans ?_
    let eval (u : Set.Ici t0) := A.yosidaRegularization hA (lam u) (hlam u u.property) (x u)
    exact congrArg eval (Subtype.ext (max_eq_right ht) :
      (⟨clamp t, le_max_left t0 t⟩ : Set.Ici t0) = ⟨t, ht⟩).symm
  have hdisscont : ContinuousOn diss (Set.Ici t0) := by
    exact (continuous_id.continuousOn.mul hlamcont.continuousOn).mul (hYcont.norm.pow 2)
  have hanchor (w : H) (hw : w ∈ zeroSet A) :
      (∃ l : ℝ, Filter.Tendsto (fun t => (1 / 2 : ℝ) * ‖x t - w‖ ^ 2)
        Filter.atTop (nhds l)) ∧ IntegrableOn diss (Set.Ici t0) := by
    let a (t : ℝ) := (1 / 2 : ℝ) * ‖x t - w‖ ^ 2
    let k (t : ℝ) := t * g t + (R + ‖z - w‖) * b t
    have ha : ContDiff ℝ 2 a :=
      contDiff_const.mul (ContDiff.norm_sq ℝ (hx.sub contDiff_const))
    have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
    have had : ContDiff ℝ 1 (deriv a) :=
      contDiff_iff_contDiffAt.mpr (fun _ => ha.contDiffAt.derivWithin (m := 1) (by norm_num))
    have hdeq (t : ℝ) (ht : t0 ≤ t) : derivWithin a (Set.Ici t0) t = deriv a t :=
      (ha.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici t0 t ht)
    have ha_ac (T : ℝ) (hT : t0 ≤ T) :
        AbsolutelyContinuousOnInterval (derivWithin a (Set.Ici t0)) t0 T := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      refine had.contDiffOn.congr (fun t ht => hdeq t ?_)
      rw [Set.uIcc_of_le hT] at ht
      exact ht.1
    have hki : IntegrableOn k (Set.Ici t0) := hgi.add (hf1.const_mul _)
    have hkn (t : ℝ) (ht : t0 ≤ t) : 0 ≤ k t :=
      add_nonneg (mul_nonneg (ht0.trans_le ht).le (sq_nonneg _))
        (mul_nonneg (add_nonneg hR (norm_nonneg _)) (hb_nonneg t ht))
    have hineq : ∀ᵐ t ∂volume.restrict (Set.Ioi t0),
        t * deriv (derivWithin a (Set.Ici t0)) t + alpha * derivWithin a (Set.Ici t0) t +
          diss t ≤ k t := by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      filter_upwards with t ht
      have htpos : 0 < t := ht0.trans ht
      have heq : deriv (derivWithin a (Set.Ici t0)) t = deriv (deriv a) t := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Ici_mem_nhds ht] with s hs using hdeq s hs
      have hdw : ‖x t - w‖ ≤ R + ‖z - w‖ := by
        calc
          ‖x t - w‖ = ‖(x t - z) + (z - w)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖x t - z‖ + ‖z - w‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (hbounds t ht.le).1 _
      have h65w := perturbed_anchor_energy_inequality A hA Y x f lam alpha t0 w hw hx
        hlambda yosida_selection equation64 t ht
      have h65w' : deriv (deriv a) t + (alpha / t) * deriv a t +
          lam t * ‖Y (lam t) (x t)‖ ^ 2 ≤ g t + ‖x t - w‖ * ‖f t‖ := h65w
      have hm := mul_le_mul_of_nonneg_left h65w' htpos.le
      have hforce := mul_le_mul_of_nonneg_right hdw (hb_nonneg t ht.le)
      have htalpha : t * (alpha / t) = alpha := by field_simp [htpos.ne']
      rw [mul_add, mul_add, ← mul_assoc t (alpha / t), htalpha] at hm
      rw [hdeq t ht.le, heq]
      dsimp [diss, k, b] at *
      nlinarith only [hm, hforce]
    obtain ⟨_, hlim, hdi⟩ := weighted_differential_inequality a diss k t0 alpha ht0
      (by linarith) (fun t ht => mul_nonneg (mul_nonneg (ht0.trans_le ht).le (hlam t ht).le)
        (sq_nonneg _)) hkn ha1.contDiffOn ha_ac
      (hdisscont.aestronglyMeasurable measurableSet_Ici)
      ⟨0, fun _ _ => by dsimp [a]; positivity⟩ hineq hki
    exact ⟨hlim, hdi⟩
  have hdist (w : H) (hw : w ∈ zeroSet A) :
      ∃ l : ℝ, Filter.Tendsto (fun t => ‖x t - w‖) Filter.atTop (nhds l) := by
    obtain ⟨l, hl⟩ := (hanchor w hw).1
    refine ⟨Real.sqrt (2 * l), ?_⟩
    have hlim := (Real.continuous_sqrt.continuousAt (x := 2 * l)).tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hl : Filter.Tendsto
        (fun t => 2 * ((1 / 2 : ℝ) * ‖x t - w‖ ^ 2)) Filter.atTop (nhds (2 * l)))
    apply hlim.congr
    intro t
    change Real.sqrt (2 * ((1 / 2 : ℝ) * ‖x t - w‖ ^ 2)) = ‖x t - w‖
    rw [show 2 * ((1 / 2 : ℝ) * ‖x t - w‖ ^ 2) = ‖x t - w‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  apply opialContinuousPaperFormulation (zeroSet A) x ⟨z, hz⟩ hdist
  have hweighted (t : ℝ) (ht : t0 ≤ t) :
      t * diss t = (alpha ^ 2 / (1 + epsilon)) * ‖res t‖ ^ 2 := by
    rw [show ‖res t‖ = lam t * ‖Y (lam t) (x t)‖ by
      simp [res, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam t ht)]]
    have hl : (alpha ^ 2 / (1 + epsilon)) * lam t = t ^ 2 := by
      dsimp [lam]
      field_simp [halpha0.ne', (show 1 + epsilon ≠ 0 by linarith)]
    dsimp [diss]
    calc
      _ = (t ^ 2) * (lam t * ‖Y (lam t) (x t)‖ ^ 2) := by ring
      _ = _ := by rw [← hl]; ring
  have hdi := (hanchor z hz).2
  let J (t : ℝ) := ∫ s in t0..t, diss s
  have hJ : Filter.Tendsto J Filter.atTop (nhds (∫ s in Set.Ioi t0, diss s)) :=
    intervalIntegral_tendsto_integral_Ioi t0 ((integrableOn_Ici_iff_integrableOn_Ioi).mp hdi)
      Filter.tendsto_id
  have hlocalD (a T : ℝ) (ha : t0 ≤ a) (hT : a ≤ T) :
      IntervalIntegrable diss volume a T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hdi.mono_set (fun _ hs => ha.trans hs.1))
  have hshort (e : ℝ) (he : 0 < e) :
      ∀ᶠ t : ℝ in Filter.atTop, t0 ≤ t ∧
        ∃ s ∈ Set.Icc t ((1 + e) * t), ‖res s‖ ≤ e := by
    let mu := alpha ^ 2 / (1 + epsilon)
    have hmu : 0 < mu := by dsimp [mu]; positivity
    have hf : Filter.Tendsto (fun t : ℝ => (1 + e) * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.2 (fun b => by
        filter_upwards [Filter.eventually_ge_atTop (b / (1 + e))] with t ht
        exact (div_le_iff₀ (show 0 < 1 + e by linarith)).mp ht |>.trans_eq (mul_comm _ _))
    have hsmall : Filter.Tendsto (fun t : ℝ => J ((1 + e) * t) - J t) Filter.atTop (nhds 0) := by
      simpa using (hJ.comp hf).sub hJ
    have hk : 0 < mu * e ^ 3 / (1 + e) := by positivity
    filter_upwards [Filter.eventually_ge_atTop t0, hsmall.eventually (gt_mem_nhds hk)] with t ht htiny
    refine ⟨ht, ?_⟩
    by_contra! hbad
    have htpos : 0 < t := ht0.trans_le ht
    let T := (1 + e) * t
    have htT : t ≤ T := by dsimp [T]; nlinarith only [mul_pos he htpos]
    let k := mu * e ^ 2 / T
    have hTpos : 0 < T := htpos.trans_le htT
    have hmono (s : ℝ) (hs : s ∈ Set.Icc t T) : k ≤ diss s := by
      have hspos : 0 < s := htpos.trans_le hs.1
      have hsq : e ^ 2 ≤ ‖res s‖ ^ 2 := by nlinarith only [hbad s hs, he, sq_nonneg (‖res s‖ - e)]
      have hn : 0 ≤ diss s := mul_nonneg
        (mul_nonneg hspos.le (hlam s (ht.trans hs.1)).le) (sq_nonneg _)
      apply (div_le_iff₀ hTpos).mpr
      calc
        mu * e ^ 2 ≤ mu * ‖res s‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hmu.le
        _ = s * diss s := (hweighted s (ht.trans hs.1)).symm
        _ ≤ diss s * T := by rw [mul_comm (diss s) T]; exact mul_le_mul_of_nonneg_right hs.2 hn
    have hInt := intervalIntegral.integral_mono_on htT
      (continuous_const.intervalIntegrable t T : IntervalIntegrable (fun _ : ℝ => k) volume t T)
      (hlocalD t T ht htT) hmono
    have heq : (∫ s in t..T, diss s) = J T - J t := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hlocalD t0 t le_rfl ht) (hlocalD t T ht htT)
      change J t + (∫ s in t..T, diss s) = J T at ha
      linarith only [ha]
    rw [intervalIntegral.integral_const, heq, smul_eq_mul] at hInt
    have hconst : (T - t) * k = mu * e ^ 3 / (1 + e) := by
      dsimp [T, k]
      field_simp [ne_of_gt (show 0 < 1 + e by linarith), htpos.ne']
      ring
    rw [hconst] at hInt
    exact (not_lt_of_ge hInt) htiny
  intro w phi _ hphi hweak
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he0 : Filter.Tendsto e Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) : ∃ j ≥ n, t0 ≤ phi j ∧
      ∃ s ∈ Set.Icc (phi j) ((1 + e n) * phi j), ‖res s‖ ≤ e n := by
    have hev := (hphi.eventually (hshort (e n) (he n))).and (Filter.eventually_ge_atTop n)
    obtain ⟨j, hj, hjn⟩ := hev.exists
    exact ⟨j, hjn, hj⟩
  choose j hj htj s hs hrs using hchoose
  have hjtop : Filter.Tendsto j Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 (fun b => (Filter.eventually_ge_atTop b).mono (fun n hn => hn.trans (hj n)))
  have hst (n : ℕ) : t0 ≤ s n := (htj n).trans (hs n).1
  have hr0 : Filter.Tendsto (fun n => res (s n)) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hrs he0
  have hdiff (n : ℕ) : ‖x (s n) - x (phi (j n))‖ ≤ R * e n := by
    let t := phi (j n)
    have ht : 0 < t := ht0.trans_le (htj n)
    have hdx := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := t) (b := s n) (C := R / t)
      (fun q _ => (hx.differentiable (by norm_num) q).hasDerivAt.hasDerivWithinAt)
      (fun q hq => by
        have hqpos : 0 < q := ht.trans_le hq.1
        have hqv := (hbounds q ((htj n).trans hq.1)).2
        have hmul := mul_le_mul_of_nonneg_right hq.1 (norm_nonneg (deriv x q))
        apply (le_div_iff₀ ht).mpr
        simpa only [mul_comm] using hmul.trans hqv)
      (s n) ⟨(hs n).1, le_rfl⟩
    have hspan : s n - t ≤ e n * t := by
      have hp := (hs n).2
      change s n ≤ (1 + e n) * t at hp
      nlinarith only [hp]
    calc
      _ ≤ R / t * (s n - t) := hdx
      _ ≤ R / t * (e n * t) := mul_le_mul_of_nonneg_left hspan (div_nonneg hR ht.le)
      _ = _ := by field_simp [ht.ne']
  have hdx0 : Filter.Tendsto (fun n => x (s n) - x (phi (j n))) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff (by
      simpa using ((tendsto_const_nhds (x := R)).mul he0))
  have hdelta : Filter.Tendsto (fun n => x (s n) - x (phi (j n)) - res (s n))
      Filter.atTop (nhds 0) := by simpa using hdx0.sub hr0
  have hdeltaW : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (s n) - x (phi (j n)) - res (s n)))
      Filter.atTop (nhds 0) := by
    simpa using ((toWeakSpaceCLM ℝ H).continuous.continuousAt.tendsto.comp hdelta)
  have hgraphW : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (s n) - res (s n)))
      Filter.atTop (nhds (toWeakSpace ℝ H w)) := by
    have hl := (hweak.comp hjtop).add hdeltaW
    rw [add_zero] at hl
    apply hl.congr
    intro n
    change (toWeakSpaceCLM ℝ H) (x (phi (j n))) +
      (toWeakSpaceCLM ℝ H) (x (s n) - x (phi (j n)) - res (s n)) =
        (toWeakSpaceCLM ℝ H) (x (s n) - res (s n))
    rw [← map_add]
    exact congrArg (toWeakSpaceCLM ℝ H) (by abel)
  have hY0 : Filter.Tendsto (fun n => Y (lam (s n)) (x (s n))) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlower (n : ℕ) : lam t0 ≤ lam (s n) := by
      apply (div_le_div_iff_of_pos_right halpha2).mpr
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hst n, ht0, sq_nonneg (s n - t0)])
        (by linarith)
    have hnorm (n : ℕ) : ‖Y (lam (s n)) (x (s n))‖ ≤ e n / lam t0 := by
      apply (le_div_iff₀ (hlam t0 le_rfl)).mpr
      calc
        _ ≤ ‖Y (lam (s n)) (x (s n))‖ * lam (s n) :=
          mul_le_mul_of_nonneg_left (hlower n) (norm_nonneg _)
        _ = ‖res (s n)‖ := by simp [res, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hlam (s n) (hst n)), mul_comm]
        _ ≤ e n := hrs n
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm (by
      simpa using he0.div_const (lam t0))
  exact maximalMonotoneGraphWeakStrongClosed A hA w 0
    (fun n => x (s n) - res (s n)) (fun n => Y (lam (s n)) (x (s n))) hgraphW hY0
    (fun n => paperYosidaApproximation_mem_original A hA _ (hlam _ (hst n))
      (yosida_selection _ (hlam _ (hst n)) _))
