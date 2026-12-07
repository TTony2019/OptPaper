import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import Foundation.Hilbert.Basic
import Mathlib.Tactic

open Filter Topology

noncomputable def globalEnergy {H : Type*} [NormedAddCommGroup H]
    (Φ : H → ℝ) (x v : ℝ → H) (t : ℝ) : ℝ :=
  Φ (x t) - sInf (Set.range Φ) + (1 / 2 : ℝ) * ‖v t‖ ^ 2

recall cauchy_schwarz_and_eq_iff_linearly_dependent_pair

private theorem quadratic_sInf_eq_zero {H : Type*} [NormedAddCommGroup H] :
    sInf (Set.range fun y : H => (1 / 2 : ℝ) * ‖y‖ ^ 2) = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (Set.range_nonempty (fun y : H => (1 / 2 : ℝ) * ‖y‖ ^ 2)) ?_ ?_
  · rintro _ ⟨y, rfl⟩
    positivity
  · intro w hw
    exact ⟨0, ⟨0, by simp⟩, by simpa using hw⟩

private theorem quadratic_cross_term_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    |inner ℝ u v| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  calc
    |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring

private theorem quadratic_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ → ℝ) (x : ℝ → H) {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t)
    (hxx : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + γ t • deriv x t + x t = 0) :
    HasDerivAt
      (fun u => (1 / 2 : ℝ) * ‖x u‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (-γ t * ‖deriv x t‖ ^ 2) t := by
  have hxn : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖x u‖ ^ 2)
      (inner ℝ (x t) (deriv x t)) t := by
    convert (hx.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hvn : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (inner ℝ (deriv x t) (deriv (deriv x) t)) t := by
    convert (hxx.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hode' : deriv (deriv x) t = -γ t • deriv x t - x t := by
    calc
      deriv (deriv x) t =
          (deriv (deriv x) t + γ t • deriv x t + x t) - (γ t • deriv x t + x t) := by
            module
      _ = -γ t • deriv x t - x t := by rw [hode]; module
  convert hxn.add hvn using 1
  rw [hode', inner_sub_right, inner_smul_right]
  simp [real_inner_comm]

private theorem quadratic_modified_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : ℝ → ℝ) (x : ℝ → H) {t : ℝ}
    (hγ : HasDerivAt γ (deriv γ t) t)
    (hx : HasDerivAt x (deriv x t) t)
    (hxx : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + γ t • deriv x t + x t = 0) :
    HasDerivAt
      (fun u => (1 / 2 : ℝ) * ‖x u‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2 +
        (γ u / 2) * inner ℝ (deriv x u) (x u))
      ((deriv γ t / 2) * inner ℝ (deriv x t) (x t) - γ t *
        ((1 / 2 : ℝ) * ‖x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 +
          (γ t / 2) * inner ℝ (deriv x t) (x t))) t := by
  have hxn : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖x u‖ ^ 2)
      (inner ℝ (x t) (deriv x t)) t := by
    convert (hx.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hvn : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (inner ℝ (deriv x t) (deriv (deriv x) t)) t := by
    convert (hxx.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hinner : HasDerivAt (fun u => inner ℝ (deriv x u) (x u))
      (inner ℝ (deriv (deriv x) t) (x t) + ‖deriv x t‖ ^ 2) t := by
    convert HasDerivAt.inner (𝕜 := ℝ) hxx hx using 1 <;>
      simp [real_inner_self_eq_norm_sq] <;> ring
  have hcross := (hγ.div_const 2).mul hinner
  have hderiv := (hxn.add hvn).add hcross
  have hode' : deriv (deriv x) t = -γ t • deriv x t - x t := by
    calc
      deriv (deriv x) t =
          (deriv (deriv x) t + γ t • deriv x t + x t) - (γ t • deriv x t + x t) := by
            module
      _ = -γ t • deriv x t - x t := by rw [hode]; module
  convert hderiv using 1
  rw [hode']
  rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left]
  simp [real_inner_comm]
  ring

/-- Proposition 2 for the quadratic potential. The ambient ODE is imposed only
on the open half-line; `ContDiffOn` retains right regularity at the endpoint. -/
theorem quadratic_energy_asymptotic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t₀ : ℝ) (x : ℝ → H) (γ : ℝ → ℝ)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀))
    (hγ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t, t₀ < t → deriv (deriv x) t + γ t • deriv x t + x t = 0)
    (hγ0 : Tendsto γ Filter.atTop (nhds 0))
    (hγint : MeasureTheory.IntegrableOn (deriv γ) (Set.Ici t₀)) :
    (∀ t, t₀ ≤ t → x t = 0) ∨
      ∃ C, 0 < C ∧ IsAsymptoticEquivalentAtTop
        (globalEnergy (fun y : H => (1 / 2 : ℝ) * ‖y‖ ^ 2) x (deriv x))
        (fun t => C * Real.exp (-∫ s in t₀..t, γ s)) := by
  rcases hx with ⟨hxreg, hode⟩
  let W : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * ‖x t‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2
  let Wtilde : ℝ → ℝ := fun t =>
    W t + (γ t / 2) * inner ℝ (deriv x t) (x t)
  have henergy : ∀ t,
      globalEnergy (fun y : H => (1 / 2 : ℝ) * ‖y‖ ^ 2) x (deriv x) t = W t := by
    intro t
    simp only [W, globalEnergy, quadratic_sInf_eq_zero]
    ring
  have hW_nonneg : ∀ t, 0 ≤ W t := by
    intro t
    dsimp [W]
    positivity
  have hcross : ∀ t, |inner ℝ (deriv x t) (x t)| ≤ W t := by
    intro t
    simpa [W, add_comm] using quadratic_cross_term_bound (deriv x t) (x t)
  -- On the open half-line, `quadratic_modified_energy_hasDerivAt` gives the
  -- exact identity used by the integrating-factor argument in the paper.
  -- The remaining work is the tail comparison, ODE uniqueness in the zero
  -- branch, and convergence of the positive integrating factor.
  have hγ_small : ∀ᶠ t in atTop, |γ t| ≤ 1 := by
    have hball : ∀ᶠ t in atTop, γ t ∈ Metric.ball 0 1 :=
      hγ0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hball] with t ht
    have ht' : |γ t| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hγ_small
  let t₁ : ℝ := max (t₀ + 1) T
  have ht₀t₁ : t₀ < t₁ := by
    dsimp [t₁]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htail_gamma : ∀ t, t₁ ≤ t → |γ t| ≤ 1 := by
    intro t ht
    apply hT t
    exact le_trans (le_max_right _ _) ht
  have htail_difference : ∀ t, t₁ ≤ t → |Wtilde t - W t| ≤ W t / 2 := by
    intro t ht
    rw [show Wtilde t - W t = (γ t / 2) * inner ℝ (deriv x t) (x t) by
      simp only [Wtilde]
      ring]
    rw [abs_mul]
    calc
      |γ t / 2| * |inner ℝ (deriv x t) (x t)| =
          (|γ t| / 2) * |inner ℝ (deriv x t) (x t)| := by
            rw [abs_div]
            norm_num
      _ ≤ (|γ t| / 2) * W t :=
        mul_le_mul_of_nonneg_left (hcross t) (by positivity)
      _ ≤ W t / 2 := by
        nlinarith [hW_nonneg t, htail_gamma t ht]
  have htail_lower : ∀ t, t₁ ≤ t → W t / 2 ≤ Wtilde t := by
    intro t ht
    have h := htail_difference t ht
    rw [abs_le] at h
    linarith
  have htail_upper : ∀ t, t₁ ≤ t → Wtilde t ≤ 3 * W t / 2 := by
    intro t ht
    have h := htail_difference t ht
    rw [abs_le] at h
    linarith
  have hmodified_identity : ∀ t, t₀ < t →
      deriv Wtilde t + γ t * Wtilde t =
        (deriv γ t / 2) * inner ℝ (deriv x t) (x t) := by
    intro t ht
    have hγ' : HasDerivAt γ (deriv γ t) t :=
      (hγ.contDiffAt (Ici_mem_nhds ht)).differentiableAt_one.hasDerivAt
    have hxat : ContDiffAt ℝ 2 x t := hxreg.contDiffAt (Ici_mem_nhds ht)
    have hx' : HasDerivAt x (deriv x t) t :=
      (hxat.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hxx' : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (hxat.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    have hd := quadratic_modified_energy_hasDerivAt γ x hγ' hx' hxx' (hode t ht)
    have hd' : deriv Wtilde t =
        (deriv γ t / 2) * inner ℝ (deriv x t) (x t) - γ t * Wtilde t := by
      simpa only [W, Wtilde] using hd.deriv
    linarith
  have htail_deriv_bound : ∀ t, t₁ ≤ t →
      |deriv Wtilde t + γ t * Wtilde t| ≤ |deriv γ t| * Wtilde t := by
    intro t ht
    rw [hmodified_identity t (lt_of_lt_of_le ht₀t₁ ht)]
    calc
      |(deriv γ t / 2) * inner ℝ (deriv x t) (x t)| =
          (|deriv γ t| / 2) * |inner ℝ (deriv x t) (x t)| := by
            rw [abs_mul, abs_div]
            norm_num
      _ ≤ (|deriv γ t| / 2) * W t :=
        mul_le_mul_of_nonneg_left (hcross t) (by positivity)
      _ ≤ |deriv γ t| * Wtilde t := by
        have hlow := htail_lower t ht
        have hnonneg := hW_nonneg t
        nlinarith [abs_nonneg (deriv γ t)]
  -- Multiplication by the usual integrating factor removes the damping term.
  let A : ℝ → ℝ := fun t => ∫ s in t₁..t, γ s
  let F : ℝ → ℝ := fun t => Real.exp (A t) * Wtilde t
  have hF_deriv : ∀ t, t₁ ≤ t → HasDerivAt F
      (Real.exp (A t) * (deriv Wtilde t + γ t * Wtilde t)) t := by
    intro t ht
    have ht₀t : t₀ < t := lt_of_lt_of_le ht₀t₁ ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      (hγ.contDiffAt (Ici_mem_nhds ht₀t)).differentiableAt_one.hasDerivAt
    have hγcont : ContinuousAt γ t := hγat.continuousAt
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₁ t := by
      apply (hγ.continuousOn.mono ?_).intervalIntegrable
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact le_trans ht₀t₁.le hs.1
    have hA : HasDerivAt A (γ t) t := by
      have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
          (hγ.continuousOn.mono fun s hs => hs.le) t ht₀t
      simpa [A] using intervalIntegral.integral_hasDerivAt_right hγint
        hγmeas hγcont
    have hxat : ContDiffAt ℝ 2 x t := hxreg.contDiffAt (Ici_mem_nhds ht₀t)
    have hx' : HasDerivAt x (deriv x t) t :=
      (hxat.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hxx' : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (hxat.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    have hd := quadratic_modified_energy_hasDerivAt γ x hγat hx' hxx' (hode t ht₀t)
    have hWtilde_deriv : deriv Wtilde t =
        (deriv γ t / 2) * inner ℝ (deriv x t) (x t) - γ t * Wtilde t := by
      simpa [Wtilde, W] using hd.deriv
    have hWtilde : HasDerivAt Wtilde (deriv Wtilde t) t := by
      rw [hWtilde_deriv]
      simpa [Wtilde, W] using hd
    have hexp : HasDerivAt (fun u => Real.exp (A u))
        (Real.exp (A t) * γ t) t :=
      (Real.hasDerivAt_exp (A t)).comp t hA
    convert hexp.mul hWtilde using 1 <;> ring
  have hF_deriv_bound : ∀ t, t₁ ≤ t → |deriv F t| ≤ |deriv γ t| * F t := by
    intro t ht
    have hd := hF_deriv t ht
    rw [hd.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (A t) * |deriv Wtilde t + γ t * Wtilde t| ≤
          Real.exp (A t) * (|deriv γ t| * Wtilde t) :=
        mul_le_mul_of_nonneg_left (htail_deriv_bound t ht) (Real.exp_nonneg _)
      _ = |deriv γ t| * F t := by simp [F]; ring
  have hW_deriv : ∀ t, t₀ < t →
      HasDerivAt W (-γ t * ‖deriv x t‖ ^ 2) t := by
    intro t ht
    have hxat : ContDiffAt ℝ 2 x t := hxreg.contDiffAt (Ici_mem_nhds ht)
    have hx' : HasDerivAt x (deriv x t) t :=
      (hxat.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hxx' : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (hxat.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [W] using quadratic_energy_hasDerivAt γ x hx' hxx' (hode t ht)
  have hzero_right : ∀ {a b : ℝ}, t₀ < a → a ≤ b → W a = 0 →
      ∀ s ∈ Set.Icc a b, W s = 0 := by
    intro a b ha hab hzero
    have hWcont : ContinuousOn W (Set.Icc a b) := by
      intro s hs
      exact (hW_deriv s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt
    have hqcont : ContinuousOn (fun s : ℝ => 2 * |γ s|) (Set.Icc a b) := by
      exact ((hγ.continuousOn.mono fun s hs =>
        le_trans ha.le hs.1).abs.const_mul 2)
    have hMbd : BddAbove ((fun s : ℝ => 2 * |γ s|) '' Set.Icc a b) :=
      isCompact_Icc.bddAbove_image hqcont
    obtain ⟨M, hMnonneg, hM⟩ := hMbd.exists_ge 0
    have hWwithin : ∀ s ∈ Set.Ico a b,
        HasDerivWithinAt W (-γ s * ‖deriv x s‖ ^ 2) (Set.Ici s) s := by
      intro s hs
      exact (hW_deriv s (lt_of_lt_of_le ha hs.1)).hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Ico a b,
        ‖-γ s * ‖deriv x s‖ ^ 2‖ ≤ M * ‖W s‖ := by
      intro s hs
      have hkin : ‖deriv x s‖ ^ 2 ≤ 2 * W s := by
        dsimp [W]
        nlinarith [sq_nonneg (‖x s‖)]
      have hWs : 0 ≤ W s := hW_nonneg s
      calc
        ‖-γ s * ‖deriv x s‖ ^ 2‖ = |γ s| * ‖deriv x s‖ ^ 2 := by
          rw [norm_mul, norm_neg, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg (‖deriv x s‖))]
        _ ≤ |γ s| * (2 * W s) :=
          mul_le_mul_of_nonneg_left hkin (abs_nonneg _)
        _ = (2 * |γ s|) * ‖W s‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hWs]; ring
        _ ≤ M * ‖W s‖ := by
          exact mul_le_mul_of_nonneg_right (hM _ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) (norm_nonneg _)
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hWcont hWwithin hzero hbound
  have hzero_left : ∀ {a b : ℝ}, t₀ < a → a ≤ b → W b = 0 →
      ∀ s ∈ Set.Icc a b, W s = 0 := by
    intro a b ha hab hzero
    let R : ℝ → ℝ := fun u => W (b - u)
    have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
    have hRderiv : ∀ u ∈ Set.Icc 0 (b - a),
        HasDerivAt R (γ (b - u) * ‖deriv x (b - u)‖ ^ 2) u := by
      intro u hu
      have harg : t₀ < b - u := by linarith [ha, hu.2]
      dsimp [R]
      have hsub : HasDerivAt (fun v : ℝ => b - v) (-1) u := by
        exact HasDerivAt.const_sub b (by simpa only [id] using hasDerivAt_id u)
      convert (hW_deriv (b - u) harg).comp u hsub using 1 <;> ring
    have hRcont : ContinuousOn R (Set.Icc 0 (b - a)) := by
      intro u hu
      exact (hRderiv u hu).continuousAt.continuousWithinAt
    have hqcont : ContinuousOn (fun u : ℝ => 2 * |γ (b - u)|)
        (Set.Icc 0 (b - a)) := by
      have hcomp : ContinuousOn (fun u : ℝ => γ (b - u)) (Set.Icc 0 (b - a)) := by
        simpa only [Function.comp_apply] using hγ.continuousOn.comp
          (continuousOn_const.sub continuousOn_id) (fun u hu => by
            have : t₀ < b - u := by linarith [ha, hu.2]
            exact this.le)
      exact hcomp.abs.const_mul 2
    have hMbd : BddAbove ((fun u : ℝ => 2 * |γ (b - u)|) '' Set.Icc 0 (b - a)) :=
      isCompact_Icc.bddAbove_image hqcont
    obtain ⟨M, hMnonneg, hM⟩ := hMbd.exists_ge 0
    have hRwithin : ∀ u ∈ Set.Ico 0 (b - a),
        HasDerivWithinAt R (γ (b - u) * ‖deriv x (b - u)‖ ^ 2) (Set.Ici u) u := by
      intro u hu
      exact (hRderiv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
    have hbound : ∀ u ∈ Set.Ico 0 (b - a),
        ‖γ (b - u) * ‖deriv x (b - u)‖ ^ 2‖ ≤ M * ‖R u‖ := by
      intro u hu
      have hkin : ‖deriv x (b - u)‖ ^ 2 ≤ 2 * W (b - u) := by
        dsimp [W]
        nlinarith [sq_nonneg (‖x (b - u)‖)]
      have hWs : 0 ≤ W (b - u) := hW_nonneg _
      calc
        ‖γ (b - u) * ‖deriv x (b - u)‖ ^ 2‖ =
            |γ (b - u)| * ‖deriv x (b - u)‖ ^ 2 := by
          rw [norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg (‖deriv x (b - u)‖))]
        _ ≤ |γ (b - u)| * (2 * W (b - u)) :=
          mul_le_mul_of_nonneg_left hkin (abs_nonneg _)
        _ = (2 * |γ (b - u)|) * ‖R u‖ := by
          rw [show R u = W (b - u) by rfl, Real.norm_eq_abs, abs_of_nonneg hWs]
          ring
        _ ≤ M * ‖R u‖ := by
          exact mul_le_mul_of_nonneg_right
            (hM _ ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩) (norm_nonneg _)
    have hRzero : R 0 = 0 := by simpa [R] using hzero
    have hRvanish := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hRcont hRwithin hRzero hbound
    intro s hs
    have hmem : b - s ∈ Set.Icc 0 (b - a) := by constructor <;> linarith [hs.1, hs.2]
    simpa [R] using hRvanish (b - s) hmem
  by_cases hz : ∃ τ, t₁ ≤ τ ∧ F τ = 0
  · rcases hz with ⟨τ, hτ, hFτ⟩
    have hWtildeτ : Wtilde τ = 0 := by
      have : Real.exp (A τ) * Wtilde τ = 0 := by simpa [F] using hFτ
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (Real.exp_pos _))
    have hWτ : W τ = 0 := by
      have hlow := htail_lower τ hτ
      have hnonneg := hW_nonneg τ
      linarith
    have hWright : ∀ s, τ ≤ s → W s = 0 := by
      intro s hs
      exact hzero_right (a := τ) (b := s) (lt_of_lt_of_le ht₀t₁ hτ) hs hWτ s ⟨hs, le_rfl⟩
    have hWleft : ∀ s, t₀ < s → s ≤ τ → W s = 0 := by
      intro s hs hsτ
      exact hzero_left (a := s) (b := τ) hs hsτ hWτ s ⟨le_rfl, hsτ⟩
    have hxpos : ∀ s, t₀ < s → x s = 0 := by
      intro s hs
      have hWs : W s = 0 := by
        by_cases hst : τ ≤ s
        · exact hWright s hst
        · exact hWleft s hs (le_of_lt (lt_of_not_ge hst))
      have hsq : ‖x s‖ ^ 2 = 0 := by
        dsimp [W] at hWs
        nlinarith [sq_nonneg (‖deriv x s‖)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hxt0 : x t₀ = 0 := by
      have hclosed : IsClosed (Set.Ici t₀ ∩ x ⁻¹' ({0} : Set H)) :=
        hxreg.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
      have hsub : Set.Ioi t₀ ⊆ Set.Ici t₀ ∩ x ⁻¹' ({0} : Set H) := by
        intro s hs
        change t₀ < s at hs
        exact ⟨hs.le, by simpa [Set.mem_preimage] using hxpos s hs⟩
      have htmem : t₀ ∈ closure (Set.Ioi t₀) := by simp [closure_Ioi]
      have : t₀ ∈ Set.Ici t₀ ∩ x ⁻¹' ({0} : Set H) :=
        closure_minimal hsub hclosed (by simpa only using htmem)
      simpa using this.2
    exact Or.inl (fun s hs => by
      by_cases h : s = t₀
      · simpa [h] using hxt0
      · exact hxpos s (lt_of_le_of_ne hs (Ne.symm h)))
  · have hFpos : ∀ t, t₁ ≤ t → 0 < F t := by
      intro t ht
      have hWtilde_nonneg : 0 ≤ Wtilde t := by
        linarith [htail_lower t ht, hW_nonneg t]
      have hFnonneg : 0 ≤ F t := by
        exact mul_nonneg (Real.exp_nonneg _) hWtilde_nonneg
      have hFne : F t ≠ 0 := by
        intro hzero
        exact hz ⟨t, ht, hzero⟩
      exact lt_of_le_of_ne hFnonneg (Ne.symm hFne)
    have hlog_deriv : ∀ t, t₁ < t →
        HasDerivAt (fun u => Real.log (F u)) (deriv F t / F t) t := by
      intro t ht
      have hd := hF_deriv t ht.le
      rw [hd.deriv]
      exact hd.log (ne_of_gt (hFpos t ht.le))
    have hlog_bound : ∀ t, t₁ < t →
        |deriv F t / F t| ≤ |deriv γ t| := by
      intro t ht
      have hpos := hFpos t ht.le
      calc
        |deriv F t / F t| = |deriv F t| / F t := by
          rw [abs_div, abs_of_pos hpos]
        _ ≤ (|deriv γ t| * F t) / F t :=
          div_le_div_of_nonneg_right (hF_deriv_bound t ht.le) hpos.le
        _ = |deriv γ t| := by field_simp [ne_of_gt hpos]
    have hDint : MeasureTheory.IntegrableOn (deriv γ) (Set.Ioi t₁) :=
      hγint.mono_set (fun t ht => ht₀t₁.le.trans ht.le)
    have hGmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => deriv F t / F t)
        (MeasureTheory.volume.restrict (Set.Ioi t₁)) := by
      apply (aestronglyMeasurable_deriv (fun t : ℝ => Real.log (F t)) _).congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hlog_deriv t ht).deriv
    have hDabs : MeasureTheory.IntegrableOn (fun t : ℝ => |deriv γ t|)
        (Set.Ioi t₁) := hDint.abs
    have hlog_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => deriv F t / F t) (Set.Ioi t₁) := by
      apply MeasureTheory.Integrable.mono' hDabs hGmeas
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hlog_bound t ht
    let L : ℝ := Filter.limUnder atTop (fun t => Real.log (F t))
    have hlog_tendsto : Tendsto (fun t => Real.log (F t)) atTop (nhds L) := by
      simpa [L] using
        (MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hlog_deriv hlog_int)
    let K : ℝ := Real.exp L
    have hKpos : 0 < K := Real.exp_pos L
    have hF_tendsto : Tendsto F atTop (nhds K) := by
      have hexp := Real.continuous_exp.tendsto L |>.comp hlog_tendsto
      refine hexp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      change Real.exp (Real.log (F t)) = F t
      exact Real.exp_log (hFpos t ht)
    have hWtilde_pos : ∀ t, t₁ ≤ t → 0 < Wtilde t := by
      intro t ht
      have hprod : 0 < Real.exp (A t) * Wtilde t := by simpa [F] using hFpos t ht
      rcases mul_pos_iff.mp hprod with h | h
      · exact h.2
      · exact False.elim ((not_lt_of_ge (Real.exp_nonneg _)) h.1)
    have hWpos : ∀ t, t₁ ≤ t → 0 < W t := by
      intro t ht
      nlinarith [htail_upper t ht, hWtilde_pos t ht]
    have herror : ∀ t, t₁ ≤ t → |Wtilde t - W t| ≤ (|γ t| / 2) * W t := by
      intro t ht
      rw [show Wtilde t - W t = (γ t / 2) * inner ℝ (deriv x t) (x t) by
        simp only [Wtilde]
        ring, abs_mul, abs_div]
      norm_num
      exact mul_le_mul_of_nonneg_left (hcross t) (by positivity)
    have hratio_error : ∀ t, t₁ ≤ t → |Wtilde t / W t - 1| ≤ |γ t| / 2 := by
      intro t ht
      have hWp := hWpos t ht
      have hquot : Wtilde t / W t - 1 = (Wtilde t - W t) / W t := by
        field_simp [ne_of_gt hWp]
      calc
        |Wtilde t / W t - 1| = |(Wtilde t - W t) / W t| := by rw [hquot]
        _ = |Wtilde t - W t| / W t := by rw [abs_div, abs_of_pos hWp]
        _ ≤ ((|γ t| / 2) * W t) / W t :=
          div_le_div_of_nonneg_right (herror t ht) hWp.le
        _ = |γ t| / 2 := by field_simp [ne_of_gt hWp]
    have habs_gamma : Tendsto (fun t : ℝ => |γ t| / 2) atTop (nhds 0) := by
      convert (hγ0.abs.div_const 2) using 1 <;> norm_num
    have hratio_sub : Tendsto (fun t : ℝ => Wtilde t / W t - 1) atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun t : ℝ => -(|γ t| / 2)) atTop (nhds 0) from
          by simpa using habs_gamma.neg)
        habs_gamma
      · filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
        exact neg_le_of_abs_le (hratio_error t ht)
      · filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
        exact le_of_abs_le (hratio_error t ht)
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds (1 : ℝ)) :=
      tendsto_const_nhds
    have hWtilde_div_W : Tendsto (fun t : ℝ => Wtilde t / W t) atTop (nhds (1 : ℝ)) := by
      convert hratio_sub.add hone using 1 <;> ext t <;> ring
    have hW_div_Wtilde : Tendsto (fun t : ℝ => W t / Wtilde t) atTop (nhds (1 : ℝ)) := by
      have hinv : Tendsto (fun t : ℝ => (Wtilde t / W t)⁻¹)
          atTop (nhds (1 : ℝ)) := by
        simpa using hWtilde_div_W.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      field_simp [ne_of_gt (hWpos t ht), ne_of_gt (hWtilde_pos t ht)]
    let I₀ : ℝ := ∫ s in t₀..t₁, γ s
    let C : ℝ := K * Real.exp I₀
    have hCpos : 0 < C := mul_pos hKpos (Real.exp_pos I₀)
    have hF_div_K : Tendsto (fun t => F t / K) atTop (nhds 1) := by
      convert hF_tendsto.div_const K using 1 <;> field_simp [ne_of_gt hKpos]
    have hmul : Tendsto (fun t : ℝ => W t / Wtilde t * (F t / K))
        atTop (nhds ((1 : ℝ) * 1)) := hW_div_Wtilde.mul hF_div_K
    have htarget' : Tendsto
        (fun t : ℝ => W t / (C * Real.exp (-∫ s in t₀..t, γ s)))
        atTop (nhds ((1 : ℝ) * 1)) := by
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      have hγint01 : IntervalIntegrable γ MeasureTheory.volume t₀ t₁ := by
        apply (hγ.continuousOn.mono ?_).intervalIntegrable
        intro s hs
        rw [Set.uIcc_of_le ht₀t₁.le] at hs
        exact hs.1
      have hγint1t : IntervalIntegrable γ MeasureTheory.volume t₁ t := by
        apply (hγ.continuousOn.mono ?_).intervalIntegrable
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact le_trans ht₀t₁.le hs.1
      have hint : (∫ s in t₀..t, γ s) = I₀ + A t := by
        simpa [I₀, A] using
          (intervalIntegral.integral_add_adjacent_intervals hγint01 hγint1t).symm
      change W t / Wtilde t * (F t / K) =
        W t / (C * Real.exp (-∫ s in t₀..t, γ s))
      rw [hint, neg_add_rev, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp [C, F, ne_of_gt hKpos, ne_of_gt (hWtilde_pos t ht),
        ne_of_gt (Real.exp_pos I₀), ne_of_gt (Real.exp_pos (A t))]
      ring
    refine Or.inr ⟨C, hCpos, ?_⟩
    constructor
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t _ht
      exact mul_pos hCpos (Real.exp_pos _)
    · simpa only [henergy, one_mul] using htarget'
