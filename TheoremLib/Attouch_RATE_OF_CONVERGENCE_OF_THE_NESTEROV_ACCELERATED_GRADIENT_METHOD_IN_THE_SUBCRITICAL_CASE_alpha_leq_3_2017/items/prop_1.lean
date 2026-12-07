import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1

private theorem gap_tendsto_zero_of_bigO_inv_sq (g : ℝ → ℝ) (t0 : ℝ)
    (hg : IsBigOAtTop g (fun t : ℝ => t⁻¹ ^ 2) t0) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rcases hg with ⟨hgnonneg, _, C, T, hC, hTpos, hT, hbound⟩
  have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero
  have hupper : Filter.Tendsto (fun t : ℝ => C * (t⁻¹ ^ 2)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hinv.pow 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (max t0 T)] with t ht
    exact hgnonneg t (show t ∈ Set.Ici t0 from le_trans (le_max_left _ _) ht)
  · filter_upwards [Filter.eventually_ge_atTop (max t0 T)] with t ht
    exact hbound t (le_trans (le_max_right _ _) ht)

private theorem tail_infDist_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {Phi : H → ℝ} {phiMin t0 : ℝ}
    {S : Set H} {u : ℝ → H} (hbounded : Bornology.IsBounded (u '' Set.Ici t0))
    (hPhi : Continuous Phi) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hvalue : Filter.Tendsto (fun t => Phi (u t)) Filter.atTop (nhds phiMin)) :
    Filter.Tendsto (fun t => Metric.infDist (u t) S) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  by_contra hlim
  push Not at hlim
  have hq : ∀ n : ℕ, ∃ t : ℝ, max t0 n ≤ t ∧ ε ≤ Metric.infDist (u t) S := by
    intro n
    rcases hlim (max t0 n) with ⟨t, ht, hbad⟩
    refine ⟨t, ht, ?_⟩
    apply le_of_not_gt
    simpa [Real.dist_eq, abs_of_nonneg (Metric.infDist_nonneg)] using hbad
  choose q hqbound hqsep using hq
  have hqtail : ∀ n : ℕ, t0 ≤ q n := fun n =>
    le_trans (le_max_left _ _) (hqbound n)
  have hmem : ∀ n : ℕ, u (q n) ∈ closure (u '' Set.Ici t0) := by
    intro n
    apply subset_closure
    exact ⟨q n, hqtail n, rfl⟩
  rcases hbounded.isCompact_closure.tendsto_subseq hmem with
    ⟨z, hz, φ, hφ, huconv⟩
  have htimes : Filter.Tendsto (fun n : ℕ => q (φ n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_ge B
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    calc
      B ≤ (N : ℝ) := hN
      _ ≤ (n : ℝ) := by exact_mod_cast hn
      _ ≤ φ n := by exact_mod_cast hφ.id_le n
      _ ≤ q (φ n) := le_trans (le_max_right _ _) (hqbound (φ n))
  have hPhi_conv : Filter.Tendsto (fun n : ℕ => Phi (u (q (φ n)))) Filter.atTop (nhds (Phi z)) := by
    simpa [Function.comp_def] using hPhi.continuousAt.tendsto.comp huconv
  have hmin_conv : Filter.Tendsto (fun n : ℕ => Phi (u (q (φ n)))) Filter.atTop (nhds phiMin) :=
    hvalue.comp htimes
  have hPhi_z : Phi z = phiMin := tendsto_nhds_unique hPhi_conv hmin_conv
  have hzS : z ∈ S := (hS z).mpr hPhi_z
  have hdist_conv : Filter.Tendsto (fun n : ℕ => Metric.infDist (u (q (φ n))) S)
      Filter.atTop (nhds (Metric.infDist z S)) := by
    simpa [Function.comp_def] using (Metric.continuous_infDist_pt S).tendsto z |>.comp huconv
  have hle : ε ≤ Metric.infDist z S := by
    apply ge_of_tendsto' hdist_conv
    intro n
    exact hqsep (φ n)
  rw [Metric.infDist_zero_of_mem hzS] at hle
  exact (not_le_of_gt hε) hle

private theorem free_avd3_tail_tendsto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v a : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hu' : ∀ t, T ≤ t → HasDerivAt u (v t) t)
    (hv' : ∀ t, T ≤ t → HasDerivAt v (a t) t)
    (heq : ∀ t, T ≤ t → a t + (3 / t) • v t = 0) :
    Filter.Tendsto u Filter.atTop (nhds (u T + (T / 2) • v T)) := by
  let V : ℝ → H := fun s => s ^ 3 • v s
  have hVderiv : ∀ t, T ≤ t → HasDerivAt V 0 t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht
    have hscaled : t ^ 3 • a t + (3 * t ^ 2) • v t = 0 := by
      have h := congrArg (fun y : H => t ^ 3 • y) (heq t ht)
      change t ^ 3 • (a t + (3 / t) • v t) = t ^ 3 • 0 at h
      rw [smul_add, smul_zero] at h
      have hcoeff : 3 * t ^ 2 = t ^ 3 * (3 / t) := by
        field_simp [ne_of_gt htpos]
      calc
        t ^ 3 • a t + (3 * t ^ 2) • v t =
            t ^ 3 • a t + (t ^ 3 * (3 / t)) • v t := by rw [hcoeff]
        _ = t ^ 3 • a t + t ^ 3 • ((3 / t) • v t) := by rw [smul_smul]
        _ = 0 := h
    have hprod := (hasDerivAt_pow 3 t).smul (hv' t ht)
    change HasDerivAt (fun s => s ^ 3 • v s) 0 t
    convert hprod using 1
    simpa [pow_succ] using hscaled.symm
  have hV : ∀ t, T ≤ t → t ^ 3 • v t = T ^ 3 • v T := by
    intro t ht
    have hEq := (convex_Ici T).eqOn_of_fderivWithin_eq (𝕜 := ℝ)
      (fun s hs => (hVderiv s hs).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (c := T ^ 3 • v T))
      (uniqueDiffOn_Ici T)
      (by
        intro s hs
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ici T s hs)
          (hVderiv s hs).differentiableAt,
          fderivWithin_eq_fderiv (uniqueDiffOn_Ici T s hs)
          (differentiableAt_const (c := T ^ 3 • v T))]
        simp [(hVderiv s hs).hasFDerivAt.fderiv])
      (show T ∈ Set.Ici T from (show T ≤ T from le_rfl)) (by rfl)
    exact hEq ht
  have hvel : ∀ t, T ≤ t → v t = (T ^ 3 / t ^ 3) • v T := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht
    have htpow : t ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt htpos)
    have h := congrArg (fun y : H => (t ^ 3)⁻¹ • y) (hV t ht)
    simpa [smul_smul, div_eq_mul_inv, htpow, mul_comm] using h
  let c : ℝ → ℝ := fun s => T / 2 - (T ^ 3 / 2) * (s ^ 2)⁻¹
  have hcderiv : ∀ t, T ≤ t → HasDerivAt c (T ^ 3 / t ^ 3) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht
    have ht2pow : t ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt htpos)
    have hinv := (hasDerivAt_pow 2 t).inv ht2pow
    have hderiv := HasDerivAt.const_mul (T ^ 3 / 2) hinv
    change HasDerivAt (fun s => T / 2 - (T ^ 3 / 2) * (s ^ 2)⁻¹) (T ^ 3 / t ^ 3) t
    convert (hderiv.const_sub (T / 2)) using 1
    field_simp [ht2pow, ne_of_gt htpos]
    ring
  let w : ℝ → H := fun s => u T + c s • v T
  have hwderiv : ∀ t, T ≤ t → HasDerivAt w (v t) t := by
    intro t ht
    have hderiv := (hcderiv t ht).smul_const (v T)
    change HasDerivAt (fun s => u T + c s • v T) (v t) t
    convert (hderiv.const_add (u T)) using 1
    exact hvel t ht
  have huw : ∀ t, T ≤ t → u t = w t := by
    intro t ht
    have hcT : c T = 0 := by
      dsimp [c]
      field_simp [ne_of_gt hT]
      ring
    have hEq := (convex_Ici T).eqOn_of_fderivWithin_eq (𝕜 := ℝ)
      (fun s hs => (hu' s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hwderiv s hs).differentiableAt.differentiableWithinAt)
      (uniqueDiffOn_Ici T)
      (by
        intro s hs
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ici T s hs)
          (hu' s hs).differentiableAt,
          fderivWithin_eq_fderiv (uniqueDiffOn_Ici T s hs)
          (hwderiv s hs).differentiableAt]
        rw [(hu' s hs).hasFDerivAt.fderiv, (hwderiv s hs).hasFDerivAt.fderiv])
      (show T ∈ Set.Ici T from (show T ≤ T from le_rfl)) (by
        dsimp [w]
        rw [hcT, zero_smul, add_zero])
    exact hEq ht
  have hcinv : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    have heq : (fun t : ℝ => (t ^ 2)⁻¹) = fun t => (t⁻¹) ^ 2 := by
      funext t
      exact (inv_pow t 2).symm
    rw [heq]
    simpa using
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0)).pow 2
  have hclim : Filter.Tendsto c Filter.atTop (nhds (T / 2)) := by
    dsimp [c]
    convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hcinv) using 1
    simp
  have hwlim : Filter.Tendsto w Filter.atTop (nhds (u T + (T / 2) • v T)) := by
    dsimp [w]
    simpa using tendsto_const_nhds.add (hclim.smul_const (v T))
  apply hwlim.congr'
  filter_upwards [Filter.eventually_ge_atTop T] with t ht
  exact (huw t ht).symm

/-- Proposition 3.1: finite-dimensional critical trajectories approach the minimizer set. -/
theorem critical_trajectory_distance_to_minimizers (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (Phi : H → ℝ) (gradPhi : H → H) (phiMin t0 : ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (S : Set H) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hSnonempty : S.Nonempty) (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y : H, phiMin ≤ Phi y)
    (x : ClassicalAVDSolution H Phi gradPhi 3 t0) :
    Bornology.IsBounded (x.x '' Set.Ici t0) ∧
      Filter.Tendsto (fun t => distanceToSet H (x.x t) S) Filter.atTop (nhds 0) ∧
      ((∃ T, ∀ t, T ≤ t → x.x t ∈ S) → ∃ z ∈ S, Filter.Tendsto x.x Filter.atTop (nhds z)) := by
  rcases hSnonempty with ⟨z0, hz0⟩
  have hPhiC1 : ContDiff ℝ 1 Phi := by
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨fun y => innerSL ℝ (gradPhi y), (innerSL ℝ).continuous.comp hgrad_cont, hgrad⟩
  have hrate := (avd_value_rate H Phi gradPhi phiMin 3 t0 S hconvex hPhiC1 hS ⟨z0, hz0⟩ hgrad hmin x).2.1
    (by norm_num) (by norm_num)
  have hrate' : IsBigOAtTop (fun t => Phi (x.x t) - phiMin) (fun t : ℝ => t⁻¹ ^ 2) t0 := by
    convert hrate using 1
    norm_num
  have hgap : Filter.Tendsto (fun t => Phi (x.x t) - phiMin) Filter.atTop (nhds 0) :=
    gap_tendsto_zero_of_bigO_inv_sq _ t0 hrate'
  have hvalue : Filter.Tendsto (fun t => Phi (x.x t)) Filter.atTop (nhds phiMin) := by
    have hsum := hgap.add (show Filter.Tendsto (fun _ : ℝ => phiMin) Filter.atTop (nhds phiMin)
      from tendsto_const_nhds)
    simpa [sub_add_cancel] using hsum
  have htail := ((avd_pointwise_speed_estimates H Phi gradPhi phiMin 3 t0 S z0 hconvex hS
    ⟨z0, hz0⟩ hgrad hgrad_cont hmin hz0 x).1 (by norm_num)).1
  have hPhi_cont : Continuous Phi := continuous_iff_continuousAt.2 fun y => (hgrad y).continuousAt
  have hSclosed : IsClosed S := by
    have hSeq : S = Phi ⁻¹' ({phiMin} : Set ℝ) := by
      ext y
      simpa using hS y
    rw [hSeq]
    exact isClosed_singleton.preimage hPhi_cont
  have hdist : Filter.Tendsto (fun t => distanceToSet H (x.x t) S) Filter.atTop (nhds 0) := by
    have hreal := tail_infDist_tendsto_zero htail hPhi_cont hS hvalue
    simpa [Function.comp_def, distanceToSet, Metric.infDist,
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨z0, hz0⟩)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine ⟨htail, hdist, ?_⟩
  rintro ⟨T0, hEvent⟩
  let T := max T0 (t0 + 1)
  have hT0 : T0 ≤ T := le_max_left _ _
  have ht0lt : t0 < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ht0 : t0 ≤ T := ht0lt.le
  have hTpos : 0 < T := lt_of_lt_of_le x.t0_pos ht0
  have hmem : ∀ t, T ≤ t → x.x t ∈ S := fun t ht => hEvent t (le_trans hT0 ht)
  have hgrad_zero : ∀ t, T ≤ t → gradPhi (x.x t) = 0 := by
    intro t ht
    have hminimizer : Phi (x.x t) = phiMin := (hS _).mp (hmem t ht)
    have hlocal : IsLocalMin Phi (x.x t) := by
      apply Filter.Eventually.of_forall
      intro y
      rw [hminimizer]
      exact hmin y
    have hderiv : innerSL ℝ (gradPhi (x.x t)) = 0 := by
      rw [← (hgrad (x.x t)).fderiv]
      exact hlocal.fderiv_eq_zero
    have hself := congrArg (fun L : H →L[ℝ] ℝ => L (gradPhi (x.x t))) hderiv
    have hnorm : ‖gradPhi (x.x t)‖ = 0 := by
      apply (sq_eq_zero_iff).mp
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq,
        ContinuousLinearMap.zero_apply] using hself
    exact norm_eq_zero.mp hnorm
  have hfree : ∀ t, T ≤ t → x.acceleration t + (3 / t) • x.velocity t = 0 := by
    intro t ht
    have heq := x.equation t (le_trans ht0 ht)
    rw [hgrad_zero t ht] at heq
    simpa using heq
  let z := x.x T + (T / 2) • x.velocity T
  have hlim : Filter.Tendsto x.x Filter.atTop (nhds z) := by
    exact free_avd3_tail_tendsto hTpos
      (fun t ht => (x.velocity_is_deriv t (le_trans ht0 ht)).hasDerivAt
        (Ici_mem_nhds (lt_of_lt_of_le ht0lt ht)))
      (fun t ht => (x.acceleration_is_deriv t (le_trans ht0 ht)).hasDerivAt
        (Ici_mem_nhds (lt_of_lt_of_le ht0lt ht))) hfree
  have hz : z ∈ S := hSclosed.mem_of_tendsto hlim (by
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    exact hmem t ht)
  exact ⟨z, hz, hlim⟩
