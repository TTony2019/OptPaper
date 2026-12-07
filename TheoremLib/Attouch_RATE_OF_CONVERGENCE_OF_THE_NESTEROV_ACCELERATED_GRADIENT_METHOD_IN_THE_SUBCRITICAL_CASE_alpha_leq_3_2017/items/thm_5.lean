import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_lem_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_3
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.lem_2

private theorem convex_gap_le_inner_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) {y z : H} :
    Phi y - Phi z ≤ inner ℝ (gradPhi y) (y - z) := by
  let f : ℝ → ℝ := fun s => Phi (y + s • (z - y))
  have hline : ConvexOn ℝ Set.univ f := by
    let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have hline' : ConvexOn ℝ Set.univ (Phi ∘ ell) := by
      simpa [ell] using hconvex.comp_affineMap ell
    apply hline'.congr
    intro s _
    simp [f, ell, AffineMap.lineMap_apply_module', add_comm]
  have haffine : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y) |>.const_add y using 1 <;> simp
  have hderiv : HasDerivAt f (inner ℝ (gradPhi y) (z - y)) 0 := by
    have hy : HasFDerivAt Phi (innerSL ℝ (gradPhi y))
        (y + (0 : ℝ) • (z - y)) := by
      simpa using hgrad y
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

private theorem gap_tendsto_zero_of_bigO_inv_sq (g : ℝ → ℝ) (t0 : ℝ)
    (hg : IsBigOAtTop g (fun t : ℝ => t⁻¹ ^ 2) t0) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rcases hg with ⟨hgnonneg, _, C, T, hC, hT, _, hbound⟩
  have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero
  have hupper : Filter.Tendsto (fun t : ℝ => C * (t⁻¹ ^ 2)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hinv.pow 2))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (max t0 T)] with t ht
    exact hgnonneg t (show t ∈ Set.Ici t0 from le_trans (le_max_left _ _) ht)
  · filter_upwards [Filter.eventually_ge_atTop (max t0 T)] with t ht
    exact hbound t (le_trans (le_max_right _ _) ht)

private theorem log_rescaled_integrable {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ)
    (hq : MeasureTheory.IntegrableOn (fun t => t * q t) (Set.Ici a)) :
    MeasureTheory.IntegrableOn (fun s => (a * Real.exp s) ^ 2 * q (a * Real.exp s)) (Set.Ioi 0) := by
  let T : ℝ → ℝ := fun s => a * Real.exp s
  let F : ℝ → ℝ := fun t => t * q t
  have hTderiv : ∀ s : ℝ, HasDerivAt T (T s) s := by
    intro s
    dsimp [T]
    simpa [mul_comm] using ((hasDerivAt_id s).exp.const_mul a)
  have hTpos : ∀ s : ℝ, 0 < T s := fun s => mul_pos ha (Real.exp_pos s)
  have hTzero : T 0 = a := by simp [T]
  have hTcont : Continuous T := by
    simpa [T] using (continuous_const.mul Real.continuous_exp)
  have hlocal : ∀ R : ℝ, MeasureTheory.IntegrableOn
      (fun s => (a * Real.exp s) ^ 2 * q (a * Real.exp s)) (Set.Ioc 0 R) := by
    intro R
    by_cases hR : R ≤ 0
    · rw [Set.Ioc_eq_empty_of_le hR]
      exact MeasureTheory.integrableOn_empty
    have hTR : a ≤ T R := by
      dsimp [T]
      nlinarith [Real.add_one_le_exp R]
    have hF_on : MeasureTheory.IntegrableOn F (Set.Icc a (T R)) :=
      hq.mono_set (by intro t ht; exact ht.1)
    have hF : IntervalIntegrable F MeasureTheory.volume a (T R) := by
      constructor
      · refine hF_on.mono_set ?_
        intro t ht
        exact ⟨ht.1.le, ht.2⟩
      · rw [Set.Ioc_eq_empty_of_le hTR]
        exact MeasureTheory.integrableOn_empty
    have hsub : IntervalIntegrable (fun s => (F ∘ T) s * T s) MeasureTheory.volume 0 R := by
      refine (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
        (f := T) (f' := T) (g := F) (a := 0) (b := R)
        hTcont.continuousOn ?_ ?_).mpr ?_
      · intro s hs
        exact hTderiv s
      · intro s hs
        exact (hTpos s).le
      · simpa [hTzero] using hF
    have heq : (fun s => (a * Real.exp s) ^ 2 * q (a * Real.exp s)) =
        fun s => (F ∘ T) s * T s := by
      funext s
      dsimp [F, T, Function.comp_def]
      ring
    rw [heq]
    exact hsub.1
  have hqnorm : MeasureTheory.IntegrableOn (fun t => ‖F t‖) (Set.Ioi a) := by
    have hqnorm0 : MeasureTheory.IntegrableOn (fun t => ‖F t‖) (Set.Ici a) := by
      simpa [F] using hq.norm
    exact hqnorm0.mono_set (Set.Ioi_subset_Ici le_rfl)
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (∫ t in Set.Ioi a, ‖F t‖) 0 hlocal Filter.tendsto_id ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  have hTR : a ≤ T R := by
    dsimp [T]
    nlinarith [Real.add_one_le_exp R]
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := T) (f' := T) (g := fun t => ‖F t‖) (a := 0) (b := R)
    hTcont.continuousOn (by intro s hs; exact hTderiv s)
    (by intro s hs; exact (hTpos s).le)
  have hrewrite : (fun s => ‖(a * Real.exp s) ^ 2 * q (a * Real.exp s)‖) =
      fun s => ((fun t => ‖F t‖) ∘ T) s * T s := by
    funext s
    dsimp [F, T, Function.comp_def]
    rw [show (a * Real.exp s) ^ 2 * q (a * Real.exp s) =
      (a * Real.exp s) * ((a * Real.exp s) * q (a * Real.exp s)) by ring]
    rw [abs_mul, abs_of_pos (mul_pos ha (Real.exp_pos s))]
    ring
  rw [hrewrite, hchange]
  rw [hTzero]
  rw [intervalIntegral.integral_of_le hTR,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  apply MeasureTheory.setIntegral_mono_set hqnorm
  · exact Filter.Eventually.of_forall fun t => norm_nonneg _
  · exact Filter.Eventually.of_forall fun t ht => ht.1

private theorem distance_energy_derivatives {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (X V A : ℝ → H) (z : H) (t : ℝ)
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (A t) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖X s - z‖ ^ 2)
      (inner ℝ (X t - z) (V t)) t ∧
    HasDerivAt (fun s => inner ℝ (X s - z) (V s))
      (‖V t‖ ^ 2 + inner ℝ (X t - z) (A t)) t := by
  have hsub : HasDerivAt (fun s => X s - z) (V t) t := hX.sub_const z
  constructor
  · have h := HasDerivAt.const_mul (1 / 2 : ℝ) hsub.norm_sq
    convert h using 1 <;> simp [inner_self_eq_norm_sq] <;> ring
  · have h := hsub.inner ℝ hV
    convert h using 1 <;> simp [inner_self_eq_norm_sq] <;> ring

/-- Theorem 3.1: weak convergence in the supercritical AVD regime. -/
theorem supercritical_avd_weakly_converges (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (S : Set H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hSnonempty : S.Nonempty) (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y : H, phiMin ≤ Phi y)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) (ha : 3 < alpha) :
    ∃ z ∈ S, WeaklyConvergesTo H x.x z := by
  have hspeed :=
    (avd_speed_integrable H Phi gradPhi phiMin alpha t0 S (Classical.choose hSnonempty)
      hconvex hS (Classical.choose_spec hSnonempty) hmin hgrad hgrad_cont x).1 ha
  have hPhi : ContDiff ℝ 1 Phi := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun y => (hgrad y).differentiableAt, ?_⟩
    have heq : fderiv ℝ Phi = fun y => innerSL ℝ (gradPhi y) :=
      funext fun y => (hgrad y).fderiv
    rw [heq]
    exact (innerSL ℝ).continuous.comp hgrad_cont
  have hrate :=
    (avd_value_rate H Phi gradPhi phiMin alpha t0 S hconvex hPhi hS hSnonempty hgrad hmin x).1 ha
  have hgap : Filter.Tendsto (fun t => Phi (x.x t) - phiMin) Filter.atTop (nhds 0) :=
    gap_tendsto_zero_of_bigO_inv_sq (fun t => Phi (x.x t) - phiMin) t0 hrate
  have hvalue : Filter.Tendsto (fun t => Phi (x.x t)) Filter.atTop (nhds phiMin) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => phiMin) Filter.atTop (nhds phiMin) :=
      tendsto_const_nhds
    have hsum := hconst.add hgap
    simp only [add_zero] at hsum
    convert hsum using 1
    ext t
    ring
  have hdist : ∀ z ∈ S, ∃ l : ℝ,
      Filter.Tendsto (fun t : ℝ => ‖x.x t - z‖) Filter.atTop (nhds l) := by
    let a : ℝ := t0 * Real.exp 2
    have ha0 : 0 < a := mul_pos x.t0_pos (Real.exp_pos _)
    have ha_t0 : t0 ≤ a :=
      le_mul_of_one_le_right x.t0_pos.le (Real.one_le_exp_iff.mpr (by norm_num))
    have hforce : MeasureTheory.IntegrableOn
        (fun s => (a * Real.exp s) ^ 2 * ‖x.velocity (a * Real.exp s)‖ ^ 2)
        (Set.Ioi 0) :=
      log_rescaled_integrable ha0 (fun t => ‖x.velocity t‖ ^ 2)
        (hspeed.mono_set (Set.Ici_subset_Ici.mpr ha_t0))
    intro z hz
    have hzval : Phi z = phiMin := (hS z).mp hz
    let h : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x.x t - z‖ ^ 2
    have hh : ContDiffOn ℝ 2 h (Set.Ici t0) := by
      dsimp [h]
      have hsq : ContDiffOn ℝ 2 (fun t => ‖x.x t - z‖ ^ 2) (Set.Ici t0) :=
        ContDiffOn.norm_sq ℝ (x.twice_continuously_differentiable.sub contDiffOn_const)
      exact contDiffOn_const.mul hsq
    have hnonneg : ∀ t : ℝ, 0 ≤ h t := by
      intro t
      dsimp [h]
      positivity
    have hderiv : ∀ t, t0 < t →
        deriv h t = inner ℝ (x.x t - z) (x.velocity t) := by
      intro t ht
      exact (distance_energy_derivatives x.x x.velocity x.acceleration z t
        ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))
        ((x.acceleration_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).1.deriv
    have hderiv2 : ∀ t, t0 < t → deriv (deriv h) t =
        ‖x.velocity t‖ ^ 2 + inner ℝ (x.x t - z) (x.acceleration t) := by
      intro t ht
      let d : ℝ → ℝ := fun s => inner ℝ (x.x s - z) (x.velocity s)
      have heq : d =ᶠ[nhds t] deriv h := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        symm
        exact hderiv s hs
      have hdaux := (distance_energy_derivatives x.x x.velocity x.acceleration z t
        ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))
        ((x.acceleration_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).2
      exact (hdaux.congr_of_eventuallyEq heq.symm).deriv
    have henergy : ∀ t, t0 < t →
        t * deriv (deriv h) t + alpha * deriv h t ≤ t * ‖x.velocity t‖ ^ 2 := by
      intro t ht
      have htpos : 0 < t := lt_trans x.t0_pos ht
      have hgap := convex_gap_le_inner_gradient_local Phi gradPhi hconvex hgrad
        (y := x.x t) (z := z)
      have hgapnonneg : 0 ≤ Phi (x.x t) - Phi z := by
        rw [hzval]
        exact sub_nonneg.mpr (hmin (x.x t))
      have hinner : 0 ≤ inner ℝ (gradPhi (x.x t)) (x.x t - z) :=
        hgapnonneg.trans hgap
      have hacc : x.acceleration t = -((alpha / t) • x.velocity t) - gradPhi (x.x t) := by
        have heq := x.equation t ht.le
        rw [show x.acceleration t + (alpha / t) • x.velocity t + gradPhi (x.x t) =
          x.acceleration t + ((alpha / t) • x.velocity t + gradPhi (x.x t)) by ac_rfl] at heq
        calc
          x.acceleration t = -((alpha / t) • x.velocity t + gradPhi (x.x t)) :=
            eq_neg_of_add_eq_zero_left heq
          _ = -((alpha / t) • x.velocity t) - gradPhi (x.x t) := by module
      rw [hderiv2 t ht, hderiv t ht, hacc]
      rw [inner_sub_right, inner_neg_right, inner_smul_right]
      have hsymm : inner ℝ (x.x t - z) (gradPhi (x.x t)) =
          inner ℝ (gradPhi (x.x t)) (x.x t - z) := real_inner_comm _ _
      rw [hsymm]
      field_simp [htpos.ne']
      nlinarith
    -- Smoothly extend the time change to negative logarithmic times inside the solution ray.
    let cut : ℝ → ℝ := fun s => s * Real.smoothTransition (s + 1)
    let T : ℝ → ℝ := fun s => a * Real.exp s
    let k : ℝ → ℝ := fun s => h (T (cut s))
    have hcut (s : ℝ) (hs : 0 ≤ s) : cut s = s := by
      simp [cut, Real.smoothTransition.one_of_one_le (show 1 ≤ s + 1 by linarith)]
    have hcutLower (s : ℝ) : -1 ≤ cut s := by
      by_cases hs : s ≤ -1
      · simp [cut, Real.smoothTransition.zero_of_nonpos (show s + 1 ≤ 0 by linarith)]
      · by_cases hp : 0 ≤ s
        · rw [hcut s hp]
          linarith
        · have hle := Real.smoothTransition.le_one (s + 1)
          dsimp [cut]
          nlinarith [mul_nonneg (show 0 ≤ -s by linarith) (sub_nonneg.mpr hle)]
    have hTderiv : ∀ s : ℝ, HasDerivAt T (T s) s := by
      intro s
      dsimp [T]
      simpa [mul_comm] using ((hasDerivAt_id s).exp.const_mul a)
    have hTpos : ∀ s : ℝ, 0 < T s := fun s => mul_pos ha0 (Real.exp_pos s)
    have hTtail : ∀ s : ℝ, -1 ≤ s → t0 < T s := by
      intro s hs
      have hexp : 1 < Real.exp (2 + s) := Real.one_lt_exp_iff.mpr (by linarith)
      dsimp [T, a]
      rw [mul_assoc, ← Real.exp_add]
      simpa using mul_lt_mul_of_pos_left hexp x.t0_pos
    have hk : ContDiff ℝ 2 k := by
      have hT : ContDiff ℝ 2 T := contDiff_const.mul Real.contDiff_exp
      have hc : ContDiff ℝ 2 cut :=
        contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
      exact hh.comp_contDiff (hT.comp hc) (fun s => (hTtail (cut s) (hcutLower s)).le)
    have hkderiv : ∀ s : ℝ, 0 < s → deriv k s = deriv h (T s) * T s := by
      intro s hs
      have ht := hTtail s (by linarith)
      have hh' : HasDerivAt h (deriv h (T s)) (T s) := by
        rw [hderiv _ ht]
        exact (distance_energy_derivatives x.x x.velocity x.acceleration z (T s)
          ((x.velocity_is_deriv _ ht.le).hasDerivAt (Ici_mem_nhds ht))
          ((x.acceleration_is_deriv _ ht.le).hasDerivAt (Ici_mem_nhds ht))).1
      have heq : k =ᶠ[nhds s] h ∘ T := by
        filter_upwards [eventually_gt_nhds hs] with u hu
        simp [k, Function.comp_def, hcut u hu.le]
      exact ((hh'.comp s (hTderiv s)).congr_of_eventuallyEq heq).deriv
    have hkderiv2 : ∀ s : ℝ, 0 < s → deriv (deriv k) s =
        T s * deriv h (T s) + (T s) ^ 2 * deriv (deriv h) (T s) := by
      intro s hs
      have ht := hTtail s (by linarith)
      have hhd : HasDerivAt (deriv h) (deriv (deriv h) (T s)) (T s) := by
        have heq : deriv h =ᶠ[nhds (T s)] fun u => inner ℝ (x.x u - z) (x.velocity u) := by
          filter_upwards [eventually_gt_nhds ht] with u hu
          exact hderiv u hu
        have hd := (distance_energy_derivatives x.x x.velocity x.acceleration z (T s)
          ((x.velocity_is_deriv _ ht.le).hasDerivAt (Ici_mem_nhds ht))
          ((x.acceleration_is_deriv _ ht.le).hasDerivAt (Ici_mem_nhds ht))).2
        rw [hderiv2 _ ht]
        exact hd.congr_of_eventuallyEq heq
      have hcomp : HasDerivAt (fun u : ℝ => deriv h (T u))
          (deriv (deriv h) (T s) * T s) s := by
        simpa [Function.comp_def] using hhd.comp s (hTderiv s)
      have hprod := hcomp.mul (hTderiv s)
      have heq : deriv k =ᶠ[nhds s] (fun u : ℝ => deriv h (T u)) * T := by
        filter_upwards [eventually_gt_nhds hs] with u hu
        exact hkderiv u hu
      rw [(hprod.congr_of_eventuallyEq heq).deriv]
      ring
    have hkineq : ∀ s ∈ Set.Ioi 0,
        deriv (deriv k) s + (alpha - 1) * deriv k s ≤
          (T s) ^ 2 * ‖x.velocity (T s)‖ ^ 2 := by
      intro s hs
      have hs' : 0 < s := hs
      have hphys := henergy (T s) (hTtail s (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hphys (hTpos s).le
      rw [hkderiv2 s hs', hkderiv s hs']
      nlinarith
    have hforce_nonneg : ∀ s ∈ Set.Ioi 0,
        0 ≤ (T s) ^ 2 * ‖x.velocity (T s)‖ ^ 2 := by
      intro s hs
      positivity
    obtain ⟨_, ell, hk_tendsto⟩ :=
      positive_derivative_integrable_of_second_order_bound k
        (fun s => (T s) ^ 2 * ‖x.velocity (T s)‖ ^ 2) (alpha - 1)
        (by linarith) hk (by intro s hs; exact hnonneg (T (cut s)))
        (by simpa [T] using hforce) hforce_nonneg hkineq
    have hlog : Filter.Tendsto (fun t : ℝ => Real.log (t / a)) Filter.atTop Filter.atTop := by
      exact Real.tendsto_log_atTop.comp
        (Filter.tendsto_id.atTop_div_const ha0)
    have hh_tendsto : Filter.Tendsto h Filter.atTop (nhds ell) := by
      have hcomp := hk_tendsto.comp hlog
      apply hcomp.congr'
      filter_upwards [Filter.eventually_gt_atTop a] with t ht
      have hquot : 1 < t / a := (lt_div_iff₀ ha0).2 (by simpa using ht)
      change k (Real.log (t / a)) = h t
      dsimp [k, T]
      rw [hcut _ (Real.log_nonneg hquot.le), Real.exp_log (by linarith)]
      field_simp [ha0.ne']
    let r : ℝ → ℝ := fun u => Real.sqrt (2 * u)
    have hrcont : Continuous r := by
      dsimp [r]
      fun_prop
    have hsqrt : Filter.Tendsto (fun t : ℝ => Real.sqrt (2 * h t))
        Filter.atTop (nhds (Real.sqrt (2 * ell))) := by
      simpa [r] using (hrcont.tendsto ell).comp hh_tendsto
    refine ⟨Real.sqrt (2 * ell), ?_⟩
    convert hsqrt using 1
    ext t
    dsimp [h]
    rw [show 2 * ((1 / 2 : ℝ) * ‖x.x t - z‖ ^ 2) = ‖x.x t - z‖ ^ 2 by ring]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hcluster : ∀ w : H,
      (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop Filter.atTop ∧
        ∀ v : H, Filter.Tendsto (fun n => inner ℝ (x.x (u n)) v) Filter.atTop
          (nhds (inner ℝ w v))) → w ∈ S := by
    intro w hw
    rcases hw with ⟨u, huTop, huWeak⟩
    have hvalue_u : Filter.Tendsto (fun n => Phi (x.x (u n))) Filter.atTop (nhds phiMin) :=
      hvalue.comp huTop
    have hlinear := (huWeak (gradPhi w)).sub
      (tendsto_const_nhds (x := inner ℝ w (gradPhi w)) (f := Filter.atTop))
    have hsupport : ∀ n, Phi w ≤
        Phi (x.x (u n)) - (inner ℝ (x.x (u n)) (gradPhi w) - inner ℝ w (gradPhi w)) := by
      intro n
      have h := convex_gap_le_inner_gradient_local Phi gradPhi hconvex hgrad
        (y := w) (z := x.x (u n))
      rw [inner_sub_right, real_inner_comm w (gradPhi w),
        real_inner_comm (x.x (u n)) (gradPhi w)] at h
      linarith
    have hlim := hvalue_u.sub hlinear
    rw [sub_self, sub_zero] at hlim
    exact (hS w).mpr (le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall hsupport)) (hmin w))
  simpa only [WeaklyConvergesTo] using
    (continuous_opial_lemma H S x.x hSnonempty hdist hcluster)
