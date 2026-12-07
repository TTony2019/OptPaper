import Foundation.Differentiation.ODE
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_7
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_3
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_4
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_4

open Filter

/-! Theorem 5.2 is a forward-time statement.  We keep total representatives
for use with filters, while imposing the equations only on `[0, ∞)`. -/
private def IsForwardSD_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (x v : ℝ → H) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), v t + data.gradPhi (x t) = 0

private def IsForwardRescaledHBF_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (data : HBFSetup H) (eps : ℝ)
    (x v a : ℝ → H) : Prop :=
  0 < eps ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (a t) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), eps • a t + v t + data.gradPhi (x t) = 0

private theorem rescaled_to_hbf_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} {e : ℝ} {x v a : ℝ → H}
    (h : IsForwardRescaledHBF_local data e x v a) :
    IsHBFSystemOn data e⁻¹ e⁻¹ x v a (Set.Ici 0) := by
  refine ⟨h.2.1, h.2.2.1, fun t ht => ?_⟩
  have hs := congrArg (fun y : H => e⁻¹ • y) (h.2.2.2 t ht)
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ h.1.ne', one_smul, smul_zero] using hs

/-- The forward HBF construction together with the energy asymptotics that
are needed for the uniform-in-`ε` comparison estimate. -/
private theorem forward_rescaled_hbf_exists_asymptotic_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (x0 v0 : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ x v a : ℝ → H, IsForwardRescaledHBF_local data eps x v a ∧
      x 0 = x0 ∧ v 0 = v0 ∧ HasHBFAsymptotics data eps⁻¹ x v a := by
  obtain ⟨x, hxprops, _⟩ :=
    hbf_global_existence_energy data eps⁻¹ eps⁻¹ (by positivity) (by positivity) x0 v0
  obtain ⟨_, hx0, v, a, _, _, hv0, hsys, hasympt⟩ := hxprops
  rcases hsys with ⟨hx, hv, hode⟩
  refine ⟨x, v, a, ⟨heps, hx, hv, ?_⟩, hx0, hv0, hasympt⟩
  intro t ht
  have hscaled := congrArg (fun z : H => eps • z) (hode t ht)
  simpa [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt heps)] using hscaled

/-- Choose, once and for all, the forward rescaled HBF orbit for each positive
mass.  Keeping the asymptotic package attached to this choice is important:
the later comparison estimate needs its improper-integral component. -/
private theorem selected_forward_rescaled_hbf_family_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (x0 v0 : H) :
    ∃ xe ve ae : ∀ eps : ℝ, 0 < eps → ℝ → H, ∀ (eps : ℝ) (heps : 0 < eps),
      IsForwardRescaledHBF_local data eps (xe eps heps) (ve eps heps) (ae eps heps) ∧
        xe eps heps 0 = x0 ∧ ve eps heps 0 = v0 ∧
          HasHBFAsymptotics data eps⁻¹ (xe eps heps) (ve eps heps) (ae eps heps) := by
  classical
  have hexists : ∀ eps : ℝ, 0 < eps → ∃ x v a : ℝ → H,
      IsForwardRescaledHBF_local data eps x v a ∧ x 0 = x0 ∧ v 0 = v0 ∧
        HasHBFAsymptotics data eps⁻¹ x v a :=
    fun eps heps => forward_rescaled_hbf_exists_asymptotic_local data x0 v0 heps
  choose xe ve ae hsys hxe0 hve0 hasympt using hexists
  exact ⟨xe, ve, ae, fun eps heps =>
    ⟨hsys eps heps, hxe0 eps heps, hve0 eps heps, hasympt eps heps⟩⟩

private theorem relaxation_convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi) (p q : H) :
    data.Phi p + inner ℝ (data.gradPhi p) (q - p) ≤ data.Phi q := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap p q
  have hline : ConvexOn ℝ Set.univ (fun r : ℝ => data.Phi (p + r • (q - p))) := by
    simpa [L, Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using
      hconvex.comp_affineMap L
  have hd := data.gradPhi_is_gradient p (q - p)
  have h := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  have h' : inner ℝ (data.gradPhi p) (q - p) ≤ data.Phi q - data.Phi p := by
    simpa [slope, sub_ne_zero.mpr zero_ne_one, div_eq_mul_inv] using h
  linarith

private theorem gradPhi_monotone_of_convex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi) (p q : H) :
    0 ≤ inner ℝ (data.gradPhi p - data.gradPhi q) (p - q) := by
  have hp := relaxation_convex_support data hconvex p q
  have hq := relaxation_convex_support data hconvex q p
  rw [show q - p = -(p - q) by abel, inner_neg_right] at hp
  rw [inner_sub_left]
  linarith

private theorem sd_unique_on_forward_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} (hconvex : ConvexOn ℝ Set.univ data.Phi) {x v y w : ℝ → H}
    (hx : IsForwardSD_local data x v) (hy : IsForwardSD_local data y w)
    (h0 : x 0 = y 0) : Set.EqOn x y (Set.Ici 0) ∧ Set.EqOn v w (Set.Ici 0) := by
  have hc : ContinuousOn (fun t => ‖x t - y t‖ ^ 2) (Set.Ici 0) :=
    ((show ContinuousOn x (Set.Ici 0) from fun t ht => (hx.1 t ht).continuousWithinAt).sub
      (fun t ht => (hy.1 t ht).continuousWithinAt)).norm.pow 2
  have hanti : AntitoneOn (fun t => ‖x t - y t‖ ^ 2) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc
      (f' := fun t => 2 * inner ℝ (x t - y t) (v t - w t))
    · intro t ht
      exact (((hx.1 t (interior_subset ht)).sub
        (hy.1 t (interior_subset ht))).norm_sq).mono interior_subset
    · intro t ht
      have ht' : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      have hv := eq_neg_of_add_eq_zero_left (hx.2 t ht')
      have hw := eq_neg_of_add_eq_zero_left (hy.2 t ht')
      have hm := gradPhi_monotone_of_convex data hconvex (x t) (y t)
      have heq : v t - w t = -(data.gradPhi (x t) - data.gradPhi (y t)) := by
        rw [hv, hw]
        abel
      rw [heq, inner_neg_right,
        real_inner_comm (data.gradPhi (x t) - data.gradPhi (y t)) (x t - y t)]
      linarith
  have hxy : Set.EqOn x y (Set.Ici 0) := by
    intro t ht
    have h := hanti Set.self_mem_Ici ht ht
    have h' : ‖x t - y t‖ ^ 2 ≤ 0 := by simpa [h0] using h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _))))
  refine ⟨hxy, fun t ht => ?_⟩
  rw [eq_neg_of_add_eq_zero_left (hx.2 t ht), eq_neg_of_add_eq_zero_left (hy.2 t ht), hxy ht]

private theorem relaxation_phi_comp_hasDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {x : ℝ → H} {t : ℝ} {v : H}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => data.Phi (x s)) (inner ℝ (data.gradPhi (x t)) v) t := by
  have hphi : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t) :=
    ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hlineArg : HasDerivAt (fun r : ℝ => x t + r • v) v 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add (x t))
  have hphiZero : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t))
      (x t + (0 : ℝ) • v) := by simpa using hphi
  have hline : HasDerivAt (fun r : ℝ => data.Phi (x t + r • v))
      (fderiv ℝ data.Phi (x t) v) 0 := hphiZero.comp_hasDerivAt 0 hlineArg
  simpa [Function.comp_def, hline.unique (data.gradPhi_is_gradient (x t) v)] using
    hphi.comp_hasDerivAt t hx

private theorem relaxation_grad_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) : Continuous data.gradPhi := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨L, hL0, hL⟩ := data.grad_lipschitz_on_bounded (‖p‖ + 1) (by positivity)
  have hnorm (q : H) (hq : q ∈ Metric.ball p 1) : ‖q‖ ≤ ‖p‖ + 1 := by
    have hd := Metric.mem_ball.mp hq
    rw [dist_eq_norm] at hd
    linarith [norm_le_norm_sub_add q p]
  have hLip : LipschitzOnWith ⟨L, hL0⟩ data.gradPhi (Metric.ball p 1) :=
    LipschitzOnWith.of_dist_le_mul (fun q hq r hr => by
      simpa only [dist_eq_norm] using hL q r (hnorm q hq) (hnorm r hr))
  have hp : Metric.ball p 1 ∈ nhds p := Metric.ball_mem_nhds p zero_lt_one
  exact (hLip.continuousOn p (mem_of_mem_nhds hp)).continuousAt hp

private theorem sd_interval_energy_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {x : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Set.Icc 0 t, HasDerivAt x (-data.gradPhi (x s)) s) :
    data.Phi (x t) + (∫ s in (0 : ℝ)..t, ‖data.gradPhi (x s)‖ ^ 2) = data.Phi (x 0) := by
  have hv : ContinuousOn (fun s => data.gradPhi (x s)) (Set.Icc 0 t) :=
    (relaxation_grad_continuous data).comp_continuousOn
      (fun s hs => (hx s hs).continuousAt.continuousWithinAt)
  have hd (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      HasDerivAt (fun r => data.Phi (x r)) (-‖data.gradPhi (x s)‖ ^ 2) s := by
    simpa [real_inner_self_eq_norm_sq] using
      relaxation_phi_comp_hasDeriv data (hx s ⟨hs.1.le, hs.2.le⟩)
  have hc : ContinuousOn (fun r => data.Phi (x r)) (Set.Icc 0 t) :=
    data.phi_contDiff.continuous.comp_continuousOn
      (fun s hs => (hx s hs).continuousAt.continuousWithinAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
    ((hv.norm.pow 2).intervalIntegrable_of_Icc ht).neg
  rw [intervalIntegral.integral_neg] at h
  linarith

private theorem sd_global_solution_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (x0 : H) :
    ∃ x : ℝ → H, x 0 = x0 ∧ ∀ t ≥ 0, HasDerivAt x (-data.gradPhi (x t)) t := by
  let F (u : H) := -data.gradPhi u
  have hL (R : ℝ) (hR : 0 ≤ R) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : H, ‖p‖ ≤ R → ‖q‖ ≤ R →
        ‖F p - F q‖ ≤ L * ‖p - q‖ := by
    obtain ⟨L, hL0, hL⟩ := data.grad_lipschitz_on_bounded R hR
    exact ⟨L, hL0, fun p q hp hq => by
      simpa only [F, neg_sub_neg, norm_sub_rev] using hL p q hp hq⟩
  have hF (p : H) : ∃ U ∈ nhds p, ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ∈ U, ∀ r ∈ U, ‖F q - F r‖ ≤ L * ‖q - r‖ := by
    obtain ⟨L, hL0, hL⟩ := hL (‖p‖ + 1) (by positivity)
    have hnorm (q : H) (hq : q ∈ Metric.ball p 1) : ‖q‖ ≤ ‖p‖ + 1 := by
      have h := Metric.mem_ball.mp hq
      rw [dist_eq_norm] at h
      linarith [norm_le_norm_sub_add q p]
    exact ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, L, hL0,
      fun q hq r hr => hL q r (hnorm q hq) (hnorm r hr)⟩
  have hFc : Continuous F := (relaxation_grad_continuous data).neg
  obtain ⟨Tmax, x, hmax, _, hcontinue⟩ := cauchy_lipschitz_continuation F x0 hF
  induction Tmax using WithTop.recTopCoe with
  | top =>
    exact ⟨x, hmax.2.1.2.1, fun t ht => hmax.2.1.2.2 t ⟨ht, by simp⟩⟩
  | coe T =>
    have hT : 0 < T := by simpa using hmax.1
    have hx (t : ℝ) (ht : t ∈ Set.Ico 0 T) : HasDerivAt x (F (x t)) t :=
      hmax.2.1.2.2 t ⟨ht.1, by exact_mod_cast ht.2⟩
    obtain ⟨m, hm⟩ := data.bounded_below
    let R := ‖x 0‖ + T + (data.Phi (x 0) - m)
    have hR : 0 ≤ R := by dsimp [R]; linarith [norm_nonneg (x 0), hm (x 0)]
    have hbound (t : ℝ) (ht : t ∈ Set.Ico 0 T) : ‖x t‖ ≤ R := by
      have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hxc : ContinuousOn x (Set.Icc 0 t) :=
        fun s hs => (hx s (hsub hs)).continuousAt.continuousWithinAt
      have hvc := hFc.comp_continuousOn hxc
      have hE := sd_interval_energy_local data ht.1 (fun s hs => hx s (hsub hs))
      have hdisp := hbf_position_interval_identity x (fun s => F (x s)) ht.1 hxc
        (fun s hs => hx s (hsub ⟨hs.1.le, hs.2.le⟩)) (hvc.intervalIntegrable_of_Icc ht.1)
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) (f := fun s => F (x s)) ht.1
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.1
        (hvc.norm.intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.add (hvc.norm.pow 2)).intervalIntegrable_of_Icc ht.1)
        (fun s _ => (show ‖F (x s)‖ ≤ 1 + ‖F (x s)‖ ^ 2 by
          nlinarith [sq_nonneg (‖F (x s)‖ - 1)]))
      change (∫ s in (0 : ℝ)..t, ‖F (x s)‖) ≤
        ∫ s in (0 : ℝ)..t, 1 + ‖F (x s)‖ ^ 2 at hmono
      have hAdd : (∫ s in (0 : ℝ)..t, 1 + ‖F (x s)‖ ^ 2) =
          (∫ _ in (0 : ℝ)..t, (1 : ℝ)) + ∫ s in (0 : ℝ)..t, ‖F (x s)‖ ^ 2 :=
        intervalIntegral.integral_add intervalIntegrable_const
          ((hvc.norm.pow 2).intervalIntegrable_of_Icc ht.1)
      rw [hAdd] at hmono
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, F, norm_neg] at hmono
      rw [← hdisp] at hnorm
      simp only [F, norm_neg] at hnorm
      dsimp [R]
      linarith [norm_le_norm_sub_add (x t) (x 0), hm (x t), ht.2]
    obtain ⟨L, hL0, hLip⟩ := hL R hR
    obtain ⟨l, hl⟩ := tendsto_at_right_of_norm_deriv_le hT
      (show 0 ≤ L * R + ‖F 0‖ by positivity)
      (fun t ht0 htT => hx t ⟨ht0, htT⟩) (by
        intro t ht0 htT
        have ht := hbound t ⟨ht0, htT⟩
        have hd := hLip (x t) 0 ht (by simpa using hR)
        calc
          ‖F (x t)‖ ≤ ‖F (x t) - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
          _ ≤ L * R + ‖F 0‖ := by
            simp only [sub_zero] at hd
            gcongr
            exact hd.trans (mul_le_mul_of_nonneg_left ht hL0))
    have hl' : Tendsto x (nhdsWithin T {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)})
        (nhds l) := by simpa [Set.Ico] using hl
    obtain ⟨S, hTS, z, hz, hzx⟩ := hcontinue T rfl l hl'
    have hsub : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} ⊆ Set.Ico 0 S :=
      fun t ht => ⟨ht.1, (show t < T by exact_mod_cast ht.2).trans hTS⟩
    have hcontra := hmax.2.2 (Set.Ico 0 S) z Set.ordConnected_Ico hz.1 hz hsub
      (fun t ht0 htT => (hzx t ht0 (by exact_mod_cast htT)).symm)
      (show T ∈ Set.Ico 0 S ∩ Set.Ici 0 from ⟨⟨hT.le, hTS⟩, hT.le⟩)
    exact ((lt_irrefl (T : WithTop ℝ)) hcontra.2).elim

private theorem rescaled_interval_energy_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {eps : ℝ} {x v a : ℝ → H}
    (hsys : IsForwardRescaledHBF_local data eps x v a) {t : ℝ} (ht : 0 ≤ t) :
    eps / 2 * ‖v t‖ ^ 2 + data.Phi (x t) + (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) =
      eps / 2 * ‖v 0‖ ^ 2 + data.Phi (x 0) := by
  obtain ⟨_, hx, hv, hode⟩ := hsys
  have hxc : ContinuousOn x (Set.Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici 0) := fun s hs => (hv s hs).continuousWithinAt
  let E (s : ℝ) := eps / 2 * ‖v s‖ ^ 2 + data.Phi (x s)
  have hEc : ContinuousOn E (Set.Icc 0 t) :=
    (((hvc.norm.pow 2).const_mul (eps / 2)).add
      (data.phi_contDiff.continuous.comp_continuousOn hxc)).mono Set.Icc_subset_Ici_self
  have hEd (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt E (-‖v s‖ ^ 2) s := by
    have hx' := (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hv' := (hv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hd := (hv'.norm_sq.const_mul (eps / 2)).add (relaxation_phi_comp_hasDeriv data hx')
    have heq := congrArg (fun y : H => inner ℝ y (v s)) (hode s hs.1.le)
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq] at heq
    rw [real_inner_comm (a s) (v s)] at hd
    exact hd.congr_deriv (by linarith)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hEc hEd
    (((hvc.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).neg
  rw [intervalIntegral.integral_neg] at h
  change E t + (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) = E 0
  linarith

/-- The distance to a minimizer and the scaled objective gap are controlled by
the initial distance through the convex gradient-flow inequality. -/
private theorem sd_minimum_decay_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    {x : ℝ → H} (hx : ∀ t ≥ 0, HasDerivAt x (-data.gradPhi (x t)) t)
    {z : H} (hz : z ∈ argmin data.Phi) :
    (∀ t ≥ 0, ‖x t - z‖ ≤ ‖x 0 - z‖) ∧
    Tendsto (fun t => data.Phi (x t)) atTop (nhds (data.Phi z)) := by
  let W (t : ℝ) := t * (data.Phi (x t) - data.Phi z) + (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
  let W' (t : ℝ) := data.Phi (x t) - data.Phi z - t * ‖data.gradPhi (x t)‖ ^ 2 +
    inner ℝ (x t - z) (-data.gradPhi (x t))
  have hW (t : ℝ) (ht : 0 ≤ t) : HasDerivAt W (W' t) t := by
    have hp : HasDerivAt (fun s => data.Phi (x s)) (-‖data.gradPhi (x t)‖ ^ 2) t := by
      simpa [real_inner_self_eq_norm_sq] using relaxation_phi_comp_hasDeriv data (hx t ht)
    have hd := ((hasDerivAt_id t).mul (hp.sub_const (data.Phi z))).add
      (((hx t ht).sub_const z).norm_sq.const_mul (1 / 2 : ℝ))
    apply hd.congr_deriv
    dsimp [W']
    ring
  have hW' (t : ℝ) (ht : 0 ≤ t) : W' t ≤ 0 := by
    have h := relaxation_convex_support data hconvex (x t) z
    rw [show z - x t = -(x t - z) by abel, inner_neg_right] at h
    dsimp [W']
    rw [inner_neg_right, real_inner_comm (data.gradPhi (x t)) (x t - z)]
    linarith [mul_nonneg ht (sq_nonneg ‖data.gradPhi (x t)‖)]
  have hWb (t : ℝ) (ht : 0 ≤ t) : W t ≤ (1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2 := by
    have hanti : AntitoneOn W (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s hs => (hW s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hW s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => hW' s (interior_subset hs))
    simpa [W] using hanti Set.self_mem_Ici ht ht
  refine ⟨fun t ht => ?_, ?_⟩
  · have h := hWb t ht
    dsimp [W] at h
    exact le_of_sq_le_sq
      (by linarith [mul_nonneg ht (sub_nonneg.mpr (hz (x t)))]) (norm_nonneg _)
  · have htop : Tendsto (fun t : ℝ => data.Phi z + ((1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2) / t)
        atTop (nhds (data.Phi z)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.const_mul ((1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    · exact Eventually.of_forall fun t => hz (x t)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h := hWb t ht.le
      dsimp [W] at h
      have hgap : data.Phi (x t) - data.Phi z ≤ (1 / 2 : ℝ) * ‖x 0 - z‖ ^ 2 / t :=
        (le_div_iff₀ ht).mpr (by linarith [sq_nonneg ‖x t - z‖])
      linarith

/-- Integrating the derivative of the squared position error plus the
endpoint term gives the comparison estimate from (5.18). -/
private theorem rescaled_position_comparison
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    {eps : ℝ} {xe ve ae x v : ℝ → H}
    (hsys : IsForwardRescaledHBF_local data eps xe ve ae)
    (hsd : IsForwardSD_local data x v) (h0 : xe 0 = x 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖xe t - x t‖ ^ 2 + inner ℝ (eps • ve t) (xe t - x t) ≤
      eps * ((3 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖ve s‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2)) := by
  obtain ⟨heps, hxe, hve, hode⟩ := hsys
  obtain ⟨hx, hsd⟩ := hsd
  let d (s : ℝ) := xe s - x s
  let P (s : ℝ) := (1 / 2 : ℝ) * ‖d s‖ ^ 2 + inner ℝ (eps • ve s) (d s)
  let q (s : ℝ) := eps * ((3 / 2 : ℝ) * ‖ve s‖ ^ 2 + (1 / 2 : ℝ) * ‖v s‖ ^ 2)
  have hxc : ContinuousOn x (Set.Ici 0) := fun s hs => (hx s hs).continuousWithinAt
  have hdc : ContinuousOn d (Set.Ici 0) :=
    (show ContinuousOn xe (Set.Ici 0) from fun s hs => (hxe s hs).continuousWithinAt).sub hxc
  have hvec : ContinuousOn ve (Set.Ici 0) := fun s hs => (hve s hs).continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici 0) := by
    have hEq : Set.EqOn (fun s => -data.gradPhi (x s)) v (Set.Ici 0) :=
      fun s hs => (eq_neg_of_add_eq_zero_left (hsd s hs)).symm
    exact ((relaxation_grad_continuous data).neg.comp_continuousOn hxc).congr hEq.symm
  have hqc : ContinuousOn q (Set.Ici 0) :=
    (((hvec.norm.pow 2).const_mul (3 / 2)).add ((hvc.norm.pow 2).const_mul (1 / 2))).const_mul eps
  have hPc : ContinuousOn P (Set.Ici 0) :=
    ((hdc.norm.pow 2).const_mul (1 / 2)).add ((hvec.const_smul eps).inner hdc)
  let acc (s : ℝ) := -ve s - data.gradPhi (xe s)
  let pDeriv (s : ℝ) :=
    inner ℝ (d s) (ve s - v s) +
      (inner ℝ (acc s) (d s) + inner ℝ (eps • ve s) (ve s - v s))
  have hacc (s : ℝ) (hs : 0 ≤ s) : eps • ae s = acc s := by
    dsimp [acc]
    calc
      eps • ae s = (eps • ae s + ve s + data.gradPhi (xe s)) - ve s -
          data.gradPhi (xe s) := by abel
      _ = _ := by rw [hode s hs, zero_sub]
  have hxec : ContinuousOn xe (Set.Ici 0) := fun s hs => (hxe s hs).continuousWithinAt
  have haccC : ContinuousOn acc (Set.Ici 0) :=
    hvec.neg.sub ((relaxation_grad_continuous data).comp_continuousOn hxec)
  have hpdc : ContinuousOn pDeriv (Set.Ici 0) :=
    (hdc.inner (hvec.sub hvc)).add ((haccC.inner hdc).add
      ((hvec.const_smul eps).inner (hvec.sub hvc)))
  have hpd (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt P (pDeriv s) s := by
    have hd : HasDerivAt d (ve s - v s) s :=
      ((hxe s hs.1.le).sub (hx s hs.1.le)).hasDerivAt (Ici_mem_nhds hs.1)
    have hv' : HasDerivAt (fun u => eps • ve u) (eps • ae s) s :=
      ((hve s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).const_smul eps
    have hderivP := (hd.norm_sq.const_mul (1 / 2 : ℝ)).add (HasDerivAt.inner ℝ hv' hd)
    apply hderivP.congr_deriv
    dsimp only [pDeriv]
    rw [← hacc s hs.1.le]
    ring
  have hp_le (s : ℝ) (hs : s ∈ Set.Icc 0 t) : pDeriv s ≤ q s := by
    have hs0 := hs.1
    have hmon := gradPhi_monotone_of_convex data hconvex (xe s) (x s)
    have hvEq : data.gradPhi (x s) = -v s := eq_neg_of_add_eq_zero_right (hsd s hs0)
    have heEq : data.gradPhi (xe s) = -(eps • ae s + ve s) :=
      eq_neg_of_add_eq_zero_right (hode s hs0)
    rw [hvEq, heEq, inner_sub_left, inner_neg_left, inner_add_left, inner_neg_left] at hmon
    have hi : inner ℝ (ve s) (ve s - v s) ≤
        (3 / 2 : ℝ) * ‖ve s‖ ^ 2 + (1 / 2 : ℝ) * ‖v s‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hi' := real_inner_le_norm (ve s) (-v s)
      rw [norm_neg, inner_neg_right] at hi'
      nlinarith [sq_nonneg (‖ve s‖ - ‖v s‖)]
    dsimp only [pDeriv, q]
    rw [← hacc s hs0, real_inner_comm (ve s - v s) (d s), inner_sub_left,
      real_inner_smul_left (ve s) (ve s - v s) eps]
    change 0 ≤ -(inner ℝ (eps • ae s) (d s) + inner ℝ (ve s) (d s)) -
      -inner ℝ (v s) (d s) at hmon
    linarith [mul_le_mul_of_nonneg_left hi heps.le]
  have hpInt := (hpdc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht
  have hqInt := (hqc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hPc.mono Set.Icc_subset_Ici_self) hpd hpInt
  have hP0 : P 0 = 0 := by simp [P, d, h0]
  have hle := intervalIntegral.integral_mono_on ht hpInt hqInt hp_le
  rw [hftc, hP0, sub_zero] at hle
  have hev := ((hvec.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht
  have hsv := ((hvc.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht
  calc
    P t ≤ ∫ s in (0 : ℝ)..t, q s := hle
    _ = _ := by
      dsimp only [q]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hev.const_mul _) (hsv.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]

private theorem convex_relaxation_sq_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u du f : ℝ → H} {eps s t M : ℝ} (heps : 0 < eps) (hst : s ≤ t) (_hM : 0 ≤ M)
    (hc : ContinuousOn u (Set.Icc s t))
    (hd : ∀ r ∈ Set.Ioo s t, HasDerivAt u (du r) r)
    (hode : ∀ r ∈ Set.Ioo s t, eps • du r + u r = f r)
    (hf : ∀ r ∈ Set.Ioo s t, ‖f r‖ ≤ M) :
    ‖u t‖ ^ 2 ≤ Real.exp (-(t - s) / eps) * ‖u s‖ ^ 2 + M ^ 2 := by
  let W : ℝ → ℝ := fun r => Real.exp ((r - s) / eps) * (‖u r‖ ^ 2 - M ^ 2)
  have hWc : ContinuousOn W (Set.Icc s t) := by
    exact (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const eps)).continuousOn.mul
      ((hc.norm.pow 2).sub continuousOn_const)
  have hWd (r : ℝ) (hr : r ∈ Set.Ioo s t) :
      HasDerivAt W
        (Real.exp ((r - s) / eps) *
          ((‖u r‖ ^ 2 - M ^ 2) / eps + 2 * inner ℝ (u r) (du r))) r := by
    have hex := (((hasDerivAt_id r).sub_const s).div_const eps).exp
    convert hex.mul ((hd r hr).norm_sq.sub_const (M ^ 2)) using 1
    simp
    ring
  have hmono : AntitoneOn W (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hWc
    · intro r hr
      rw [interior_Icc] at hr
      exact (hWd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hWd r hr).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hi : eps * inner ℝ (u r) (du r) + ‖u r‖ ^ 2 = inner ℝ (u r) (f r) := by
        simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] using
          congrArg (inner ℝ (u r)) (hode r hr)
      have hle : inner ℝ (u r) (f r) ≤ ‖u r‖ * M :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hf r hr) (norm_nonneg _)))
      have hquad : ‖u r‖ ^ 2 - M ^ 2 + eps * (2 * inner ℝ (u r) (du r)) ≤ 0 := by
        nlinarith [sq_nonneg (‖u r‖ - M)]
      convert (div_nonpos_of_nonpos_of_nonneg hquad heps.le) using 1
      field_simp
  have hWt := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  dsimp [W] at hWt
  simp only [sub_self, zero_div, Real.exp_zero, one_mul] at hWt
  have hex : 0 < Real.exp ((t - s) / eps) := Real.exp_pos _
  have hscaled := (le_div_iff₀ hex).2 (by simpa [mul_comm] using hWt)
  rw [div_eq_mul_inv, ← Real.exp_neg] at hscaled
  have hsmall : Real.exp (-((t - s) / eps)) * (‖u s‖ ^ 2 - M ^ 2) ≤
      Real.exp (-((t - s) / eps)) * ‖u s‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg M)) (Real.exp_pos _).le
  rw [neg_div]
  linarith [hscaled, hsmall]

private theorem relaxation_velocity_on_compact_intervals
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {x v : ℝ → H} {xe ve ae : ℝ → ℝ → H} {C R : ℝ}
    (hR : 0 ≤ R) (hv : v = fun t => -data.gradPhi (x t))
    (hvc : ContinuousOn v (Set.Ici 0))
    (hxe : ∀ e, 0 < e → IsForwardRescaledHBF_local data e (xe e) (ve e) (ae e))
    {v0 : H} (hinit : ∀ e, 0 < e → ve e 0 = v0)
    (hpos : ∀ e, 0 < e → e ≤ 1 → ∀ t ≥ 0, ‖xe e t - x t‖ ≤ C * Real.sqrt e)
    (hb : ∀ t ≥ 0, ‖x t‖ ≤ R)
    (hbe : ∀ e, 0 < e → e ≤ 1 → ∀ t ≥ 0, ‖xe e t‖ ≤ R) :
    (∀ t : ℝ, 0 < t → Tendsto (fun e => ve e t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v t))) ∧
    ∀ T : ℝ, 0 < T → Tendsto
      (fun e => ∫ t in (0 : ℝ)..T, ‖ve e t - v t‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨L, hL, hLip⟩ := data.grad_lipschitz_on_bounded R hR
  let G := ‖data.gradPhi 0‖ + L * R
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hforce {p : H} (hp : ‖p‖ ≤ R) : ‖-data.gradPhi p‖ ≤ G := by
    have hd := hLip p 0 hp (by simpa using hR)
    simp only [sub_zero] at hd
    rw [norm_neg]
    calc
      ‖data.gradPhi p‖ ≤ ‖data.gradPhi p - data.gradPhi 0‖ + ‖data.gradPhi 0‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ G := by dsimp [G]; linarith [mul_le_mul_of_nonneg_left hp hL]
  have hvb (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ G := by rw [hv]; exact hforce (hb t ht)
  let V := ‖v0‖ + G
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hveC (e : ℝ) (he : 0 < e) : ContinuousOn (ve e) (Set.Ici 0) :=
    fun t ht => ((hxe e he).2.2.1 t ht).continuousWithinAt
  have hveD (e : ℝ) (he : 0 < e) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (ve e) (ae e t) t :=
    ((hxe e he).2.2.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hode (e : ℝ) (he : 0 < e) (t : ℝ) (ht : 0 ≤ t) :
      e • ae e t + ve e t = -data.gradPhi (xe e t) :=
    eq_neg_of_add_eq_zero_left ((hxe e he).2.2.2 t ht)
  have hveb (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (t : ℝ) (ht : 0 ≤ t) : ‖ve e t‖ ≤ V := by
    have h := convex_relaxation_sq_bound he ht hG ((hveC e he).mono Set.Icc_subset_Ici_self)
      (fun r hr => hveD e he r hr.1)
      (fun r hr => hode e he r hr.1.le) (fun r hr => hforce (hbe e he he1 r hr.1.le))
    have hex : Real.exp (-(t - 0) / e) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
    rw [hinit e he] at h
    apply le_of_sq_le_sq _ hV
    dsimp [V]
    have hle := mul_le_mul_of_nonneg_right hex (sq_nonneg ‖v0‖)
    nlinarith [mul_nonneg (norm_nonneg v0) hG]
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hsmall : ∀ᶠ e in l, 0 < e ∧ e ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with e he he1
    exact ⟨he, he1.le⟩
  have hpoint (t : ℝ) (ht : 0 < t) : Tendsto (fun e => ve e t) l (nhds (v t)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hct : ContinuousAt v t := (hvc t ht.le).continuousAt (Ici_mem_nhds ht)
    obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hct (δ / 4) (by positivity)
    let s := t - min (d / 2) (t / 2)
    have hs : 0 ≤ s := by dsimp [s]; linarith [min_le_right (d / 2) (t / 2)]
    have hst : s < t := by dsimp [s]; linarith [lt_min (half_pos hd) (half_pos ht)]
    have hclose (r : ℝ) (hr : r ∈ Set.Ioo s t) : ‖v r - v t‖ ≤ δ / 4 := by
      rw [← dist_eq_norm]
      apply (hnear ?_).le
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
      have hsr : t - min (d / 2) (t / 2) < r := hr.1
      linarith [min_le_left (d / 2) (t / 2)]
    have hscale : Tendsto (fun e : ℝ => (t - s) * e⁻¹) l atTop :=
      Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hst) tendsto_const_nhds tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun e : ℝ => Real.exp (-(t - s) / e)) l (nhds 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    have hsqrt : Tendsto Real.sqrt l (nhds 0) := by
      have h : Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hsmall₁ : ∀ᶠ e in l, Real.exp (-(t - s) / e) * (V + G) ^ 2 < δ ^ 2 / 2 := by
      have h := hexp.mul_const ((V + G) ^ 2)
      rw [zero_mul] at h
      exact h.eventually_lt_const (by positivity)
    have hsmall₂ : ∀ᶠ e in l, (L * C) * Real.sqrt e < δ / 4 := by
      have h := hsqrt.const_mul (L * C)
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    filter_upwards [hsmall, hsmall₁, hsmall₂] with e he h₁ h₂
    obtain ⟨he, he1⟩ := he
    let u (r : ℝ) := ve e r - v t
    let f (r : ℝ) := -data.gradPhi (xe e r) - v t
    have hf (r : ℝ) (hr : r ∈ Set.Ioo s t) : ‖f r‖ ≤ δ / 2 := by
      have hr0 := hs.trans hr.1.le
      have hg := hLip (xe e r) (x r) (hbe e he he1 r hr0) (hb r hr0)
      have hgrad := hg.trans (mul_le_mul_of_nonneg_left (hpos e he he1 r hr0) hL)
      have heq : f r = -(data.gradPhi (xe e r) - data.gradPhi (x r)) + (v r - v t) := by
        simp only [f, hv]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (by
        rw [norm_neg]
        linarith [hclose r hr, hgrad, show L * (C * Real.sqrt e) = (L * C) * Real.sqrt e by ring])
    have hrel := convex_relaxation_sq_bound he hst.le (half_pos hδ).le
      (((hveC e he).mono (fun _ hr => hs.trans hr.1)).sub continuousOn_const :
        ContinuousOn u (Set.Icc s t))
      (fun r hr => (hveD e he r (hs.trans_lt hr.1)).sub_const (v t))
      (fun r hr => by dsimp [u, f]; rw [← add_sub_assoc, hode e he r (hs.trans hr.1.le)])
      hf
    have hub : ‖u s‖ ≤ V + G := (norm_sub_le _ _).trans (add_le_add (hveb e he he1 s hs) (hvb t ht.le))
    have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hub 2)
      (Real.exp_pos (-(t - s) / e)).le
    rw [dist_eq_norm]
    change ‖u t‖ < δ
    by_contra! hbad
    have hsq := pow_le_pow_left₀ hδ.le hbad 2
    nlinarith [sq_nonneg δ]
  refine ⟨hpoint, fun T hT => ?_⟩
  let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc 0 T)
  letI : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hmeas : ∀ᶠ e in l, MeasureTheory.AEStronglyMeasurable (fun t => ‖ve e t - v t‖ ^ 2) μ :=
    hsmall.mono fun e he => (((hveC e he.1).sub hvc).norm.pow 2
      |>.mono (fun _ ht => ht.1.le)).aestronglyMeasurable measurableSet_Ioc
  have hmaj : ∀ᶠ e in l, ∀ᵐ t ∂μ, ‖‖ve e t - v t‖ ^ 2‖ ≤ (V + G) ^ 2 := by
    filter_upwards [hsmall] with e he
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := T))] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hveb e he.1 he.2 t ht.1.le) (hvb t ht.1.le))) 2
  have hp : ∀ᵐ t ∂μ, Tendsto (fun e => ‖ve e t - v t‖ ^ 2) l (nhds (0 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := T))] with t ht
    simpa using ((hpoint t ht.1).sub_const (v t)).norm.pow 2
  simpa only [intervalIntegral.integral_of_le hT.le, μ, MeasureTheory.integral_zero] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun _ => (V + G) ^ 2)
      hmeas hmaj (MeasureTheory.integrable_const _) hp

private theorem forward_square_bound_of_eventual_local
    {H : Type*} [NormedAddCommGroup H] {v : ℝ → H} {B : ℝ}
    (hc : ContinuousOn v (Set.Ici 0))
    (hb : ∀ᶠ t in atTop, (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) ≤ B) :
    MeasureTheory.IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Ici 0) ∧
      (∫ s in Set.Ici (0 : ℝ), ‖v s‖ ^ 2) ≤ B := by
  have hIoc (t : ℝ) : MeasureTheory.IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Ioc 0 t) := by
    by_cases ht : 0 ≤ t
    · exact (((hc.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).1
    · rw [Set.Ioc_eq_empty (fun h => ht h.le)]
      exact MeasureTheory.integrableOn_empty
  have hi : MeasureTheory.IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Ioi 0) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 hIoc
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  exact ⟨by
      unfold MeasureTheory.IntegrableOn at *
      simpa only [MeasureTheory.restrict_Ioi_eq_restrict_Ici] using hi,
    by simpa only [MeasureTheory.restrict_Ioi_eq_restrict_Ici] using le_of_tendsto hlim hb⟩

private theorem relaxation_velocity_tail_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {x v xe ve ae : ℝ → H} {e : ℝ}
    (he : IsForwardRescaledHBF_local data e xe ve ae)
    (hvc : ContinuousOn v (Set.Ici 0))
    (hE : ∀ t ≥ 0, data.Phi (x t) + (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) = data.Phi (x 0))
    {z : H} (hz : z ∈ argmin data.Phi) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Set.Ici (0 : ℝ), ‖ve t - v t‖ ^ 2) ≤
      (∫ t in (0 : ℝ)..T, ‖ve t - v t‖ ^ 2) +
        2 * (e / 2 * ‖ve T‖ ^ 2 + data.Phi (xe T) - data.Phi z +
          (data.Phi (x T) - data.Phi z)) := by
  have hec : ContinuousOn ve (Set.Ici 0) := fun s hs => (he.2.2.1 s hs).continuousWithinAt
  have hdc := hec.sub hvc
  refine (forward_square_bound_of_eventual_local hdc ?_).2
  filter_upwards [eventually_ge_atTop T] with t ht
  have h0t := hT.trans ht
  have hinterval (w : ℝ → H) (hw : ContinuousOn w (Set.Ici 0)) :
      (∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2) + (∫ s in T..t, ‖w s‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ‖w s‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (((hw.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
      (((hw.norm.pow 2).mono (fun _ hs => hT.trans hs.1)).intervalIntegrable_of_Icc ht)
  have hdiff_int := hinterval (fun s => ve s - v s) hdc
  have hve_int := hinterval ve hec
  have hv_int := hinterval v hvc
  have hveT := rescaled_interval_energy_local data he hT
  have hvet := rescaled_interval_energy_local data he h0t
  have hvT := hE T hT
  have hvt := hE t h0t
  have hke : 0 ≤ e / 2 * ‖ve t‖ ^ 2 := mul_nonneg (by linarith [he.1]) (sq_nonneg _)
  have htleft : (∫ s in T..t, ‖ve s - v s‖ ^ 2) ≤
      2 * ((∫ s in T..t, ‖ve s‖ ^ 2) + ∫ s in T..t, ‖v s‖ ^ 2) := by
    have hsub : Set.Icc T t ⊆ Set.Ici (0 : ℝ) := fun _ hs => hT.trans hs.1
    have hei := ((hec.norm.pow 2).mono hsub).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) ht
    have hvi := ((hvc.norm.pow 2).mono hsub).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) ht
    have hmono : (∫ s in T..t, ‖ve s - v s‖ ^ 2) ≤
        ∫ s in T..t, 2 * (‖ve s‖ ^ 2 + ‖v s‖ ^ 2) :=
      intervalIntegral.integral_mono_on ht (((hdc.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht)
        ((hei.add hvi).const_mul 2) (fun s _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ve s) (v s)) 2).trans
            (by nlinarith [sq_nonneg (‖ve s‖ - ‖v s‖)]))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hei hvi] at hmono
    exact hmono
  change (∫ s in (0 : ℝ)..T, ‖ve s - v s‖ ^ 2) + (∫ s in T..t, ‖ve s - v s‖ ^ 2) =
    ∫ s in (0 : ℝ)..t, ‖ve s - v s‖ ^ 2 at hdiff_int
  linarith [hz (xe t), hz (x t)]

private def scale_hbf_setup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (k : ℝ) (hk : 0 ≤ k) : HBFSetup H where
  Phi := fun p => k * data.Phi p
  gradPhi := fun p => k • data.gradPhi p
  phi_contDiff := contDiff_const.mul data.phi_contDiff
  gradPhi_is_gradient := fun p q => by
    simpa only [real_inner_smul_left] using (data.gradPhi_is_gradient p q).const_mul k
  bounded_below := by
    obtain ⟨m, hm⟩ := data.bounded_below
    exact ⟨k * m, fun p => mul_le_mul_of_nonneg_left (hm p) hk⟩
  grad_lipschitz_on_bounded := fun R hR => by
    obtain ⟨L, hL0, hL⟩ := data.grad_lipschitz_on_bounded R hR
    refine ⟨k * L, mul_nonneg hk hL0, fun p q hp hq => ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL p q hp hq) hk

private theorem rescaled_weak_limit_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    (hmin : (argmin data.Phi).Nonempty) {eps : ℝ} {x v a : ℝ → H}
    (hsys : IsForwardRescaledHBF_local data eps x v a) :
    ∃ z ∈ argmin data.Phi, TendsToWeakly x z ∧
      Tendsto (fun t => data.Phi (x t)) atTop (nhds (data.Phi z)) := by
  let k := eps⁻¹
  have hk : 0 < k := inv_pos.mpr hsys.1
  let scaled := scale_hbf_setup data k hk.le
  have hscaled : IsHBFSystemOn scaled k 1 x v a (Set.Ici 0) := by
    refine ⟨hsys.2.1, hsys.2.2.1, fun t ht => ?_⟩
    have h := congrArg (fun z : H => k • z) (hsys.2.2.2 t ht)
    have hcancel : k * eps = 1 := inv_mul_cancel₀ hsys.1.ne'
    simpa [scaled, scale_hbf_setup, smul_add, smul_smul, hcancel] using h
  have hconvex' : ConvexOn ℝ Set.univ scaled.Phi := by
    simpa [scaled, scale_hbf_setup, smul_eq_mul] using hconvex.smul hk.le
  have harg : argmin scaled.Phi = argmin data.Phi := by
    ext p
    change (∀ q, k * data.Phi p ≤ k * data.Phi q) ↔ ∀ q, data.Phi p ≤ data.Phi q
    exact forall_congr' fun q => mul_le_mul_iff_of_pos_left hk
  have hmin' : (argmin scaled.Phi).Nonempty := harg.symm ▸ hmin
  obtain ⟨y, w, b, z, hy0, hw0, hsysY, hz, hweak, hphi⟩ :=
    hbf_weak_convergence_for_convex_potential scaled k hk hconvex' hmin' (x 0) (v 0)
  have heq := (hbf_forward_unique hsysY hscaled hy0 hw0).1
  refine ⟨z, harg ▸ hz, fun p => (hweak p).congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq ht]
  · have h : Tendsto (fun t => k * data.Phi (y t)) atTop (nhds (k * data.Phi z)) := hphi
    have hcancel : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
    have h' : Tendsto (fun t => data.Phi (y t)) atTop (nhds (data.Phi z)) := by
      simpa only [← mul_assoc, hcancel, one_mul] using h.const_mul k⁻¹
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq ht]

private theorem weak_limit_norm_le_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℝ → H} {z : H} {D : ℝ} (hweak : TendsToWeakly x z)
    (hbound : ∀ᶠ t in atTop, ‖x t‖ ≤ D) : ‖z‖ ≤ D := by
  by_cases hz : z = 0
  · obtain ⟨t, ht⟩ := hbound.exists
    simpa [hz] using (norm_nonneg (x t)).trans ht
  · have hle := le_of_tendsto (hweak z) (hbound.mono fun t ht =>
        (real_inner_le_norm (x t) z).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg z)))
    rw [real_inner_self_eq_norm_sq, pow_two] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hz)

private theorem uniform_weak_limit_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℝ → H} {xe : ℝ → ℝ → H} {ze : ℝ → H} {C : ℝ}
    (hweak : ∀ e, 0 < e → e ≤ 1 → TendsToWeakly (xe e) (ze e))
    (hbound : ∀ e, 0 < e → e ≤ 1 → ∀ t ≥ 0, ‖xe e t - x t‖ ≤ C * Real.sqrt e) :
    ∃ z, TendsToWeakly x z ∧ Tendsto ze (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  haveI : l.NeBot := by dsimp [l]; infer_instance
  have hsmall : ∀ᶠ e in l, 0 < e ∧ e ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with e he he1
    exact ⟨he, he1.le⟩
  have hg : Tendsto (fun e : ℝ => C * Real.sqrt e) l (nhds 0) := by
    have hs : Tendsto Real.sqrt l (nhds 0) := by
      have hs0 : Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      simpa using hs0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hs.const_mul C
  have hpair (e f : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1) :
      ‖ze e - ze f‖ ≤ C * Real.sqrt e + C * Real.sqrt f := by
    apply weak_limit_norm_le_local (x := fun t => xe e t - xe f t)
    · intro w
      simpa only [inner_sub_left] using (hweak e he he1 w).sub (hweak f hf hf1 w)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have he' := hbound e he he1 t ht
      have hf' := hbound f hf hf1 t ht
      calc
        ‖xe e t - xe f t‖ = ‖(xe e t - x t) - (xe f t - x t)‖ := by congr 1; abel
        _ ≤ ‖xe e t - x t‖ + ‖xe f t - x t‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add he' hf'
  obtain ⟨z, hz⟩ : ∃ z, Tendsto ze l (nhds z) := by
    apply cauchy_map_iff_exists_tendsto.mp
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun δ hδ => ?_⟩
    let S := {e : ℝ | (0 < e ∧ e ≤ 1) ∧ C * Real.sqrt e < δ / 2}
    have hS : S ∈ l := hsmall.and (hg.eventually_lt_const (by positivity))
    refine ⟨ze '' S, mem_map.mpr (mem_of_superset hS (Set.subset_preimage_image _ _)), ?_⟩
    rintro _ ⟨e, ⟨⟨he, he1⟩, heδ⟩, rfl⟩ _ ⟨f, ⟨⟨hf, hf1⟩, hfδ⟩, rfl⟩
    rw [dist_eq_norm]
    exact (hpair e f he he1 hf hf1).trans_lt (by linarith)
  refine ⟨z, ?_, hz⟩
  intro w
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have herr : Tendsto (fun e => C * Real.sqrt e * ‖w‖ + ‖ze e - z‖ * ‖w‖)
      l (nhds 0) := by
    have hz' : Tendsto (fun e => ‖ze e - z‖) l (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hz
    simpa using (hg.mul_const ‖w‖).add (hz'.mul_const ‖w‖)
  obtain ⟨e, ⟨he, he1⟩, heδ⟩ :=
    (hsmall.and (herr.eventually_lt_const (show 0 < δ / 2 by positivity))).exists
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp (hweak e he he1 w) (δ / 2) (by positivity)] with t ht hmid
  have hleft : dist (inner ℝ (x t) w) (inner ℝ (xe e t) w) ≤ C * Real.sqrt e * ‖w‖ := by
    rw [dist_eq_norm, ← inner_sub_left, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa only [norm_sub_rev] using hbound e he he1 t ht)
        (norm_nonneg w))
  have hright : dist (inner ℝ (ze e) w) (inner ℝ z w) ≤ ‖ze e - z‖ * ‖w‖ := by
    rw [dist_eq_norm, ← inner_sub_left, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have htri := dist_triangle4 (inner ℝ (x t) w) (inner ℝ (xe e t) w)
    (inner ℝ (ze e) w) (inner ℝ z w)
  linarith

theorem rescaled_hbf_uniform_convergence_for_convex_potential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    (x0 v0 : H) : ∃ (x v : ℝ → H) (C : ℝ) (xe ve ae : ℝ → ℝ → H),
      0 ≤ C ∧ IsForwardSD_local data x v ∧ x 0 = x0 ∧
      (∀ (y w : ℝ → H), IsForwardSD_local data y w → y 0 = x0 →
        Set.EqOn x y (Set.Ici 0) ∧ Set.EqOn v w (Set.Ici 0)) ∧
      MeasureTheory.IntegrableOn (fun t => ‖v t‖ ^ 2) (Set.Ici 0) ∧
      (∀ eps : ℝ, 0 < eps →
        IsForwardRescaledHBF_local data eps (xe eps) (ve eps) (ae eps) ∧
        xe eps 0 = x0 ∧ ve eps 0 = v0 ∧
        (∀ (y w b : ℝ → H), IsForwardRescaledHBF_local data eps y w b →
          y 0 = x0 → w 0 = v0 →
          Set.EqOn (xe eps) y (Set.Ici 0) ∧ Set.EqOn (ve eps) w (Set.Ici 0) ∧
            Set.EqOn (ae eps) b (Set.Ici 0)) ∧
        MeasureTheory.IntegrableOn (fun t => ‖ve eps t‖ ^ 2) (Set.Ici 0) ∧
        (eps ≤ 1 → ∀ t ∈ Set.Ici (0 : ℝ), ‖xe eps t - x t‖ ≤ C * Real.sqrt eps)) ∧
      ((argmin data.Phi).Nonempty → ∃ xInf : H, ∃ xeInf : ℝ → H,
        (∀ z : H, Tendsto (fun t => inner ℝ (x t) z) Filter.atTop (nhds (inner ℝ xInf z))) ∧
        (∀ eps : ℝ, 0 < eps →
          ∀ z : H, Tendsto (fun t => inner ℝ (xe eps t) z) Filter.atTop (nhds (inner ℝ (xeInf eps) z))) ∧
        Tendsto xeInf (nhdsWithin 0 (Set.Ioi 0)) (nhds xInf) ∧
        Tendsto (fun eps => ∫ t in Set.Ici 0, ‖ve eps t - v t‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  classical
  obtain ⟨xePos, vePos, aePos, hpos⟩ :=
    selected_forward_rescaled_hbf_family_local data x0 v0
  let xe : ℝ → ℝ → H := fun eps =>
    if heps : 0 < eps then xePos eps heps else fun _ => x0
  let ve : ℝ → ℝ → H := fun eps =>
    if heps : 0 < eps then vePos eps heps else fun _ => v0
  let ae : ℝ → ℝ → H := fun eps =>
    if heps : 0 < eps then aePos eps heps else fun _ => 0
  have hfamily_asymptotic : ∀ (eps : ℝ) (heps : 0 < eps),
      IsForwardRescaledHBF_local data eps (xe eps) (ve eps) (ae eps) ∧
        xe eps 0 = x0 ∧ ve eps 0 = v0 ∧
          HasHBFAsymptotics data eps⁻¹ (xe eps) (ve eps) (ae eps) := by
    intro eps heps
    simpa only [xe, ve, ae, dif_pos heps] using hpos eps heps
  obtain ⟨m, hm⟩ := data.bounded_below
  let D : ℝ := ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)
  have hD0 : 0 ≤ D := by
    dsimp [D]
    nlinarith [hm x0, sq_nonneg ‖v0‖]
  have hscaled_velocity : ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 →
      ∀ t ∈ Set.Ici (0 : ℝ), ‖eps • ve eps t‖ ^ 2 ≤ eps * D := by
    intro eps heps heps1 t ht
    obtain ⟨_, henergy_mono, _, _, _, _⟩ :=
      (hfamily_asymptotic eps heps).2.2.2
    have hE := henergy_mono 0 t (by norm_num) ht
    have hE' :
        (1 / 2 : ℝ) * ‖ve eps t‖ ^ 2 + eps⁻¹ * data.Phi (xe eps t) ≤
          (1 / 2 : ℝ) * ‖v0‖ ^ 2 + eps⁻¹ * data.Phi x0 := by
      simpa [hbfEnergy, (hfamily_asymptotic eps heps).2.1,
        (hfamily_asymptotic eps heps).2.2.1] using hE
    have hEmul := mul_le_mul_of_nonneg_left hE' heps.le
    have hinv : eps * eps⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt heps)
    have hmass : eps * ‖ve eps t‖ ^ 2 ≤
        eps * ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m) := by
      have hscale_t : eps * (eps⁻¹ * data.Phi (xe eps t)) =
          data.Phi (xe eps t) := by
        rw [← mul_assoc, hinv, one_mul]
      have hscale_0 : eps * (eps⁻¹ * data.Phi x0) = data.Phi x0 := by
        rw [← mul_assoc, hinv, one_mul]
      rw [mul_add, mul_add] at hEmul
      rw [hscale_t, hscale_0] at hEmul
      nlinarith [hm (xe eps t)]
    have hmass_scaled := mul_le_mul_of_nonneg_left hmass heps.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos heps]
    calc
      (eps * ‖ve eps t‖) ^ 2 = eps * (eps * ‖ve eps t‖ ^ 2) := by ring
      _ ≤ eps * (eps * ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)) := hmass_scaled
      _ ≤ eps * D := by
        dsimp [D]
        gcongr
        nlinarith [sq_nonneg ‖v0‖]
  have hscaled_velocity_sqrt : ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 →
      ∀ t ∈ Set.Ici (0 : ℝ),
        ‖eps • ve eps t‖ ≤ Real.sqrt D * Real.sqrt eps := by
    intro eps heps heps1 t ht
    have hsq := hscaled_velocity eps heps heps1 t ht
    have hsqrtD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD0
    have hsqrteps : (Real.sqrt eps) ^ 2 = eps := Real.sq_sqrt heps.le
    have hright : 0 ≤ Real.sqrt D * Real.sqrt eps :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hright_sq : (Real.sqrt D * Real.sqrt eps) ^ 2 = eps * D := by
      rw [mul_pow, hsqrtD, hsqrteps]
      ring
    rw [← hright_sq] at hsq
    nlinarith [norm_nonneg (eps • ve eps t)]
  have hmain : ∃ (x v : ℝ → H) (C : ℝ),
      0 ≤ C ∧ IsForwardSD_local data x v ∧ x 0 = x0 ∧
      MeasureTheory.IntegrableOn (fun t => ‖v t‖ ^ 2) (Set.Ici 0) ∧
      (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
        ∀ t ∈ Set.Ici (0 : ℝ), ‖xe eps t - x t‖ ≤ C * Real.sqrt eps) ∧
      ((argmin data.Phi).Nonempty → ∃ xInf : H, ∃ xeInf : ℝ → H,
        (∀ z : H, Tendsto (fun t => inner ℝ (x t) z) Filter.atTop
          (nhds (inner ℝ xInf z))) ∧
        (∀ eps : ℝ, 0 < eps →
          ∀ z : H, Tendsto (fun t => inner ℝ (xe eps t) z) Filter.atTop
            (nhds (inner ℝ (xeInf eps) z))) ∧
        Tendsto xeInf (nhdsWithin 0 (Set.Ioi 0)) (nhds xInf) ∧
        Tendsto (fun eps => ∫ t in Set.Ici 0, ‖ve eps t - v t‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
    obtain ⟨xsd, hxsd_zero, hxsd_deriv⟩ := sd_global_solution_local data x0
    let vsd : ℝ → H := fun t => -data.gradPhi (xsd t)
    have hsd : IsForwardSD_local data xsd vsd :=
      ⟨fun t ht => (hxsd_deriv t ht).hasDerivWithinAt, fun t ht => neg_add_cancel _⟩
    have hsd_energy (t : ℝ) (ht : 0 ≤ t) :
        data.Phi (xsd t) + (∫ s in (0 : ℝ)..t, ‖vsd s‖ ^ 2) = data.Phi x0 := by
      simpa [vsd, hxsd_zero] using
        sd_interval_energy_local data ht (fun s hs => hxsd_deriv s hs.1)
    have hsd_bound (t : ℝ) (ht : 0 ≤ t) :
        (∫ s in (0 : ℝ)..t, ‖vsd s‖ ^ 2) ≤ D / 2 := by
      dsimp [D]
      linarith [hsd_energy t ht, hm (xsd t), sq_nonneg ‖v0‖]
    have hxe_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
        (∫ s in (0 : ℝ)..t, ‖ve eps s‖ ^ 2) ≤ D / 2 := by
      obtain ⟨he, hex0, hev0, _⟩ := hfamily_asymptotic eps heps
      have hE := rescaled_interval_energy_local data he ht
      rw [hex0, hev0] at hE
      have hk : 0 ≤ eps / 2 * ‖ve eps t‖ ^ 2 := by positivity
      have hinit := mul_le_mul_of_nonneg_right heps1 (sq_nonneg ‖v0‖)
      dsimp [D]
      linarith [hm (xe eps t)]
    have huniform (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
        ‖xe eps t - xsd t‖ ≤ (3 * Real.sqrt D) * Real.sqrt eps := by
      obtain ⟨he, hex0, _, _⟩ := hfamily_asymptotic eps heps
      let r := ‖xe eps t - xsd t‖
      let S := Real.sqrt D * Real.sqrt eps
      have hS0 : 0 ≤ S := by dsimp [S]; positivity
      have hr0 : 0 ≤ r := norm_nonneg _
      have hS2 : S ^ 2 = eps * D := by
        dsimp [S]
        rw [mul_pow, Real.sq_sqrt hD0, Real.sq_sqrt heps.le, mul_comm]
      have hcomp := rescaled_position_comparison data hconvex he hsd
        (hex0.trans hxsd_zero.symm) ht
      have hupper : eps * ((3 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖ve eps s‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ‖vsd s‖ ^ 2)) ≤ eps * D :=
        mul_le_mul_of_nonneg_left (by linarith [hxe_bound eps heps heps1 t ht, hsd_bound t ht])
          heps.le
      have hlower : - (S * r) ≤ inner ℝ (eps • ve eps t) (xe eps t - xsd t) := by
        have habs := abs_real_inner_le_norm (eps • ve eps t) (xe eps t - xsd t)
        exact (abs_le.mp (habs.trans (mul_le_mul_of_nonneg_right
          (hscaled_velocity_sqrt eps heps heps1 t ht) hr0))).1
      have hr : (1 / 2 : ℝ) * r ^ 2 ≤ S * r + S ^ 2 := by
        have := hcomp.trans hupper
        change (1 / 2 : ℝ) * r ^ 2 + inner ℝ (eps • ve eps t) (xe eps t - xsd t) ≤ eps * D at this
        linarith
      have hrsq : r ^ 2 ≤ (3 * S) ^ 2 := by
        nlinarith [sq_nonneg (r / 2 - S), sq_nonneg S]
      have hfinal : r ≤ 3 * S := le_of_sq_le_sq hrsq (by positivity)
      simpa only [r, S, mul_assoc] using hfinal
    have hvc : ContinuousOn vsd (Set.Ici 0) :=
      (relaxation_grad_continuous data).neg.comp_continuousOn
        (fun t ht => (hxsd_deriv t ht).continuousAt.continuousWithinAt)
    have hvsd_int := (forward_square_bound_of_eventual_local hvc
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hsd_bound t ht)).1
    refine ⟨xsd, vsd, 3 * Real.sqrt D, by positivity, hsd, hxsd_zero, hvsd_int, huniform, ?_⟩
    intro hmin
    have hex : ∀ e : ℝ, ∃ z : H, 0 < e →
        z ∈ argmin data.Phi ∧ TendsToWeakly (xe e) z ∧
          Tendsto (fun t => data.Phi (xe e t)) atTop (nhds (data.Phi z)) := by
      intro e
      by_cases he : 0 < e
      · obtain ⟨z, hz, hw, hval⟩ :=
          rescaled_weak_limit_local data hconvex hmin (hfamily_asymptotic e he).1
        exact ⟨z, fun _ => ⟨hz, hw, hval⟩⟩
      · exact ⟨0, fun h => (he h).elim⟩
    choose ze hze using hex
    have hweak (e : ℝ) (he : 0 < e) : TendsToWeakly (xe e) (ze e) :=
      (hze e he).2.1
    obtain ⟨z, hweakSD, hstrong⟩ :=
      uniform_weak_limit_local (fun e he _ => hweak e he) huniform
    refine ⟨z, ze, hweakSD, hweak, hstrong, ?_⟩
    obtain ⟨p, hp⟩ := hmin
    obtain ⟨hdist, hphiMin⟩ := sd_minimum_decay_local data hconvex hxsd_deriv hp
    let C := 3 * Real.sqrt D
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let R := ‖x0 - p‖ + ‖p‖ + C
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hxBound (t : ℝ) (ht : 0 ≤ t) : ‖xsd t‖ ≤ ‖x0 - p‖ + ‖p‖ := by
      have h := hdist t ht
      rw [hxsd_zero] at h
      exact (norm_le_norm_sub_add _ p).trans (add_le_add_left h _)
    have hxR (t : ℝ) (ht : 0 ≤ t) : ‖xsd t‖ ≤ R := by
      dsimp [R]
      linarith [hxBound t ht]
    have hxeR (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
        ‖xe e t‖ ≤ R := by
      have hs : Real.sqrt e ≤ 1 := by simpa using Real.sqrt_le_sqrt he1
      have h := (huniform e he he1 t ht).trans (show C * Real.sqrt e ≤ C by
        simpa using mul_le_mul_of_nonneg_left hs hC)
      have hnorm := norm_le_norm_sub_add (xe e t) (xsd t)
      dsimp [R]
      linarith [hxBound t ht]
    obtain ⟨hpoint, hfinite⟩ := relaxation_velocity_on_compact_intervals data hR
      (v := vsd) (x := xsd) (xe := xe) (ve := ve) (ae := ae) rfl hvc
      (fun e he => (hfamily_asymptotic e he).1)
      (fun e he => (hfamily_asymptotic e he).2.2.1) huniform hxR hxeR
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have hsmall : ∀ᶠ e in l, 0 < e ∧ e ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with e he he1
      exact ⟨he, he1.le⟩
    have hposlim (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun e => xe e t) l (nhds (xsd t)) := by
      have hs0 : Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      have hs : Tendsto Real.sqrt l (nhds 0) := by
        simpa using hs0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa using hs.const_mul C)
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact hsmall.mono fun e he => huniform e he.1 he.2 t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hgap : ∀ᶠ T in atTop, 0 < T ∧ data.Phi (xsd T) - data.Phi p < δ / 4 := by
      refine (eventually_gt_atTop (0 : ℝ)).and ?_
      exact (by simpa using (hphiMin.sub_const (data.Phi p)) :
        Tendsto (fun t => data.Phi (xsd t) - data.Phi p) atTop (nhds 0)).eventually_lt_const
          (by positivity)
    obtain ⟨T, hT, hgapT⟩ := hgap.exists
    let U (e : ℝ) := (∫ t in (0 : ℝ)..T, ‖ve e t - vsd t‖ ^ 2) +
      2 * (e / 2 * ‖ve e T‖ ^ 2 + data.Phi (xe e T) - data.Phi p +
        (data.Phi (xsd T) - data.Phi p))
    have hkin : Tendsto (fun e => e / 2 * ‖ve e T‖ ^ 2) l (nhds 0) := by
      have hid : Tendsto (fun e : ℝ => e) l (nhds 0) := nhdsWithin_le_nhds
      simpa using (hid.div_const 2).mul ((hpoint T hT).norm.pow 2)
    have hphi : Tendsto (fun e => data.Phi (xe e T)) l (nhds (data.Phi (xsd T))) :=
      data.phi_contDiff.continuous.continuousAt.tendsto.comp (hposlim T hT.le)
    have hU : Tendsto U l (nhds (4 * (data.Phi (xsd T) - data.Phi p))) := by
      convert (hfinite T hT).add
        ((((hkin.add hphi).sub_const (data.Phi p)).add_const
          (data.Phi (xsd T) - data.Phi p)).const_mul 2) using 1
      congr 1
      ring
    filter_upwards [hsmall, hU.eventually_lt_const (show 4 * (data.Phi (xsd T) - data.Phi p) < δ
      by linarith)] with e he hUe
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
    exact (relaxation_velocity_tail_bound data (hfamily_asymptotic e he.1).1 hvc
      (by simpa only [hxsd_zero] using hsd_energy) hp hT.le).trans_lt hUe
  rcases hmain with ⟨x, v, C, hC, hsd, hx0, hvInt, huniform, hinf⟩
  refine ⟨x, v, C, xe, ve, ae, hC, hsd, hx0,
    (fun y w hy hy0 => sd_unique_on_forward_local hconvex hsd hy (hx0.trans hy0.symm)),
    hvInt, ?_, hinf⟩
  intro eps heps
  obtain ⟨he, hxe0, hve0, hasympt⟩ := hfamily_asymptotic eps heps
  obtain ⟨_, _, _, _, hsq, _⟩ := hasympt
  refine ⟨he, hxe0, hve0, ?_, hsq, huniform eps heps⟩
  intro y w b hy hy0 hw0
  exact hbf_forward_unique (rescaled_to_hbf_local he) (rescaled_to_hbf_local hy)
    (hxe0.trans hy0.symm) (hve0.trans hw0.symm)
