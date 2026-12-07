import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_5
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_1

open Filter

private theorem hbf_phi_comp_hasDeriv_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (x : ℝ → H) {t : ℝ} {v : H}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => data.Phi (x s)) (inner ℝ (data.gradPhi (x t)) v) t := by
  have hphi : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t) :=
    ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hcomp := hphi.comp_hasDerivAt t hx
  have hlinear : HasDerivAt (fun s : ℝ => x t + s • v) v 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add (x t))
  have hphi' : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t + (0 : ℝ) • v) := by
    simpa using hphi
  have hline : HasDerivAt (fun s : ℝ => data.Phi (x t + s • v))
      (fderiv ℝ data.Phi (x t) v) 0 := by
    simpa [Function.comp_def] using hphi'.comp_hasDerivAt 0 hlinear
  have hgradient := data.gradPhi_is_gradient (x t) v
  have hderiv : fderiv ℝ data.Phi (x t) v = inner ℝ (data.gradPhi (x t)) v :=
    hline.unique hgradient
  simpa [Function.comp_def, hderiv] using hcomp

private theorem hbf_energy_hasDeriv_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v a : ℝ → H) {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hode : a t + lambda • v t + g • data.gradPhi (x t) = 0) :
    HasDerivAt (hbfEnergy data.Phi g x v) (-lambda * ‖v t‖ ^ 2) t := by
  have hnorm := hv.norm_sq
  have hphi := hbf_phi_comp_hasDeriv_local data x hx
  have hsum := (hnorm.const_mul (1 / 2 : ℝ)).add (hphi.const_mul g)
  have ha : a t = -lambda • v t - g • data.gradPhi (x t) := by
    calc
      a t = (a t + lambda • v t + g • data.gradPhi (x t)) -
          (lambda • v t + g • data.gradPhi (x t)) := by abel
      _ = -lambda • v t - g • data.gradPhi (x t) := by rw [hode]; module
  have hscalar :
      (1 / 2 : ℝ) * (2 * inner ℝ (v t) (a t)) +
          g * inner ℝ (data.gradPhi (x t)) (v t) = -lambda * ‖v t‖ ^ 2 := by
    rw [ha, inner_sub_right, inner_smul_right, inner_smul_right,
      ← real_inner_comm (data.gradPhi (x t)) (v t), real_inner_self_eq_norm_sq]
    ring
  convert hsum.congr_deriv hscalar using 1

private theorem hbf_exists_pos_velocity_ne_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v a : ℝ → H) (hv0 : v 0 = 0) (hderiv : HasDerivWithinAt v (a 0) (Set.Ici 0) 0)
    (ha0 : a 0 ≠ 0) : ∃ t : ℝ, 0 < t ∧ v t ≠ 0 := by
  by_contra! h
  have heq : (fun _ : ℝ => (0 : H)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] v := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).symm
  have hd : HasDerivWithinAt (fun _ : ℝ => (0 : H)) (a 0) (Set.Ioi 0) 0 :=
    (hderiv.mono Set.Ioi_subset_Ici_self).congr_of_eventuallyEq heq (by simp [hv0])
  have hz : HasDerivWithinAt (fun _ : ℝ => (0 : H)) 0 (Set.Ioi 0) 0 :=
    hasDerivWithinAt_const 0 (Set.Ioi 0) 0
  have : a 0 = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi 0) hd hz
  exact ha0 this

private theorem hbf_energy_strictly_below_initial_from_rest
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda g : ℝ) (hlambda : 0 < lambda) (hg : 0 < g)
    (x0 : H) (hcritical : data.gradPhi x0 ≠ 0) (x v a : ℝ → H)
    (hinit : x 0 = x0 ∧ v 0 = 0)
    (hsys : IsHBFSystemOn data lambda g x v a (Set.Ici 0)) :
    ∃ E : ℝ, Tendsto (hbfEnergy data.Phi g x v) atTop (nhds E) ∧ E / g < data.Phi x0 := by
  rcases hinit with ⟨hx0, hv0⟩
  have hasympt := ((hbf_theorem_3_1 data lambda g hlambda hg).2 x v a hsys).2
  rcases hasympt with ⟨E_inf, hmono, hE_lim, hv_bdd, hv_sq_int, htail⟩

  have hzero : (0 : ℝ) ∈ Set.Ici 0 := by simp
  have ha0 : a 0 = -(g • data.gradPhi x0) := by
    have hode0 := hsys.2.2 0 hzero
    rw [hx0, hv0] at hode0
    simp only [smul_zero, add_zero] at hode0
    exact eq_neg_of_add_eq_zero_left hode0
  have ha0_ne : a 0 ≠ 0 := by
    rw [ha0]
    exact neg_ne_zero.mpr (smul_ne_zero (ne_of_gt hg) hcritical)
  obtain ⟨t0, ht0, hv0_ne⟩ :=
    hbf_exists_pos_velocity_ne_zero v a hv0 (hsys.2.1 0 hzero) ha0_ne
  have hderivs (s : ℝ) (hs : 0 < s) :
      HasDerivAt (hbfEnergy data.Phi g x v) (-lambda * ‖v s‖ ^ 2) s := by
    have hmem : Set.Ici (0 : ℝ) ∈ nhds s := Ici_mem_nhds hs
    exact hbf_energy_hasDeriv_local data lambda g x v a
      ((hsys.1 s hs.le).hasDerivAt hmem) ((hsys.2.1 s hs.le).hasDerivAt hmem)
      (hsys.2.2 s hs.le)
  have hvcont := ((hsys.2.1 t0 ht0.le).hasDerivAt (Ici_mem_nhds ht0)).continuousAt
  have hne : ∀ᶠ s in nhds t0, v s ≠ 0 :=
    hvcont.eventually_ne hv0_ne
  rcases Metric.mem_nhds_iff.mp hne with ⟨δ, hδ, hball⟩
  let T : ℝ := t0 + δ / 2
  have hT : t0 < T := by dsimp [T]; linarith
  have hT0 : 0 ≤ T := le_trans (le_of_lt ht0) (le_of_lt hT)
  have hcont : ContinuousOn (hbfEnergy data.Phi g x v) (Set.Icc t0 T) := by
    intro s hs
    exact (hderivs s (ht0.trans_le hs.1)).continuousAt.continuousWithinAt
  have hneg : ∀ s ∈ interior (Set.Icc t0 T), deriv (hbfEnergy data.Phi g x v) s < 0 := by
    intro s hs
    have hsIoo : s ∈ Set.Ioo t0 T := by simpa [interior_Icc] using hs
    have hdist : dist s t0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hsIoo.1))]
      dsimp [T] at hsIoo
      have hupper : s - t0 < δ / 2 := by linarith [hsIoo.2]
      nlinarith
    have hvs : v s ≠ 0 := hball (by simpa [Metric.mem_ball, dist_comm] using hdist)
    have hsq : 0 < ‖v s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvs)
    rw [(hderivs s (ht0.trans hsIoo.1)).deriv]
    nlinarith
  have hET0 : hbfEnergy data.Phi g x v T < hbfEnergy data.Phi g x v t0 :=
    (strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont hneg)
      ⟨le_rfl, le_of_lt hT⟩ ⟨le_of_lt hT, le_rfl⟩ hT
  have hEt0 : hbfEnergy data.Phi g x v t0 ≤ hbfEnergy data.Phi g x v 0 :=
    hmono 0 t0 (by linarith) (le_of_lt ht0)
  have hET : hbfEnergy data.Phi g x v T < hbfEnergy data.Phi g x v 0 := lt_of_lt_of_le hET0 hEt0
  have hEinf : E_inf ≤ hbfEnergy data.Phi g x v T := by
    apply le_of_tendsto hE_lim
    filter_upwards [eventually_atTop.2 ⟨T, fun t ht => hmono T t hT0 ht⟩] with t ht
    exact ht
  have hstrict : E_inf < hbfEnergy data.Phi g x v 0 := lt_of_le_of_lt hEinf hET
  have hphi_strict : E_inf / g < data.Phi x0 := by
    apply (div_lt_iff₀ hg).mpr
    simpa [hbfEnergy, hv0, hx0, mul_comm] using hstrict
  exact ⟨E_inf, hE_lim, hphi_strict⟩

/-- Uniform improvement on the forward tail, with convergence when the trajectory is bounded. -/
theorem hbf_strict_function_decrease_from_rest
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda g : ℝ) (hlambda : 0 < lambda) (hg : 0 < g)
    (x0 : H) (hcritical : data.gradPhi x0 ≠ 0) (x v a : ℝ → H)
    (hinit : x 0 = x0 ∧ v 0 = 0)
    (hsys : IsHBFSystemOn data lambda g x v a (Set.Ici 0)) :
    (∃ c : ℝ, c < data.Phi x0 ∧ ∀ᶠ t in atTop, data.Phi (x t) ≤ c) ∧
    (Bornology.IsBounded (x '' Set.Ici 0) →
      ∃ ell : ℝ, Tendsto (fun t => data.Phi (x t)) atTop (nhds ell) ∧ ell < data.Phi x0) := by
  obtain ⟨E, hE, hstrict⟩ :=
    hbf_energy_strictly_below_initial_from_rest data lambda g hlambda hg x0 hcritical x v a
      hinit hsys
  constructor
  · let c := (E / g + data.Phi x0) / 2
    have hc : E / g < c := by dsimp [c]; linarith
    refine ⟨c, by dsimp [c]; linarith, ?_⟩
    filter_upwards [(hE.div_const g).eventually (Iio_mem_nhds hc)] with t ht
    have hle : data.Phi (x t) ≤ hbfEnergy data.Phi g x v t / g := by
      apply (le_div_iff₀ hg).2
      unfold hbfEnergy
      nlinarith [sq_nonneg ‖v t‖]
    exact hle.trans ht.le
  · intro hbounded
    obtain ⟨E', _, hE', _, _, htail⟩ :=
      ((hbf_theorem_3_1 data lambda g hlambda hg).2 x v a hsys).2
    have heq : E' = E := tendsto_nhds_unique hE' hE
    exact ⟨E / g, heq ▸ (htail hbounded).2.2.2.2, hstrict⟩
