import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_7
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_3
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_thm_3

open Filter

/-! The systems in Theorem 5.1 are forward systems.  The total functions
below are used only as convenient representatives for the half-line problem. -/
private def IsForwardSD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (x v : ℝ → H) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), v t + data.gradPhi (x t) = 0

private def IsForwardRescaledHBF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (data : HBFSetup H) (eps : ℝ)
    (x v a : ℝ → H) : Prop :=
  0 < eps ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (a t) (Set.Ici 0) t) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), eps • a t + v t + data.gradPhi (x t) = 0

private theorem IsForwardRescaledHBF.toHBF
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} {eps : ℝ} {x v a : ℝ → H}
    (h : IsForwardRescaledHBF data eps x v a) :
    IsHBFSystemOn data eps⁻¹ eps⁻¹ x v a (Set.Ici 0) := by
  refine ⟨h.2.1, h.2.2.1, fun t ht => ?_⟩
  simpa [smul_add, smul_smul, inv_mul_cancel₀ h.1.ne'] using
    congrArg (fun z : H => eps⁻¹ • z) (h.2.2.2 t ht)

/-! The energy differentiation used below is kept local because the analogous
calculation in `thm_1` is private.  Unlike the forward equations, this lemma
is deliberately stated with ordinary derivatives, so it can be used at
interior points of a compact time interval. -/
private theorem rescaled_hbf_phi_comp_hasDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (x : ℝ → H) {t : ℝ} {v : H}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => data.Phi (x s)) (inner ℝ (data.gradPhi (x t)) v) t := by
  have hphi : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t) :=
    ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hcomp := hphi.comp_hasDerivAt t hx
  have hlinear : HasDerivAt (fun s : ℝ => x t + s • v) v 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add (x t))
  have hphi' : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t))
      (x t + (0 : ℝ) • v) := by
    simpa using hphi
  have hline : HasDerivAt (fun s : ℝ => data.Phi (x t + s • v))
      (fderiv ℝ data.Phi (x t) v) 0 := by
    simpa [Function.comp_def] using hphi'.comp_hasDerivAt 0 hlinear
  have hgradient := data.gradPhi_is_gradient (x t) v
  have hderiv : fderiv ℝ data.Phi (x t) v = inner ℝ (data.gradPhi (x t)) v :=
    hline.unique hgradient
  simpa [Function.comp_def, hderiv] using hcomp

private theorem rescaled_hbf_energy_hasDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {eps t : ℝ} {x v a : ℝ → H} (heps : 0 < eps)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hode : eps • a t + v t + data.gradPhi (x t) = 0) :
    HasDerivAt (fun r => eps / 2 * ‖v r‖ ^ 2 + data.Phi (x r))
      (-‖v t‖ ^ 2) t := by
  have hnorm := hv.norm_sq
  have hphi := rescaled_hbf_phi_comp_hasDeriv data x hx
  have hsum := (hnorm.const_mul (eps / 2)).add hphi
  have ha : a t = -eps⁻¹ • v t - eps⁻¹ • data.gradPhi (x t) := by
    have hscaled := congrArg (fun z : H => eps⁻¹ • z) hode
    have he : eps⁻¹ * eps = 1 := inv_mul_cancel₀ (ne_of_gt heps)
    calc
      a t = (a t + eps⁻¹ • v t + eps⁻¹ • data.gradPhi (x t)) -
          (eps⁻¹ • v t + eps⁻¹ • data.gradPhi (x t)) := by module
      _ = -eps⁻¹ • v t - eps⁻¹ • data.gradPhi (x t) := by
        rw [show a t + eps⁻¹ • v t + eps⁻¹ • data.gradPhi (x t) = 0 by
          simpa [smul_add, smul_smul, he, add_assoc] using hscaled]
        module
  have hscalar :
      (eps / 2) * (2 * inner ℝ (v t) (a t)) +
          inner ℝ (data.gradPhi (x t)) (v t) = -‖v t‖ ^ 2 := by
    rw [ha, inner_sub_right, inner_smul_right, inner_smul_right,
      ← real_inner_comm (data.gradPhi (x t)) (v t), real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt heps]
    ring
  convert hsum.congr_deriv hscalar using 1

/-- Finite-time energy balance for the equation with mass `eps`.  This is
the rescaled form of `hbf_energy_interval_identity`. -/
private theorem rescaled_energy_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {eps : ℝ} {x v a : ℝ → H} (heps : 0 < eps)
    (hsys : IsForwardRescaledHBF data eps x v a) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    eps / 2 * ‖v t‖ ^ 2 + data.Phi (x t) + ∫ u in s..t, ‖v u‖ ^ 2 =
      eps / 2 * ‖v s‖ ^ 2 + data.Phi (x s) := by
  rcases hsys with ⟨_, hx, hv, hode⟩
  have hxcont : ContinuousOn x (Set.Icc s t) := by
    intro u hu
    exact (hx u (le_trans hs hu.1)).continuousWithinAt.mono
      (fun z hz => le_trans hs hz.1)
  have hvcont : ContinuousOn v (Set.Icc s t) := by
    intro u hu
    exact (hv u (le_trans hs hu.1)).continuousWithinAt.mono
      (fun z hz => le_trans hs hz.1)
  let E := fun r => eps / 2 * ‖v r‖ ^ 2 + data.Phi (x r)
  have hEcont : ContinuousOn E (Set.Icc s t) := by
    have hphi : ContinuousOn (fun u => data.Phi (x u)) (Set.Icc s t) :=
      data.phi_contDiff.continuous.continuousOn.comp' hxcont (fun _ _ => Set.mem_univ _)
    exact ((hvcont.norm.pow 2).const_mul (eps / 2)).add hphi
  have hderiv (u : ℝ) (hu : u ∈ Set.Ioo s t) : HasDerivAt E (-‖v u‖ ^ 2) u := by
    have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
    exact rescaled_hbf_energy_hasDeriv data heps
      ((hx u hu0.le).hasDerivAt (Ici_mem_nhds hu0))
      ((hv u hu0.le).hasDerivAt (Ici_mem_nhds hu0)) (hode u hu0.le)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hst hEcont hderiv ((hvcont.norm.pow 2).intervalIntegrable_of_Icc hst).neg
  rw [intervalIntegral.integral_neg] at h
  change E t + (∫ u in s..t, ‖v u‖ ^ 2) = E s
  linarith
/-- The forward HBF existence theorem, with `λ = g = ε⁻¹`, supplies the
rescaled equation used in Theorem 5.1. -/
private theorem forward_rescaled_hbf_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (x0 v0 : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ x v a : ℝ → H, IsForwardRescaledHBF data eps x v a ∧ x 0 = x0 ∧ v 0 = v0 ∧
      HasHBFAsymptotics data eps⁻¹ x v a := by
  obtain ⟨x, hxprops, hxuniq⟩ :=
    hbf_global_existence_energy data eps⁻¹ eps⁻¹ (by positivity) (by positivity) x0 v0
  obtain ⟨hxneg, hx0, v, a, hvneg, haneg, hv0, hsys, hasympt⟩ := hxprops
  rcases hsys with ⟨hx, hv, hode⟩
  refine ⟨x, v, a, ⟨heps, ?_, ?_, ?_⟩, hx0, hv0, hasympt⟩
  · intro t ht
    exact hx t ht
  · intro t ht
    exact hv t ht
  · intro t ht
    have hscaled := congrArg (fun z : H => eps • z) (hode t ht)
    simpa [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt heps)] using hscaled

private theorem sd_ode_eqOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u w : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ r ∈ Set.Icc s t, HasDerivWithinAt u (F (u r)) (Set.Ici r) r)
    (hw : ∀ r ∈ Set.Icc s t, HasDerivWithinAt w (F (w r)) (Set.Ici r) r)
    (huc : ContinuousOn u (Set.Icc s t)) (hwc : ContinuousOn w (Set.Icc s t))
    (hinit : u s = w s) : Set.EqOn u w (Set.Icc s t) := by
  have hb := (isCompact_Icc.image_of_continuousOn huc).isBounded.union
    (isCompact_Icc.image_of_continuousOn hwc).isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  have hmemu (r) (hr : r ∈ Set.Icc s t) : u r ∈ Metric.closedBall (0 : E) R :=
    hR (Or.inl ⟨r, hr, rfl⟩)
  have hmemw (r) (hr : r ∈ Set.Icc s t) : w r ∈ Metric.closedBall (0 : E) R :=
    hR (Or.inr ⟨r, hr, rfl⟩)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg (u s))
    (by simpa using Metric.mem_closedBall.mp (hmemu s ⟨le_rfl, hst⟩))
  obtain ⟨L, hL0, hL⟩ := hF R hR0
  have hLip : LipschitzOnWith ⟨L, hL0⟩ F (Metric.closedBall (0 : E) R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm_sub] using
      hL x y (by simpa using Metric.mem_closedBall.mp hx)
        (by simpa using Metric.mem_closedBall.mp hy)
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip) huc
    (fun r hr => hu r (Set.Ico_subset_Icc_self hr))
    (fun r hr => hmemu r (Set.Ico_subset_Icc_self hr)) hwc
    (fun r hr => hw r (Set.Ico_subset_Icc_self hr))
    (fun r hr => hmemw r (Set.Ico_subset_Icc_self hr)) hinit

private theorem sd_uniform_local_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (R : ℝ) (hR : 0 ≤ R) : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (z : E), ‖z‖ ≤ R →
      ∃ w : ℝ → E, w s = z ∧
        ∀ t ∈ Set.Ioo (s - ε) (s + ε), HasDerivAt w (F (w t)) t := by
  obtain ⟨L, hL0, hL⟩ := hF (R + 1) (by positivity)
  let B := L * (R + 1) + ‖F 0‖
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let ε := 1 / (B + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, fun s z hz => ?_⟩
  have hnorm (u : E) (hu : u ∈ Metric.closedBall z 1) : ‖u‖ ≤ R + 1 := by
    have hu' : ‖u - z‖ ≤ 1 := by simpa [dist_eq_norm_sub] using hu
    linarith [norm_le_norm_sub_add u z]
  have hbound (u : E) (hu : u ∈ Metric.closedBall z 1) : ‖F u‖ ≤ B := by
    calc
      ‖F u‖ ≤ ‖F u - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖u‖ + ‖F 0‖ := by
        gcongr
        simpa using hL u 0 (hnorm u hu) (by simpa using (show 0 ≤ R + 1 by positivity))
      _ ≤ B := by dsimp [B]; gcongr; exact hnorm u hu
  have hlip : LipschitzOnWith ⟨L, hL0⟩ F (Metric.closedBall z 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [dist_eq_norm_sub] using hL u v (hnorm u hu) (hnorm v hv)
  have htime : B * max ((s + ε) - s) (s - (s - ε)) ≤ 1 := by
    rw [show (s + ε) - s = ε by ring, show s - (s - ε) = ε by ring, max_self]
    dsimp [ε]
    field_simp
    nlinarith
  let pl := IsPicardLindelof.of_time_independent (tmin := s - ε) (tmax := s + ε)
    (t₀ := ⟨s, by constructor <;> linarith⟩)
    (a := 1) (r := 0) (L := ⟨B, hB0⟩) (K := ⟨L, hL0⟩) hbound hlip
    (by simpa using htime)
  obtain ⟨w, hw, hderiv⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨w, hw, fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

private theorem sd_maximal_contains_forward
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {y0 : E} {y : ℝ → E} {I : Set ℝ} (hmax : IsMaximalODESolution F y0 y I)
    (hbounded : ∀ b : ℝ, 0 ≤ b → ∃ R, 0 ≤ R ∧
      ∀ t ∈ I ∩ Set.Icc 0 b, ‖y t‖ ≤ R) : Set.Ici 0 ⊆ I := by
  classical
  obtain ⟨hopen, hconn, hzero, hy0, hy⟩ := hmax.1
  intro b hb
  by_contra hbI
  let S := I ∩ Set.Icc (0 : ℝ) b
  have hS : S.Nonempty := ⟨0, hzero, le_rfl, hb⟩
  have hSb : BddAbove S := ⟨b, fun _ ht => ht.2.2⟩
  let B := sSup S
  have hBb : B ≤ b := csSup_le hS (fun _ ht => ht.2.2)
  obtain ⟨R, hR, hbound⟩ := hbounded b hb
  obtain ⟨ε, hε, hlocal⟩ := sd_uniform_local_solution hF R hR
  obtain ⟨s, hs, hsB⟩ := exists_lt_of_lt_csSup hS (show B - ε < B by linarith)
  have hBend : B < s + ε := by linarith
  obtain ⟨w, hw, hw'⟩ := hlocal s (y s) (hbound s hs)
  let J := Set.Ioo s (s + ε)
  let z : ℝ → E := fun t => if t ∈ I then y t else w t
  have hJopen : IsOpen J := isOpen_Ioo
  have hslice : Set.EqOn y w (I ∩ J) := by
    intro t ht
    have hst : s ≤ t := le_of_lt ht.2.1
    have hIccI := hconn.Icc_subset hs.1 ht.1
    have hIccW : Set.Icc s t ⊆ Set.Ioo (s - ε) (s + ε) := by
      intro r hr
      exact ⟨by linarith [hr.1], lt_of_le_of_lt hr.2 ht.2.2⟩
    exact sd_ode_eqOn_Icc hF hst
      (fun r hr => (hy r (hIccI hr)).hasDerivWithinAt)
      (fun r hr => (hw' r (hIccW hr)).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun r hr => hy r (hIccI hr))
      (HasDerivAt.continuousOn fun r hr => hw' r (hIccW hr))
      hw.symm ⟨hst, le_rfl⟩
  have hzI : Set.EqOn z y I := fun t ht => if_pos ht
  have hzJ : Set.EqOn z w J := by
    intro t ht
    by_cases h : t ∈ I
    · simpa only [z, if_pos h] using hslice ⟨h, ht⟩
    · exact if_neg h
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hopen s hs.1
  let r := s + min d ε / 2
  have hsr : s < r := by dsimp [r]; have := lt_min hd hε; linarith
  have hrJ : r ∈ J := ⟨hsr, by dsimp [r]; linarith [min_le_right d ε]⟩
  have hrI : r ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsr)]
    dsimp [r]
    linarith [min_le_left d ε])
  have hsol : IsODESolutionOn F y0 z (I ∪ J) := by
    refine ⟨hopen.union hJopen, IsPreconnected.union' ⟨r, hrI, hrJ⟩ hconn
      (convex_Ioo s (s + ε)).isPreconnected, Or.inl hzero, (hzI hzero).trans hy0, ?_⟩
    intro t ht
    rcases ht with ht | ht
    · rw [hzI ht]
      exact (hy t ht).congr_of_eventuallyEq (Filter.mem_of_superset (hopen.mem_nhds ht)
        fun _ hu => hzI hu)
    · rw [hzJ ht]
      exact (hw' t ⟨by linarith [ht.1], ht.2⟩).congr_of_eventuallyEq
        (Filter.mem_of_superset (hJopen.mem_nhds ht) fun _ hu => hzJ hu)
  have hJI := hmax.2 z (I ∪ J) hsol Set.subset_union_left hzI
  have hsleB : s ≤ B := le_csSup hSb hs
  by_cases h : b < s + ε
  · exact hbI (hJI (Or.inr ⟨lt_of_le_of_ne hs.2.2 (fun e => hbI (e ▸ hs.1)), h⟩))
  · let t := (B + (s + ε)) / 2
    have htJ : t ∈ J := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have htS : t ∈ S := ⟨hJI (Or.inr htJ), by linarith [htJ.1, hs.2.1],
      le_trans (le_of_lt htJ.2) (le_of_not_gt h)⟩
    have htB := le_csSup hSb htS
    dsimp [t] at htB
    linarith

/-- The squared norm of a solution of a forced linear relaxation equation
decays exponentially to the squared bound on the forcing. -/
private theorem relaxation_sq_bound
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
    convert hex.mul ((hd r hr).norm_sq.sub_const (M ^ 2)) using 1 <;> simp [W] <;> ring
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

private theorem forward_square_integral_bound
    {H : Type*} [NormedAddCommGroup H] {v : ℝ → H} {B : ℝ}
    (hc : ContinuousOn v (Set.Ici 0))
    (hb : ∀ t : ℝ, 0 ≤ t → (∫ r in (0 : ℝ)..t, ‖v r‖ ^ 2) ≤ B) :
    MeasureTheory.IntegrableOn (fun t => ‖v t‖ ^ 2) (Set.Ici 0) ∧
      (∫ t in Set.Ici (0 : ℝ), ‖v t‖ ^ 2) ≤ B := by
  have hc2 := hc.norm.pow 2
  have hIoc (t : ℝ) : MeasureTheory.IntegrableOn (fun r => ‖v r‖ ^ 2) (Set.Ioc 0 t) := by
    by_cases ht : 0 ≤ t
    · exact ((hc2.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).1
    · rw [Set.Ioc_eq_empty (fun h => ht h.le)]
      exact MeasureTheory.integrableOn_empty
  have hi : MeasureTheory.IntegrableOn (fun r => ‖v r‖ ^ 2) (Set.Ioi 0) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 hIoc
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb t ht
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hle := le_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono hb)
  rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hi
  exact ⟨hi, by rwa [MeasureTheory.restrict_Ioi_eq_restrict_Ici] at hle⟩

private theorem integral_inner_young
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : MeasureTheory.Measure ℝ} {f w : ℝ → H}
    (hf : MeasureTheory.AEStronglyMeasurable f μ)
    (hw : MeasureTheory.AEStronglyMeasurable w μ)
    (hf2 : MeasureTheory.Integrable (fun t => ‖f t‖ ^ 2) μ)
    (hw2 : MeasureTheory.Integrable (fun t => ‖w t‖ ^ 2) μ)
    {k : ℝ} (hk : 0 < k) :
    MeasureTheory.Integrable (fun t => inner ℝ (f t) (w t)) μ ∧
      ‖∫ t, inner ℝ (f t) (w t) ∂μ‖ ≤
        k * (∫ t, ‖f t‖ ^ 2 ∂μ) + (4 * k)⁻¹ * (∫ t, ‖w t‖ ^ 2 ∂μ) := by
  have hmajor := (hf2.const_mul k).add (hw2.const_mul (4 * k)⁻¹)
  have hpt (t : ℝ) : ‖inner ℝ (f t) (w t)‖ ≤
      k * ‖f t‖ ^ 2 + (4 * k)⁻¹ * ‖w t‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    have hk' : 0 < 4 * k := by positivity
    apply (le_of_mul_le_mul_left ?_ hk')
    have hcancel : (4 * k) * (4 * k)⁻¹ = 1 := mul_inv_cancel₀ hk'.ne'
    rw [mul_add, ← mul_assoc (4 * k) (4 * k)⁻¹, hcancel, one_mul]
    nlinarith [sq_nonneg (2 * k * ‖f t‖ - ‖w t‖)]
  have hi := hmajor.mono' (hf.inner hw) (Eventually.of_forall hpt)
  refine ⟨hi, (MeasureTheory.norm_integral_le_integral_norm _).trans ?_⟩
  have hle := MeasureTheory.integral_mono hi.norm hmajor hpt
  change (∫ t, ‖inner ℝ (f t) (w t)‖ ∂μ) ≤
    ∫ t, k * ‖f t‖ ^ 2 + (4 * k)⁻¹ * ‖w t‖ ^ 2 ∂μ at hle
  rwa [MeasureTheory.integral_add (hf2.const_mul k) (hw2.const_mul (4 * k)⁻¹),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle

set_option maxHeartbeats 1400000 in
theorem rescaled_hbf_converges_to_steepest_descent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (hcompact : HasCompactSublevelSets data.Phi) (x0 v0 : H) :
    ∃ (x v : ℝ → H) (xe ve ae : ℝ → ℝ → H), IsForwardSD data x v ∧ x 0 = x0 ∧
      (∀ y w, IsForwardSD data y w → y 0 = x0 → Set.EqOn y x (Set.Ici 0)) ∧
      (∀ eps : ℝ, 0 < eps → IsForwardRescaledHBF data eps (xe eps) (ve eps) (ae eps) ∧
        xe eps 0 = x0 ∧ ve eps 0 = v0) ∧
      (∀ eps : ℝ, 0 < eps → ∀ y w b, IsForwardRescaledHBF data eps y w b →
        y 0 = x0 → w 0 = v0 → Set.EqOn y (xe eps) (Set.Ici 0)) ∧
      (∀ T : ℝ, 0 < T → ∀ delta : ℝ, 0 < delta →
        ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), ∀ t ∈ Set.Icc (0 : ℝ) T,
          ‖xe eps t - x t‖ < delta) ∧
      MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
      (∀ eps : ℝ, 0 < eps →
        MeasureTheory.MemLp (ve eps) 2 (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
      (∀ w : ℝ → H, MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Ici 0)) →
        Tendsto (fun eps => ∫ t in Set.Ici 0, inner ℝ (ve eps t - v t) (w t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ T : ℝ, 0 < T →
        (∀ eps : ℝ, 0 < eps → MeasureTheory.MemLp (fun t => ve eps t - v t) 2
          (MeasureTheory.volume.restrict (Set.Icc 0 T))) ∧ Tendsto
        (fun eps => ∫ t in Set.Icc (0 : ℝ) T, ‖ve eps t - v t‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (ContDiff ℝ 2 data.Phi →
        (∀ eps : ℝ, 0 < eps → MeasureTheory.MemLp (fun t => eps • ae eps t) 2
          (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
        Tendsto (fun eps => ∫ t in Set.Ici 0, ‖eps • ae eps t‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  classical
  have hforward : ∀ eps : ℝ, 0 < eps → ∃ x v a : ℝ → H,
      IsForwardRescaledHBF data eps x v a ∧ x 0 = x0 ∧ v 0 = v0 ∧
        HasHBFAsymptotics data eps⁻¹ x v a :=
    fun eps heps => forward_rescaled_hbf_exists data x0 v0 heps
  choose xe ve ae hsys hxe0 hve0 hasympt using hforward
  have htrajectory_sublevel :
      ∀ (eps : ℝ) (heps : 0 < eps) (t : ℝ), 0 ≤ t →
        data.Phi (xe eps heps t) ≤ data.Phi x0 + eps / 2 * ‖v0‖ ^ 2 := by
    intro eps heps t ht
    rcases hasympt eps heps with ⟨Einf, hmono, hlim, hvbdd, hvint, htail⟩
    have hE := hmono 0 t (by norm_num) ht
    have hE' :
        (1 / 2 : ℝ) * ‖ve eps heps t‖ ^ 2 + eps⁻¹ * data.Phi (xe eps heps t) ≤
          (1 / 2 : ℝ) * ‖v0‖ ^ 2 + eps⁻¹ * data.Phi x0 := by
      simpa [hbfEnergy, hxe0 eps heps, hve0 eps heps] using hE
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖ve eps heps t‖ ^ 2 := by positivity
    have hinv : eps * eps⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt heps)
    have hEmul := mul_le_mul_of_nonneg_left hE' heps.le
    have hEmul' :
        eps * ((1 / 2 : ℝ) * ‖ve eps heps t‖ ^ 2) + data.Phi (xe eps heps t) ≤
          eps * ((1 / 2 : ℝ) * ‖v0‖ ^ 2) + data.Phi x0 := by
      rw [mul_add, mul_add] at hEmul
      have hscale_t : eps * (eps⁻¹ * data.Phi (xe eps heps t)) =
          data.Phi (xe eps heps t) := by
        rw [← mul_assoc, hinv, one_mul]
      have hscale_0 : eps * (eps⁻¹ * data.Phi x0) = data.Phi x0 := by
        rw [← mul_assoc, hinv, one_mul]
      rw [hscale_t, hscale_0] at hEmul
      simpa using hEmul
    nlinarith
  have htrajectory_sublevel_uniform :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 → ∀ t : ℝ, 0 ≤ t →
        data.Phi (xe eps heps t) ≤ data.Phi x0 + (1 / 2 : ℝ) * ‖v0‖ ^ 2 := by
    intro eps heps heps1 t ht
    calc
      data.Phi (xe eps heps t) ≤ data.Phi x0 + eps / 2 * ‖v0‖ ^ 2 :=
        htrajectory_sublevel eps heps t ht
      _ ≤ data.Phi x0 + (1 / 2 : ℝ) * ‖v0‖ ^ 2 := by
        gcongr
  let C : ℝ := data.Phi x0 + (1 / 2 : ℝ) * ‖v0‖ ^ 2
  have hcompact_C : IsCompact {z : H | data.Phi z ≤ C} := by
    exact hcompact C
  have htrajectory_mem_compact :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 → ∀ t : ℝ, 0 ≤ t →
        xe eps heps t ∈ {z : H | data.Phi z ≤ C} := by
    intro eps heps heps1 t ht
    change data.Phi (xe eps heps t) ≤ C
    simpa [C] using htrajectory_sublevel_uniform eps heps heps1 t ht
  have henergy_identity :
      ∀ (eps : ℝ) (heps : 0 < eps) (s t : ℝ), 0 ≤ s → s ≤ t →
        eps / 2 * ‖ve eps heps t‖ ^ 2 + data.Phi (xe eps heps t) +
            ∫ u in s..t, ‖ve eps heps u‖ ^ 2 =
          eps / 2 * ‖ve eps heps s‖ ^ 2 + data.Phi (xe eps heps s) := by
    intro eps heps s t hs hst
    exact rescaled_energy_identity data heps (hsys eps heps) hs hst
  obtain ⟨m, hm⟩ := data.bounded_below
  have hvelocity_integral_bound :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 → ∀ t : ℝ, 0 ≤ t →
        ∫ u in (0 : ℝ)..t, ‖ve eps heps u‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m := by
    intro eps heps heps1 t ht
    have hid := henergy_identity eps heps 0 t (by norm_num) ht
    have hkin_t : 0 ≤ eps / 2 * ‖ve eps heps t‖ ^ 2 := by positivity
    have hphi_t : m ≤ data.Phi (xe eps heps t) := hm _
    have hint : 0 ≤ ∫ u in (0 : ℝ)..t, ‖ve eps heps u‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht (fun u _ => sq_nonneg _)
    have hinit : eps / 2 * ‖ve eps heps 0‖ ^ 2 + data.Phi (xe eps heps 0) =
        eps / 2 * ‖v0‖ ^ 2 + data.Phi x0 := by
      rw [hxe0 eps heps, hve0 eps heps]
    rw [hinit] at hid
    have hkin0 : eps / 2 * ‖v0‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v0‖ ^ 2 := by
      gcongr
    nlinarith
  let xef : ℝ → ℝ → H := fun eps t =>
    if heps : 0 < eps then xe eps heps t else x0
  let vef : ℝ → ℝ → H := fun eps t =>
    if heps : 0 < eps then ve eps heps t else v0
  let aef : ℝ → ℝ → H := fun eps t =>
    if heps : 0 < eps then ae eps heps t else 0
  have hfamily :
      ∀ eps : ℝ, 0 < eps →
        IsForwardRescaledHBF data eps (xef eps) (vef eps) (aef eps) ∧
          xef eps 0 = x0 ∧ vef eps 0 = v0 := by
    intro eps heps
    refine ⟨?_, ?_, ?_⟩
    · simpa [xef, vef, aef, heps] using hsys eps heps
    · simpa [xef, heps] using hxe0 eps heps
    · simpa [vef, heps] using hve0 eps heps
  have hHBunique (eps : ℝ) (heps : 0 < eps) (y w b : ℝ → H)
      (hy : IsForwardRescaledHBF data eps y w b) (hy0 : y 0 = x0) (hw0 : w 0 = v0) :
      Set.EqOn y (xef eps) (Set.Ici 0) := by
    obtain ⟨hx, hinit, hvinit⟩ := hfamily eps heps
    exact (hbf_forward_unique hy.toHBF hx.toHBF (hy0.trans hinit.symm)
      (hw0.trans hvinit.symm)).1
  have htrajectory_continuous :
      ∀ (eps : ℝ) (heps : 0 < eps) (T : ℝ), 0 ≤ T →
        ContinuousOn (xef eps) (Set.Icc (0 : ℝ) T) := by
    intro eps heps T hT t ht
    have hder := (hsys eps heps).2.1 t ht.1
    have hcont := hder.continuousWithinAt
    simpa [xef, heps] using hcont.mono (fun s hs => hs.1)
  have hvelocity_continuous :
      ∀ (eps : ℝ) (heps : 0 < eps) (s t : ℝ), 0 ≤ s → s ≤ t →
        ContinuousOn (vef eps) (Set.Icc s t) := by
    intro eps heps s t hs hst u hu
    have hder := (hsys eps heps).2.2.1 u (le_trans hs hu.1)
    have hcont := hder.continuousWithinAt
    simpa [vef, heps] using hcont.mono (fun z hz => le_trans hs hz.1)
  have hposition_identity :
      ∀ (eps : ℝ) (heps : 0 < eps) (s t : ℝ), 0 ≤ s → s ≤ t →
        xef eps t - xef eps s = ∫ u in s..t, vef eps u := by
    intro eps heps s t hs hst
    have hxc : ContinuousOn (xef eps) (Set.Icc s t) := by
      intro u hu
      have hder := (hsys eps heps).2.1 u (le_trans hs hu.1)
      have hcont := hder.continuousWithinAt
      simpa [xef, heps] using hcont.mono (fun z hz => le_trans hs hz.1)
    have hvi : IntervalIntegrable (vef eps) MeasureTheory.volume s t :=
      (hvelocity_continuous eps heps s t hs hst).intervalIntegrable_of_Icc hst
    have hxd : ∀ u ∈ Set.Ioo s t, HasDerivAt (xef eps) (vef eps u) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
      have hder := (hsys eps heps).2.1 u (le_of_lt hu0)
      have hder' := hder.hasDerivAt (by
        simpa [← mem_interior_iff_mem_nhds] using hu0)
      simpa [xef, vef, heps] using hder'
    exact hbf_position_interval_identity (xef eps) (vef eps) hst hxc hxd hvi
  have hposition_norm_bound :
      ∀ (eps : ℝ) (heps : 0 < eps) (s t : ℝ), 0 ≤ s → s ≤ t →
        ‖xef eps t - xef eps s‖ ≤ ∫ u in s..t, ‖vef eps u‖ := by
    intro eps heps s t hs hst
    rw [hposition_identity eps heps s t hs hst]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  have hvelocity_interval_bound :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 →
        ∀ (s t : ℝ), 0 ≤ s → s ≤ t →
          ∫ u in s..t, ‖vef eps u‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m := by
    intro eps heps heps1 s t hs hst
    have h0s : IntervalIntegrable (fun u => ‖vef eps u‖ ^ 2)
        MeasureTheory.volume 0 s := by
      exact (hvelocity_continuous eps heps 0 s (by norm_num) hs).norm.pow 2
        |>.intervalIntegrable_of_Icc hs
    have hst' : IntervalIntegrable (fun u => ‖vef eps u‖ ^ 2)
        MeasureTheory.volume s t := by
      exact (hvelocity_continuous eps heps s t hs hst).norm.pow 2
        |>.intervalIntegrable_of_Icc hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hst'
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..s, ‖vef eps u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hs (fun u _ => sq_nonneg _)
    have hbound := hvelocity_integral_bound eps heps heps1 t (le_trans hs hst)
    have hbound' : ∫ u in (0 : ℝ)..t, ‖vef eps u‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m := by
      simpa [vef, heps] using hbound
    nlinarith
  have hinterval_holder_bound :
      ∀ {f : ℝ → H} {s t C : ℝ}, s ≤ t →
        ContinuousOn f (Set.Icc s t) →
        (∫ u in s..t, ‖f u‖ ^ 2) ≤ C →
        ∫ u in s..t, ‖f u‖ ≤ Real.sqrt (t - s) * Real.sqrt C := by
    intro f s t C hst hcont hbound
    let μ : MeasureTheory.Measure ℝ :=
      MeasureTheory.volume.restrict (Set.Ioc s t)
    have hfmeas : MeasureTheory.AEStronglyMeasurable (fun u => ‖f u‖) μ := by
      dsimp [μ]
      exact (hcont.norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    obtain ⟨R, hR⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : H)
    have hfmem : MeasureTheory.MemLp (fun u => ‖f u‖) (ENNReal.ofReal 2) μ := by
      apply MeasureTheory.MemLp.of_bound hfmeas R
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      have hfu : f u ∈ Metric.closedBall (0 : H) R :=
        hR ⟨u, Set.Ioc_subset_Icc_self hu, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hfu
    have hgmem : MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ))
        (ENNReal.ofReal 2) μ := by
      simpa using
        (MeasureTheory.memLp_const (μ := μ) (p := ENNReal.ofReal 2) (1 : ℝ))
    have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (Real.holderConjugate_iff.mpr
        (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1))
      hfmem hgmem
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_one, mul_one]
      at hholder
    norm_num [Real.rpow_natCast] at hholder
    have hleft : (∫ a, ‖f a‖ ∂μ) = ∫ u in s..t, ‖f u‖ := by
      rw [intervalIntegral.integral_of_le hst]
    have hsq : (∫ a, ‖f a‖ ^ 2 ∂μ) = ∫ u in s..t, ‖f u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hst]
    have hmu : μ.real Set.univ = t - s := by
      simp [μ, MeasureTheory.measureReal_def, Real.volume_Ioc, hst]
    rw [hleft, hsq, hmu] at hholder
    have hI0 : 0 ≤ (∫ u in s..t, ‖f u‖ ^ 2) :=
      intervalIntegral.integral_nonneg hst (fun u _ => sq_nonneg _)
    have hlen0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hroot : (∫ u in s..t, ‖f u‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        C ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hI0 hbound (by norm_num)
    have hlenroot : 0 ≤ (t - s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hlen0 _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    calc
      ∫ u in s..t, ‖f u‖ ≤
          (∫ u in s..t, ‖f u‖ ^ 2) ^ (1 / 2 : ℝ) *
            (t - s) ^ (1 / 2 : ℝ) := hholder
      _ ≤ C ^ (1 / 2 : ℝ) * (t - s) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot hlenroot
      _ = (t - s) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) := by ring
  have hposition_holder_bound :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 →
        ∀ (s t : ℝ), 0 ≤ s → s ≤ t →
          ‖xef eps t - xef eps s‖ ≤
            Real.sqrt (t - s) *
              Real.sqrt ((1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m) := by
    intro eps heps heps1 s t hs hst
    calc
      ‖xef eps t - xef eps s‖ ≤ ∫ u in s..t, ‖vef eps u‖ :=
        hposition_norm_bound eps heps s t hs hst
      _ ≤ Real.sqrt (t - s) *
          Real.sqrt ((1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m) :=
        hinterval_holder_bound hst
          (hvelocity_continuous eps heps s t hs hst)
          (hvelocity_interval_bound eps heps heps1 s t hs hst)
  have hfamily_equicontinuous :
      ∀ (T : ℝ), 0 ≤ T → ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (eps : ℝ), 0 < eps → eps ≤ 1 →
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
              |s - t| < δ → dist (xef eps s) (xef eps t) < η := by
    intro T hT η hη
    let B : ℝ := (1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m
    have hB0 : 0 ≤ B := by
      dsimp [B]
      have hm0 := hm x0
      have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v0‖ ^ 2 := by positivity
      linarith
    have hK0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    by_cases hK : Real.sqrt B = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro eps heps heps1 s hs t ht hstδ
      rcases le_total s t with hst | hts
      · have hb := hposition_holder_bound eps heps heps1 s t hs.1 hst
        have hz : ‖xef eps t - xef eps s‖ = 0 := by
          have hK' : Real.sqrt ((1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m) = 0 := by
            simpa [B] using hK
          rw [hK', mul_zero] at hb
          exact le_antisymm hb (norm_nonneg _)
        calc
          dist (xef eps s) (xef eps t) = ‖xef eps t - xef eps s‖ := by
            rw [dist_eq_norm, norm_sub_rev]
          _ = 0 := hz
          _ < η := hη
      · have hb := hposition_holder_bound eps heps heps1 t s ht.1 hts
        have hz : ‖xef eps s - xef eps t‖ = 0 := by
          have hK' : Real.sqrt ((1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m) = 0 := by
            simpa [B] using hK
          rw [hK', mul_zero] at hb
          exact le_antisymm hb (norm_nonneg _)
        calc
          dist (xef eps s) (xef eps t) = ‖xef eps s - xef eps t‖ := by
            rw [dist_eq_norm]
          _ = 0 := hz
          _ < η := hη
    · have hKpos : 0 < Real.sqrt B := lt_of_le_of_ne hK0 (Ne.symm hK)
      let δ : ℝ := (η / Real.sqrt B) ^ 2
      have hδ : 0 < δ := by
        dsimp [δ]
        positivity
      refine ⟨δ, hδ, ?_⟩
      intro eps heps heps1 s hs t ht hstδ
      rcases le_total s t with hst | hts
      · have hdiff : t - s < (η / Real.sqrt B) ^ 2 := by
          have hnonpos : s - t ≤ 0 := sub_nonpos.mpr hst
          rw [abs_of_nonpos hnonpos] at hstδ
          simpa [δ, sub_eq_add_neg, add_comm] using hstδ
        have hsqrt : Real.sqrt (t - s) < η / Real.sqrt B := by
          apply (Real.sqrt_lt' (div_pos hη hKpos)).2
          exact hdiff
        have hmul : Real.sqrt (t - s) * Real.sqrt B < η := by
          have hmul' := mul_lt_mul_of_pos_right hsqrt hKpos
          field_simp at hmul' ⊢
          exact hmul'
        have hb := hposition_holder_bound eps heps heps1 s t hs.1 hst
        calc
          dist (xef eps s) (xef eps t) = ‖xef eps t - xef eps s‖ := by
            rw [dist_eq_norm, norm_sub_rev]
          _ ≤ Real.sqrt (t - s) * Real.sqrt B := by simpa [B] using hb
          _ < η := hmul
      · have hdiff : s - t < (η / Real.sqrt B) ^ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hstδ
          simpa [δ] using hstδ
        have hsqrt : Real.sqrt (s - t) < η / Real.sqrt B := by
          apply (Real.sqrt_lt' (div_pos hη hKpos)).2
          exact hdiff
        have hmul : Real.sqrt (s - t) * Real.sqrt B < η := by
          have hmul' := mul_lt_mul_of_pos_right hsqrt hKpos
          field_simp at hmul' ⊢
          exact hmul'
        have hb := hposition_holder_bound eps heps heps1 t s ht.1 hts
        calc
          dist (xef eps s) (xef eps t) = ‖xef eps s - xef eps t‖ := by
            rw [dist_eq_norm]
          _ ≤ Real.sqrt (s - t) * Real.sqrt B := by
            simpa [B, norm_sub_rev] using hb
          _ < η := hmul
  have hfinite_family_compact :
      ∀ (T : ℝ), 0 ≤ T →
        IsCompact (closure {f : C(Set.Icc (0 : ℝ) T, H) |
          ∃ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 ∧
            ∃ hcont : ContinuousOn (xef eps) (Set.Icc (0 : ℝ) T),
              f = ⟨(Set.Icc (0 : ℝ) T).restrict (xef eps),
                continuousOn_iff_continuous_restrict.mp hcont⟩}) := by
    intro T hT
    let F : Set (C(Set.Icc (0 : ℝ) T, H)) :=
      {f | ∃ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 ∧
        ∃ hcont : ContinuousOn (xef eps) (Set.Icc (0 : ℝ) T),
          f = ⟨(Set.Icc (0 : ℝ) T).restrict (xef eps),
            continuousOn_iff_continuous_restrict.mp hcont⟩}
    have hrange : ∀ f ∈ F, ∀ t, f t ∈ {z : H | data.Phi z ≤ C} := by
      intro f hf t
      rcases hf with ⟨eps, heps, heps1, hcont, rfl⟩
      simpa [xef, heps] using htrajectory_mem_compact eps heps heps1 t.1 t.2.1
    have hequicont : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ f ∈ F, ∀ (s t : Set.Icc (0 : ℝ) T),
          |(s : ℝ) - (t : ℝ)| < δ → dist (f s) (f t) < η := by
      intro η hη
      obtain ⟨δ, hδ, hδfamily⟩ := hfamily_equicontinuous T hT η hη
      refine ⟨δ, hδ, ?_⟩
      intro f hf s t hst
      rcases hf with ⟨eps, heps, heps1, hcont, rfl⟩
      simpa using hδfamily eps heps heps1 s.1 s.2 t.1 t.2 hst
    exact arzela_ascoli_compactness_criterion T hT
      {z : H | data.Phi z ≤ C} hcompact_C F hrange hequicont
  have hgrad_continuous : Continuous data.gradPhi := by
    rw [continuous_iff_continuousAt]
    intro u
    obtain ⟨L, hL0, hLip⟩ :=
      data.grad_lipschitz_on_bounded (‖u‖ + 1) (by positivity)
    apply Metric.continuousAt_iff.2
    intro eta heta
    by_cases hL : L = 0
    · refine ⟨1 / 2, by positivity, ?_⟩
      intro y hy
      rw [dist_eq_norm] at hy ⊢
      have hyR : ‖y‖ ≤ ‖u‖ + 1 := by
        calc
          ‖y‖ = ‖(y - u) + u‖ := by congr 1; module
          _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ ‖u‖ + 1 := by linarith
      have huu : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      have hzero := hLip y u hyR huu
      rw [hL] at hzero
      have : ‖data.gradPhi y - data.gradPhi u‖ = 0 :=
        le_antisymm (by simpa using hzero) (norm_nonneg _)
      rw [this]
      exact heta
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
      refine ⟨min (1 / 2) (eta / L),
        lt_min (by positivity) (div_pos heta hLpos), ?_⟩
      intro y hy
      rw [dist_eq_norm] at hy ⊢
      have hyR : ‖y‖ ≤ ‖u‖ + 1 := by
        calc
          ‖y‖ = ‖(y - u) + u‖ := by congr 1; module
          _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ ‖u‖ + 1 := by
            linarith [lt_of_lt_of_le hy (min_le_left _ _)]
      have huu : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      calc
        ‖data.gradPhi y - data.gradPhi u‖ ≤ L * ‖y - u‖ :=
          hLip y u hyR huu
        _ < L * (eta / L) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) hLpos
        _ = eta := by field_simp
  have hscaled_velocity_square_bound :
      ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ 1 → ∀ t : ℝ, 0 ≤ t →
        ‖eps • vef eps t‖ ^ 2 ≤
          eps * (‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)) := by
    intro eps heps heps1 t ht
    have hid := henergy_identity eps heps 0 t (by norm_num) ht
    have hphi : m ≤ data.Phi (xe eps heps t) := hm _
    have hint : 0 ≤ ∫ u in (0 : ℝ)..t, ‖ve eps heps u‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht (fun u _ => sq_nonneg _)
    have hinit : eps / 2 * ‖ve eps heps 0‖ ^ 2 + data.Phi (xe eps heps 0) =
        eps / 2 * ‖v0‖ ^ 2 + data.Phi x0 := by
      rw [hxe0 eps heps, hve0 eps heps]
    rw [hinit] at hid
    have hmass : eps * ‖ve eps heps t‖ ^ 2 ≤
        eps * ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m) := by
      nlinarith
    have hmass_scaled := mul_le_mul_of_nonneg_left hmass heps.le
    rw [show vef eps t = ve eps heps t by simp [vef, heps],
      norm_smul, Real.norm_eq_abs, abs_of_pos heps]
    calc
      (eps * ‖ve eps heps t‖) ^ 2 =
          eps * (eps * ‖ve eps heps t‖ ^ 2) := by ring
      _ ≤ eps * (eps * ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)) := hmass_scaled
      _ ≤ eps * (‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)) := by
        gcongr
        nlinarith [sq_nonneg ‖v0‖]
  have hscaled_velocity_vanishes_uniformly :
      ∀ delta : ℝ, 0 < delta →
        ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
          ∀ t ∈ Set.Ici (0 : ℝ), ‖eps • vef eps t‖ < delta := by
    intro delta hdelta
    let D : ℝ := ‖v0‖ ^ 2 + 2 * (data.Phi x0 - m)
    have hD0 : 0 ≤ D := by
      dsimp [D]
      nlinarith [hm x0, sq_nonneg ‖v0‖]
    by_cases hD : D = 0
    · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono inf_le_left
            (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps heps heps1
      intro t ht
      have hbound := hscaled_velocity_square_bound eps heps (le_of_lt heps1) t ht
      have hzero : ‖eps • vef eps t‖ ^ 2 = 0 := by
        apply le_antisymm
        · simpa [D, hD] using hbound
        · exact sq_nonneg _
      have hnorm : ‖eps • vef eps t‖ = 0 := (sq_eq_zero_iff).mp hzero
      simpa [hnorm] using hdelta
    · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
      have hr : 0 < min (1 : ℝ) (delta ^ 2 / D) := by positivity
      filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hr)] with eps heps hepsr
      intro t ht
      have heps1 : eps ≤ 1 := le_trans (le_of_lt hepsr) (min_le_left _ _)
      have hepsD : eps * D < delta ^ 2 := by
        have hepsquot : eps < delta ^ 2 / D :=
          lt_of_lt_of_le hepsr (min_le_right _ _)
        exact (lt_div_iff₀ hDpos).mp hepsquot
      have hbound := hscaled_velocity_square_bound eps heps heps1 t ht
      have hsquare : ‖eps • vef eps t‖ ^ 2 < delta ^ 2 :=
        lt_of_le_of_lt (by simpa [D] using hbound) hepsD
      nlinarith [norm_nonneg (eps • vef eps t)]
  have hrescaled_integral_identity :
      ∀ (eps : ℝ) (heps : 0 < eps) (s t : ℝ), 0 ≤ s → s ≤ t →
        eps • (vef eps t - vef eps s) + (xef eps t - xef eps s) +
            ∫ u in s..t, data.gradPhi (xef eps u) = 0 := by
    intro eps heps s t hs hst
    let q : ℝ → H := fun u => eps • vef eps u + xef eps u
    have hxc : ContinuousOn (xef eps) (Set.Icc s t) := by
      intro u hu
      have hder := (hsys eps heps).2.1 u (le_trans hs hu.1)
      have hcont := hder.continuousWithinAt
      simpa [xef, heps] using hcont.mono (fun z hz => le_trans hs hz.1)
    have hvc := hvelocity_continuous eps heps s t hs hst
    have hqcont : ContinuousOn q (Set.Icc s t) := by
      exact (hvc.const_smul eps).add hxc
    have hgcont : ContinuousOn (fun u => -data.gradPhi (xef eps u))
        (Set.Icc s t) :=
      (hgrad_continuous.continuousOn.comp' hxc (fun _ _ => Set.mem_univ _)).neg
    have hgint : IntervalIntegrable (fun u => -data.gradPhi (xef eps u))
        MeasureTheory.volume s t := hgcont.intervalIntegrable_of_Icc hst
    have hqder : ∀ u ∈ Set.Ioo s t,
        HasDerivAt q (-data.gradPhi (xef eps u)) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt hs hu.1
      have hx := ((hsys eps heps).2.1 u (le_of_lt hu0)).hasDerivAt (by
        simpa [← mem_interior_iff_mem_nhds] using hu0)
      have hv := ((hsys eps heps).2.2.1 u (le_of_lt hu0)).hasDerivAt (by
        simpa [← mem_interior_iff_mem_nhds] using hu0)
      have hsum : HasDerivAt q (eps • aef eps u + vef eps u) u := by
        simpa [q, xef, vef, aef, heps] using (hv.const_smul eps).add hx
      have hode : eps • aef eps u + vef eps u + data.gradPhi (xef eps u) = 0 := by
        simpa [xef, vef, aef, heps] using (hsys eps heps).2.2.2 u (le_of_lt hu0)
      apply hsum.congr_deriv
      exact eq_neg_of_add_eq_zero_left hode
    have hbase := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hst hqcont hqder hgint
    have hneg : (∫ u in s..t, -data.gradPhi (xef eps u)) =
        -(∫ u in s..t, data.gradPhi (xef eps u)) := by
      rw [intervalIntegral.integral_neg]
    rw [hneg] at hbase
    calc
      eps • (vef eps t - vef eps s) + (xef eps t - xef eps s) +
          ∫ u in s..t, data.gradPhi (xef eps u) =
          (q t - q s) + ∫ u in s..t, data.gradPhi (xef eps u) := by
            dsimp [q]
            module
      _ = 0 := by rw [← hbase]; module
  have hsd_field_radial_lipschitz : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ p q : H, ‖p‖ ≤ R → ‖q‖ ≤ R →
        ‖(-data.gradPhi p) - (-data.gradPhi q)‖ ≤ L * ‖p - q‖ := by
    intro R hR
    obtain ⟨L, hL0, hL⟩ := data.grad_lipschitz_on_bounded R hR
    refine ⟨L, hL0, ?_⟩
    intro p q hp hq
    simpa only [neg_sub_neg, norm_sub_rev] using hL p q hp hq
  obtain ⟨xsd, Isd, hsd_maximal, hsd_unique, hsd_no_bounded_endpoint⟩ :=
    cauchy_lipschitz_banach (fun u : H => -data.gradPhi u)
      hsd_field_radial_lipschitz x0
  obtain ⟨hsd_open, hsd_connected, hsd_zero, hsd_init, hsd_deriv⟩ := hsd_maximal.1
  let vsd : ℝ → H := fun t => -data.gradPhi (xsd t)
  have hsd_potential_deriv (t : ℝ) (ht : t ∈ Isd) :
      HasDerivAt (fun u => data.Phi (xsd u)) (-‖vsd t‖ ^ 2) t := by
    have hd := rescaled_hbf_phi_comp_hasDeriv data xsd (hsd_deriv t ht)
    simpa [vsd, inner_neg_right, real_inner_self_eq_norm_sq] using hd
  have hsd_sublevel (t : ℝ) (ht : t ∈ Isd) (ht0 : 0 ≤ t) :
      data.Phi (xsd t) ≤ data.Phi x0 := by
    have hsub := hsd_connected.Icc_subset hsd_zero ht
    have hd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) t) := hsd_potential_deriv r (hsub hr)
    have hc : ContinuousOn (fun u => data.Phi (xsd u)) (Set.Icc (0 : ℝ) t) :=
      HasDerivAt.continuousOn hd
    have hm : AntitoneOn (fun u => data.Phi (xsd u)) (Set.Icc (0 : ℝ) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
      · exact fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hd r (interior_subset hr)).deriv]
        exact neg_nonpos.mpr (sq_nonneg _)
    simpa [hsd_init] using hm ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hsd_forward : Set.Ici 0 ⊆ Isd := by
    apply sd_maximal_contains_forward hsd_field_radial_lipschitz hsd_maximal
    intro b _
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcompact_C.isBounded
    refine ⟨max R 0, le_max_right _ _, fun t ht => ?_⟩
    apply (hR (xsd t) ?_).trans (le_max_left _ _)
    have hphi := hsd_sublevel t ht.1 ht.2.1
    exact hphi.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖v0‖ ^ 2))
  have hsd : IsForwardSD data xsd vsd :=
    ⟨fun t ht => (hsd_deriv t (hsd_forward ht)).hasDerivWithinAt,
      fun t _ => neg_add_cancel _⟩
  have hSDunique (y w : ℝ → H) (hy : IsForwardSD data y w) (hy0 : y 0 = x0) :
      Set.EqOn y xsd (Set.Ici 0) := by
    intro t ht
    have hyd (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt y (-data.gradPhi (y r)) (Set.Ici 0) r :=
      (hy.1 r hr).congr_deriv (eq_neg_of_add_eq_zero_left (hy.2 r hr))
    exact sd_ode_eqOn_Icc hsd_field_radial_lipschitz ht
      (fun r hr => (hyd r hr.1).mono (Set.Ici_subset_Ici.mpr hr.1))
      (fun r hr => (hsd_deriv r (hsd_forward hr.1)).hasDerivWithinAt)
      (fun r hr => (hyd r hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun r hr => (hsd_deriv r (hsd_forward hr.1)).continuousAt.continuousWithinAt)
      (hy0.trans hsd_init.symm) ⟨ht, le_rfl⟩
  have hsd_mem_compact (t : ℝ) (ht : 0 ≤ t) :
      xsd t ∈ {z : H | data.Phi z ≤ C} := by
    exact (hsd_sublevel t (hsd_forward ht) ht).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖v0‖ ^ 2))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcompact_C.isBounded
  have hR0 : 0 ≤ R := (norm_nonneg (xsd 0)).trans (hR _ (hsd_mem_compact 0 le_rfl))
  obtain ⟨L, hL, hLip⟩ := data.grad_lipschitz_on_bounded R hR0
  have huniform : ∀ T : ℝ, 0 < T → ∀ delta : ℝ, 0 < delta →
      ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖xef eps t - xsd t‖ < delta := by
    intro T hT delta hdelta
    let M : ℝ := 2 * Real.exp (L * T)
    have hM0 : 0 < M := by dsimp [M]; positivity
    let eta : ℝ := delta / (M + 1)
    have heta : 0 < eta := div_pos hdelta (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono inf_le_left
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hscaled_velocity_vanishes_uniformly eta heta] with eps heps heps1 hsmall
    change 0 < eps at heps
    let q : ℝ → H := fun t => eps • vef eps t + (xef eps t - xsd t)
    have hxe (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt (xef eps) (vef eps t) (Set.Ici 0) t := by
      exact (hfamily eps heps).1.2.1 t ht
    have hve (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt (vef eps) (aef eps t) (Set.Ici 0) t := by
      exact (hfamily eps heps).1.2.2.1 t ht
    have hqc : ContinuousOn q (Set.Icc (0 : ℝ) T) := by
      apply ContinuousOn.mono (s := Set.Ici 0) _ Set.Icc_subset_Ici_self
      have hvc : ContinuousOn (vef eps) (Set.Ici 0) :=
        fun t ht => (hve t ht).continuousWithinAt
      have hxc : ContinuousOn (xef eps) (Set.Ici 0) :=
        fun t ht => (hxe t ht).continuousWithinAt
      have hsdc : ContinuousOn xsd (Set.Ici 0) :=
        fun t ht => (hsd.1 t ht).continuousWithinAt
      exact (hvc.const_smul eps).add (hxc.sub hsdc)
    let f : ℝ → H := fun t => -(data.gradPhi (xef eps t) - data.gradPhi (xsd t))
    have hqd (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) :
        HasDerivWithinAt q (f t) (Set.Ici t) t := by
      have ho : eps • aef eps t + vef eps t + data.gradPhi (xef eps t) = 0 := by
        exact (hfamily eps heps).1.2.2.2 t ht.1
      have heq : eps • aef eps t + (vef eps t - vsd t) = f t := by
        dsimp [vsd, f]
        rw [show eps • aef eps t + (vef eps t - -data.gradPhi (xsd t)) =
            (eps • aef eps t + vef eps t + data.gradPhi (xef eps t)) -
              (data.gradPhi (xef eps t) - data.gradPhi (xsd t)) by abel, ho]
        exact zero_sub _
      rw [← heq]
      exact (((hve t ht.1).const_smul eps).add ((hxe t ht.1).sub (hsd.1 t ht.1))).mono
        (fun _ hs => ht.1.trans hs)
    have hq0 : ‖q 0‖ ≤ eta := by
      have hpos0 : xef eps 0 = x0 := (hfamily eps heps).2.1
      have hh := hsmall 0 (Set.mem_Ici.mpr le_rfl)
      simpa [q, hpos0, hsd_init] using hh.le
    have hdiff (t : ℝ) (ht : 0 ≤ t) :
        ‖xef eps t - xsd t‖ ≤ ‖q t‖ + ‖eps • vef eps t‖ := by
      have hh := norm_le_norm_sub_add (xef eps t - xsd t) (q t)
      rw [show xef eps t - xsd t - q t = -(eps • vef eps t) by dsimp [q]; abel,
        norm_neg, add_comm] at hh
      exact hh
    have hfd (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) :
        ‖f t‖ ≤ L * ‖q t‖ + L * eta := by
      have hp : xef eps t ∈ {z : H | data.Phi z ≤ C} := by
        simpa [xef, heps] using htrajectory_mem_compact eps heps heps1.le t ht.1
      have hh := hLip _ _ (hR _ hp) (hR _ (hsd_mem_compact t ht.1))
      rw [show ‖f t‖ = ‖data.gradPhi (xef eps t) - data.gradPhi (xsd t)‖ by dsimp [f]; rw [norm_neg]]
      exact hh.trans ((mul_le_mul_of_nonneg_left ((hdiff t ht.1).trans
        (add_le_add_right (hsmall t ht.1).le _)) hL).trans_eq (mul_add _ _ _))
    intro t ht
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le hqc hqd hq0 hfd t ht
    have hg : gronwallBound eta L (L * eta) (t - 0) ≤ eta * M := by
      have hle := gronwallBound_mono heta.le (mul_nonneg hL heta.le) hL
        (show t - 0 ≤ T by simpa using ht.2)
      apply hle.trans
      by_cases hzero : L = 0
      · simp [hzero, gronwallBound_K0, M]
        linarith
      · rw [gronwallBound_of_K_ne_0 hzero]
        have hdiv : L * eta / L = eta := by field_simp
        rw [hdiv]
        dsimp [M]
        nlinarith [heta.le]
    have heq : eta * (M + 1) = delta := div_mul_cancel₀ _ (by positivity)
    calc
      ‖xef eps t - xsd t‖ ≤ ‖q t‖ + ‖eps • vef eps t‖ := hdiff t ht.1
      _ < eta * M + eta := add_lt_add_of_le_of_lt (hb.trans hg) (hsmall t ht.1)
      _ = delta := by linarith [mul_add eta M 1]
  have hxsd_c : ContinuousOn xsd (Set.Ici 0) :=
    fun t ht => (hsd.1 t ht).continuousWithinAt
  have hvsd_c : ContinuousOn vsd (Set.Ici 0) :=
    (hgrad_continuous.continuousOn.comp' hxsd_c (fun _ _ => Set.mem_univ _)).neg
  have hforce_bound (p : H) (hp : ‖p‖ ≤ R) :
      ‖data.gradPhi p‖ ≤ L * R + ‖data.gradPhi 0‖ := by
    have hh := hLip p 0 hp (by simpa using hR0)
    have hh' : ‖data.gradPhi p - data.gradPhi 0‖ ≤ L * ‖p‖ := by simpa using hh
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (hh'.trans (mul_le_mul_of_nonneg_left hp hL)) _)
  let G := L * R + ‖data.gradPhi 0‖
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let V := ‖v0‖ + G
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hvsd_bound (t : ℝ) (ht : 0 ≤ t) : ‖vsd t‖ ≤ G := by
    simpa [vsd, G] using hforce_bound _ (hR _ (hsd_mem_compact t ht))
  have hvef_bound (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) (t : ℝ)
      (ht : 0 ≤ t) : ‖vef eps t‖ ≤ V := by
    have hb := relaxation_sq_bound (u := vef eps) (du := aef eps)
      (f := fun r => -data.gradPhi (xef eps r)) heps ht hG
      (hvelocity_continuous eps heps 0 t le_rfl ht)
      (fun r hr => ((hfamily eps heps).1.2.2.1 r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
      (fun r hr => eq_neg_of_add_eq_zero_left ((hfamily eps heps).1.2.2.2 r hr.1.le))
      (fun r hr => by
        have hp : xef eps r ∈ {z : H | data.Phi z ≤ C} := by
          simpa [xef, heps] using htrajectory_mem_compact eps heps heps1 r hr.1.le
        simpa [G] using hforce_bound _ (hR _ hp))
    rw [(hfamily eps heps).2.2] at hb
    have hex : Real.exp (-(t - 0) / eps) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
    have hle := mul_le_mul_of_nonneg_right hex (sq_nonneg ‖v0‖)
    apply le_of_not_gt
    intro hbad
    dsimp [V] at hbad
    have hs := mul_self_lt_mul_self (show 0 ≤ ‖v0‖ + G by positivity) hbad
    nlinarith [mul_nonneg (norm_nonneg v0) hG]
  have hvef_tendsto (t : ℝ) (ht : 0 < t) :
      Tendsto (fun eps => vef eps t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (vsd t)) := by
    rw [Metric.tendsto_nhds]
    intro eta heta
    have hcont : ContinuousAt vsd t := (hvsd_c t ht.le).continuousAt (Ici_mem_nhds ht)
    obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hcont (eta / 4) (by positivity)
    let s : ℝ := t - min (d / 2) (t / 2)
    have hs : 0 ≤ s := by dsimp [s]; linarith [min_le_right (d / 2) (t / 2)]
    have hst : s < t := by dsimp [s]; linarith [lt_min (half_pos hd) (half_pos ht)]
    have hclose (r : ℝ) (hr : r ∈ Set.Ioo s t) : ‖vsd r - vsd t‖ ≤ eta / 4 := by
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hnear
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
      dsimp [s] at hr
      have hsub : t - min (d / 2) (t / 2) < r := hr.1
      linarith [min_le_left (d / 2) (t / 2)]
    have hscale : Tendsto (fun eps : ℝ => (t - s) * eps⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hst) tendsto_const_nhds tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun eps : ℝ => Real.exp (-(t - s) / eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale) using 1
      funext eps
      simp only [Function.comp_apply]
      congr 1
      ring
    let D : ℝ := (V + G) ^ 2
    have hsmall : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
        Real.exp (-(t - s) / eps) * D < eta ^ 2 / 2 := by
      have hlim := hexp.mul_const D
      rw [zero_mul] at hlim
      exact hlim.eventually (Iio_mem_nhds (by positivity))
    let delta : ℝ := eta / (4 * (L + 1))
    have hdelta : 0 < delta := div_pos heta (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono inf_le_left
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      huniform t ht delta hdelta, hsmall] with eps heps heps1 hpos hbound
    change 0 < eps at heps
    let u : ℝ → H := fun r => vef eps r - vsd t
    let f : ℝ → H := fun r => -data.gradPhi (xef eps r) - vsd t
    have hf (r : ℝ) (hr : r ∈ Set.Ioo s t) : ‖f r‖ ≤ eta / 2 := by
      have hr0 : 0 ≤ r := hs.trans hr.1.le
      have hp : xef eps r ∈ {z : H | data.Phi z ≤ C} := by
        simpa [xef, heps] using htrajectory_mem_compact eps heps heps1.le r hr0
      have hgrad := hLip _ _ (hR _ hp) (hR _ (hsd_mem_compact r hr0))
      have heq : L * delta ≤ eta / 4 := by
        have h := div_mul_cancel₀ eta (show 4 * (L + 1) ≠ 0 by positivity)
        change delta * (4 * (L + 1)) = eta at h
        nlinarith
      calc
        ‖f r‖ = ‖(-(data.gradPhi (xef eps r) - data.gradPhi (xsd r))) +
            (vsd r - vsd t)‖ := by dsimp [f, vsd]; congr 1; abel
        _ ≤ ‖data.gradPhi (xef eps r) - data.gradPhi (xsd r)‖ +
            ‖vsd r - vsd t‖ := by
          simpa only [norm_neg] using
            norm_add_le (-(data.gradPhi (xef eps r) - data.gradPhi (xsd r))) (vsd r - vsd t)
        _ ≤ L * delta + eta / 4 := add_le_add
          (hgrad.trans (mul_le_mul_of_nonneg_left (hpos r ⟨hr0, hr.2.le⟩).le hL))
          (hclose r hr)
        _ ≤ eta / 2 := by linarith
    have hvc : ContinuousOn u (Set.Icc s t) :=
      (hvelocity_continuous eps heps s t hs hst.le).sub continuousOn_const
    have hvd (r : ℝ) (hr : r ∈ Set.Ioo s t) : HasDerivAt u (aef eps r) r :=
      (((hfamily eps heps).1.2.2.1 r (hs.trans hr.1.le)).hasDerivAt
        (Ici_mem_nhds (hs.trans_lt hr.1))).sub_const _
    have hode (r : ℝ) (hr : r ∈ Set.Ioo s t) : eps • aef eps r + u r = f r := by
      have he := eq_neg_of_add_eq_zero_left
        ((hfamily eps heps).1.2.2.2 r (hs.trans hr.1.le))
      dsimp [u, f]
      rw [← add_sub_assoc, he]
    have hrel := relaxation_sq_bound heps hst.le (half_pos heta).le hvc hvd hode hf
    have hus : ‖u s‖ ≤ V + G :=
      (norm_sub_le _ _).trans (add_le_add (hvef_bound eps heps heps1.le s hs)
        (hvsd_bound t ht.le))
    have hsq : ‖u s‖ ^ 2 ≤ D := pow_le_pow_left₀ (norm_nonneg _) hus 2
    rw [dist_eq_norm]
    change ‖u t‖ < eta
    have hfirst := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(t - s) / eps)).le
    apply lt_of_not_ge
    intro hbad
    have hbad2 := pow_le_pow_left₀ heta.le hbad 2
    nlinarith [sq_nonneg eta]
  have hstrong : ∀ T : ℝ, 0 < T → Tendsto
      (fun eps => ∫ t in Set.Icc (0 : ℝ) T, ‖vef eps t - vsd t‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro T hT
    have hμ : (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 T) =
        MeasureTheory.volume.restrict (Set.Ioc 0 T) :=
      MeasureTheory.restrict_Ioc_eq_restrict_Icc.symm
    simp only [hμ]
    let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc 0 T)
    letI : MeasureTheory.IsFiniteMeasure μ :=
      ⟨by simp [μ, Real.volume_Ioc]⟩
    have hmeas : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
        MeasureTheory.AEStronglyMeasurable (fun t => ‖vef eps t - vsd t‖ ^ 2) μ := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      have hcv := hvelocity_continuous eps (show 0 < eps from heps) 0 T le_rfl hT.le
      exact (((hcv.sub (hvsd_c.mono Set.Icc_subset_Ici_self)).norm.pow 2).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hmaj : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
        ∀ᵐ t ∂μ, ‖‖vef eps t - vsd t‖ ^ 2‖ ≤ (V + G) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, Filter.Eventually.filter_mono inf_le_left
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps heps heps1
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        (hvef_bound eps heps heps1.le t ht.1.le) (hvsd_bound t ht.1.le))) 2
    have hpoint : ∀ᵐ t ∂μ, Tendsto (fun eps => ‖vef eps t - vsd t‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      simpa using ((hvef_tendsto t ht.1).sub_const (vsd t)).norm.pow 2
    simpa only [MeasureTheory.integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (f := fun _ => (0 : ℝ)) (fun _ => (V + G) ^ 2)
        hmeas hmaj (MeasureTheory.integrable_const _) hpoint
  let B : ℝ := (1 / 2 : ℝ) * ‖v0‖ ^ 2 + data.Phi x0 - m
  have hB : 0 ≤ B := by dsimp [B]; linarith [hm x0, sq_nonneg ‖v0‖]
  have hSDsq (t : ℝ) (ht : 0 ≤ t) :
      (∫ u in (0 : ℝ)..t, ‖vsd u‖ ^ 2) = data.Phi x0 - data.Phi (xsd t) := by
    have hsub : Set.Icc (0 : ℝ) t ⊆ Isd := fun _ hr => hsd_forward hr.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (HasDerivAt.continuousOn fun r hr => hsd_potential_deriv r (hsub hr))
      (fun r hr => hsd_potential_deriv r (hsub (Set.Ioo_subset_Icc_self hr)))
      (((hvsd_c.norm.pow 2).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).neg
    rw [intervalIntegral.integral_neg, hsd_init] at h
    linarith
  have hSDglobal := forward_square_integral_bound hvsd_c (B := B) (fun t ht => by
    rw [hSDsq t ht]
    dsimp [B]
    linarith [hm (xsd t), sq_nonneg ‖v0‖])
  have hvel_cont (eps : ℝ) (heps : 0 < eps) : ContinuousOn (vef eps) (Set.Ici 0) :=
    fun t ht => ((hfamily eps heps).1.2.2.1 t ht).continuousWithinAt
  have hSDmem : MeasureTheory.MemLp vsd 2 (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (hvsd_c.aestronglyMeasurable measurableSet_Ici)).2 hSDglobal.1
  have hHBint (eps : ℝ) (heps : 0 < eps) :
      MeasureTheory.IntegrableOn (fun t => ‖vef eps t‖ ^ 2) (Set.Ici 0) := by
    obtain ⟨_, _, _, _, hi, _⟩ := hasympt eps heps
    simpa [vef, heps] using hi
  have hHBmem (eps : ℝ) (heps : 0 < eps) :
      MeasureTheory.MemLp (vef eps) 2 (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      ((hvel_cont eps heps).aestronglyMeasurable measurableSet_Ici)).2 (hHBint eps heps)
  have hHBglobal (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1) :=
    forward_square_integral_bound (hvel_cont eps heps)
      (hvelocity_interval_bound eps heps heps1 0 · le_rfl ·)
  have hweak (w : ℝ → H) (hw : MeasureTheory.MemLp w 2
      (MeasureTheory.volume.restrict (Set.Ici 0))) :
      Tendsto (fun eps => ∫ t in Set.Ici 0, inner ℝ (vef eps t - vsd t) (w t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    let W : ℝ → ℝ := fun t => ‖w t‖ ^ 2
    have hWi : MeasureTheory.IntegrableOn W (Set.Ici 0) :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm hw.1).mp hw
    let J : ℝ := ∫ t in Set.Ici (0 : ℝ), W t
    have hJ : 0 ≤ J := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    rw [Metric.tendsto_nhds]
    intro eta heta
    let k : ℝ := eta / (16 * B + 4)
    have hk : 0 < k := div_pos heta (by positivity)
    have hkB : k * (4 * B) < eta / 4 := by
      have h := div_mul_cancel₀ eta (show 16 * B + 4 ≠ 0 by positivity)
      change k * (16 * B + 4) = eta at h
      nlinarith
    have htail : Tendsto (fun T : ℝ => ∫ t in Set.Ioi T, W t) atTop (nhds 0) := by
      have h := MeasureTheory.tendsto_setIntegral_of_antitone
        (s := fun T : ℝ => Set.Ioi T) (fun _ => measurableSet_Ioi)
        (fun _ _ h => Set.Ioi_subset_Ioi h) ⟨0, hWi.mono_set Set.Ioi_subset_Ici_self⟩
      have he : (⋂ T : ℝ, Set.Ioi T) = ∅ := by
        ext t
        simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
        exact fun h => (lt_irrefl t) (h t)
      simpa [he] using h
    obtain ⟨T0, hT0⟩ := (eventually_atTop.1
      (htail.eventually (Iio_mem_nhds (show 0 < eta * k by positivity))))
    let T : ℝ := max 1 T0
    have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
    have hWtail : (∫ t in Set.Ioi T, W t) < eta * k := hT0 T (le_max_right _ _)
    let K : ℝ := (J + 1) / eta
    have hK : 0 < K := div_pos (by positivity) heta
    have hKJ : (4 * K)⁻¹ * J < eta / 4 := by
      have h4K : 0 < 4 * K := by positivity
      rw [← div_eq_inv_mul, div_lt_iff₀ h4K]
      have h := div_mul_cancel₀ (J + 1) heta.ne'
      change K * eta = J + 1 at h
      nlinarith
    have hloc : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
        (∫ t in Set.Icc (0 : ℝ) T, ‖vef eps t - vsd t‖ ^ 2) < eta / (4 * K) :=
      (hstrong T hT).eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, Filter.Eventually.filter_mono inf_le_left
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hloc] with eps heps heps1 hsmall
    change 0 < eps at heps
    let f : ℝ → H := fun t => vef eps t - vsd t
    have hfc : ContinuousOn f (Set.Ici 0) := (hvel_cont eps heps).sub hvsd_c
    have hfm : MeasureTheory.AEStronglyMeasurable f
        (MeasureTheory.volume.restrict (Set.Ici 0)) := hfc.aestronglyMeasurable measurableSet_Ici
    obtain ⟨hiV, hIV⟩ := hHBglobal eps heps heps1.le
    have hu (t : ℝ) : ‖f t‖ ^ 2 ≤ 2 * (‖vef eps t‖ ^ 2 + ‖vsd t‖ ^ 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg (f t)) (norm_sub_le (vef eps t) (vsd t)) 2
      nlinarith [sq_nonneg (‖vef eps t‖ - ‖vsd t‖)]
    have hmajor := (hiV.add hSDglobal.1).const_mul (2 : ℝ)
    have hfi : MeasureTheory.IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Ici 0) :=
      hmajor.mono' (hfm.norm.pow 2) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hu t)
    have hItotal : (∫ t in Set.Ici (0 : ℝ), ‖f t‖ ^ 2) ≤ 4 * B := by
      have hle := MeasureTheory.integral_mono hfi hmajor hu
      change (∫ t in Set.Ici (0 : ℝ), ‖f t‖ ^ 2) ≤
        ∫ t in Set.Ici (0 : ℝ), 2 * (‖vef eps t‖ ^ 2 + ‖vsd t‖ ^ 2) at hle
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hiV hSDglobal.1] at hle
      have hVB : (∫ t in Set.Ici (0 : ℝ), ‖vef eps t‖ ^ 2) ≤ B := hIV
      have hsum := add_le_add hVB hSDglobal.2
      exact hle.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (2 : ℝ))).trans_eq
        (by ring))
    have hcut {S : Set ℝ} (hS : S ⊆ Set.Ici 0) (c : ℝ) (hc : 0 < c) :=
      integral_inner_young (hfm.mono_measure (MeasureTheory.Measure.restrict_mono hS le_rfl))
        (hw.1.mono_measure (MeasureTheory.Measure.restrict_mono hS le_rfl))
        (hfi.mono_set hS) (hWi.mono_set hS) hc
    have hST : Set.Ioi T ⊆ Set.Ici (0 : ℝ) := fun _ ht => hT.le.trans ht.le
    have hFT : (∫ t in Set.Ioi T, ‖f t‖ ^ 2) ≤ 4 * B :=
      (MeasureTheory.setIntegral_mono_set hfi (Eventually.of_forall fun _ => sq_nonneg _)
        hST.eventuallyLE).trans hItotal
    have hWT : (∫ t in Set.Icc (0 : ℝ) T, W t) ≤ J :=
      MeasureTheory.setIntegral_mono_set hWi (Eventually.of_forall fun _ => sq_nonneg _)
        Set.Icc_subset_Ici_self.eventuallyLE
    have hKsmall : K * (∫ t in Set.Icc (0 : ℝ) T, ‖f t‖ ^ 2) < eta / 4 := by
      apply (lt_div_iff₀ (show 0 < (4 : ℝ) by norm_num)).2
      have hh := (lt_div_iff₀ (show 0 < 4 * K by positivity)).1 hsmall
      change (∫ t in Set.Icc (0 : ℝ) T, ‖f t‖ ^ 2) * (4 * K) < eta at hh
      linarith [hh]
    have hksmall : (4 * k)⁻¹ * (∫ t in Set.Ioi T, W t) < eta / 4 := by
      rw [← div_eq_inv_mul, div_lt_iff₀ (show 0 < 4 * k by positivity)]
      linarith
    have hL := hcut (S := Set.Icc 0 T) Set.Icc_subset_Ici_self K hK
    have hR := hcut hST k hk
    have hS : Set.Icc (0 : ℝ) T ∪ Set.Ioi T = Set.Ici 0 := by
      ext t
      constructor
      · exact fun h => h.elim (fun h => h.1) (fun h => hST h)
      · intro ht
        rcases le_or_gt t T with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
    have hdisj : Disjoint (Set.Icc (0 : ℝ) T) (Set.Ioi T) :=
      Set.disjoint_left.2 fun _ h h' => h'.not_ge h.2
    rw [dist_zero_right]
    change ‖∫ t in Set.Ici (0 : ℝ), inner ℝ (f t) (w t)‖ < eta
    rw [← hS, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hL.1 hR.1]
    apply (norm_add_le _ _).trans_lt
    have hc1 := mul_le_mul_of_nonneg_left hWT (inv_nonneg.mpr (by positivity : 0 ≤ 4 * K))
    have hc2 := mul_le_mul_of_nonneg_left hFT hk.le
    dsimp [W] at hksmall hc1
    linarith [hL.2, hR.2]
  have haccel :
      ContDiff ℝ 2 data.Phi →
        (∀ eps : ℝ, 0 < eps → MeasureTheory.MemLp (fun t => eps • aef eps t) 2
          (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
        Tendsto (fun eps => ∫ t in Set.Ici 0, ‖eps • aef eps t‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro hC2
    have hgrad_eq : data.gradPhi =
        fun p => (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ data.Phi p) := by
      funext p
      apply (InnerProductSpace.toDual ℝ H).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext v
      rw [InnerProductSpace.toDual_apply_apply]
      have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add p)
      have hp : HasFDerivAt data.Phi (fderiv ℝ data.Phi p) (p + (0 : ℝ) • v) := by
        simpa using ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt
          (x := p)).hasFDerivAt
      exact (data.gradPhi_is_gradient p v).unique (hp.comp_hasDerivAt 0 hline)
    have hgrad_C1 : ContDiff ℝ 1 data.gradPhi := by
      rw [hgrad_eq]
      exact ((InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff).comp
        (hC2.fderiv_right (by norm_num))
    let D := fderiv ℝ data.gradPhi
    have hD : Continuous D := hgrad_C1.continuous_fderiv (by norm_num)
    obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp (hcompact_C.image hD).isBounded
    let M := max K 0
    have hM : 0 ≤ M := le_max_right _ _
    have hD_bound (p : H) (hp : p ∈ {z : H | data.Phi z ≤ C}) : ‖D p‖ ≤ M :=
      (hK _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
    have hestimate (eps : ℝ) (heps : 0 < eps) (bound kinetic : ℝ)
        (hbound : ∀ t, 0 ≤ t → ‖D (xef eps t)‖ ≤ bound)
        (hkinetic : ∀ t : ℝ, 0 ≤ t → (∫ r in (0 : ℝ)..t, ‖vef eps r‖ ^ 2) ≤ kinetic) :
        MeasureTheory.MemLp (fun t => eps • aef eps t) 2
          (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
        (∫ t in Set.Ici (0 : ℝ), ‖eps • aef eps t‖ ^ 2) ≤
          eps * ‖-v0 - data.gradPhi x0‖ ^ 2 + eps ^ 2 * bound ^ 2 * kinetic := by
      have hs := (hfamily eps heps).1
      let q : ℝ → H := fun t => -vef eps t - data.gradPhi (xef eps t)
      let F : ℝ → H := fun t => -(eps • D (xef eps t) (vef eps t))
      have hq (t : ℝ) (ht : 0 ≤ t) : q t = eps • aef eps t := by
        have ho := hs.2.2.2 t ht
        dsimp [q]
        calc
          -vef eps t - data.gradPhi (xef eps t) =
              eps • aef eps t -
                (eps • aef eps t + vef eps t + data.gradPhi (xef eps t)) := by abel
          _ = _ := by rw [ho, sub_zero]
      have hposc : ContinuousOn (xef eps) (Set.Ici 0) :=
        fun t ht => (hs.2.1 t ht).continuousWithinAt
      have hvc := hvel_cont eps heps
      have hqc : ContinuousOn q (Set.Ici 0) :=
        hvc.neg.sub (hgrad_continuous.continuousOn.comp' hposc (fun _ _ => Set.mem_univ _))
      have hFc : ContinuousOn F (Set.Ici 0) := by
        have hDc : ContinuousOn (fun t => D (xef eps t)) (Set.Ici 0) :=
          hD.continuousOn.comp' hposc (fun _ _ => Set.mem_univ _)
        exact ((hDc.clm_apply hvc).const_smul eps).neg
      let E : ℝ → ℝ := fun t => eps * ‖q t‖ ^ 2
      let dE : ℝ → ℝ := fun t => 2 * inner ℝ (q t) (F t - q t)
      have hEd (t : ℝ) (ht : 0 < t) : HasDerivAt E (dE t) t := by
        have hxt := (hs.2.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
        have hvt := (hs.2.2.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
        have hgt : HasFDerivAt data.gradPhi (D (xef eps t)) (xef eps t) :=
          (hgrad_C1.differentiable (by norm_num) (xef eps t)).hasFDerivAt
        have hqt : HasDerivAt q (-aef eps t - D (xef eps t) (vef eps t)) t :=
          hvt.neg.sub (hgt.comp_hasDerivAt t hxt)
        have h := (hqt.norm_sq.const_mul eps)
        apply h.congr_deriv
        have heq : F t - q t = eps • (-aef eps t - D (xef eps t) (vef eps t)) := by
          dsimp [F]
          rw [hq t ht.le]
          module
        dsimp [dE]
        rw [heq, inner_smul_right]
        ring
      have hDc : ContinuousOn dE (Set.Ici 0) :=
        ((hqc.inner (𝕜 := ℝ) (hFc.sub hqc)).const_mul 2)
      have hpt (t : ℝ) (ht : 0 ≤ t) :
          dE t + ‖q t‖ ^ 2 ≤ eps ^ 2 * bound ^ 2 * ‖vef eps t‖ ^ 2 := by
        have hf : ‖F t‖ ≤ eps * bound * ‖vef eps t‖ := by
          dsimp [F]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg heps.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))) heps.le
        have hpair := (le_abs_self (inner ℝ (q t) (F t))).trans (abs_real_inner_le_norm _ _)
        have hpair' := hpair.trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
        dsimp [dE]
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg (‖q t‖ - eps * bound * ‖vef eps t‖)]
      have hinit : E 0 = eps * ‖-v0 - data.gradPhi x0‖ ^ 2 := by
        simp [E, q, (hfamily eps heps).2.1, (hfamily eps heps).2.2]
      have hint (t : ℝ) (ht : 0 ≤ t) :
          (∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2) ≤
            eps * ‖-v0 - data.gradPhi x0‖ ^ 2 + eps ^ 2 * bound ^ 2 * kinetic := by
        have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
        have hde : IntervalIntegrable dE MeasureTheory.volume 0 t :=
          (hDc.mono hsub).intervalIntegrable_of_Icc ht
        have hqq : IntervalIntegrable (fun r => ‖q r‖ ^ 2) MeasureTheory.volume 0 t :=
          ((hqc.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht
        have hvv : IntervalIntegrable (fun r => ‖vef eps r‖ ^ 2) MeasureTheory.volume 0 t :=
          ((hvc.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht
        have hid : (∫ r in (0 : ℝ)..t, dE r) = E t - E 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
            (((hqc.norm.pow 2).const_mul eps).mono hsub) (fun r hr => hEd r hr.1) hde
        have hle : (∫ r in (0 : ℝ)..t, dE r + ‖q r‖ ^ 2) ≤
            ∫ r in (0 : ℝ)..t, (eps ^ 2 * bound ^ 2) * ‖vef eps r‖ ^ 2 :=
          intervalIntegral.integral_mono_on ht (hde.add hqq)
            (hvv.const_mul (eps ^ 2 * bound ^ 2)) (fun r hr => hpt r hr.1)
        rw [intervalIntegral.integral_add hde hqq, hid, hinit,
          intervalIntegral.integral_const_mul] at hle
        have hnorm : 0 ≤ E t := by dsimp [E]; positivity
        linarith [mul_le_mul_of_nonneg_left (hkinetic t ht)
          (by positivity : 0 ≤ eps ^ 2 * bound ^ 2)]
      obtain ⟨hqi, hqbound⟩ := forward_square_integral_bound hqc hint
      have heq : Set.EqOn q (fun t => eps • aef eps t) (Set.Ici 0) := fun t ht => hq t ht
      have hscaled : ContinuousOn (fun t => eps • aef eps t) (Set.Ici 0) :=
        hqc.congr heq.symm
      have hsqeq : Set.EqOn (fun t => ‖q t‖ ^ 2) (fun t => ‖eps • aef eps t‖ ^ 2)
          (Set.Ici 0) := fun t ht => congrArg (fun p : H => ‖p‖ ^ 2) (heq ht)
      refine ⟨(MeasureTheory.memLp_two_iff_integrable_sq_norm
        (hscaled.aestronglyMeasurable measurableSet_Ici)).2
        (hqi.congr_fun hsqeq measurableSet_Ici), ?_⟩
      rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ici hsqeq]
      exact hqbound
    constructor
    · intro eps heps
      let Ceps := data.Phi x0 + eps / 2 * ‖v0‖ ^ 2
      obtain ⟨Keps, hKeps⟩ := isBounded_iff_forall_norm_le.mp
        ((hcompact Ceps).image hD).isBounded
      have hDe (t : ℝ) (ht : 0 ≤ t) : ‖D (xef eps t)‖ ≤ Keps := by
        apply hKeps
        refine ⟨xef eps t, ?_, rfl⟩
        simpa [Ceps, xef, heps] using htrajectory_sublevel eps heps t ht
      have hV (t : ℝ) (ht : 0 ≤ t) :
          (∫ r in (0 : ℝ)..t, ‖vef eps r‖ ^ 2) ≤
            ∫ r in Set.Ici (0 : ℝ), ‖vef eps r‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le ht]
        exact MeasureTheory.setIntegral_mono_set (hHBint eps heps)
          (Eventually.of_forall fun _ => sq_nonneg _)
          (show Set.Ioc (0 : ℝ) t ⊆ Set.Ici 0 from fun _ hr => hr.1.le).eventuallyLE
      exact (hestimate eps heps Keps _ hDe hV).1
    have hlim : Tendsto
        (fun eps : ℝ => eps * ‖-v0 - data.gradPhi x0‖ ^ 2 + eps ^ 2 * M ^ 2 * B)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht : Tendsto (fun eps : ℝ => eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left inf_le_left
      simpa using (ht.mul_const (‖-v0 - data.gradPhi x0‖ ^ 2)).add
        (((ht.pow 2).mul_const (M ^ 2)).mul_const B)
    apply squeeze_zero'
    · exact Eventually.of_forall fun _ => MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, Filter.Eventually.filter_mono inf_le_left
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps heps heps1
      change 0 < eps at heps
      have hDe (t : ℝ) (ht : 0 ≤ t) : ‖D (xef eps t)‖ ≤ M := by
        apply hD_bound
        simpa [xef, heps] using htrajectory_mem_compact eps heps heps1.le t ht
      exact (hestimate eps heps M B hDe
        (hvelocity_interval_bound eps heps heps1.le 0 · le_rfl ·)).2
    · exact hlim
  refine ⟨xsd, vsd, xef, vef, aef, hsd, hsd_init, hSDunique, hfamily, hHBunique, huniform,
    hSDmem, hHBmem, hweak, ?_, haccel⟩
  exact fun T hT => ⟨fun eps heps => ((hHBmem eps heps).sub hSDmem).mono_measure
    (MeasureTheory.Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl), hstrong T hT⟩
