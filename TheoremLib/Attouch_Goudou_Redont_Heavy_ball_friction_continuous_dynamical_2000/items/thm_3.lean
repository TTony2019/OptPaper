import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.lem_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.lem_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_4

open Filter

private theorem hbf_convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi) (u w : H) :
    data.Phi w ≥ data.Phi u + inner ℝ (data.gradPhi u) (w - u) := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u w
  have hline : ConvexOn ℝ Set.univ (fun r : ℝ => data.Phi (u + r • (w - u))) := by
    simpa [L, Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using
      (hconvex.comp_affineMap L)
  have hderiv : HasDerivAt (fun r : ℝ => data.Phi (u + r • (w - u)))
      (inner ℝ (data.gradPhi u) (w - u)) 0 :=
    data.gradPhi_is_gradient u (w - u)
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ from Set.mem_univ _)
    (show (1 : ℝ) ∈ Set.univ from Set.mem_univ _) zero_lt_one hderiv
  have hslope' : inner ℝ (data.gradPhi u) (w - u) ≤ data.Phi w - data.Phi u := by
    simpa [slope, sub_ne_zero.mpr zero_ne_one, div_eq_mul_inv] using hslope
  linarith

private theorem hbf_grad_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) : Continuous data.gradPhi := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨L, hL0, hLip⟩ :=
    data.grad_lipschitz_on_bounded (‖u‖ + 1) (by positivity)
  apply Metric.continuousAt_iff.2
  intro ε hε
  by_cases hL : L = 0
  · refine ⟨1 / 2, by positivity, ?_⟩
    intro y hy
    rw [dist_eq_norm] at hy
    rw [dist_eq_norm]
    have hyu : ‖y - u‖ ≤ 1 / 2 := le_of_lt hy
    have hyR : ‖y‖ ≤ ‖u‖ + 1 := by
      calc
        ‖y‖ = ‖(y - u) + u‖ := by congr 1; module
        _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖u‖ + 1 := by linarith
    have huu : ‖u‖ ≤ ‖u‖ + 1 := by linarith
    have := hLip y u hyR huu
    rw [hL] at this
    have hzero : ‖data.gradPhi y - data.gradPhi u‖ = 0 := by
      simp at this
      simp [this]
    rw [hzero]
    exact hε
  · refine ⟨min (1 / 2) (ε / L), lt_min (by positivity) (div_pos hε (lt_of_le_of_ne hL0 (Ne.symm hL))), ?_⟩
    intro y hy
    rw [dist_eq_norm] at hy
    rw [dist_eq_norm]
    have hy' : ‖y - u‖ < min (1 / 2) (ε / L) := hy
    have hyhalf : ‖y - u‖ < 1 / 2 := lt_of_lt_of_le hy' (min_le_left _ _)
    have hyR : ‖y‖ ≤ ‖u‖ + 1 := by
      calc
        ‖y‖ = ‖(y - u) + u‖ := by congr 1; module
        _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖u‖ + 1 := by linarith
    have huu : ‖u‖ ≤ ‖u‖ + 1 := by linarith
    calc
      ‖data.gradPhi y - data.gradPhi u‖ ≤ L * ‖y - u‖ := hLip y u hyR huu
      _ < L * (ε / L) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy' (min_le_right _ _))
        (lt_of_le_of_ne hL0 (Ne.symm hL))
      _ = ε := by field_simp

private theorem hbf_distance_differential_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) (x v a : ℝ → H)
    (hsys : IsHBFSystemOn data lambda 1 x v a (Set.Ici 0))
    (hconvex : ConvexOn ℝ Set.univ data.Phi) {z : H} (hz : z ∈ argmin data.Phi)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t +
        lambda * deriv (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t ≤ ‖v t‖ ^ 2 := by
  rcases hsys with ⟨hxsys, hvsys, hode⟩
  have ht0 : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht
  have hx : HasDerivAt x (v t) t :=
    (hxsys t ht0).hasDerivAt (Ici_mem_nhds ht)
  have hv : HasDerivAt v (a t) t :=
    (hvsys t ht0).hasDerivAt (Ici_mem_nhds ht)
  have hfirst : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)
      (inner ℝ (x t - z) (v t)) t := by
    convert ((hx.sub_const z).norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hsecond : HasDerivAt (fun s : ℝ => inner ℝ (x s - z) (v s))
      (‖v t‖ ^ 2 + inner ℝ (x t - z) (a t)) t := by
    convert HasDerivAt.inner (𝕜 := ℝ) (hx.sub_const z) hv using 1
    rw [real_inner_self_eq_norm_sq]
    ring
  have hderiv1 : deriv (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t =
      inner ℝ (x t - z) (v t) := hfirst.deriv
  have hfirst_pos : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * ‖x r - z‖ ^ 2)
        (inner ℝ (x s - z) (v s)) s := by
    intro s hs
    have hs0 : s ∈ Set.Ici (0 : ℝ) := le_of_lt hs
    have hxs : HasDerivAt x (v s) s :=
      (hxsys s hs0).hasDerivAt (Ici_mem_nhds hs)
    convert ((hxs.sub_const z).norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have heq : deriv (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) =ᶠ[nhds t]
      fun s => inner ℝ (x s - z) (v s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact (hfirst_pos s hs).deriv
  have hderiv2 : deriv (deriv (fun s : ℝ => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t =
      ‖v t‖ ^ 2 + inner ℝ (x t - z) (a t) := by
    rw [Filter.EventuallyEq.deriv_eq heq]
    exact hsecond.deriv
  have hnonneg : 0 ≤ inner ℝ (x t - z) (data.gradPhi (x t)) := by
    have hs := hbf_convex_support data hconvex (x t) z
    have hzle : data.Phi z ≤ data.Phi (x t) := hz (x t)
    rw [show z - x t = -(x t - z) by module, inner_neg_right,
      ← real_inner_comm (data.gradPhi (x t)) (x t - z)] at hs
    linarith
  have ha : a t = -lambda • v t - data.gradPhi (x t) := by
    calc
      a t = (a t + lambda • v t + (1 : ℝ) • data.gradPhi (x t)) -
          (lambda • v t + (1 : ℝ) • data.gradPhi (x t)) := by abel
      _ = -lambda • v t - data.gradPhi (x t) := by rw [hode t ht0]; module
  rw [hderiv1, hderiv2, ha, inner_sub_right, inner_smul_right]
  linarith

/-- Translation preserves the square-velocity integrability available from the
energy identity.  This is useful for tail arguments in later HBF results. -/
theorem hbf_velocity_sq_integrable_shift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℝ → H)
    (hv : MeasureTheory.IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0)) :
    MeasureTheory.IntegrableOn (fun s : ℝ => ‖v (s + 1)‖ ^ 2) (Set.Ioi 0) := by
  let q : ℝ → ℝ := fun t => ‖v t‖ ^ 2
  have hq : MeasureTheory.IntegrableOn q (Set.Ioi 1) :=
    hv.mono_set (by
      intro t ht
      change 1 < t at ht
      exact le_of_lt (lt_trans zero_lt_one ht))
  have hmp := MeasureTheory.measurePreserving_add_right
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) (1 : ℝ)
  have hemb : MeasurableEmbedding (fun s : ℝ => s + 1) :=
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
  have hpre : (fun s : ℝ => s + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro hs <;> linarith
  rw [← hmp.integrableOn_comp_preimage hemb, hpre] at hq
  simpa [q, Function.comp_def] using hq

/-- On the open positive half-line the squared distance to a fixed point is
twice continuously differentiable.  No regularity at the artificial
negative-time extension is asserted here. -/
private theorem hbf_distance_contDiffOn_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) (x v a : ℝ → H)
    (hsys : IsHBFSystemOn data lambda 1 x v a (Set.Ici 0)) (z : H) :
    ContDiffOn ℝ 2 (fun t : ℝ => (1 / 2 : ℝ) * ‖x t - z‖ ^ 2) (Set.Ioi 0) := by
  rcases hsys with ⟨hx, hv, hode⟩
  have hv_cont : ContinuousOn v (Set.Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    exact ((hv t ht0).hasDerivAt
      (Ici_mem_nhds ht)).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    exact ((hx t ht0).hasDerivAt
      (Ici_mem_nhds ht)).continuousAt.continuousWithinAt
  have ha_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      a t = -lambda • v t - data.gradPhi (x t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    calc
      a t = (a t + lambda • v t + (1 : ℝ) • data.gradPhi (x t)) -
          (lambda • v t + (1 : ℝ) • data.gradPhi (x t)) := by abel
      _ = -lambda • v t - data.gradPhi (x t) := by
        rw [hode t ht0]
        module
  have ha_cont : ContinuousOn a (Set.Ioi 0) := by
    have hright : ContinuousOn (fun t : ℝ => -lambda • v t - data.gradPhi (x t))
        (Set.Ioi 0) :=
      (continuousOn_const.smul hv_cont).sub
        ((hbf_grad_continuous data).continuousOn.comp hx_cont (fun _ _ => Set.mem_univ _))
    apply ContinuousOn.congr
      hright
    intro t ht
    simpa [Function.comp_def] using ha_eq t ht
  have hv_cd : ContDiffOn ℝ 1 v (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact ((hv t ht0).hasDerivAt
        (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro h; exact False.elim (by simp at h)
    · apply ContDiffOn.congr (contDiffOn_zero.mpr ha_cont)
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact ((hv t ht0).hasDerivAt (Ici_mem_nhds ht)).deriv
  have hx_cd : ContDiffOn ℝ 2 x (Set.Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact ((hx t ht0).hasDerivAt
        (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro h; exact False.elim (by simp at h)
    · apply ContDiffOn.congr hv_cd
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact ((hx t ht0).hasDerivAt (Ici_mem_nhds ht)).deriv
  have hsub : ContDiffOn ℝ 2 (fun t : ℝ => x t - z) (Set.Ioi 0) :=
    hx_cd.sub (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ => z) (Set.Ioi 0))
  exact (contDiffOn_const.mul (hsub.norm_sq ℝ) :
    ContDiffOn ℝ 2 (fun t : ℝ => (1 / 2 : ℝ) * ‖x t - z‖ ^ 2) (Set.Ioi 0))

/-- The elementary derivative facts needed when the scalar Lyapunov function
is only smooth on the open positive half-line. -/
private theorem hbf_contDiffOn_two_deriv_facts {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioi 0)) :
    ContinuousOn (deriv h) (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi 0, HasDerivAt h (deriv h t) t) ∧
      ∀ t ∈ Set.Ioi 0, HasDerivAt (deriv h) (deriv (deriv h) t) t := by
  have hh' : ContDiffOn ℝ 1 (deriv h) (Set.Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hh
    exact hh.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact hh'.continuousOn
  · intro t ht
    exact (hh.differentiableOn (by norm_num) t ht).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioi ht) |>.hasDerivAt
  · intro t ht
    exact (hh'.differentiableOn (by norm_num) t ht).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioi ht) |>.hasDerivAt

/-- Integrating-factor comparison on the positive tail.  Unlike the analogous
global lemma in `lem_2`, all regularity and FTC uses here stay in `Ioi 0`. -/
private theorem hbf_exp_comparison_from_one (f g : ℝ → ℝ) (lambda : ℝ)
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (hineq : ∀ t ∈ Set.Ioi 0, deriv (deriv f) t + lambda * deriv f t ≤ g t) :
    ∀ t ∈ Set.Ici (1 : ℝ),
      deriv f t ≤ Real.exp (-lambda * (t - 1)) * deriv f 1 +
        ∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s := by
  intro t ht
  let q : ℝ → ℝ := fun u => Real.exp (lambda * u) * deriv f u
  obtain ⟨hf_cont, hf_has, hff_has⟩ := hbf_contDiffOn_two_deriv_facts hf
  have hq_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt q
      (Real.exp (lambda * u) * (deriv (deriv f) u + lambda * deriv f u)) u := by
    intro u hu
    have hu' := ((hasDerivAt_id u).const_mul lambda).exp.mul (hff_has u hu)
    dsimp [q]
    convert hu' using 1 <;> simp [id] <;> ring
  have hg_int : IntervalIntegrable (fun u => Real.exp (lambda * u) * g u)
      MeasureTheory.volume 1 t := by
    have hg' : IntervalIntegrable g MeasureTheory.volume 1 t := by
      apply (hg.mono_set (by
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        exact lt_of_lt_of_le zero_lt_one hu.1)).intervalIntegrable
    simpa [Function.comp_def, mul_comm] using hg'.mul_continuousOn
      ((Real.continuous_exp.comp (continuous_id.const_mul lambda)).continuousOn)
  have hq_int : IntervalIntegrable (fun u =>
      Real.exp (lambda * u) * (deriv (deriv f) u + lambda * deriv f u))
      MeasureTheory.volume 1 t := by
    have hf' : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
      hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hff_cont : ContinuousOn (deriv (deriv f)) (Set.Ioi 0) :=
      hf'.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    apply ((Real.continuous_exp.comp (continuous_id.const_mul lambda)).continuousOn.mul
      (hff_cont.add (continuousOn_const.mul hf_cont))).mono
      (by
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        exact lt_of_lt_of_le zero_lt_one hu.1) |>.intervalIntegrable
  have hpoint : ∀ u ∈ Set.Icc (1 : ℝ) t,
      Real.exp (lambda * u) * (deriv (deriv f) u + lambda * deriv f u) ≤
        Real.exp (lambda * u) * g u := by
    intro u hu
    exact mul_le_mul_of_nonneg_left (hineq u
      (lt_of_lt_of_le zero_lt_one hu.1)) (Real.exp_pos _).le
  have hq_le : q t - q 1 ≤ ∫ u in (1 : ℝ)..t, Real.exp (lambda * u) * g u := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le ht] at hu
        exact hq_deriv u (lt_of_lt_of_le zero_lt_one hu.1)) hq_int]
    apply intervalIntegral.integral_mono_on ht
    · exact hq_int
    · exact hg_int
    · exact hpoint
  have he : 0 < Real.exp (-lambda * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hq_le he.le
  rw [show Real.exp (-lambda * t) * (q t - q 1) =
      deriv f t - Real.exp (-lambda * (t - 1)) * deriv f 1 by
        dsimp [q]
        have e0 : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
          rw [← Real.exp_add]
          convert Real.exp_zero using 1 <;> ring
        have e1 : Real.exp (-lambda * t) * Real.exp (lambda * 1) =
            Real.exp (-lambda * (t - 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_sub]
        calc
          Real.exp (-lambda * t) * (Real.exp (lambda * t) * deriv f t) -
              Real.exp (-lambda * t) * (Real.exp (lambda * 1) * deriv f 1) =
              (Real.exp (-lambda * t) * Real.exp (lambda * t)) * deriv f t -
                (Real.exp (-lambda * t) * Real.exp (lambda * 1)) * deriv f 1 := by ring
          _ = _ := by rw [e0, e1]; ring,
    show Real.exp (-lambda * t) * (∫ u in (1 : ℝ)..t,
      Real.exp (lambda * u) * g u) =
      ∫ u in (1 : ℝ)..t, Real.exp (-lambda * (t - u)) * g u by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        calc
          Real.exp (-lambda * t) * (Real.exp (lambda * u) * g u) =
              (Real.exp (-lambda * t) * Real.exp (lambda * u)) * g u := by ring
          _ = Real.exp (-lambda * (t - u)) * g u := by
            rw [← Real.exp_add]
            congr 2
            ring] at hmul
  linarith

theorem hbf_weak_convergence_for_convex_potential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda)
    (hconvex : ConvexOn ℝ Set.univ data.Phi) (hmin : (argmin data.Phi).Nonempty)
    (x0 v0 : H) : ∃ x v a z, x 0 = x0 ∧ v 0 = v0 ∧
      IsHBFSystemOn data lambda 1 x v a (Set.Ici 0) ∧
      z ∈ argmin data.Phi ∧ TendsToWeakly x z ∧
      Tendsto (fun t => data.Phi (x t)) Filter.atTop (nhds (data.Phi z)) := by
  obtain ⟨x, hxdata, _⟩ :=
    hbf_global_existence_energy data lambda 1 hlambda (by norm_num) x0 v0
  rcases hxdata with ⟨hnegx, hx0, v, a, hnegv, hnega, hv0, hsys, hasympt⟩
  rcases hasympt with ⟨Einf, henergy_mono, henergy_lim, hv_bdd, hv_sq_int, htail⟩
  have hdist : ∀ z ∈ argmin data.Phi, ∃ r : ℝ,
      Tendsto (fun t => ‖x t - z‖) Filter.atTop (nhds r) := by
    intro z hz
    let h : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
    let g : ℝ → ℝ := fun t => ‖v t‖ ^ 2
    have hreg : ContDiffOn ℝ 2 h (Set.Ioi 0) := by
      simpa [h] using hbf_distance_contDiffOn_two data lambda x v a hsys z
    have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ h t := by
      intro t ht
      dsimp [h]
      positivity
    have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
      intro t ht
      exact sq_nonneg _
    have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
      hv_sq_int.mono_set (by
        intro t ht
        exact le_of_lt (Set.mem_Ioi.mp ht))
    have hineq : ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (deriv h) t + lambda * deriv h t ≤ g t := by
      intro t ht
      simpa [h, g] using hbf_distance_differential_bound data lambda x v a hsys hconvex hz
        (Set.mem_Ioi.mp ht)
    let c : ℝ → ℝ := fun t => Real.smoothTransition (2 * t + 1)
    let Htilde : ℝ → ℝ := fun t => c t * h (t + 1)
    let G : ℝ → ℝ := fun t => g (t + 1)
    have hc : ContDiff ℝ 2 c := by
      dsimp [c]
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hHtilde : ContDiff ℝ 2 Htilde := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht : t < -(1 / 2 : ℝ)
      · have heq : Htilde =ᶠ[nhds t] fun _ : ℝ => 0 := by
          filter_upwards [eventually_lt_nhds ht] with s hs
          have hcut : c s = 0 := by
            dsimp [c]
            apply Real.smoothTransition.zero_of_nonpos
            linarith
          simp [Htilde, hcut]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · have htpos : 0 < t + 1 := by linarith
        have hhAt : ContDiffAt ℝ 2 h (t + 1) :=
          (hreg (t + 1) (show t + 1 ∈ Set.Ioi (0 : ℝ) by exact htpos)).contDiffAt
            (IsOpen.mem_nhds isOpen_Ioi htpos)
        have hshiftAt : ContDiffAt ℝ 2 (fun s : ℝ => h (s + 1)) t := by
          fun_prop
        exact hc.contDiffAt.mul hshiftAt
    have htail_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
        Htilde =ᶠ[nhds t] fun s => h (s + 1) := by
      intro t ht
      filter_upwards [eventually_gt_nhds (Set.mem_Ioi.mp ht)] with s hs
      have hc_one : c s = 1 := by
        dsimp [c]
        apply Real.smoothTransition.one_of_one_le
        linarith
      simp [Htilde, hc_one]
    have hG : MeasureTheory.IntegrableOn G (Set.Ioi 0) := by
      simpa [G, g] using hbf_velocity_sq_integrable_shift v hv_sq_int
    have hG_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ G t := by
      intro t ht
      exact sq_nonneg _
    have hH_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Htilde t := by
      intro t ht
      rw [Filter.EventuallyEq.eq_of_nhds (htail_eq t ht)]
      exact hnonneg (t + 1) (by
        simp only [Set.mem_Ioi]
        have ht0 := Set.mem_Ioi.mp ht
        linarith)
    have hHineq : ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (deriv Htilde) t + lambda * deriv Htilde t ≤ G t := by
      intro t ht
      have hderiv_eq : deriv Htilde =ᶠ[nhds t]
          deriv (fun s => h (s + 1)) := by
        filter_upwards [eventually_gt_nhds (Set.mem_Ioi.mp ht)] with s hs
        exact Filter.EventuallyEq.deriv_eq
          (htail_eq s (show s ∈ Set.Ioi (0 : ℝ) from hs))
      rw [Filter.EventuallyEq.deriv_eq hderiv_eq,
        Filter.EventuallyEq.deriv_eq (htail_eq t ht)]
      have hdshift : deriv (fun s => h (s + 1)) = fun s => deriv h (s + 1) := by
        funext s
        exact deriv_comp_add_const h 1 s
      rw [hdshift]
      rw [deriv_comp_add_const]
      exact hineq (t + 1) (by
        simp only [Set.mem_Ioi]
        have ht0 := Set.mem_Ioi.mp ht
        linarith)
    obtain ⟨_, ell, hlim⟩ := positive_derivative_integrable_of_second_order_bound
      Htilde G lambda hlambda hHtilde hH_nonneg hG hG_nonneg hHineq
    have hshift_lim : Tendsto (fun t => h (t + 1)) Filter.atTop (nhds ell) := by
      apply hlim.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (htail_eq t (show t ∈ Set.Ioi (0 : ℝ) from ht)).eq_of_nhds
    have hh_lim : Tendsto h Filter.atTop (nhds ell) := by
      have hadd : Tendsto (fun t : ℝ => t + (-1)) Filter.atTop Filter.atTop :=
        tendsto_atTop_add_const_right Filter.atTop (-1) tendsto_id
      simpa [Function.comp_def] using hshift_lim.comp hadd
    have hsq_lim : Tendsto (fun t => ‖x t - z‖ ^ 2) Filter.atTop (nhds (2 * ell)) := by
      simpa [h] using hh_lim.const_mul 2
    have hsqrt_lim := hsq_lim.sqrt
    refine ⟨Real.sqrt (2 * ell), ?_⟩
    convert hsqrt_lim using 1
    funext t
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨z0, hz0⟩ := hmin
  obtain ⟨r0, hdist0⟩ := hdist z0 hz0
  rcases (Metric.tendsto_atTop.1 hdist0) 1 (by norm_num) with ⟨T, hT⟩
  have hxcont : ContinuousOn x (Set.Icc (0 : ℝ) (max T 0)) := by
    intro t ht
    exact (hsys.1 t (show t ∈ Set.Ici (0 : ℝ) from ht.1)).continuousWithinAt.mono
      (by intro s hs; exact hs.1)
  have hcompact : IsCompact (x '' Set.Icc (0 : ℝ) (max T 0)) :=
    isCompact_Icc.image_of_continuousOn hxcont
  rcases isBounded_iff_forall_norm_le.mp hcompact.isBounded with ⟨C, hC⟩
  have hxbounded : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖x0‖ (max C (1 + |r0| + ‖z0‖)), ?_⟩
    rintro y ⟨t, rfl⟩
    by_cases ht0 : t ≤ 0
    · rw [hnegx t ht0]
      exact le_max_left _ _
    · by_cases htT : T ≤ t
      · have htail := hT t htT
        rw [Real.dist_eq] at htail
        have hdist_le : ‖x t - z0‖ ≤ 1 + |r0| := by
          calc
            ‖x t - z0‖ = |‖x t - z0‖| := (abs_of_nonneg (norm_nonneg _)).symm
            _ = |(‖x t - z0‖ - r0) + r0| := by ring_nf
            _ ≤ |‖x t - z0‖ - r0| + |r0| := abs_add_le _ _
            _ ≤ 1 + |r0| := by gcongr
        calc
          ‖x t‖ = ‖(x t - z0) + z0‖ := by congr 1; abel
          _ ≤ ‖x t - z0‖ + ‖z0‖ := norm_add_le _ _
          _ ≤ 1 + |r0| + ‖z0‖ := by gcongr
          _ ≤ max C (1 + |r0| + ‖z0‖) := le_max_right _ _
          _ ≤ max ‖x0‖ (max C (1 + |r0| + ‖z0‖)) := le_max_right _ _
      · have htmem : t ∈ Set.Icc (0 : ℝ) (max T 0) := by
          constructor
          · exact le_of_not_ge ht0
          · exact le_trans (le_of_not_ge htT) (le_max_left _ _)
        exact (hC _ ⟨t, htmem, rfl⟩).trans
          ((le_max_left C (1 + |r0| + ‖z0‖)).trans (le_max_right _ _))
  rcases htail (hxbounded.subset (Set.image_subset_range x _)) with
    ⟨hvzero, ha_bdd, hazero, hgradzero, hphi_lim⟩
  rcases isBounded_iff_forall_norm_le.mp hxbounded with ⟨B, hB⟩
  have hpair_zero : ∀ w : H, Tendsto
      (fun t => inner ℝ (data.gradPhi (x t)) (w - x t)) Filter.atTop (nhds 0) := by
    intro w
    have hgrad_norm : Tendsto (fun t => ‖data.gradPhi (x t)‖) Filter.atTop (nhds 0) := by
      simpa using hgradzero.norm
    have hmajor : Tendsto (fun t => (‖w‖ + B) * ‖data.gradPhi (x t)‖)
        Filter.atTop (nhds 0) := by
      simpa using hgrad_norm.const_mul (‖w‖ + B)
    apply squeeze_zero_norm
    · intro t
      have hBt : ‖x t‖ ≤ B := hB (x t) (Set.mem_range_self t)
      calc
        ‖inner ℝ (data.gradPhi (x t)) (w - x t)‖ =
            |inner ℝ (data.gradPhi (x t)) (w - x t)| := by rw [Real.norm_eq_abs]
        _ ≤ ‖data.gradPhi (x t)‖ * ‖w - x t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖data.gradPhi (x t)‖ * (‖w‖ + B) := by
          gcongr
          calc
            ‖w - x t‖ ≤ ‖w‖ + ‖x t‖ := norm_sub_le _ _
            _ ≤ ‖w‖ + B := by linarith
        _ = (‖w‖ + B) * ‖data.gradPhi (x t)‖ := mul_comm _ _
    · exact hmajor
  have hcluster : ∀ z, (∃ t : ℕ → ℝ, Tendsto t Filter.atTop Filter.atTop ∧
      ∀ y : H, Tendsto (fun n => inner ℝ (x (t n)) y) Filter.atTop
        (nhds (inner ℝ z y))) → z ∈ argmin data.Phi := by
    intro z hz
    rcases hz with ⟨t, ht, hinner⟩
    intro w
    have hfixed : Tendsto
        (fun n => inner ℝ (data.gradPhi z) (x (t n) - z)) Filter.atTop (nhds 0) := by
      have hc := (hinner (data.gradPhi z)).sub_const (inner ℝ z (data.gradPhi z))
      simpa [inner_sub_left, real_inner_comm] using hc
    have hmoving : Tendsto
        (fun n => inner ℝ (data.gradPhi (x (t n))) (w - x (t n)))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (hpair_zero w).comp ht
    have hsum : Tendsto (fun n => data.Phi z +
        (inner ℝ (data.gradPhi z) (x (t n) - z) +
          inner ℝ (data.gradPhi (x (t n))) (w - x (t n))))
        Filter.atTop (nhds (data.Phi z)) := by
      simpa using tendsto_const_nhds.add (hfixed.add hmoving)
    apply le_of_tendsto hsum
    filter_upwards with n
    have hzx := hbf_convex_support data hconvex z (x (t n))
    have hxw := hbf_convex_support data hconvex (x (t n)) w
    linarith
  obtain ⟨z, hz, hweak⟩ := opial_continuous_time x (argmin data.Phi)
    ⟨z0, hz0⟩ hcluster hdist
  have hphi_lim' : Tendsto (fun t => data.Phi (x t)) Filter.atTop (nhds Einf) := by
    simpa using hphi_lim
  have hle : data.Phi z ≤ Einf := by
    apply ge_of_tendsto hphi_lim'
    exact Filter.Eventually.of_forall fun t => hz (x t)
  have hge : Einf ≤ data.Phi z := by
    have hsum : Tendsto (fun t => data.Phi (x t) +
        inner ℝ (data.gradPhi (x t)) (z - x t)) Filter.atTop (nhds Einf) := by
      simpa using hphi_lim'.add (hpair_zero z)
    apply le_of_tendsto hsum
    exact Filter.Eventually.of_forall fun t => hbf_convex_support data hconvex (x t) z
  refine ⟨x, v, a, z, hx0, hv0, hsys, hz, hweak, ?_⟩
  simpa [le_antisymm hle hge] using hphi_lim'
