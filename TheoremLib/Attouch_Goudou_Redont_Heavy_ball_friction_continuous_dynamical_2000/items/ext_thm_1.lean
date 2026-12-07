import Mathlib.Analysis.Convex.Deriv
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_6
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_prop_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_2

open Filter

open scoped Gradient

private theorem hbf_compact_forward_range_of_compact_sublevels
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) {lambda : ℝ} (hlambda : 0 < lambda)
    (hcompact : ∀ c : ℝ, IsCompact {w : H | data.Phi w ≤ c})
    {y0 : H × H} (solution : UniqueMaximalHBFSolution data lambda y0)
    (hforward : Set.Ici 0 ⊆ solution.timeDomain) :
    IsNormPrecompactTrajectory (fun t => solution.x (t : ℝ)) := by
  let E := hbfEnergy data.Phi 1 solution.x solution.v
  have henergy (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt E (-lambda * ‖solution.v t‖ ^ 2) t := by
    obtain ⟨hx, hv, hode⟩ := solution.isMaximal.1.2.2.2.2.2 t (hforward ht)
    have ha : solution.acceleration t =
        -(lambda • solution.v t) - data.gradPhi (solution.x t) := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
      simpa [add_assoc, add_comm, add_left_comm] using hode
    have hp := (data.phi_contDiff.differentiable (by norm_num)
      |>.differentiableAt (x := solution.x t)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => solution.x t + s • solution.v t)
        (solution.v t) 0 := by
      simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (solution.v t)).const_add
        (solution.x t))
    have hp' : HasFDerivAt data.Phi (fderiv ℝ data.Phi (solution.x t))
        (solution.x t + (0 : ℝ) • solution.v t) := by simpa using hp
    have hscalar := (hp'.comp_hasDerivAt 0 hline).unique
      (data.gradPhi_is_gradient (solution.x t) (solution.v t))
    have hpotential := (hp.comp_hasDerivAt t hx).congr_deriv hscalar
    have htotal := (hv.norm_sq.const_mul (1 / 2 : ℝ)).add hpotential
    convert htotal using 1
    · ext s
      simp [E, hbfEnergy, Function.comp_def]
    · rw [ha, inner_sub_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq,
        real_inner_comm (solution.v t) (data.gradPhi (solution.x t))]
      ring
  have hanti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (henergy t ht).continuousAt.continuousWithinAt)
      (fun t ht => (henergy t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlambda.le) (sq_nonneg _))
  apply (hcompact (E 0)).closure_of_subset
  rintro _ ⟨t, rfl⟩
  have hPhi : data.Phi (solution.x (t : ℝ)) ≤ E (t : ℝ) := by
    simpa [E, hbfEnergy] using
      (le_add_of_nonneg_left (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (sq_nonneg ‖solution.v (t : ℝ)‖)) :
        data.Phi (solution.x (t : ℝ)) ≤
          (1 / 2 : ℝ) * ‖solution.v (t : ℝ)‖ ^ 2 + data.Phi (solution.x (t : ℝ)))
  exact hPhi.trans (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr t.coe_nonneg) t.coe_nonneg)

private theorem hbf_isLocalMin_of_convex_critical
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    {z : H} (hz : data.gradPhi z = 0) : IsLocalMin data.Phi z := by
  apply Filter.Eventually.of_forall
  intro w
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z w
  have hline : ConvexOn ℝ Set.univ (data.Phi ∘ line) := by
    simpa using hconvex.comp_affineMap line
  have hd : HasDerivAt (data.Phi ∘ line) 0 0 := by
    simpa [line, AffineMap.lineMap_apply_module', Function.comp_def, add_comm, hz] using
      data.gradPhi_is_gradient z (w - z)
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 : ℝ)) zero_lt_one hd
  simpa [slope_def_field, Function.comp_def, line] using hslope

/-- With convexity and compact sublevels, every initial state converges to a minimum. -/
theorem generic_convergence_to_local_minimum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda)
    (hmorse : IsMorseFunction data.Phi) (hconvex : ConvexOn ℝ Set.univ data.Phi)
    (hcompact : ∀ c : ℝ, IsCompact {w : H | data.Phi w ≤ c}) :
    let basin : Set (H × H) := {y0 | ∃ I x v a z,
      IsHBFStateSolutionOn data lambda y0 x v a I ∧ Set.Ici 0 ⊆ I ∧
      z ∈ criticalSet data ∧ IsLocalMin data.Phi z ∧ Tendsto x atTop (nhds z)}
    basin = Set.univ ∧ IsOpen basin ∧ Dense basin := by
  classical
  dsimp only
  suffices hbasin : {y0 : H × H | ∃ I x v a z,
      IsHBFStateSolutionOn data lambda y0 x v a I ∧ Set.Ici 0 ⊆ I ∧
      z ∈ criticalSet data ∧ IsLocalMin data.Phi z ∧ Tendsto x atTop (nhds z)} = Set.univ by
    rw [hbasin]
    exact ⟨rfl, isOpen_univ, dense_univ⟩
  apply Set.eq_univ_of_forall
  intro y0
  by_cases hsub : ∀ p q : H, p = q
  · let z : H := 0
    have hz (p : H) : p = z := by
      dsimp [z]
      exact hsub p 0
    have hgradz : data.gradPhi z = 0 := by
      exact (hz (data.gradPhi z)).trans (hz 0).symm
    let x : ℝ → H := fun _ => z
    let v : ℝ → H := fun _ => 0
    let a : ℝ → H := fun _ => 0
    have hxderiv : ∀ t, HasDerivAt x (v t) t := by
      intro t
      change HasDerivAt (fun _ : ℝ => z) 0 t
      exact hasDerivAt_const t z
    have hvderiv : ∀ t, HasDerivAt v (a t) t := by
      intro t
      change HasDerivAt (fun _ : ℝ => (0 : H)) 0 t
      exact hasDerivAt_const t (0 : H)
    have hsys : IsHBFSystem lambda 1 1 one_ne_zero data.Phi data.gradPhi data.gradPhi_is_gradient x v a := by
      unfold IsHBFSystem
      refine ⟨hxderiv, hvderiv, ?_⟩
      intro t
      simp [x, v, a, hgradz]
    have hx0 : x 0 = y0.1 := by
      exact (hz y0.1).symm
    have hv0 : v 0 = y0.2 := by
      exact (hz 0).trans (hz y0.2).symm
    refine ⟨Set.univ, x, v, a, z, ?_, Set.subset_univ _, ?_, ?_, ?_⟩
    · refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, hx0, hv0, ?_⟩
      intro t _
      exact ⟨hxderiv t, hvderiv t, by simpa using hsys.2.2 t⟩
    · simpa [criticalSet] using hgradz
    · apply Filter.Eventually.of_forall
      intro w
      have hwz : w = z := hz w
      subst w
      exact le_rfl
    · change Tendsto (fun _ : ℝ => z) atTop (nhds z)
      exact tendsto_const_nhds
  · by_cases hzero : ∀ p : H, data.gradPhi p = 0
    · have hphi_diff : Differentiable ℝ data.Phi :=
        data.phi_contDiff.differentiable (by norm_num)
      have hfderiv : ∀ p : H, fderiv ℝ data.Phi p = 0 := by
        intro p
        apply ContinuousLinearMap.ext
        intro q
        have hd := data.gradPhi_is_gradient p q
        have hfd := (hphi_diff.differentiableAt (x := p)).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => data.Phi (p + t • q))
            (fderiv ℝ data.Phi p q) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
            simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const q).const_add p)
          have hfd' : HasFDerivAt data.Phi (fderiv ℝ data.Phi p)
              (p + (0 : ℝ) • q) := by simpa using hfd
          simpa using hfd'.comp_hasDerivAt 0 hlin
        rw [hline.unique hd, hzero p]
        simp
      have hphi_const : ∀ p q : H, data.Phi p = data.Phi q := by
        intro p q
        exact is_const_of_fderiv_eq_zero hphi_diff hfderiv p q
      let z : H := y0.1 + (lambda⁻¹) • y0.2
      let x : ℝ → H :=
        fun t => y0.1 + (lambda⁻¹ * (1 - Real.exp (-lambda * t))) • y0.2
      let v : ℝ → H := fun t => Real.exp (-lambda * t) • y0.2
      let a : ℝ → H := fun t => (-lambda * Real.exp (-lambda * t)) • y0.2
      have hxderiv : ∀ t, HasDerivAt x (v t) t := by
        intro t
        have he : HasDerivAt (fun s : ℝ => Real.exp (-lambda * s))
            (-lambda * Real.exp (-lambda * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-lambda)).exp using 1 <;>
            simp [id] <;> ring
        have hc : HasDerivAt (fun s : ℝ =>
            (lambda⁻¹ * (1 - Real.exp (-lambda * s))))
            (lambda⁻¹ * (lambda * Real.exp (-lambda * t))) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub he |>.const_mul (lambda⁻¹) using 1 <;>
            ring
        have hs := hc.smul_const y0.2
        have hadd := (hasDerivAt_const t y0.1).add hs
        convert hadd using 1
        · dsimp [v]
          simp only [zero_add]
          congr 1
          field_simp [ne_of_gt hlambda]
      have hvderiv : ∀ t, HasDerivAt v (a t) t := by
        intro t
        have he : HasDerivAt (fun s : ℝ => Real.exp (-lambda * s))
            (-lambda * Real.exp (-lambda * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-lambda)).exp using 1 <;>
            simp [id] <;> ring
        simpa [v, a] using he.smul_const y0.2
      have hsys : IsHBFSystem lambda 1 1 one_ne_zero data.Phi data.gradPhi data.gradPhi_is_gradient x v a := by
        unfold IsHBFSystem
        refine ⟨hxderiv, hvderiv, ?_⟩
        intro t
        rw [hzero]
        simp [a, v]
        module
      have hx0 : x 0 = y0.1 := by
        simp [x]
      have hv0 : v 0 = y0.2 := by
        simp [v]
      have hzcrit : z ∈ criticalSet data := by
        simp [criticalSet, hzero]
      have hzmin : IsLocalMin data.Phi z :=
        Filter.Eventually.of_forall (fun w => le_of_eq (hphi_const z w))
      have hxtend : Tendsto x atTop (nhds z) := by
        have he : Tendsto (fun t : ℝ => Real.exp (-lambda * t)) atTop (nhds 0) := by
          have hmul : Tendsto (fun t : ℝ => lambda * t) atTop atTop := by
            simpa [id, mul_comm] using (tendsto_id.atTop_mul_const' hlambda)
          convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul using 1
          funext t
          congr 1
          ring
        have hc : Tendsto (fun t : ℝ =>
            lambda⁻¹ * (1 - Real.exp (-lambda * t))) atTop (nhds (lambda⁻¹)) := by
          convert tendsto_const_nhds.sub he |>.const_mul (lambda⁻¹) using 1 <;> simp
        have hs := hc.smul_const y0.2
        have hconst : Tendsto (fun _ : ℝ => y0.1) atTop (nhds y0.1) := tendsto_const_nhds
        have hadd := hconst.add hs
        simpa [x, z] using hadd
      refine ⟨Set.univ, x, v, a, z, ?_, Set.subset_univ _, hzcrit, hzmin, hxtend⟩
      refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, hx0, hv0, ?_⟩
      intro t _
      exact ⟨hxderiv t, hvderiv t, by simpa using hsys.2.2 t⟩
    · obtain ⟨solution, hforward, hconv⟩ :=
        hbf_converges_at_morse_precompact_trajectory data lambda hlambda hmorse y0
      obtain ⟨z, hz, htend⟩ :=
        hconv (hbf_compact_forward_range_of_compact_sublevels data hlambda hcompact
          solution hforward)
      exact ⟨solution.timeDomain, solution.x, solution.v, solution.acceleration, z,
        solution.isMaximal.1, hforward, hz,
        hbf_isLocalMin_of_convex_critical data hconvex hz, htend⟩

/-- The standing hypotheses in the unrestricted reading of Theorem 4.2
can hold even when the potential has no local minimum. -/
theorem hbf_morse_setup_without_local_minimum :
    ∃ data : HBFSetup ℝ, IsMorseFunction data.Phi ∧ ∀ z : ℝ, ¬IsLocalMin data.Phi z := by
  let phi (x : ℝ) := Real.exp (-x)
  let grad (x : ℝ) := -Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt phi (grad x) x := by
    simpa [phi, grad] using ((hasDerivAt_id x).neg.exp)
  have hgrad (x : ℝ) : HasDerivAt grad (Real.exp (-x)) x := by
    simpa [grad] using (hd x).neg
  have hsmooth : ∀ n : WithTop ℕ∞, ContDiff ℝ n phi := by
    intro n
    exact Real.contDiff_exp.comp contDiff_id.neg
  let data : HBFSetup ℝ :=
    { Phi := phi
      gradPhi := grad
      phi_contDiff := hsmooth 1
      gradPhi_is_gradient := fun x v => by
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add x)
        have hphi : HasDerivAt phi (grad x) (x + (0 : ℝ) • v) := by simpa using hd x
        simpa [Function.comp_def, RCLike.inner_apply', mul_comm] using hphi.comp 0 hline
      bounded_below := ⟨0, fun x => (Real.exp_pos (-x)).le⟩
      grad_lipschitz_on_bounded := fun R _ => by
        refine ⟨Real.exp R, (Real.exp_pos R).le, fun x y hx hy => ?_⟩
        have hxB : x ∈ Metric.closedBall (0 : ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hyB : y ∈ Metric.closedBall (0 : ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        refine (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ => (hgrad t).hasDerivWithinAt) (fun t ht => ?_) hyB hxB
        have ht' : |t| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((neg_le_abs t).trans ht') }
  refine ⟨data, ⟨hsmooth 2, ?_⟩, ?_⟩
  · intro x hx
    change gradient phi x = 0 at hx
    rw [gradient_eq_deriv', (hd x).deriv] at hx
    exact (neg_ne_zero.mpr (Real.exp_ne_zero (-x)) hx).elim
  · intro x hmin
    exact neg_ne_zero.mpr (Real.exp_ne_zero (-x)) (hmin.hasDerivAt_eq_zero (hd x))
