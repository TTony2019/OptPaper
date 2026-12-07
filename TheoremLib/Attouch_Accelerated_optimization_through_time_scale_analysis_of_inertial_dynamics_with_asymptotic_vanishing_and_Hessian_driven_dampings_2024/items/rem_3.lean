import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1

namespace AttouchTimeScale

/-- Remark 6.3: the limiting first-order system on the forward half-line
eliminates to Levenberg--Marquardt flow. Derivatives at the initial time
are taken within the half-line, hence are right derivatives. -/
theorem limiting_first_order_system_gives_levenberg_marquardt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (beta0 t0 : ℝ) (y z dy dz : ℝ → H)
    (hbeta0 : 0 < beta0)
    (hfirst : ∀ s ∈ Set.Ici t0,
      beta0 • P.gradient (y s) + (1 / beta0) • z s + y s = 0)
    (hsecond : ∀ s ∈ Set.Ici t0, dz s + (1 / beta0) • z s + y s = 0)
    (hy : ∀ s ∈ Set.Ici t0, HasDerivWithinAt y (dy s) (Set.Ici t0) s)
    (hz : ∀ s ∈ Set.Ici t0, HasDerivWithinAt z (dz s) (Set.Ici t0) s)
    (hgradient : ∀ s ∈ Set.Ici t0,
      HasDerivWithinAt (fun r : ℝ => P.gradient (y r))
        (P.hessian (y s) (dy s)) (Set.Ici t0) s) :
    ∀ s ∈ Set.Ici t0,
      dy s + P.gradient (y s) + beta0 • P.hessian (y s) (dy s) = 0 := by
  intro s hs
  have hderiv : HasDerivWithinAt
      (fun r : ℝ => beta0 • P.gradient (y r) + (1 / beta0) • z r + y r)
      (beta0 • P.hessian (y s) (dy s) + (1 / beta0) • dz s + dy s)
      (Set.Ici t0) s :=
    (((hgradient s hs).const_smul beta0).add
      ((hz s hs).const_smul (1 / beta0))).add (hy s hs)
  have hzero : HasDerivWithinAt (fun _ : ℝ => (0 : H))
      (beta0 • P.hessian (y s) (dy s) + (1 / beta0) • dz s + dy s)
      (Set.Ici t0) s :=
    hderiv.congr_of_mem (fun r hr => (hfirst r hr).symm) hs
  have hd : beta0 • P.hessian (y s) (dy s) + (1 / beta0) • dz s + dy s = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici t0) ((uniqueDiffOn_Ici t0) s hs)
      hzero (hasDerivWithinAt_const s (Set.Ici t0) (0 : H))
  have hdz : dz s = beta0 • P.gradient (y s) := by
    apply add_right_cancel (b := (1 / beta0) • z s)
    apply add_right_cancel (b := y s)
    exact (hsecond s hs).trans (hfirst s hs).symm
  rw [hdz] at hd
  simpa only [one_div, smul_smul, inv_mul_cancel₀ (ne_of_gt hbeta0), one_smul,
    add_comm, add_left_comm, add_assoc] using hd

end AttouchTimeScale
