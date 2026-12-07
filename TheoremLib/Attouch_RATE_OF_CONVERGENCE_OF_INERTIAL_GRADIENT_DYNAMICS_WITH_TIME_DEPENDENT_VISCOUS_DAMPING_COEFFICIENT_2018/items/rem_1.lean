import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1
import Mathlib

open Filter Topology

/-- Restricted tail formulation of Remark 1 for globally nonnegative, antitone
extensions: eventual nonnegative curvature, convexity on a closed tail, and decay. -/
theorem damping_eventually_convex_tendsTo_zero (γ : ℝ → ℝ)
    (hpos : ∀ t, 0 ≤ γ t) (hmono : Antitone γ)
    (hregular : ∃ T₀ : ℝ, ContDiffOn ℝ 2 γ (Set.Ici T₀))
    (hcond : SatisfiesDampingCondition γ) :
    (∃ T, ∀ t, T ≤ t → 0 ≤ deriv (deriv γ) t) ∧
      (∃ A : ℝ, ConvexOn ℝ (Set.Ici A) γ) ∧
      Tendsto γ Filter.atTop (nhds 0) := by
  rcases hcond with ⟨r, hr, hr₃, T, hdd⟩
  have hcurvature_and_limit :
      (∃ T, ∀ t, T ≤ t → 0 ≤ deriv (deriv γ) t) ∧
        Tendsto γ Filter.atTop (nhds 0) := by
    constructor
    · refine ⟨T, fun t ht => ?_⟩
      have hleft : 0 ≤ 2 * r ^ 2 * γ t ^ 3 := by
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
          (pow_nonneg (hpos t) _)
      exact hleft.trans (hdd t ht)
    · let L : ℝ := ⨅ t : ℝ, γ t
      have hbounded : BddBelow (Set.range γ) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact hpos t
      have hlim : Tendsto γ Filter.atTop (nhds L) := by
        simpa [L] using (tendsto_atTop_ciInf hmono hbounded)
      have hLnonneg : 0 ≤ L := by
        dsimp [L]
        exact le_ciInf (fun t => hpos t)
      have hLzero : L = 0 := by
        by_contra hne
        have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hne)
        obtain ⟨Tlim, hTlim⟩ := (Metric.tendsto_atTop.1 hlim) (L / 2) (by linarith)
        have hhalf : ∀ t, Tlim ≤ t → L / 2 ≤ γ t := by
          intro t ht
          have hd : dist (γ t) L < L / 2 := hTlim t ht
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1]
        rcases hregular with ⟨T₀, hreg⟩
        let A : ℝ := max T (max T₀ Tlim) + 1
        have hAcond : T ≤ A := by
          dsimp [A]
          linarith [le_max_left T (max T₀ Tlim)]
        have hAlim : Tlim ≤ A := by
          dsimp [A]
          exact le_trans (le_trans (le_max_right T₀ Tlim) (le_max_right T (max T₀ Tlim)))
            (le_add_of_nonneg_right zero_le_one)
        have hAreg : T₀ < A := by
          dsimp [A]
          linarith [le_max_left T₀ Tlim, le_max_right T (max T₀ Tlim)]
        let c : ℝ := 2 * r ^ 2 * (L / 2) ^ 3
        have hcpos : 0 < c := by
          dsimp [c]
          positivity
        have hcdd : ∀ t, A ≤ t → c ≤ deriv (deriv γ) t := by
          intro t ht
          have hγ : L / 2 ≤ γ t := hhalf t (hAlim.trans ht)
          have hcube : (L / 2) ^ 3 ≤ γ t ^ 3 :=
            pow_le_pow_left₀ (by linarith) hγ _
          have hcoef : 0 ≤ 2 * r ^ 2 := by positivity
          exact (mul_le_mul_of_nonneg_left hcube hcoef).trans (hdd t (hAcond.trans ht))
        have hderivreg : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi T₀) := by
          apply (hreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
          norm_num
        have hqmono : MonotoneOn (fun x : ℝ => deriv γ x - c * x) (Set.Ici A) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici A)
          · apply ContinuousOn.sub
            · exact hderivreg.continuousOn.mono (fun x hx => by
                change A ≤ x at hx
                exact lt_of_lt_of_le hAreg hx)
            · exact continuousOn_const.mul continuousOn_id
          · intro x hx
            have hxreg : T₀ < x := by
              rw [interior_Ici, Set.mem_Ioi] at hx
              linarith [hAreg, hx]
            have hdx : DifferentiableAt ℝ (deriv γ) x :=
              (hderivreg.differentiableOn one_ne_zero x hxreg).differentiableAt
                (isOpen_Ioi.mem_nhds hxreg)
            exact (hdx.sub (differentiableAt_id.const_mul c)).differentiableWithinAt
          · intro x hx
            have hxA : A ≤ x := by
              rw [interior_Ici, Set.mem_Ioi] at hx
              linarith
            have hxreg : T₀ < x := lt_of_lt_of_le hAreg hxA
            have hdx : DifferentiableAt ℝ (deriv γ) x :=
              (hderivreg.differentiableOn one_ne_zero x hxreg).differentiableAt
                (isOpen_Ioi.mem_nhds hxreg)
            have hderivq : deriv (fun y : ℝ => deriv γ y - c * y) x = deriv (deriv γ) x - c := by
              have hcx : DifferentiableAt ℝ (fun y : ℝ => c * y) x := by fun_prop
              calc
                deriv (fun y : ℝ => deriv γ y - c * y) x =
                    deriv (deriv γ) x - deriv (fun y : ℝ => c * y) x := by
                  simpa only using (deriv_sub hdx hcx)
                _ = deriv (deriv γ) x - c := by
                  have hcderiv : deriv (fun y : ℝ => c * y) x = c := by
                    simpa using (hasDerivAt_id x).const_mul c |>.deriv
                  rw [hcderiv]
            rw [hderivq]
            exact sub_nonneg.mpr (hcdd x hxA)
        let u : ℝ := A + (|deriv γ A| / c + 1)
        have huA : A ≤ u := by
          dsimp [u]
          have : 0 ≤ |deriv γ A| / c + 1 := by positivity
          linarith
        have hqu := hqmono (show A ∈ Set.Ici A by simp) (show u ∈ Set.Ici A by exact huA) huA
        have hderivpos : 0 < deriv γ u := by
          have hmul : c * (u - A) = |deriv γ A| + c := by
            dsimp [u]
            field_simp [ne_of_gt hcpos]
            ring
          have hcalc : 0 < deriv γ A + c * (u - A) := by
            rw [hmul]
            have habs : 0 ≤ deriv γ A + |deriv γ A| := by
              linarith [neg_le_abs (deriv γ A)]
            linarith
          change deriv γ A - c * A ≤ deriv γ u - c * u at hqu
          linarith
        exact (not_lt_of_ge (hmono.deriv_nonpos : deriv γ u ≤ 0)) hderivpos
      simpa [hLzero] using hlim
  refine ⟨hcurvature_and_limit.1, ?_, hcurvature_and_limit.2⟩
  obtain ⟨T₀, hreg⟩ := hregular
  obtain ⟨Tcurv, hcurv⟩ := hcurvature_and_limit.1
  let A : ℝ := max Tcurv T₀ + 1
  have hAreg : T₀ < A := by
    dsimp [A]
    linarith [le_max_right Tcurv T₀]
  have hAcurv : Tcurv ≤ A := by
    dsimp [A]
    linarith [le_max_left Tcurv T₀]
  have hderivreg : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi T₀) := by
    apply (hreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  refine ⟨A, ?_⟩
  refine convexOn_of_deriv2_nonneg (convex_Ici A) ?_ ?_ ?_ ?_
  · exact hreg.continuousOn.mono (fun x hx => le_trans hAreg.le hx)
  · intro x hx
    have hxreg : T₀ < x := by
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact hAreg.trans hx
    exact (((hreg.mono Set.Ioi_subset_Ici_self).differentiableOn (by norm_num))
      x hxreg).differentiableAt (isOpen_Ioi.mem_nhds hxreg) |>.differentiableWithinAt
  · intro x hx
    have hxreg : T₀ < x := by
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact hAreg.trans hx
    exact (hderivreg.differentiableOn one_ne_zero x hxreg).differentiableAt
      (isOpen_Ioi.mem_nhds hxreg) |>.differentiableWithinAt
  · intro x hx
    have hxcurv : Tcurv ≤ x := by
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact hAcurv.trans hx.le
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hcurv x hxcurv
