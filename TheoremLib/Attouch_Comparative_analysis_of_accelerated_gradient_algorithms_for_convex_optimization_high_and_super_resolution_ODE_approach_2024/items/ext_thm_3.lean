import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_bridge
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_1

/-- Weak convergence, including the source-permitted beta = 0 case. -/
theorem igahd_weak_convergence_comparative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (L a b s : ℝ) (x y : ℕ → H) (z : H)
    (hp : IsConvexSmoothMinimization f g L z) (hx : IsIGAHD a b s g x y)
    (ha : 3 < a) (hb : 0 ≤ b) (hbs : b < 2 * Real.sqrt s)
    (hsL : s * L ≤ 1) :
    ∃ limit : H, (∀ u, f limit ≤ f u) ∧ ∀ u : H,
      Filter.Tendsto (fun k : ℕ => inner ℝ (x k) u) Filter.atTop (nhds (inner ℝ limit u)) := by
  have hs : 0 < s := Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt s)
  have hm : IsMinOn f Set.univ z := fun u _ => hp.2.2.2 u
  have hd := fun u => (hp.2.1 u).hasFDerivAt
  have hL : 0 < 1/s := by positivity
  have hbound : L ≤ 1/s := (le_div_iff₀ hs).2 (by nlinarith)
  have hl : LipschitzWith (1/s).toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,dist_eq_norm,Real.toNNReal_of_nonneg hL.le]
    exact (hp.2.2.1.2 u v).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have hsL' : s*(1/s) ≤ 1 := by rw [one_div,mul_inv_cancel₀ (ne_of_gt hs)]
  have weak : ∃ limit : H, IsMinOn f Set.univ limit ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H limit)) := by
    by_cases hzero : b = 0
    · have hn : IsNAG a s g x y := by
        intro k hk
        simpa [hzero] using hx k hk
      have r := ComparativeSupport.nag_lyapunov_rates a s (1/s) f g x y z hp.1 hd hl hL hm
        (Comparative2024.nag_bridge hp.2.1 hn) ha.le hs hsL'
      exact (r.2.2.2 ha).2.2
    · have r := ComparativeSupport.igahd_rates a b s (1/s) f g x y z hp.1 hd hl hm
        (Comparative2024.igahd_bridge hp.2.1 hx hs.le) ha.le
        ⟨lt_of_le_of_ne hb (Ne.symm hzero),hbs⟩ hL.le hsL'
      exact (r.2.2.2.2 ha).2.2
  obtain ⟨limit,hm,hweak⟩ := weak
  exact ⟨limit,fun u => hm (Set.mem_univ u),
    (ComparativeSupport.weakConvergence_sequence_iff_forall_tendsto_inner_right x limit).1 hweak⟩
