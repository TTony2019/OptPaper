import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_bridge
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_6

noncomputable def nagTime (alpha : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - 1) / (alpha - 1)
noncomputable def nagEnergy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (alpha s : ℝ) (f : H → ℝ) (x : ℕ → H) (z : H) (k : ℕ) : ℝ :=
  nagTime alpha k ^ 2 * (f (x k) - f z) +
    (1 / (2 * s)) * ‖x (k - 1) - z + nagTime alpha k • (x k - x (k - 1))‖ ^ 2

/-- All asymptotic conclusions of Theorem 2.1, with the necessary tail-index
correction for its energy. Big/little O have their usual eventual meaning. -/
structure NAGConvergenceConclusion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (a s : ℝ) (x : ℕ → H) (z : H) : Prop where
  energy_nonincreasing : ∀ k : ℕ, 1 ≤ k → a - 1 ≤ (k : ℝ) →
    nagEnergy a s f x z (k+1) ≤ nagEnergy a s f x z k
  objective_rate : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f z)
    (fun k => 1 / (k : ℝ)^2)
  velocity_rate : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k-1)‖)
    (fun k => 1 / (k : ℝ))
  weighted_gradient_summable : Summable (fun k : ℕ => (k : ℝ)^2 * ‖g (x k)‖^2)
  improved_objective_rate : 3 < a → Asymptotics.IsLittleO Filter.atTop
    (fun k : ℕ => f (x k) - f z) (fun k => 1 / (k : ℝ)^2)
  improved_velocity_rate : 3 < a → Asymptotics.IsLittleO Filter.atTop
    (fun k : ℕ => ‖x k - x (k-1)‖) (fun k => 1 / (k : ℝ))
  weak_limit : 3 < a → ∃ limit : H, (∀ u, f limit ≤ f u) ∧ ∀ u : H,
    Filter.Tendsto (fun k : ℕ => inner ℝ (x k) u) Filter.atTop (nhds (inner ℝ limit u))

theorem nag_convergence_theorem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (L a s : ℝ) (x y : ℕ → H) (z : H)
    (hp : IsConvexSmoothMinimization f g L z) (hx : IsNAG a s g x y)
    (ha : 3 ≤ a) (hs : 0 < s) (hsL : s < 1/L) :
    NAGConvergenceConclusion f g a s x z := by
  have hL : 0 < L := by
    have hn := hp.2.2.1.1
    by_contra h
    have hz : L = 0 := le_antisymm (le_of_not_gt h) hn
    simp [hz] at hsL
    linarith
  have hsL' : s * L < 1 := (lt_div_iff₀ hL).mp hsL
  have hd := fun u => (hp.2.1 u).hasFDerivAt
  have hl := Comparative2024.problem_lipschitz hp
  have hm : IsMinOn f Set.univ z := fun u _ => hp.2.2.2 u
  have hb := Comparative2024.nag_bridge hp.2.1 hx
  obtain ⟨he,ho,hv,hstrict⟩ := ComparativeSupport.nag_lyapunov_rates a s L f g x y z
    hp.1 hd hl hL hm hb ha hs hsL'.le
  have hg := ComparativeSupport.nag_weighted_gradient_summability a s L f g x y z
    hp.1 hd hl hm hb ha hs hL hsL'
  refine ⟨?_,ho,hv,hg.1,fun h => (hstrict h).1,fun h => (hstrict h).2.1,?_⟩
  · intro k hk ht
    simpa [nagEnergy,nagTime] using he k hk ht
  · intro h
    obtain ⟨limit,hm,hweak⟩ := (hstrict h).2.2
    exact ⟨limit, fun u => hm (Set.mem_univ u),
      (ComparativeSupport.weakConvergence_sequence_iff_forall_tendsto_inner_right x limit).1 hweak⟩
