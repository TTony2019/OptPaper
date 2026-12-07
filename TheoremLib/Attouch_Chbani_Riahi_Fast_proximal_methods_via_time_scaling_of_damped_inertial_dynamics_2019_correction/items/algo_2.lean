import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_2

/-- Güler's proximal algorithm recurrence. -/
structure GulerProximalTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (x ν : ℕ → H) (A γ l : ℕ → ℝ) : Prop where
  proper_convex : IsProperConvexFunction Φ
  A_zero_pos : 0 < A 0
  γ_pos : ∀ k, 0 < γ k
  l_pos : ∀ k, 0 < l k
  quadratic : ∀ k, γ k ^ 2 + γ k * A k * l k - A k * l k = 0
  step : ∀ k, IsExtendedProximalPoint Φ (l k) ((1 - γ k) • x k + γ k • ν k) (x (k + 1))
  ν_update : ∀ k, ν (k + 1) = ν k + (γ k)⁻¹ • (x (k + 1) - ((1 - γ k) • x k + γ k • ν k))
  A_update : ∀ k, A (k + 1) = (1 - γ k) * A k
