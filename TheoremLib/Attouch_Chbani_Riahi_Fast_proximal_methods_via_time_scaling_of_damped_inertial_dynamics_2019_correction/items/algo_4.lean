import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_2

/-- General IPA from the initial pair `x 0, x 1`, with the first update at `k = 1`. -/
structure IsGeneralInertialProximalTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (α l : ℕ → ℝ) (x : ℕ → H) : Prop where
  proper_convex : IsProperConvexFunction Φ
  α_pos : ∀ k : ℕ, 0 < k → 0 < α k
  l_pos : ∀ k : ℕ, 0 < k → 0 < l k
  step : ∀ k : ℕ, 0 < k →
    IsExtendedProximalPoint Φ (l k) (x k + α k • (x k - x (k - 1))) (x (k + 1))
