import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1

/-! Equation (69): RIPA with an additive perturbation. -/
structure PerturbedRIPA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (a : ℝ) (x y f : ℕ → H)
    (alpha lambda : ℕ → ℝ) (s : ℝ) : Prop where
  s_pos : 0 < s
  parameter_pos : ∀ k : ℕ, k ≥ 1 → 0 < lambda k + s
  momentum_parameter : ∀ k : ℕ, k ≥ 1 → alpha k = 1 - a / k
  momentum : ∀ k : ℕ, k ≥ 1 → y k = x k + alpha k • (x k - x (k - 1))
  update : ∀ k : ℕ, ∀ hk : k ≥ 1,
    x (k + 1) = (y k + s • f k) -
      s • A.yosidaRegularization hA (lambda k + s) (parameter_pos k hk) (y k + s • f k)
