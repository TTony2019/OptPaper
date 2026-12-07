import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_1

/-- The Section 5 Lyapunov energy. -/
noncomputable def ragEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α h : ℝ) (f : H → ℝ) (y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * (f (y k) - f xStar) +
    (1 / 2) * ‖(α - 1) • (y (k + 1) - xStar) +
      (h * ((k : ℝ) + 2 - α)) •
        (discreteVelocity h y k + h • gradient f (y k))‖ ^ 2
