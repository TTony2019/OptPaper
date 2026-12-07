import Foundation.SetValued.Yosida

/-! Equation (13): the continuous anchor function. -/
noncomputable def anchorFunction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t0 alpha : ℝ) (x : ℝ → H)
    (_ht0 : 0 < t0)
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (lambda : ℝ → ℝ) (hlambda : ∀ t ≥ t0, 0 < lambda t)
    (_lambda_continuous : ContinuousOn lambda (Set.Ici t0))
    (_trajectory_differentiable : DifferentiableOn ℝ x (Set.Ici t0))
    (_trajectory_equation : ∀ t (ht : t0 < t),
      HasDerivWithinAt (derivWithin x (Set.Ici t0))
        (-((alpha / t) • derivWithin x (Set.Ici t0) t +
          A.yosidaRegularization hA (lambda t) (hlambda t ht.le) (x t))) (Set.Ici t0) t)
    (z : H) (t : Set.Ici t0) : ℝ :=
  (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
