import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.asm_1

/-!
# Coordinate curvature and the supplied equations of motion

Spatial derivatives are taken within `[0,S]`, and time derivatives within
`[0,∞)`, as in the dependency's derivative interfaces.

The supplied component equations are retained literally, including both square
root factors. They point along the right normal and include an extra tangent
length factor, whereas `PlanarMovingCurveSetting` records motion along the left
unit normal. Consequently the system below is a predicate, not an assertion
that every setting satisfies it. Resolving this source/interface discrepancy
requires source clarification; no change of sign or normalization is imposed.

Since `γ 0` is a set in the dependency, the notation `X(s,0) = γ(0)` is
interpreted as saying that the initial parametrized curve has image `γ 0`.
-/

namespace OsherSethian1988

/-- The supplied signed coordinate-curvature formula
`(y_ss * x_s - x_ss * y_s) / (x_s^2 + y_s^2)^(3/2)`.
This is the coordinate expression; its identification with the setting's
geometric curvature is recorded separately in the equation system. -/
noncomputable def coordinateCurvature (c : PlanarMovingCurveSetting) (s t : ℝ) : ℝ :=
  let xs := fun r => derivWithin (fun u => c.X u t 0) (Set.Icc 0 c.period) r
  let ys := fun r => derivWithin (fun u => c.X u t 1) (Set.Icc 0 c.period) r
  (derivWithin ys (Set.Icc 0 c.period) s * xs s -
      derivWithin xs (Set.Icc 0 c.period) s * ys s) /
    Real.rpow ((xs s) ^ 2 + (ys s) ^ 2) (3 / 2 : ℝ)

/-- The curvature identity, two component equations (2.1), and initial curve
condition, for all `s ∈ [0,S]` and `t ≥ 0`.

This packages the supplied equation system without asserting existence or
compatibility with the dependency's different normal-velocity convention.
`HasDerivWithinAt` ensures that the time derivatives in the equations exist.
The explicit spatial regularity condition ensures existence of the second
spatial derivatives used in `coordinateCurvature`; the dependency does not
assert this regularity at positive times. -/
structure PlanarCurveMotionEquations (c : PlanarMovingCurveSetting) : Prop where
  second_spatial_derivatives :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      DifferentiableWithinAt ℝ
        (fun r => derivWithin (fun u => c.X u t 0) (Set.Icc 0 c.period) r)
        (Set.Icc 0 c.period) s ∧
      DifferentiableWithinAt ℝ
        (fun r => derivWithin (fun u => c.X u t 1) (Set.Icc 0 c.period) r)
        (Set.Icc 0 c.period) s
  curvature_eq :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      c.curvature s t = coordinateCurvature c s t
  x_motion :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let xs := derivWithin (fun r => c.X r t 0) (Set.Icc 0 c.period) s
      let ys := derivWithin (fun r => c.X r t 1) (Set.Icc 0 c.period) s
      HasDerivWithinAt (fun u => c.X s u 0)
        (c.speed (c.curvature s t) * Real.sqrt (xs ^ 2 + ys ^ 2) * ys /
          Real.sqrt (xs ^ 2 + ys ^ 2))
        (Set.Ici 0) t
  y_motion :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let xs := derivWithin (fun r => c.X r t 0) (Set.Icc 0 c.period) s
      let ys := derivWithin (fun r => c.X r t 1) (Set.Icc 0 c.period) s
      HasDerivWithinAt (fun u => c.X s u 1)
        (-c.speed (c.curvature s t) * Real.sqrt (xs ^ 2 + ys ^ 2) * xs /
          Real.sqrt (xs ^ 2 + ys ^ 2))
        (Set.Ici 0) t
  initial_curve :
    (fun s => c.X s 0) '' Set.Icc 0 c.period = c.γ 0

end OsherSethian1988
