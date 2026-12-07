import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.prop_1

/-!
# Proposition 2.2: level curves are characteristic

For the nonlinear second-order equation (2.2), the characteristic test is
the vanishing of its principal symbol on a conormal to the curve. We express
this as a zero derivative of the equation in the Hessian direction `n ⊗ n`,
holding the point and first derivatives fixed. This formulation uses the
actual equation, including the curvature-dependent speed, and does not assume
that the speed function is differentiable. `HasDerivAt` asserts existence of
the directional derivative; a default value of `deriv` cannot certify it.

The equation depends on the Hessian only through
`f_xx f_y² - 2 f_xy f_x f_y + f_yy f_x²`. On a level curve, its conormal is
parallel to `(f_x, f_y)`, so the above Hessian variation leaves this expression
unchanged. This is the characteristic condition, rather than a claim that
all three Hessian entries are uniquely recoverable from the Cauchy data.

This statement uses the centered local charts of `def_2`. The incompatible
auxiliary component-motion predicate is not assumed. The characteristic test
below needs only chart smoothness and the level identity; it does not assert
the arrival-time PDE away from the swept parameter-time rectangle.
-/

namespace OsherSethian1988

/-- The left side of (2.2), minus one, evaluated on a second-order jet.
`p, q` are `f_x, f_y`, and `r, u, v` are `f_xx, f_xy, f_yy`.
The curvature formula is precisely that of `arrivalTimeCurvature`, extended
to independent Hessian entries so that its principal symbol can be tested. -/
noncomputable def arrivalTimeEquationOnJet
    (F : ℝ → ℝ) (p q r u v : ℝ) : ℝ :=
  F ((r * q ^ 2 - 2 * u * p * q + v * p ^ 2) /
      Real.rpow (p ^ 2 + q ^ 2) (3 / 2 : ℝ)) ^ 2 * (p ^ 2 + q ^ 2) - 1

/-- A regular parametrized characteristic curve for (2.2), along `f`.
The conormal `n = (-y_s, x_s)` is nonzero by regularity. The final field
is the principal-symbol test: the derivative with respect to the normal
second derivative vanishes. Coordinate partial derivatives use the same
canonical `deriv` expressions as `arrivalTimeCurvature`. -/
structure ArrivalTimeCharacteristicCurve
    (F : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (curve : ℝ → ℝ × ℝ) (parameters : Set ℝ) : Prop where
  regular : ∀ s ∈ parameters, derivWithin curve parameters s ≠ 0
  principal_symbol_zero :
    ∀ s ∈ parameters,
      let z := curve s
      let tangent := derivWithin curve parameters s
      let nx := -tangent.2
      let ny := tangent.1
      let p := deriv (fun x => f (x, z.2)) z.1
      let q := deriv (fun y => f (z.1, y)) z.2
      let r := deriv (fun x => deriv (fun w => f (w, z.2)) x) z.1
      let u := deriv (fun y => deriv (fun x => f (x, y)) z.1) z.2
      let v := deriv (fun y => deriv (fun w => f (z.1, w)) y) z.2
      HasDerivAt
        (fun e => arrivalTimeEquationOnJet F p q
          (r + e * nx ^ 2) (u + e * nx * ny) (v + e * ny ^ 2)) 0 0

/-- Prerequisite `level-tangency`: differentiating a constant level identity
on a nondegenerate closed interval annihilates its within-tangent, including
at the endpoints. Regularity of the curve is not required for this identity.
Use `arrival_cartesian_hessian_bridge` for the coordinate differential. -/
lemma arrival_level_tangency
    (A B : ℝ) (hAB : A < B) (f : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (smooth : ContDiffOn ℝ 2 f U)
    (t0 : ℝ) (curve : ℝ → ℝ × ℝ)
    (curve_smooth : ContDiffOn ℝ 2 curve (Set.Icc A B))
    (curve_in_domain : ∀ s ∈ Set.Icc A B, curve s ∈ U)
    (level_curve : ∀ s ∈ Set.Icc A B, f (curve s) = t0)
    (s : ℝ) (hs : s ∈ Set.Icc A B) :
    let z := curve s
    let tangent := derivWithin curve (Set.Icc A B) s
    deriv (fun x => f (x, z.2)) z.1 * tangent.1 +
      deriv (fun y => f (z.1, y)) z.2 * tangent.2 = 0 := by
  dsimp only
  have hf : DifferentiableAt ℝ f (curve s) :=
    (smooth.contDiffAt (hU.mem_nhds (curve_in_domain s hs))).differentiableAt
      (by norm_num)
  have hc : DifferentiableWithinAt ℝ curve (Set.Icc A B) s :=
    (curve_smooth s hs).differentiableWithinAt (by norm_num)
  have hcomp := hf.hasFDerivAt.comp_hasDerivWithinAt s hc.hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun r => f (curve r)) 0 (Set.Icc A B) s :=
    (hasDerivAt_const s t0).hasDerivWithinAt.congr
      (fun r hr => level_curve r hr) (level_curve s hs)
  have hu := uniqueDiffOn_Icc hAB s hs
  have hzero : fderiv ℝ f (curve s) (derivWithin curve (Set.Icc A B) s) = 0 :=
    (hcomp.derivWithin hu).symm.trans (hconst.derivWithin hu)
  exact ((arrival_cartesian_hessian_bridge f U hU smooth (curve s)
    (curve_in_domain s hs)).1 (derivWithin curve (Set.Icc A B) s)).symm.trans hzero

/-- Prerequisite `conormal-jet-invariance`: tangency makes the actual
equation residual invariant under a conormal rank-one Hessian variation.
This is algebraic and requires no regularity of `F` or nonzero denominator. -/
lemma arrivalTimeEquationOnJet_conormal_invariant
    (F : ℝ → ℝ) (p q r u v a b : ℝ) (htangent : p * a + q * b = 0)
    (e : ℝ) :
    arrivalTimeEquationOnJet F p q
      (r + e * (-b) ^ 2) (u + e * (-b) * a) (v + e * a ^ 2) =
      arrivalTimeEquationOnJet F p q r u v := by
  have hnum : (r + e * (-b) ^ 2) * q ^ 2 -
      2 * (u + e * (-b) * a) * p * q + (v + e * a ^ 2) * p ^ 2 =
      r * q ^ 2 - 2 * u * p * q + v * p ^ 2 := by
    calc
      _ = r * q ^ 2 - 2 * u * p * q + v * p ^ 2 +
          e * (p * a + q * b) ^ 2 := by ring
      _ = _ := by rw [htangent]; ring
  unfold arrivalTimeEquationOnJet
  rw [hnum]

/-- Proposition 2.2, in the centered local-chart scope of `def_2`.
A smooth regular parametrization of a level curve
`a.f (curve s) = t0`, in the domain of the local arrival time, is
characteristic for equation (2.2). The inherited moving-curve setting is
retained, without the incompatible auxiliary component-motion predicate.
Smoothness and regularity
express that `curve` is a curve in the standing smooth-curve setting;
the level-curve identity is the hypothesis stated in the proposition. -/
theorem levelCurve_is_characteristic
    (c : PlanarMovingCurveSetting) (s₀ : ℝ)
    (a : LocalArrivalTime c s₀) (t0 : ℝ) (curve : ℝ → ℝ × ℝ)
    (curve_smooth : ContDiffOn ℝ 2 curve (Set.Icc 0 c.period))
    (curve_regular : ∀ s ∈ Set.Icc 0 c.period,
      derivWithin curve (Set.Icc 0 c.period) s ≠ 0)
    (curve_in_domain : ∀ s ∈ Set.Icc 0 c.period, curve s ∈ a.domain)
    (level_curve : ∀ s ∈ Set.Icc 0 c.period, a.f (curve s) = t0) :
    ArrivalTimeCharacteristicCurve c.speed a.f curve (Set.Icc 0 c.period) := by
  refine ⟨curve_regular, ?_⟩
  intro s hs
  let z := curve s
  let tangent := derivWithin curve (Set.Icc 0 c.period) s
  let p := deriv (fun x => a.f (x, z.2)) z.1
  let q := deriv (fun y => a.f (z.1, y)) z.2
  let r := deriv (fun x => deriv (fun w => a.f (w, z.2)) x) z.1
  let u := deriv (fun y => deriv (fun x => a.f (x, y)) z.1) z.2
  let v := deriv (fun y => deriv (fun w => a.f (z.1, w)) y) z.2
  have htangent : p * tangent.1 + q * tangent.2 = 0 :=
    arrival_level_tangency 0 c.period c.period_pos a.f a.domain a.domain_open
      a.smooth t0 curve curve_smooth curve_in_domain level_curve s hs
  change HasDerivAt
    (fun e => arrivalTimeEquationOnJet c.speed p q
      (r + e * (-tangent.2) ^ 2) (u + e * (-tangent.2) * tangent.1)
      (v + e * tangent.1 ^ 2)) 0 0
  have hinvariant :
      (fun e => arrivalTimeEquationOnJet c.speed p q
        (r + e * (-tangent.2) ^ 2) (u + e * (-tangent.2) * tangent.1)
        (v + e * tangent.1 ^ 2)) =
      (fun _ : ℝ => arrivalTimeEquationOnJet c.speed p q r u v) := by
    funext e
    exact arrivalTimeEquationOnJet_conormal_invariant c.speed p q r u v
      tangent.1 tangent.2 htangent e
  rw [hinvariant]
  exact hasDerivAt_const 0 _

end OsherSethian1988
