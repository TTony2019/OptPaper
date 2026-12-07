import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_2

/-!
# Proposition 2.1: the arrival-time equation

Authorized restricted variant: use the centered local arrival charts of
`def_2`, assume globally C² Cartesian motion and strictly negative speed along
the inherited left unit normal, and evaluate inside the chart rectangle.
These restrictions are recorded in the round's statement-revision draft.
The auxiliary component-motion predicate of `def_1` is not assumed: its literal
equations have a different normalization and normal convention.

The proof route reuses `arrival_chart_derivative`,
`arrival_inverse_differentiation`, `arrival_cartesian_hessian_bridge`,
`Real.sq_sqrt`, and `curvature_eq_arrivalTimeCurvature`. Only the two scalar
cancellation statements below need new item-local declarations.
-/

namespace OsherSethian1988

/-- Prerequisite `unit-normal-algebra`: Euclidean tangent-length
normalization gives a unit normal, using coordinate squares rather than the
product norm on `ℝ × ℝ`. -/
private lemma arrival_unit_normal_algebra (v n : ℝ × ℝ) (q : ℝ)
    (hq : 0 < q) (hqs : q ^ 2 = v.1 ^ 2 + v.2 ^ 2)
    (hn : n = q⁻¹ • (-v.2, v.1)) :
    n.1 ^ 2 + n.2 ^ 2 = 1 := by
  rw [hn]
  change (q⁻¹ * -v.2) ^ 2 + (q⁻¹ * v.1) ^ 2 = 1
  calc
    _ = q⁻¹ ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
    _ = 1 := by rw [← hqs]; field_simp

/-- Prerequisite `reciprocal-speed-algebra`: cancel a nonzero scalar speed
against the squared coordinates of the inverse gradient. -/
private lemma arrival_reciprocal_speed_algebra (F : ℝ) (g n : ℝ × ℝ)
    (hF : F ≠ 0) (hg : g = F⁻¹ • n) (hn : n.1 ^ 2 + n.2 ^ 2 = 1) :
    F ^ 2 * (g.1 ^ 2 + g.2 ^ 2) = 1 := by
  rw [hg]
  change F ^ 2 * ((F⁻¹ * n.1) ^ 2 + (F⁻¹ * n.2) ^ 2) = 1
  calc
    _ = F ^ 2 * F⁻¹ ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by ring
    _ = 1 := by rw [hn]; field_simp

/-- Restricted Proposition 2.1, equation (2.2), inside every centered local
arrival chart, including time zero. The speed is evaluated at the Cartesian
curvature expression of `def_2`; the partials are canonical derivatives of
coordinate sections. -/
theorem arrivalTime_satisfies_pde (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (outward : ∀ s t, s ∈ Set.Ioo 0 c.period → 0 ≤ t →
      c.speed (c.curvature s t) < 0)
    (s₀ : ℝ) (a : LocalArrivalTime c s₀) (s t : ℝ)
    (hs : s ∈ Set.Ioo (s₀ - a.parameterRadius) (s₀ + a.parameterRadius))
    (ht : t ∈ Set.Ico 0 a.timeRadius) :
    c.speed (arrivalTimeCurvature a.f (movingCurveCartesian c (s, t))) ^ 2 *
      ((deriv (fun x => a.f (x, (movingCurveCartesian c (s, t)).2))
          (movingCurveCartesian c (s, t)).1) ^ 2 +
        (deriv (fun y => a.f ((movingCurveCartesian c (s, t)).1, y))
          (movingCurveCartesian c (s, t)).2) ^ 2) = 1 := by
  let p := movingCurveCartesian c (s, t)
  let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
  let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
  let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  let F := c.speed (c.curvature s t)
  obtain ⟨_, _, hq, hn, _⟩ :=
    arrival_chart_derivative c smooth outward s t (a.parameter_mem hs) ht.1
  have hunit : n.1 ^ 2 + n.2 ^ 2 = 1 :=
    arrival_unit_normal_algebra v n q hq
      (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))) hn
  have hgrad := (arrival_inverse_differentiation c smooth outward s₀ a s t hs ht).2.2.1
  have hbridge := (arrival_cartesian_hessian_bridge a.f a.domain a.domain_open
    a.smooth p (a.swept_mem s t hs ht)).1
  have hx := hbridge (1, 0)
  have hy := hbridge (0, 1)
  simp only [mul_one, mul_zero, add_zero, zero_add] at hx hy
  have hcancel := arrival_reciprocal_speed_algebra F
    (fderiv ℝ a.f p (1, 0), fderiv ℝ a.f p (0, 1)) n
    (ne_of_lt (outward s t (a.parameter_mem hs) ht.1)) hgrad hunit
  change c.speed (arrivalTimeCurvature a.f p) ^ 2 *
    ((deriv (fun x => a.f (x, p.2)) p.1) ^ 2 +
      (deriv (fun y => a.f (p.1, y)) p.2) ^ 2) = 1
  rw [← curvature_eq_arrivalTimeCurvature c smooth outward s₀ a s t hs ht]
  simpa only [F, hx, hy] using hcancel

end OsherSethian1988
