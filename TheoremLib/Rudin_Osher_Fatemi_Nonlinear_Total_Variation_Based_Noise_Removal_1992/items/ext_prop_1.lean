import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.algo_1
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

/-- The magnitude of the spatial image gradient. -/
noncomputable def imageSpatialGradientMagnitude
    (v : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let g := imageSpatialGradient v p
  Real.sqrt (g.1 ^ 2 + g.2 ^ 2)

/-- The signed curvature of a regular level curve, with the convention induced
by the normalized spatial gradient. -/
noncomputable def imageLevelCurveCurvature
    (v : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  imageDivergence (normalizedImageSpatialGradient v) p

/-- The variant of (2.5a) used for smoothing and edge detection in reference
[8]: `Λ = 0` and the right-hand side is multiplied by `|∇u|`.
With the normal-velocity convention below, its regular level curves have
speed `κ`; the unweighted equation instead gives `κ / |∇u|`. -/
def GradientWeightedLambdaZeroEvolution
    (Omega : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ p : ℝ × ℝ, p ∈ Omega →
    HasDerivAt (fun s : ℝ => u s p.1 p.2)
      (imageSpatialGradientMagnitude (u t) p *
        imageLevelCurveCurvature (u t) p) t

/-- A differentiable trajectory on a regular level curve near time `t`.
The image is differentiable jointly in space and time and is `C²` in space
near the point, making the classical level-curve curvature meaningful.
The local level identity is a geometric hypothesis; its differentiated
chain-rule identity is a proof obligation, not an assumed field. -/
structure IsRegularLevelCurveTrajectoryAt
    (Omega : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (X : ℝ → ℝ × ℝ) (t : ℝ) (velocity : ℝ × ℝ)
    (timeDerivative : ℝ) : Prop where
  point_mem : X t ∈ Omega
  level_near : Filter.EventuallyEq (nhds t)
    (fun s : ℝ => u s (X s).1 (X s).2) (fun _ => c)
  gradient_ne_zero : imageSpatialGradientMagnitude (u t) (X t) ≠ 0
  spatial_smooth : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u t p.1 p.2) (X t)
  spacetime_differentiable :
    DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2.1 q.2.2) (t, X t)
  time_derivative :
    HasDerivAt (fun s : ℝ => u s (X t).1 (X t).2) timeDerivative t
  velocity_x : HasDerivAt (fun s : ℝ => (X s).1) velocity.1 t
  velocity_y : HasDerivAt (fun s : ℝ => (X s).2) velocity.2 t

/-- Signed velocity in the level-set normal direction.  The minus sign chooses
the orientation for which the paper states the velocity as `κ / |∇u|`. -/
noncomputable def levelCurveNormalVelocity
    (u : ℝ → ℝ → ℝ → ℝ) (X : ℝ → ℝ × ℝ)
    (t : ℝ) (velocity : ℝ × ℝ) : ℝ :=
  -1 *
    (velocity.1 * (normalizedImageSpatialGradient (u t) (X t)).1 +
      velocity.2 * (normalizedImageSpatialGradient (u t) (X t)).2)

/-- Every regular level curve of `u` has signed normal velocity equal to its
curvature divided by the magnitude of the spatial gradient.  Tangential
velocity only changes the parametrization and is therefore not constrained. -/
def EveryRegularLevelCurveMovesByCurvature
    (Omega : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (X : ℝ → ℝ × ℝ) (t : ℝ) (velocity : ℝ × ℝ)
      (timeDerivative : ℝ),
    0 < t →
    IsRegularLevelCurveTrajectoryAt Omega u c X t velocity timeDerivative →
      levelCurveNormalVelocity u X t velocity =
        imageLevelCurveCurvature (u t) (X t) /
          imageSpatialGradientMagnitude (u t) (X t)

/-- The joint differential evaluated on a spacetime direction is the sum of
the time and spatial coordinate derivatives.  This helper uses no evolution
equation or level-curve hypothesis. -/
lemma imageSpacetimeDifferential_apply
    (u : ℝ → ℝ → ℝ → ℝ) (t timeDerivative : ℝ) (p : ℝ × ℝ)
    (L : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ)
    (hDifferential :
      HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2.1 q.2.2) L (t, p))
    (hTime : HasDerivAt (fun s : ℝ => u s p.1 p.2) timeDerivative t)
    (a b e : ℝ) :
    L (a, (b, e)) = a * timeDerivative +
      b * (imageSpatialGradient (u t) p).1 +
      e * (imageSpatialGradient (u t) p).2 := by
  have hTimeLine : HasDerivAt (fun s : ℝ => (s, p)) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  have ht : L (1, (0, 0)) = timeDerivative :=
    (hDifferential.comp_hasDerivAt t (f := fun s : ℝ => (s, p)) hTimeLine).unique hTime
  have hXLine : HasDerivAt (fun s : ℝ => (t, (s, p.2))) (0, (1, 0)) p.1 :=
    (hasDerivAt_const p.1 t).prodMk
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hX : HasDerivAt (fun s : ℝ => u t s p.2) (L (0, (1, 0))) p.1 :=
    hDifferential.comp_hasDerivAt p.1 (f := fun s : ℝ => (t, (s, p.2))) hXLine
  have hx : L (0, (1, 0)) = (imageSpatialGradient (u t) p).1 := hX.deriv.symm
  have hYLine : HasDerivAt (fun s : ℝ => (t, (p.1, s))) (0, (0, 1)) p.2 :=
    (hasDerivAt_const p.2 t).prodMk
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hY : HasDerivAt (fun s : ℝ => u t p.1 s) (L (0, (0, 1))) p.2 :=
    hDifferential.comp_hasDerivAt p.2 (f := fun s : ℝ => (t, (p.1, s))) hYLine
  have hy : L (0, (0, 1)) = (imageSpatialGradient (u t) p).2 := hY.deriv.symm
  calc
    L (a, (b, e)) =
        L (a • (1, (0, 0)) + b • (0, (1, 0)) + e • (0, (0, 1))) := by
      congr 1
      ext <;> simp
    _ = _ := by
      rw [map_add, map_add, L.map_smul, L.map_smul, L.map_smul, ht, hx, hy]
      rfl

/-- Differentiating the local constant-level identity gives the transport
identity, independently of the PDE governing the image. -/
lemma regularLevelCurve_transport_identity
    (Omega : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (X : ℝ → ℝ × ℝ) (t : ℝ) (velocity : ℝ × ℝ)
    (timeDerivative : ℝ)
    (hTrajectory :
      IsRegularLevelCurveTrajectoryAt Omega u c X t velocity timeDerivative) :
    timeDerivative + (imageSpatialGradient (u t) (X t)).1 * velocity.1 +
      (imageSpatialGradient (u t) (X t)).2 * velocity.2 = 0 := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q => u q.1 q.2.1 q.2.2
  let L := fderiv ℝ F (t, X t)
  have hDifferential : HasFDerivAt F L (t, X t) :=
    hTrajectory.spacetime_differentiable.hasFDerivAt
  have hPath : HasDerivAt (fun s : ℝ => (s, X s)) (1, velocity) t :=
    (hasDerivAt_id t).prodMk (hTrajectory.velocity_x.prodMk hTrajectory.velocity_y)
  have hAlong : HasDerivAt (fun s : ℝ => u s (X s).1 (X s).2) (L (1, velocity)) t :=
    hDifferential.comp_hasDerivAt t (f := fun s : ℝ => (s, X s)) hPath
  have hConstant : HasDerivAt (fun s : ℝ => u s (X s).1 (X s).2) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq hTrajectory.level_near
  have hZero : L (1, velocity) = 0 := hAlong.unique hConstant
  rw [imageSpacetimeDifferential_apply u t timeDerivative (X t) L
    hDifferential hTrajectory.time_derivative 1 velocity.1 velocity.2] at hZero
  simpa [mul_comm] using hZero

/-- At a regular point, the transport identity converts to the chosen signed
normal velocity by dividing by the spatial gradient magnitude. -/
lemma levelCurveNormalVelocity_eq_timeDerivative_div
    (u : ℝ → ℝ → ℝ → ℝ) (X : ℝ → ℝ × ℝ)
    (t : ℝ) (velocity : ℝ × ℝ) (timeDerivative : ℝ)
    (hTransport :
      timeDerivative + (imageSpatialGradient (u t) (X t)).1 * velocity.1 +
        (imageSpatialGradient (u t) (X t)).2 * velocity.2 = 0)
    (hGradient : imageSpatialGradientMagnitude (u t) (X t) ≠ 0) :
    levelCurveNormalVelocity u X t velocity =
      timeDerivative / imageSpatialGradientMagnitude (u t) (X t) := by
  have hTime : timeDerivative =
      -((imageSpatialGradient (u t) (X t)).1 * velocity.1 +
        (imageSpatialGradient (u t) (X t)).2 * velocity.2) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hTransport)
  unfold levelCurveNormalVelocity normalizedImageSpatialGradient imageSpatialGradientMagnitude
  dsimp only
  rw [hTime]
  simp only [neg_one_mul, ← mul_div_assoc, ← add_div, neg_div, mul_comm]

/- Source correspondence and statement correction (round 12).
The abstract (printed p.259) assigns speed `kappa / |∇u|` to the TV method,
and (2.5a) (printed p.261) with `Lambda = 0` is the unweighted equation
`u_t = div(∇u / |∇u|)`.  Accordingly, the theorem below reads the ambiguous
words "this equation" in the subsequent discussion as referring back to
unweighted (2.5a).  This is a disambiguation supported by the supplied abstract
and equation context, not an author-issued correction of the paper.

Writing `g = |∇u|` and `kappa = div(∇u / |∇u|)`, the local level identity
`u(t, X(t)) = c` yields `u_t + ∇u · X' = 0`.  The chosen signed velocity is
`V = -X' · (∇u / g)`, so `V = u_t / g`.  Thus unweighted (2.5a) gives the
stated speed `kappa / g`.  This also agrees with the level-set relation
between time derivative and normal speed in Osher--Sethian, Section II,
(2.11)--(2.13), after fixing the normal and curvature sign conventions.

The theorem assumes the actual pointwise unweighted equation, using the same
`HasDerivAt` and divergence expressions as the `evolution_equation` field of
`ParabolicGradientDescentDenoisingEvolution` with `Lambda = 0`.
It does not require the full algorithm structure, whose
large-time convergence field is unrelated to this local geometric law.
The regular-level differentiability conditions are retained in
`IsRegularLevelCurveTrajectoryAt`; the differentiated identity is not assumed.

The separately attributed gradient-weighted equation `u_t = g * kappa` is
preserved in `GradientWeightedLambdaZeroEvolution`.  Its compatible speed is
`V = kappa`, so it is not the premise of the divided-speed theorem below.
Its use for smoothing and edge detection in reference [8] is bibliographic
context, recorded beside its definition rather than asserted as a theorem.

The final sentence motivates the constraints in `totalVariationConstraintSet`:
preservation of the image integral and discrepancy integral equal to `sigma²`,
with `sigma > 0`.  The supplied source does not define distortion or a precise
criterion for a nontrivial steady state, or give hypotheses ensuring that the
constraints exclude constants and a nonconstant steady state exists.  Thus a
mathematical necessity or existence theorem for those outcomes remains
unspecified.  No arbitrary outcome propositions or universal equality of
admissibility sets are asserted here.
-/

/-- Mean-curvature interpretation of unweighted (2.5a) with `Λ = 0`:
every regular level trajectory has signed normal speed `κ / |∇u|`.
This uses the qualified source interpretation recorded above.  The white-noise
assumption is retained as the Section 2 context. -/
theorem meanCurvatureInterpretationOfEvolution
    (Omega : Set (ℝ × ℝ))
    (u0 : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ)
    (sigma : ℝ)
    (uClean noise : ℝ → ℝ → ℝ)
    (hNoise : WhiteNoiseStatistics Omega u0 uClean noise sigma)
    (hEvolution : ∀ t : ℝ, 0 < t → ∀ p : ℝ × ℝ, p ∈ Omega →
      HasDerivAt (fun s : ℝ => u s p.1 p.2)
        (imageDivergence (normalizedImageSpatialGradient (u t)) p) t) :
    EveryRegularLevelCurveMovesByCurvature Omega u := by
  intro c X t velocity timeDerivative ht hTrajectory
  have hTime : timeDerivative = imageLevelCurveCurvature (u t) (X t) :=
    hTrajectory.time_derivative.unique (hEvolution t ht (X t) hTrajectory.point_mem)
  calc
    levelCurveNormalVelocity u X t velocity =
        timeDerivative / imageSpatialGradientMagnitude (u t) (X t) :=
      levelCurveNormalVelocity_eq_timeDerivative_div u X t velocity timeDerivative
        (regularLevelCurve_transport_identity Omega u c X t velocity timeDerivative hTrajectory)
        hTrajectory.gradient_ne_zero
    _ = imageLevelCurveCurvature (u t) (X t) /
        imageSpatialGradientMagnitude (u t) (X t) := by rw [hTime]

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
