import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_3
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.ODE.Gronwall

/-!
# Viscous conservation law and the printed shock expressions

This is a restricted statement formalization. The displayed curvature equations
are equation predicates, not consequences asserted about every moving curve.
The corrected `def_3` uses a smooth angle lift and left-normal motion, giving
`theta_s = g K`, `g_t = -g K F`, and `theta_t = F_s / g`.
With sufficient mixed differentiability, differentiating `K = theta_s / g`
therefore gives `K_t = (F_s / g)_s / g + K^2 F`, with both signs opposite
to the printed curvature equation.
Substituting `F = 1 - eps K` in the printed negative-sign equation gives
`eps / g * partial_s (K_s / g) + eps K^3 - K^2`; identifying its diffusion
term with `eps K_ss` requires an arclength convention absent from the supplied
general parameter setting. No such convention is silently imposed below.

There is a separate source contradiction at the shock. The printed
`S = dt/dx = (u_l-u_r)/(G(u_l)-G(u_r))` is a reciprocal slope, whereas the
characteristic velocities `G'(u_l)` and `G'(u_r)` are `dx/dt`. For example,
`G(v) = -v^2/2`, `u_l = -2`, `u_r = 0` has characteristic velocities 2 and
0 and Rankine--Hugoniot velocity 1. Translating the flux by adding `10 v`
translates these velocities to 12, 10, and 11, but the printed reciprocal
slope becomes `1/11`, which fails the printed inequalities. Thus those
inequalities with that reciprocal slope cannot generally mean that
characteristics enter the shock. The two printed expressions are recorded
separately. The authorized restricted variant also defines the geometric
criterion using Rankine--Hugoniot velocity and distinct states. It does not
assert this strict criterion for arbitrary states of a concave flux.
No viscosity-limit uniqueness or universal
nonuniqueness assertion is made: the excerpt supplies neither a solution
class and topology for that limit nor hypotheses on initial data for the
nonuniqueness claim.

The weak formulation below uses ordinary distributional test functions and
the initial boundary term. It does not impose a classical derivative on a
discontinuous solution. The rational curvature formula is used before its
pole; Lean's totalized division at the pole is not a finite solution there.
-/

namespace OsherSethian1988

open MeasureTheory

/-- The general curvature equation printed before (2.5), with derivatives
within the dependency's parameter and time domains. No derivation from
`PlanarCurveMotionEquations` or the corrected equations of `def_3` is asserted. -/
structure PrintedCurvatureEvolutionEquation (c : PlanarMovingCurveSetting) : Prop where
  flux_derivative :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      HasDerivWithinAt (fun r => c.speed (c.curvature r t))
        (derivWithin (fun r => c.speed (c.curvature r t)) (Set.Icc 0 c.period) s)
        (Set.Icc 0 c.period) s
  weighted_flux_derivative :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let q := fun r =>
        derivWithin (fun v => c.speed (c.curvature v t)) (Set.Icc 0 c.period) r /
          curveMetric c r t
      HasDerivWithinAt q (derivWithin q (Set.Icc 0 c.period) s)
        (Set.Icc 0 c.period) s
  equation :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let q := fun r =>
        derivWithin (fun v => c.speed (c.curvature v t)) (Set.Icc 0 c.period) r /
          curveMetric c r t
      HasDerivWithinAt (c.curvature s)
        (-derivWithin q (Set.Icc 0 c.period) s / curveMetric c s t -
          c.curvature s t ^ 2 * c.speed (c.curvature s t)) (Set.Ici 0) t

/-- The displayed equation (2.5) and the speed choice `F(k) = 1 - eps*k`.
This predicate records the equation in the printed `s` coordinate; it does
not assert its equivalence with the preceding metric-dependent equation.
Spatial derivatives are required when their diffusion coefficient is nonzero. -/
structure ViscousCurvatureEquation (c : PlanarMovingCurveSetting) (eps : ℝ) : Prop where
  viscosity_nonneg : 0 ≤ eps
  speed_eq : ∀ k, c.speed k = 1 - eps * k
  spatial_derivative :
    eps ≠ 0 → ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      HasDerivWithinAt (fun r => c.curvature r t)
        (derivWithin (fun r => c.curvature r t) (Set.Icc 0 c.period) s)
        (Set.Icc 0 c.period) s
  spatial_second_derivative :
    eps ≠ 0 → ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let ks := fun r => derivWithin (fun v => c.curvature v t) (Set.Icc 0 c.period) r
      HasDerivWithinAt ks (derivWithin ks (Set.Icc 0 c.period) s)
        (Set.Icc 0 c.period) s
  equation :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      let ks := fun r => derivWithin (fun v => c.curvature v t) (Set.Icc 0 c.period) r
      HasDerivWithinAt (c.curvature s)
        (eps * derivWithin ks (Set.Icc 0 c.period) s +
          eps * c.curvature s t ^ 3 - c.curvature s t ^ 2) (Set.Ici 0) t

/-- The displayed inviscid scalar curvature profile, meaningful as a solution
before the first zero of `1 + t*k0`. -/
noncomputable def inviscidCurvatureProfile (k0 t : ℝ) : ℝ := k0 / (1 + t * k0)

/-- Inventory `zero-viscosity-reduction`: extract the scalar ODE from the
conditional printed equation, without using spatial regularity. -/
lemma inviscid_curvature_hasDerivWithinAt (c : PlanarMovingCurveSetting)
    (h : ViscousCurvatureEquation c 0) (s : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (c.curvature s) (-(c.curvature s t) ^ 2) (Set.Ici 0) t := by
  simpa using h.equation s t hs ht

/-- Inventory `compact-bound`: derivative witnesses imply continuity and a
uniform bound on a finite time interval. This is an elementary ODE supplement. -/
lemma inviscid_curvature_compact_bound (k : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hk : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt k (-(k t) ^ 2) (Set.Ici 0) t) :
    ContinuousOn k (Set.Icc 0 T) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, |k t| ≤ M := by
  have hc : ContinuousOn k (Set.Icc 0 T) := fun t ht =>
    (hk t ht).continuousWithinAt.mono (fun _ hx => hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨hc, max 0 C, le_max_left _ _, ?_⟩
  intro t ht
  have hCt : |k t| ≤ C := by simpa only [Real.norm_eq_abs] using hC t ht
  exact hCt.trans (le_max_right _ _)

/-- Inventory `residual-linearization`: the residual has zero initial value
and solves a linear equation, with the right-derivative domain needed by
`ODE_solution_unique_of_mem_Icc_right`. -/
lemma inviscid_curvature_residual_linearization (k : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hk : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt k (-(k t) ^ 2) (Set.Ici 0) t) :
    let R := fun t => (1 + t * k 0) * k t - k 0
    ContinuousOn R (Set.Icc 0 T) ∧ R 0 = 0 ∧
      ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt R (-(k t) * R t) (Set.Ici t) t := by
  dsimp only
  have hc := (inviscid_curvature_compact_bound k T hT hk).1
  refine ⟨((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).mul hc).sub
    continuousOn_const, by simp, ?_⟩
  intro t ht
  have hd := (hk t ⟨ht.1, ht.2.le⟩).mono
    (show Set.Ici t ⊆ Set.Ici 0 from fun _ hx => ht.1.trans hx)
  have hp := (((hasDerivWithinAt_id t (Set.Ici t)).mul_const (k 0)).const_add 1).mul hd
  convert hp.sub_const (k 0) using 1
  dsimp
  ring

/-- Inventory `linear-Lipschitz-bound`: only the linearized vector field
needs a uniform Lipschitz constant; the nonlinear field is not assumed global
Lipschitz. -/
lemma inviscid_curvature_linear_lipschitz (k : ℝ → ℝ) (T M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc 0 T, |k t| ≤ M) :
    ∀ t ∈ Set.Ico 0 T, LipschitzWith (⟨M, hM⟩ : NNReal) (fun z : ℝ => -(k t) * z) := by
  intro t ht
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right (hbound t ⟨ht.1, ht.2.le⟩) (abs_nonneg _)

/-- The scalar ODE consequence of (2.5) with zero viscosity, before its pole.
This does not assert that the curve setting satisfies (2.5). -/
theorem inviscid_curvature_formula (c : PlanarMovingCurveSetting)
    (h : ViscousCurvatureEquation c 0) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t)
    (hbefore : 0 < 1 + t * c.curvature s 0) :
    c.curvature s t = inviscidCurvatureProfile (c.curvature s 0) t := by
  let k := c.curvature s
  have hk : ∀ u ∈ Set.Icc 0 t,
      HasDerivWithinAt k (-(k u) ^ 2) (Set.Ici 0) u := fun u hu =>
    inviscid_curvature_hasDerivWithinAt c h s hs u hu.1
  obtain ⟨_, M, hM, hbound⟩ := inviscid_curvature_compact_bound k t ht hk
  obtain ⟨hR, hR0, hRderiv⟩ := inviscid_curvature_residual_linearization k t ht hk
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun u z : ℝ => -(k u) * z) (s := fun _ => Set.univ)
    (fun u hu => (inviscid_curvature_linear_lipschitz k t M hM hbound u hu).lipschitzOnWith)
    hR hRderiv (fun _ _ => Set.mem_univ _)
    (f := fun u => (1 + u * k 0) * k u - k 0) (g := fun _ => 0)
    continuousOn_const
    (fun u _ => by simpa using (hasDerivWithinAt_const u (Set.Ici u) (0 : ℝ)))
    (fun _ _ => Set.mem_univ _) hR0
  have hzero := heq ⟨ht, le_rfl⟩
  change k t = k 0 / (1 + t * k 0)
  apply (eq_div_iff (ne_of_gt hbefore)).2
  dsimp only at hzero
  nlinarith

/-- Negative initial scalar curvature has a positive finite pole time. -/
theorem inviscid_curvature_pole_time_pos (k0 : ℝ) (hneg : k0 < 0) :
    0 < -1 / k0 := by
  exact div_pos_of_neg_of_neg (by norm_num) hneg

/-- Inventory `pole-normalization`: all denominator signs and the normalized
profile hold strictly before the pole; no value at the pole is used. -/
lemma inviscid_curvature_pole_normalization (k0 t : ℝ) (hneg : k0 < 0)
    (hbefore : t < -1 / k0) :
    0 < -1 / k0 - t ∧ 0 < 1 + t * k0 ∧
      inviscidCurvatureProfile k0 t = -1 / (-1 / k0 - t) := by
  have hd : 0 < -1 / k0 - t := sub_pos.mpr hbefore
  have hden : 0 < 1 + t * k0 := by
    have := (lt_div_iff_of_neg hneg).mp hbefore
    linarith
  refine ⟨hd, hden, ?_⟩
  unfold inviscidCurvatureProfile
  apply (div_eq_div_iff (ne_of_gt hden) (ne_of_gt hd)).2
  field_simp [ne_of_lt hneg]
  <;> ring

/-- The rational profile tends to negative infinity as time approaches its
pole from below. This explicit limit statement never evaluates at the pole. -/
theorem inviscid_curvature_profile_blowup (k0 : ℝ) (hneg : k0 < 0) :
    ∀ bound : ℝ, ∃ delta : ℝ, 0 < delta ∧
      ∀ t : ℝ, 0 ≤ t → -1 / k0 - delta < t → t < -1 / k0 →
        inviscidCurvatureProfile k0 t < bound := by
  intro bound
  have hb : 0 < |bound| + 1 := by positivity
  refine ⟨1 / (|bound| + 1), by positivity, ?_⟩
  intro t _ hnear hbefore
  obtain ⟨hd, _, hprofile⟩ := inviscid_curvature_pole_normalization k0 t hneg hbefore
  have hsmall : (-1 / k0 - t) * (|bound| + 1) < 1 :=
    (lt_div_iff₀ hb).mp (by linarith)
  rw [hprofile]
  have hstrict : -1 / (-1 / k0 - t) < -(|bound| + 1) := by
    apply (div_lt_iff₀ hd).2
    nlinarith
  have hbound : -(|bound| + 1) < bound := by
    have := neg_abs_le bound
    linarith
  exact hstrict.trans hbound

/-- Classical solutions of (2.6) on the real line for positive time, with
nonnegative viscosity and a concave flux. Derivative witnesses prevent the
totalized `deriv` operator from accepting nonexistent derivatives. At zero
viscosity the second spatial derivative is unnecessary. -/
structure ViscousScalarConservationLaw (eps : ℝ) (G : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  viscosity_nonneg : 0 ≤ eps
  flux_concave : ConcaveOn ℝ Set.univ G
  spatial_derivative :
    eps ≠ 0 → ∀ x t, 0 < t →
      HasDerivAt (fun y => u y t) (deriv (fun y => u y t) x) x
  spatial_second_derivative :
    eps ≠ 0 → ∀ x t, 0 < t →
      HasDerivAt (fun y => deriv (fun z => u z t) y)
        (deriv (fun y => deriv (fun z => u z t) y) x) x
  flux_derivative :
    ∀ x t, 0 < t →
      HasDerivAt (fun y => G (u y t)) (deriv (fun y => G (u y t)) x) x
  equation :
    ∀ x t, 0 < t →
      HasDerivAt (u x)
        (eps * deriv (fun y => deriv (fun z => u z t) y) x -
          deriv (fun y => G (u y t)) x) t

/-- Distributional solutions of the inviscid initial-value problem (2.7).
Test functions are smooth and compactly supported in space-time; restricting
the integral to positive time permits a nonzero test value at time zero.
The initial condition is encoded weakly by the boundary integral, rather than
by assigning arbitrary values on a measure-zero time slice. -/
structure WeakScalarConservationLaw (G : ℝ → ℝ) (u0 : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  flux_concave : ConcaveOn ℝ Set.univ G
  initial_locally_integrable : LocallyIntegrable u0
  solution_locally_integrable :
    LocallyIntegrableOn (fun p : ℝ × ℝ => u p.1 p.2) {p | 0 ≤ p.2}
  flux_locally_integrable :
    LocallyIntegrableOn (fun p : ℝ × ℝ => G (u p.1 p.2)) {p | 0 ≤ p.2}
  weak_equation :
    ∀ phi : TestFunction (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p : ℝ × ℝ in {p | 0 < p.2},
        (u p.1 p.2 * deriv (fun t => phi (p.1, t)) p.2 +
          G (u p.1 p.2) * deriv (fun x => phi (x, p.2)) p.1)) +
        (∫ x : ℝ, u0 x * phi (x, 0)) = 0

/-- The reciprocal jump slope printed as `dt/dx` in the supplied text.
It represents a finite reciprocal slope only when `G uLeft ≠ G uRight`.
No assertion identifying this with the shock velocity `dx/dt` is made. -/
noncomputable def printedShockReciprocalSlope (G : ℝ → ℝ) (uLeft uRight : ℝ) : ℝ :=
  (uLeft - uRight) / (G uLeft - G uRight)

/-- Only the printed pointwise inequalities, with `S` left as a parameter.
They are recorded separately from the reciprocal slope above and from the
velocity-based geometric criterion below.
The derivative witnesses give the characteristic derivatives their usual
meaning. This predicate asserts neither weak solvability nor viscosity selection. -/
structure PrintedShockInequalities (G : ℝ → ℝ) (uLeft uRight S : ℝ) : Prop where
  left_flux_derivative : HasDerivAt G (deriv G uLeft) uLeft
  right_flux_derivative : HasDerivAt G (deriv G uRight) uRight
  left_inequality : S < deriv G uLeft
  right_inequality : deriv G uRight < S

/-- Rankine--Hugoniot shock velocity `dx/dt`. Its use for a genuine jump
requires distinct states, as recorded in `GeometricShockEntropyCriterion`. -/
noncomputable def shockVelocity (G : ℝ → ℝ) (uLeft uRight : ℝ) : ℝ :=
  (G uLeft - G uRight) / (uLeft - uRight)

/-- The corrected geometric entropy criterion for a genuine shock: both
characteristic velocities point into the moving jump. This is a pointwise
criterion, not an assertion of weak solvability or viscosity-limit uniqueness. -/
structure GeometricShockEntropyCriterion (G : ℝ → ℝ) (uLeft uRight : ℝ) : Prop where
  states_ne : uLeft ≠ uRight
  left_flux_derivative : HasDerivAt G (deriv G uLeft) uLeft
  right_flux_derivative : HasDerivAt G (deriv G uRight) uRight
  left_inequality : shockVelocity G uLeft uRight < deriv G uLeft
  right_inequality : deriv G uRight < shockVelocity G uLeft uRight

end OsherSethian1988
