import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_3
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_4

/-!
# Instability of marker particles: restricted affine-candidate statement

The explicit pair in (A-5) is recorded below, using the initial metric and
principal angle already defined in `def_3`. The two time-derivative facts are
separate obligations. This is a candidate pair, not an assertion that the
geometric metric and angle of every moving curve equal it. In particular,
its first component can become negative, whereas `curveMetric` cannot.

Statement-check blockers in the supplied item:

* (A-1) is printed as `psi_t = H(psi_x) = 0`. The characteristic equations
  in (A-2) instead correspond to `psi_t + H(psi_x) = 0`. Choosing that sign
  and replacing the printed equation requires attributed clarification.
  The initial-data expression also uses `+` without an equality.
* (A-3) prints `g_t = -(cos(theta))^(-3) H''(tan(theta)) / theta_s`.
  Substituting its stated constant-speed identity
  `H''(tan(theta)) = -(cos(theta))^(-3)` yields
  `(cos(theta))^(-6) / theta_s`, not `theta_s`.
* The matrix in (A-4) is `[[1,0],[0,0]]`, so it states `g_t = g_s` and
  `theta_t = 0`. In contrast (A-5) has `g_t = theta_0'` and
  `g_s = g_0' + t theta_0''`, which generally differ. Thus (A-5) cannot
  be asserted to solve the printed (A-4). No alternative matrix is imposed.
* The principal-angle and normal-velocity conflicts documented in `def_3`
  remain unresolved. Smoothness of the curve alone does not supply a smooth
  principal angle. The derivative witness below is local and explicit.
* No function space, norm, or definition of well-posedness is supplied for
  the qualitative ill-posedness claim. The proof's numerical example also
  supplies no marker update rule with which to state a numerical blow-up
  theorem.

The authorized restricted variant concerns only the explicit candidate:
a negative initial principal-angle slope makes its first component vanish
at a positive time and become negative afterward. At that time it differs
from the regular geometric metric. The declarations below establish these
candidate consequences only, without asserting the characteristic derivation,
the claimed reduction, a solution of (A-4), or numerical instability.
-/

namespace OsherSethian1988

/-- The explicit pair `(g_0(s) + t theta_0'(s), theta_0(s))` printed in
(A-5), with the dependency's spatial derivative convention on `[0,S]`.
Its interpretation as a metric profile requires a genuine spatial angle
derivative and is restricted to times before loss of regularity. -/
noncomputable def markerParticleCandidate (c : PlanarMovingCurveSetting)
    (s t : ℝ) : ℝ × ℝ :=
  (curveMetric c s 0 +
    t * derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s,
   curveAngle c s 0)

/-- The metric component of (A-5) has the prescribed initial value. -/
theorem marker_candidate_metric_initial (c : PlanarMovingCurveSetting)
    (s : ℝ) (hs : s ∈ Set.Icc 0 c.period) :
    (markerParticleCandidate c s 0).1 = curveMetric c s 0 := by
  simp [markerParticleCandidate]

/-- The angle component of (A-5) has the prescribed initial value. -/
theorem marker_candidate_angle_initial (c : PlanarMovingCurveSetting)
    (s : ℝ) (hs : s ∈ Set.Icc 0 c.period) :
    (markerParticleCandidate c s 0).2 = curveAngle c s 0 := by
  rfl

/-- The angle in the explicit candidate is stationary in time. This does
not identify it with the evolving curve's principal angle. -/
theorem marker_candidate_angle_time_derivative (c : PlanarMovingCurveSetting)
    (s t : ℝ) (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => (markerParticleCandidate c s u).2)
      0 (Set.Ici 0) t := by
  exact (hasDerivAt_const t (curveAngle c s 0)).hasDerivWithinAt

/-- The metric component of the explicit candidate has time derivative
`theta_0'(s)`. The witness ensures that the spatial derivative is genuine;
this is not the `g_t = g_s` equation printed in (A-4). -/
theorem marker_candidate_metric_time_derivative (c : PlanarMovingCurveSetting)
    (s t : ℝ) (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t)
    (hangle : HasDerivWithinAt (fun r => curveAngle c r 0)
      (derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s)
      (Set.Icc 0 c.period) s) :
    HasDerivWithinAt (fun u => (markerParticleCandidate c s u).1)
      (derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s)
      (Set.Ici 0) t := by
  simpa only [markerParticleCandidate, one_mul] using
    (((hasDerivAt_id t).mul_const
      (derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s)).const_add
      (curveMetric c s 0)).hasDerivWithinAt (s := Set.Ici 0)

/-- Inventory `affine-factorization`: the elementary identity underlying
the sign change of the explicit affine profile. -/
lemma marker_affine_factorization (m a t : ℝ) (ha : a ≠ 0) :
    m + t * a = a * (t - (-m / a)) := by
  field_simp [ha]
  ring

/-- Restricted variant of the collapse argument for (A-5). This is a
statement about the candidate alone: no characteristic intersection,
geometric evolution law, or discrete numerical update is asserted.
The spatial witness retains the interpretation of the principal-angle slope.
Regularity of the inherited setting keeps the actual metric positive at
the candidate's zero time. -/
theorem marker_candidate_finite_time_collapse (c : PlanarMovingCurveSetting)
    (s : ℝ) (hs : s ∈ Set.Icc 0 c.period)
    (hangle : HasDerivWithinAt (fun r => curveAngle c r 0)
      (derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s)
      (Set.Icc 0 c.period) s)
    (hneg : derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s < 0) :
    let m := curveMetric c s 0
    let a := derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s
    let T := -m / a
    0 < T ∧
      (∀ t : ℝ, 0 ≤ t → t < T → 0 < (markerParticleCandidate c s t).1) ∧
      (markerParticleCandidate c s T).1 = 0 ∧
      (∀ t : ℝ, T < t → (markerParticleCandidate c s t).1 < 0) ∧
      (markerParticleCandidate c s T).1 ≠ curveMetric c s T := by
  let m := curveMetric c s 0
  let a := derivWithin (fun r => curveAngle c r 0) (Set.Icc 0 c.period) s
  let T := -m / a
  change 0 < T ∧
    (∀ t : ℝ, 0 ≤ t → t < T → 0 < (markerParticleCandidate c s t).1) ∧
    (markerParticleCandidate c s T).1 = 0 ∧
    (∀ t : ℝ, T < t → (markerParticleCandidate c s t).1 < 0) ∧
    (markerParticleCandidate c s T).1 ≠ curveMetric c s T
  have hm : 0 < m := (curve_metric_frame c s 0 hs (le_refl 0)).2.2.2.1
  have ha : a < 0 := hneg
  have ha0 : a ≠ 0 := ne_of_lt ha
  have hT : 0 < T := div_pos_of_neg_of_neg (neg_neg_of_pos hm) ha
  have hf (t : ℝ) : (markerParticleCandidate c s t).1 = a * (t - T) :=
    marker_affine_factorization m a t ha0
  have hz : (markerParticleCandidate c s T).1 = 0 := by
    rw [hf, sub_self, mul_zero]
  refine ⟨hT, ?_, hz, ?_, ?_⟩
  · intro t _ ht
    rw [hf]
    exact mul_pos_of_neg_of_neg ha (sub_neg.mpr ht)
  · intro t ht
    rw [hf]
    exact mul_neg_of_neg_of_pos ha (sub_pos.mpr ht)
  · rw [hz]
    exact ne_of_lt ((curve_metric_frame c s T hs hT.le).2.2.2.1)

end OsherSethian1988
