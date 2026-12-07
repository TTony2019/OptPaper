import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_1
import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_1

namespace BurkeQian

/-- Global linear convergence of a sequence to a limit. -/
def LinearlyConvergesTo {E : Type*} [NormedAddCommGroup E] (z : ℕ → E) (zbar : E) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖z k - zbar‖ ≤ C * q ^ k

/-- Pointwise contraction for an exact, unpreconditioned proximal step.
This item-local estimate is to be derived from graph strong monotonicity;
it is not an invocation of the cited convergence theorem. -/
lemma external_exact_step_contraction {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (kappa c : ℝ) (z zbar d : EuclideanSpace ℝ (Fin N))
    (hc : 1 ≤ c) (hzbar : 0 ∈ T zbar)
    (hd : d ∈ proximalResidual T c z)
    (hstrong : IsStronglyMonotoneSetValued T kappa) :
    ‖z + d - zbar‖ ≤ (1 / (1 + kappa)) * ‖z - zbar‖ := by
  rcases hd with ⟨p, u, hu, hzu, hdz⟩
  have hkpos : 0 < kappa := hstrong.1
  have hden : 0 < 1 + kappa := by linarith
  have hq : 0 ≤ (1 / (1 + kappa) : ℝ) := by positivity
  have hendpoint : z + d = p := by rw [hdz]; abel
  rw [hendpoint]
  by_cases hp : p = zbar
  · simpa [hp] using mul_nonneg hq (norm_nonneg (z - zbar))
  have hppos : 0 < ‖p - zbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hinner : kappa * ‖p - zbar‖ ^ 2 ≤ inner ℝ (p - zbar) u := by
    simpa using hstrong.2 p zbar u 0 hu hzbar
  have hvec : z - zbar = (p - zbar) + c • u := by rw [hzu]; abel
  have hcoeff : kappa ≤ c * kappa := by nlinarith
  have hlower : (1 + kappa) * ‖p - zbar‖ ^ 2 ≤
      inner ℝ (p - zbar) (z - zbar) := by
    rw [hvec, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right]
    have hscaled := mul_le_mul_of_nonneg_left hinner (show 0 ≤ c by linarith)
    have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖p - zbar‖)
    nlinarith only [hscaled, hcoeff']
  have hupper : inner ℝ (p - zbar) (z - zbar) ≤ ‖p - zbar‖ * ‖z - zbar‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hlinear : (1 + kappa) * ‖p - zbar‖ ≤ ‖z - zbar‖ := by
    nlinarith only [hlower, hupper, hppos]
  calc
    ‖p - zbar‖ ≤ ‖z - zbar‖ / (1 + kappa) :=
      (le_div_iff₀ hden).2 (by nlinarith only [hlinear])
    _ = (1 / (1 + kappa)) * ‖z - zbar‖ := by ring

/-- Propagate a one-step norm estimate to an all-index geometric bound. -/
lemma external_geometric_iteration {E : Type*} [NormedAddCommGroup E]
    (z : ℕ → E) (zbar : E) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ k, ‖z (k + 1) - zbar‖ ≤ q * ‖z k - zbar‖) :
    ∀ k, ‖z k - zbar‖ ≤ ‖z 0 - zbar‖ * q ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖z (k + 1) - zbar‖ ≤ q * ‖z k - zbar‖ := hstep k
      _ ≤ q * (‖z 0 - zbar‖ * q ^ k) := mul_le_mul_of_nonneg_left ih hq
      _ = ‖z 0 - zbar‖ * q ^ (k + 1) := by rw [pow_succ]; ring

/-- Restricted variant of the cited global linear convergence claim:
exact proximal iterates with identity metrics for a strongly monotone operator.
The solution and inverse differentiability hypotheses are retained; the latter
is not needed for this elementary contraction route. This does not assert the
full inexact variable-metric Theorem 19. See the round-8 revision draft. -/
theorem external_global_linear_convergence {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (alg : VariableMetricProximalPoint T)
    (zbar : EuclideanSpace ℝ (Fin N))
    (J : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hzero : T.zeros = {zbar}) (hsmooth : SetValuedDifferentiableAt T.inverse 0 zbar J)
    (kappa : ℝ) (hstrong : IsStronglyMonotoneSetValued T kappa)
    (hexact : ∀ k, alg.w k = alg.d k)
    (hidentity : ∀ k, alg.H k = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    0 < (1 / (1 + kappa) : ℝ) ∧ (1 / (1 + kappa) : ℝ) < 1 ∧
      (∀ k, ‖alg.z k - zbar‖ ≤ ‖alg.z 0 - zbar‖ * (1 / (1 + kappa)) ^ k) ∧
      LinearlyConvergesTo alg.z zbar := by
  have hkpos : 0 < kappa := hstrong.1
  have hden : 0 < 1 + kappa := by linarith
  have hqpos : 0 < (1 / (1 + kappa) : ℝ) := by positivity
  have hqlt : (1 / (1 + kappa) : ℝ) < 1 :=
    (div_lt_iff₀ hden).2 (by linarith)
  have hzbar : 0 ∈ T zbar := by
    have : zbar ∈ T.zeros := by rw [hzero]; simp
    exact this
  have hstep : ∀ k, ‖alg.z (k + 1) - zbar‖ ≤
      (1 / (1 + kappa)) * ‖alg.z k - zbar‖ := by
    intro k
    rw [alg.step k, hidentity k, ContinuousLinearMap.id_apply, hexact k]
    exact external_exact_step_contraction T kappa (alg.c k) (alg.z k) zbar
      (alg.d k) (alg.c_ge_one k) hzbar (alg.isResidual k) hstrong
  have hrate := external_geometric_iteration alg.z zbar (1 / (1 + kappa))
    hqpos.le hstep
  exact ⟨hqpos, hqlt, hrate, 1 / (1 + kappa), hqpos.le, hqlt,
    ‖alg.z 0 - zbar‖, norm_nonneg _, hrate⟩

end BurkeQian
