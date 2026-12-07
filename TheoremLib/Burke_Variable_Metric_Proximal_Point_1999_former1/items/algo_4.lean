import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_2

namespace BurkeQian

open scoped InnerProductSpace

/-- A finite objective-gap interpretation of `≈ arg min`; no tolerance schedule
is prescribed. Feasibility is required separately for the primal outputs. -/
def IsApproxArgmin {X : Type*} (phi : X → EReal) (w : X) (tol : ℝ) : Prop :=
  0 ≤ tol ∧ ∀ v, phi w ≤ phi v + (tol : EReal)

/-- Equation (16), the proximal primal subproblem objective. -/
noncomputable def primalSubproblem {n : ℕ} (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (x w : Fin n → ℝ) (c : ℝ) : EReal :=
  by
    classical
    exact if x + w ∈ C then ↑((f0 (x + w) + dotProduct w w / (2 * c) : ℝ)) else ⊤

/-- The constrained objective's canonical convex subdifferential, restricted to
its finite domain. Coordinates are transported from Euclidean space; the norm
and inner product used by the proximal run remain Euclidean. -/
noncomputable def constrainedPrimalOperator {n : ℕ}
    (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun p => {v | (fun i => p i) ∈ C ∧
    v ∈ ERealFunction.subdifferential
      (fun q : EuclideanSpace ℝ (Fin n) =>
        (f0 (fun i => q i) : EReal) +
          indicatorFunction C (fun i => q i)) p}

/-- The finite domain of (16) is exactly the feasible set of displacements. -/
lemma primalSubproblem_lt_top_iff {n : ℕ} (C : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (x u : Fin n → ℝ) (c : ℝ) :
    primalSubproblem C f0 x u c < ⊤ ↔ x + u ∈ C := by
  classical
  unfold primalSubproblem
  by_cases h : x + u ∈ C
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => EReal.coe_lt_top _⟩
  · simp [h]

private lemma mem_constrainedPrimalOperator_iff {n : ℕ}
    (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (p v : EuclideanSpace ℝ (Fin n)) :
    v ∈ constrainedPrimalOperator C f0 p ↔
      (fun i => p i) ∈ C ∧ ∀ y : EuclideanSpace ℝ (Fin n),
        (fun i => y i) ∈ C →
        inner ℝ (y - p) v + f0 (fun i => p i) ≤ f0 (fun i => y i) := by
  classical
  constructor
  · rintro ⟨hp, hv⟩
    refine ⟨hp, fun y hy => ?_⟩
    have h := hv y
    change (inner ℝ (y - p) v : EReal) +
      ((f0 (fun i => p i) : EReal) + indicatorFunction C (fun i => p i)) ≤
      (f0 (fun i => y i) : EReal) + indicatorFunction C (fun i => y i) at h
    simp only [indicatorFunction, if_pos hp, if_pos hy, add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  · rintro ⟨hp, hv⟩
    refine ⟨hp, fun y => ?_⟩
    change (inner ℝ (y - p) v : EReal) +
      ((f0 (fun i => p i) : EReal) + indicatorFunction C (fun i => p i)) ≤
      (f0 (fun i => y i) : EReal) + indicatorFunction C (fun i => y i)
    by_cases hy : (fun i => y i) ∈ C
    · simp only [indicatorFunction, if_pos hp, if_pos hy, add_zero,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hv y hy
    · simp [indicatorFunction, hy]

/-- Exact residuals for the same constrained objective minimize (16), with the
usual quadratic lower bound. No existence of a residual is asserted. -/
lemma residual_minimizes_primal {n : ℕ} (C : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (x r : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hc : 1 ≤ c)
    (hr : r ∈ proximalResidual (constrainedPrimalOperator C f0) c x) :
    (fun i => (x + r) i) ∈ C ∧
    (∀ u : EuclideanSpace ℝ (Fin n), (fun i => (x + u) i) ∈ C →
      f0 (fun i => (x + r) i) + ‖r‖ ^ 2 / (2 * c) + ‖u - r‖ ^ 2 / (2 * c) ≤
        f0 (fun i => (x + u) i) + ‖u‖ ^ 2 / (2 * c)) ∧
    (∀ u : Fin n → ℝ,
      primalSubproblem C f0 (fun i => x i) (fun i => r i) c ≤
        primalSubproblem C f0 (fun i => x i) u c) := by
  rcases hr with ⟨p, v, hv, hx, hr⟩
  obtain ⟨hp, hv⟩ := (mem_constrainedPrimalOperator_iff C f0 p v).mp hv
  have hpr : x + r = p := by rw [hr]; abel
  have hrv : r = -(c • v) := by rw [hr, hx]; abel
  have hcpos : 0 < c := by linarith
  have hbound : ∀ u : EuclideanSpace ℝ (Fin n), (fun i => (x + u) i) ∈ C →
      f0 (fun i => (x + r) i) + ‖r‖ ^ 2 / (2 * c) + ‖u - r‖ ^ 2 / (2 * c) ≤
        f0 (fun i => (x + u) i) + ‖u‖ ^ 2 / (2 * c) := by
    intro u hu
    have h := hv (x + u) hu
    have hdiff : x + u - p = u - r := by rw [← hpr]; abel
    rw [hdiff, ← hpr] at h
    have hip : inner ℝ (u - r) r = -c * inner ℝ (u - r) v := by
      rw [hrv, inner_neg_right, inner_smul_right]; ring
    have hs := norm_sub_sq_real u r
    have hi : inner ℝ (u - r) r = inner ℝ u r - ‖r‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hm := mul_le_mul_of_nonneg_left h hcpos.le
    apply (le_of_sub_nonneg ?_)
    field_simp
    nlinarith
  refine ⟨by simpa [hpr] using hp, hbound, ?_⟩
  intro u
  classical
  by_cases hu : (fun i => x i) + u ∈ C
  · let ue : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have he := hbound ue (by simpa [ue] using hu)
    have hn : 0 ≤ ‖ue - r‖ ^ 2 / (2 * c) := by positivity
    have hle : f0 (fun i => (x + r) i) + ‖r‖ ^ 2 / (2 * c) ≤
        f0 (fun i => (x + ue) i) + ‖ue‖ ^ 2 / (2 * c) := by linarith
    have hnr : dotProduct (fun i => r i) (fun i => r i) = ‖r‖ ^ 2 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        (real_inner_self_eq_norm_sq r)
    have hnu : dotProduct u u = ‖ue‖ ^ 2 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        (real_inner_self_eq_norm_sq ue)
    have hfeas : (fun i => x i) + (fun i => r i) ∈ C := by
      simpa using (show (fun i => (x + r) i) ∈ C from hpr ▸ hp)
    simpa [primalSubproblem, hu, hfeas, hnr, hnu, ue] using
      (EReal.coe_le_coe_iff.mpr hle)
  · simp [primalSubproblem, hu]

/-- The solution required by the BFGS run is a minimizer of this same primal
objective on its feasible set. -/
lemma solution_minimizes_primal {n : ℕ} (C : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    0 ∈ constrainedPrimalOperator C f0 p ↔
      (fun i => p i) ∈ C ∧ ∀ y ∈ C, f0 (fun i => p i) ≤ f0 y := by
  rw [mem_constrainedPrimalOperator_iff]
  simp only [inner_zero_right, zero_add]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun y hy => h (WithLp.toLp 2 y) hy⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun y hy => h (fun i => y i) hy⟩

/-- The outer iteration in equation (17). -/
def vpaStep {n : ℕ} (x w : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  x + Matrix.mulVec H w

/-- A restricted compatibility specification of equations (15)--(17), using
finite objective gaps and a BFGS run for the same constrained objective.
The inherited solution and summable residual-error conditions are explicit
restrictions; no existence or convergence theorem is asserted. -/
structure VPAAlgorithm {n : ℕ} (C : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) where
  x : ℕ → Fin n → ℝ
  w : ℕ → Fin n → ℝ
  wInner : ℕ → ℕ → Fin n → ℝ
  c : ℕ → ℝ
  H : ℕ → Matrix (Fin n) (Fin n) ℝ
  tolerance : ℕ → ℝ
  feasible_initial : x 0 ∈ C
  c_ge_one : ∀ k, 1 ≤ c k
  subproblem_closed : ∀ k, IsClosed (ERealFunction.epigraph
    (fun v => primalSubproblem C f0 (x k) v (c k)))
  subproblem_convex : ∀ k, Convex ℝ (ERealFunction.epigraph
    (fun v => primalSubproblem C f0 (x k) v (c k)))
  inner_initial : wInner 0 0 = 0
  inner_warm_start : ∀ k, wInner (k + 1) 0 = x k - x (k + 1) + w k
  inner_start_feasible : ∀ k, x k + wInner k 0 ∈ C
  inner_result : ∀ k, ∃ j, wInner k j = w k
  output_feasible : ∀ k, x k + w k ∈ C
  subproblem : ∀ k,
    IsApproxArgmin (fun v => primalSubproblem C f0 (x k) v (c k)) (w k) (tolerance k)
  initial_matrix : H 0 = 1
  /-- The metric is obtained by the Section 3.3 BFGS procedure, including its
      provisional update, acceptance estimate, and reset rule. -/
  bfgs_updating : BFGSUpdating (n := n)
  updating_operator : bfgs_updating.T = constrainedPrimalOperator C f0
  updating_parameters : bfgs_updating.run.c = c
  updating_iterates : bfgs_updating.z = x ∧ bfgs_updating.w = w
  updating_metrics : bfgs_updating.H = H
  step : ∀ k, x (k + 1) = vpaStep (x k) (w k) (H k)

end BurkeQian
