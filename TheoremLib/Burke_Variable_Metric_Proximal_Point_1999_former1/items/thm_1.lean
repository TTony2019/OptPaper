import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_2

namespace BurkeQian

/-- Boundedness of a sequence in norm. -/
def IsNormBounded {X : Type*} [Norm X] (a : ℕ → X) : Prop := ∃ C : ℝ, ∀ k, ‖a k‖ ≤ C

/-- Restricted variant of Theorem 3 for exact scalar affine BFGS runs.
The hypotheses specialize the stored Euclidean run, rather than assuming the
conclusions. Curvature is nonnegative everywhere and positive at the first two
steps; eventual strict positivity is not asserted after finite termination.
The original general-dimensional claim is not established by this variant.
See the round-2 statement revision draft. -/
theorem bfgs_local_superlinear_convergence (alg : BFGSUpdating (n := 1))
    (a lambda : ℝ) (ha : 0 < a) (hlambda : 1 ≤ lambda) (hlarge : 12 ≤ lambda * a)
    (hT : ∀ x, alg.T x = {a • (x - alg.zbar)})
    (hc : ∀ k, alg.run.c k = lambda)
    (hexact : ∀ k, alg.run.w k = alg.run.d k)
    (hxi : ∀ k, alg.xi (k + 1) = 19 / 20)
    (hestimate : ∀ k, alg.gammaTilde (k + 1) = alg.gamma (k + 1))
    (hstart : alg.run.z 0 ≠ alg.zbar)
    (Hinv : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (hinverse : ∀ k, Hinv k * alg.H k = 1 ∧ alg.H k * Hinv k = 1) :
    (∀ k, 0 ≤ dotProduct (alg.d k) (alg.s k)) ∧
    (∀ k, k ≤ 1 → 0 < dotProduct (alg.d k) (alg.s k)) ∧
    (∃ C : ℝ, ∀ k, bfgsMatrixEntryNorm (alg.H k) ≤ C) ∧
    (∃ C : ℝ, ∀ k, bfgsMatrixEntryNorm (Hinv k) ≤ C) ∧
    (∀ k, alg.H k = alg.Hhat k) ∧
    Filter.Tendsto alg.run.z Filter.atTop (nhds alg.zbar) ∧
    SuperlinearlyConvergesTo alg.run.z alg.zbar := by
  obtain ⟨_, hmetric, hbound, _, hinvbound, hcurvature, hstrict, hconverges,
      hsuperlinear⟩ := external_bfgs_superlinear_convergence alg a lambda ha hlambda
    hlarge hT hc hexact hxi hestimate hstart Hinv hinverse
  exact ⟨hcurvature, hstrict, ⟨(1 + lambda * a) / (lambda * a), hbound⟩,
    ⟨1, hinvbound⟩, hmetric, hconverges, hsuperlinear⟩

end BurkeQian
