import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_2

/-! Namespaced reuse of the verified thm_1 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- NAG and RAG are equivalent after identifying `w k` with `x (k+1)`. -/
theorem nag_rag_equivalence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α s : ℝ) (f : H → ℝ) (x y w : ℕ → H) :
    (IsNAG α s f x y → (∀ k, w k = x (k + 1)) → IsRAG α s f y w) ∧
    (IsRAG α s f y w → DifferentiableAt ℝ f (y 0) →
      w 0 = y 0 - s • gradient f (y 0) →
      (α = 1 → y 1 = w 0) → ∃ x : ℕ → H,
      (∀ k, x (k + 1) = y k - s • gradient f (y k)) ∧ IsNAG α s f x y) := by
  constructor
  · intro hNAG hw k hk
    refine ⟨(hNAG k hk).1, ?_, ?_⟩
    · rw [hw k]
      exact (hNAG k hk).2.2
    · have hn := (hNAG (k + 1) (by omega)).2.1
      have hn' :
          y (k + 1) = x (k + 1) + (1 - α / ((k + 1 : ℕ) : ℝ)) •
            (x (k + 1) - x k) := by
        simpa using hn
      rw [hw k, hw (k - 1)]
      simpa [Nat.sub_add_cancel hk] using hn'
  · intro hRAG _hDiff0 hw0 hfirst
    let x : ℕ → H := fun n =>
      if n = 0 then w 0 - (1 - α)⁻¹ • (y 1 - w 0) else w (n - 1)
    have hx_zero : x 0 = w 0 - (1 - α)⁻¹ • (y 1 - w 0) := by
      simp [x]
    have hx_succ : ∀ n : ℕ, x (n + 1) = w n := by
      intro n
      simp [x]
    refine ⟨x, ?_, ?_⟩
    · intro k
      rcases k with _ | k
      · simpa [hx_succ] using hw0
      · rw [hx_succ]
        exact (hRAG (k + 1) (by omega)).2.1
    · intro k hk
      refine ⟨(hRAG k hk).1, ?_, ?_⟩
      · rcases k with _ | k
        · omega
        · rcases k with _ | k
          · norm_num
            rw [hx_succ 0, hx_zero]
            by_cases hα : α = 1
            · simpa [hα] using hfirst hα
            · have hb : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
              have hdiff :
                  w 0 - (w 0 - (1 - α)⁻¹ • (y 1 - w 0)) =
                    (1 - α)⁻¹ • (y 1 - w 0) := by
                abel
              calc
                y 1 = w 0 + (y 1 - w 0) := by abel
                _ = w 0 + (1 - α) • ((1 - α)⁻¹ • (y 1 - w 0)) := by
                  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
                _ = w 0 + (1 - α) •
                    (w 0 - (w 0 - (1 - α)⁻¹ • (y 1 - w 0))) := by rw [hdiff]
          · have hr := (hRAG (k + 1) (by omega)).2.2
            have hindex : (k + 1) - 1 + 1 = k + 1 := by omega
            simpa [x, hindex] using hr
      · rcases k with _ | k
        · omega
        · simpa [hx_succ] using (hRAG (k + 1) (by omega)).2.1

end ComparativeSupport
