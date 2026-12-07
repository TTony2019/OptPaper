import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.ext_def_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_def_3

namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem canonical_gradient (f : H → ℝ) (g : H → H)
    (hg : ∀ x, HasGradientAt f (g x) x) : gradient f = g := gradient_eq hg

theorem problem_lipschitz {f : H → ℝ} {g : H → H} {L : ℝ} {z : H}
    (h : IsConvexSmoothMinimization f g L z) : LipschitzWith L.toNNReal g := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simpa [dist_eq_norm, Real.toNNReal_of_nonneg h.2.2.1.1] using h.2.2.1.2 u v

theorem nag_bridge {f : H → ℝ} {g : H → H} {a s : ℝ} {x y : ℕ → H}
    (hg : ∀ z, HasGradientAt f (g z) z) (h : IsNAG a s g x y) :
    ComparativeSupport.IsNAG a s f x y := by
  intro k hk
  have e := canonical_gradient f g hg
  exact ⟨(hg (y k)).differentiableAt, (h k hk).1, by simpa [e] using (h k hk).2⟩

theorem rag_bridge {f : H → ℝ} {g : H → H} {a s : ℝ} {y w : ℕ → H}
    (hg : ∀ z, HasGradientAt f (g z) z) (h : IsRAG a s g y w) :
    ComparativeSupport.IsRAG a s f y w := by
  intro k hk
  have e := canonical_gradient f g hg
  exact ⟨(hg (y k)).differentiableAt, by simpa [e] using (h k hk).1, (h k hk).2⟩

theorem igahd_bridge {f : H → ℝ} {g : H → H} {a b s : ℝ} {x y : ℕ → H}
    (hg : ∀ z, HasGradientAt f (g z) z) (h : IsIGAHD a b s g x y) (hs : 0 ≤ s) :
    ComparativeSupport.IsIGAHD a b s f x y := by
  refine ⟨hs, fun k hk => ?_⟩
  have e := canonical_gradient f g hg
  exact ⟨(hg (x k)).differentiableAt, (hg (x (k-1))).differentiableAt,
    (hg (y k)).differentiableAt, by simpa [e] using (h k hk).1,
    by simpa [e] using (h k hk).2⟩

end Comparative2024
