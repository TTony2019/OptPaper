import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5

namespace Guler1991
/-- Coefficients used in the Kobayashi estimate. -/
noncomputable def kobayashiAlpha (rho rhohat : ℝ) : ℝ := rhohat / (rho + rhohat)
noncomputable def kobayashiBeta (rho rhohat : ℝ) : ℝ := rho / (rho + rhohat)
noncomputable def mesh (rho : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : 0 < N then
    (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, h⟩⟩ rho
  else 0
noncomputable def kobayashiC (σ σhat d dhat : ℝ) : ℝ :=
  Real.sqrt ((σ - σhat) ^ 2 + d * σ + dhat * σhat)
end Guler1991
