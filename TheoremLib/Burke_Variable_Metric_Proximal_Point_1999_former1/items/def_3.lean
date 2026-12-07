import Mathlib
import Foundation.Analysis.ExtendedRealFunctions

namespace BurkeQian

/-- The scalar penalty function in equation (19). -/
noncomputable def augmentedPenalty (a y c : ℝ) (hc : 0 < c) : ℝ :=
  if c * a ≥ -y then y * a + c / 2 * a ^ 2 else -(y ^ 2) / (2 * c)

/-- The augmented Lagrangian in equation (18). -/
noncomputable def augmentedLagrangian {X : Type*} (C : Set X) (f0 : X → ℝ)
    {m : ℕ} (f : Fin m → X → ℝ) (x : X) (y : Fin m → ℝ) (c : ℝ) (hc : 0 < c) : EReal :=
  by
    classical
    exact if x ∈ C then ↑(f0 x + ∑ i, augmentedPenalty (f i x) (y i) c hc) else ⊤

end BurkeQian
