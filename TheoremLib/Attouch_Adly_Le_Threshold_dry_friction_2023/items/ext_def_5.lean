import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_1
import Foundation.Optimization.DescentStructures
import Mathlib.Analysis.Calculus.Gradient.Basic

open scoped Pointwise

namespace AttouchAdlyLe2023

/-- A critical point has gradient zero. -/
def IsCriticalPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x : H) : Prop :=
  HasGradientAt f (0 : H) x

/-- Toland criticality for the specified difference of convex functions. -/
def IsTolandCritical {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f g h : H → ℝ) (u : H) : Prop :=
  f = g - h ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
    (0 : H) ∈ ERealFunction.subdifferential g u - ERealFunction.subdifferential h u

end AttouchAdlyLe2023
