import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_4
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_6
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_7

/-!
# Resolvent operator
-/

/-- The resolvent `J_(λT) = (I + λT)⁻¹` of a set-valued operator. -/
recall SetValuedOperator.resolvent

open scoped Pointwise

variable {H : Type _} [AddCommGroup H] [Module ℝ H]

/-- A single-valued representative of the resolvent used by the paper notation `J_{λT}`. -/
structure ResolventSelection (T : SetValuedOperator H H) (lam : ℝ) where
  J : H → H
  selects : ∀ x, J x ∈ SetValuedOperator.resolvent (fun y : H => lam • T y) x
