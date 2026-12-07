import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1

open ERealFunction
open MeasureTheory
open scoped ENNReal

/-- Strong global solution predicate, with all differential conditions restricted to `[0,+infinity)`. -/
def IsStrongGlobalADIGEVSolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (φ f : H → ℝ) (gradf : H → H) (x velocity acceleration : ℝ → H) : Prop :=
  ContinuousOn velocity (Set.Ici 0) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (velocity t) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), HasGradientAt f (gradf (x t)) (x t)) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    HasDerivAt velocity (acceleration t) t) ∧
  (∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K velocity (Set.Icc 0 T)) ∧
  (∀ T : ℝ, 0 < T → MemLp acceleration ∞ (volume.restrict (Set.Ioo 0 T))) ∧
  ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    ∃ v ∈ subdifferential (fun x => (φ x : EReal)) (velocity t),
      acceleration t + v + gradf (x t) = 0
