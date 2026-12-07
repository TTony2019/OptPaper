import Mathlib

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- A desingularizing function on the slice above a critical value, measured from that value. -/
def IsKLDesingularizingFunction {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
    (η : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) θ ∧
    StrictMonoOn θ (Set.Icc 0 η) ∧ θ 0 = 0 ∧
    ∀ u ∈ U, 0 < G u - G x → G u - G x < η →
      1 ≤ ‖gradient (fun w ↦ θ (G w - G x)) u‖

/-- The Kurdyka–Łojasiewicz property in Euclidean space. -/
def HasKurdykaLojasiewiczProperty {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Differentiable ℝ G ∧ ∀ x, gradient G x = 0 →
    ∃ U ∈ nhds x, ∃ η : ℝ, 0 < η ∧ ∃ θ, IsKLDesingularizingFunction G x U η θ

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
