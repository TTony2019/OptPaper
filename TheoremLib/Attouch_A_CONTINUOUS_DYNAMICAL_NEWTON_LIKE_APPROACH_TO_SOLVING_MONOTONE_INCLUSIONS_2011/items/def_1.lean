import Mathlib.Tactic

namespace AttouchSvaiter2011

/-- Absolute continuity on a compact real interval, in the sense used in Definition 2.1. -/
def AbsolutelyContinuousTrajectory {H : Type*} [NormedAddCommGroup H]
    (b : ℝ) (f : ℝ → H) : Prop :=
  ContinuousOn f (Set.Icc 0 b) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (a c : Fin n → ℝ),
        (∀ i, a i ∈ Set.Icc 0 b ∧ c i ∈ Set.Icc 0 b ∧ a i ≤ c i) →
        (∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (c i)) (Set.Ioo (a j) (c j))) →
        (∑ i, |c i - a i|) ≤ η →
        (∑ i, ‖f (c i) - f (a i)‖) ≤ ε

end AttouchSvaiter2011
