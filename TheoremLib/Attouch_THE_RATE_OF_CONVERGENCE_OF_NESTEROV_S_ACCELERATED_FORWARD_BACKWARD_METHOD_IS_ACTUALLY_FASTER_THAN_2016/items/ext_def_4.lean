import Mathlib

namespace AttouchRate

/-- The norm-closed ball centered at `c` with radius `r`. -/
def closedBall {H : Type*} [PseudoMetricSpace H] (c : H) (r : ℝ) (_hr : 0 ≤ r) : Set H :=
  Metric.closedBall c r

end AttouchRate
