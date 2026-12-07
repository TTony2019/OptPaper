import Mathlib
import Foundation.Projection.BestApproximation

/-- The minimizer set of an extended-real function. -/
def argminSet (H : Type*) (f : H → WithTop ℝ) : Set H :=
  {z | ∀ u, f z ≤ f u}

/-- Distance to a set, expressed using the canonical metric infimum distance. -/
noncomputable def distanceToSet (H : Type*) [PseudoMetricSpace H] (x : H) (C : Set H) : ENNReal :=
  Metric.infEDist x C
