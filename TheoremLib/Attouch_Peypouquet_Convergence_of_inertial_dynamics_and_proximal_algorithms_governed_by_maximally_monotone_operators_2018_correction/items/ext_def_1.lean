import Foundation.Metric.FixedPoint

/-! The paper's distance from a point to a set. -/
noncomputable def distanceFromSet {H : Type*} [NormedAddCommGroup H]
    (x : H) (C : Set H) (_hC : C.Nonempty) : ℝ :=
  sInf ((fun z : H => ‖x - z‖) '' C)
