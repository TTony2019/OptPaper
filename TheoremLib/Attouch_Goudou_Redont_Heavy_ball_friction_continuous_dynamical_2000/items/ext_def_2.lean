import Mathlib

def IsNormPrecompactTrajectory {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : NNReal → H) : Prop :=
  IsCompact (closure (Set.range x))
