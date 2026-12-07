import Mathlib

/-- The accelerated vanishing-damping dynamics on the forward time domain
with the singular time zero excluded. -/
structure AVD (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Phi : H → ℝ) (gradPhi : H → H) (alpha t0 : ℝ) where
  x : ℝ → H
  velocity : ℝ → H
  acceleration : ℝ → H
  hasVelocity : ∀ t ∈ Set.Ici t0 \ {0},
    HasDerivWithinAt x (velocity t) (Set.Ici t0 \ {0}) t
  hasAcceleration : ∀ t ∈ Set.Ici t0 \ {0},
    HasDerivWithinAt velocity (acceleration t) (Set.Ici t0 \ {0}) t
  gradPhi_isGradient : ∀ t ∈ Set.Ici t0 \ {0},
    HasFDerivAt Phi (InnerProductSpace.toDualMap ℝ H (gradPhi (x t))) (x t)
  equation : ∀ t ∈ Set.Ici t0 \ {0},
    acceleration t + (alpha / t) • velocity t + gradPhi (x t) = 0
