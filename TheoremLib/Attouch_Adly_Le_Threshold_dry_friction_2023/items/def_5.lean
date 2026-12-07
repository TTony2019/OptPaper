import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_7

/-- In the paper's finite-dimensional setting, the metric Moreau envelope
is the attained real minimum for the proper closed convex objective. -/
def def_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (M : H →L[ℝ] H) (f : H → EReal) (lam : ℝ) (x : H) (value : ℝ)
    (_hf : IsProperClosedConvex f) (_hlam : 0 < lam)
    (_hMselfadjoint : ∀ u v, inner ℝ (M u) v = inner ℝ u (M v))
    (_hMposdef : ∀ u, u ≠ 0 → 0 < inner ℝ (M u) u) : Prop :=
  IsLeast (Set.range fun ξ : H => f ξ + ((metricNorm M (x - ξ) ^ 2 / (2 * lam) : ℝ) : EReal))
    (value : EReal)
