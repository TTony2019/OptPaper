import Mathlib

/-!
# Skew-symmetric bifunction

The bifunction `φ(·,·) : H × H → ℝ ∪ {+∞}` is called skew-symmetric if

$$
\varphi(u, u) - \varphi(u, v) - \varphi(v, u) + \varphi(v, v) \geq 0, \quad \forall u, v \in H.
$$
-/

variable {H : Type _}

/-- A bifunction `φ : H → H → EReal` (extended-real valued, matching the paper's
`ℝ ∪ {+∞}`) is skew-symmetric if for all `u, v ∈ H`,
`φ(u, u) - φ(u, v) - φ(v, u) + φ(v, v) ≥ 0`. -/
def IsSkewSymmetric (φ : H → H → EReal) : Prop :=
  ∀ u v : H, 0 ≤ φ u u - φ u v - φ v u + φ v v
