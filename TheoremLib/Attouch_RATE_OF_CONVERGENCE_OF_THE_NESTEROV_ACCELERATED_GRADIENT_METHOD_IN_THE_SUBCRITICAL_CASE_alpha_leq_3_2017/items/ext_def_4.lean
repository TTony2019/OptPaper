import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.Topology.Sequences

/-- Weak convergence, stated by convergence of every inner product. -/
def WeaklyConvergesTo (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Preorder ι] (x : ι → H) (xbar : H) : Prop :=
  ∀ v : H, Filter.Tendsto (fun i => inner ℝ (x i) v) Filter.atTop
    (nhds (inner ℝ xbar v))

/-- Weak sequential cluster points of a curve along times tending to infinity. -/
abbrev IsCurveWeakSequentialClusterPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℝ → H) (xbar : H) : Prop :=
  IsWeakSequentialClusterPoint x xbar
