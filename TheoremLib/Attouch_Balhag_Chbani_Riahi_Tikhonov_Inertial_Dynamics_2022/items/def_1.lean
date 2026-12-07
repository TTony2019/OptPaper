import Mathlib

namespace AttouchBalhagChbaniRiahi2022

open scoped Topology

/-- A real function differentiable at `x` which is nondecreasing on `[x, +∞[` has nonnegative
derivative at `x`.  This is the form in which monotonicity hypotheses stated on `[t0, +∞[`
(as in `(H₀)` and `(CD)_λ`) feed into derivative estimates. -/
theorem deriv_nonneg_of_monoOn_Ici {g : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ g x)
    (hmono : ∀ y, x ≤ y → g x ≤ g y) : 0 ≤ deriv g x := by
  have h : Filter.Tendsto (slope g x) (𝓝[Set.Ioi x] x) (nhds (deriv g x)) :=
    hd.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono x fun y hy => ne_of_gt hy)
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono y hy.le)) (sub_nonneg.mpr hy.le)

/-- A real function differentiable at `x` which is nonincreasing on `[x, +∞[` has nonpositive
derivative at `x`. -/
theorem deriv_nonpos_of_antitoneOn_Ici {g : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ g x)
    (hanti : ∀ y, x ≤ y → g y ≤ g x) : deriv g x ≤ 0 := by
  have h := deriv_nonneg_of_monoOn_Ici (g := fun y => -g y) hd.neg
    (fun y hy => by simpa using hanti y hy)
  simpa using h

/-- Assumption `(H₀)` of the paper.

The Tikhonov parameter `ε` is only constrained on the time domain `[t0, +∞[` on which the
dynamics is considered: it is nonincreasing there and positive there. -/
structure AssumptionH0 (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t0 : ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  differentiable : Differentiable ℝ f
  gradient_lipschitz_on_bounded_sets : ∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y : H, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖
  minimizers_nonempty : {x : H | ∀ y : H, f x ≤ f y}.Nonempty
  exists_xstar_minimum_norm : ∃ xstar ∈ {x : H | ∀ y : H, f x ≤ f y},
    ∀ z ∈ {x : H | ∀ y : H, f x ≤ f y}, ‖xstar‖ ≤ ‖z‖
  epsilon_positive : ∀ t, t0 ≤ t → 0 < ε t
  epsilon_nonincreasing : AntitoneOn ε (Set.Ici t0)
  epsilon_C1 : ContDiff ℝ 1 ε
  epsilon_tendsTo_zero : Filter.Tendsto ε Filter.atTop (nhds 0)

end AttouchBalhagChbaniRiahi2022
