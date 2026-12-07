import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_3

namespace AttouchChbaniRiahi2019

/-- One step of Guler's inertial proximal point algorithm (47). -/
structure GulerStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (x ν : H) (A β g : ℝ) where
  hA : 0 < A
  hβ : 0 < β
  hg : 0 < g
  hlsc : LowerSemicontinuous Φ
  hbot : ∀ z, Φ z ≠ ⊥
  hfinite : ∃ z, Φ z ≠ ⊤
  hconvex : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)}
  root_eq : g ^ 2 + g * A * β - A * β = 0
  y : H
  y_eq : y = (1 - g) • x + g • ν
  next : H
  next_mem : next ∈ proximalSetEReal Φ β y
  next_ν : H
  next_ν_eq : next_ν = ν + g⁻¹ • (next - y)
  next_A : ℝ
  next_A_eq : next_A = (1 - g) * A

/-- The initialized iteration of (47), with the output of each step passed to the next. -/
structure GulerIteration {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (x₀ ν₀ : H) (A₀ : ℝ) where
  x : ℕ → H
  ν : ℕ → H
  A : ℕ → ℝ
  β : ℕ → ℝ
  g : ℕ → ℝ
  initial_x : x 0 = x₀
  initial_ν : ν 0 = ν₀
  initial_A : A 0 = A₀
  step : ∀ k, GulerStep Φ (x k) (ν k) (A k) (β k) (g k)
  step_x : ∀ k, (step k).next = x (k + 1)
  step_ν : ∀ k, (step k).next_ν = ν (k + 1)
  step_A : ∀ k, (step k).next_A = A (k + 1)

end AttouchChbaniRiahi2019
