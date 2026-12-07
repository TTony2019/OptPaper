import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_2

namespace AttouchRate

/-- Algorithm (2), Nesterov's accelerated forward--backward iteration for `phi` and `psi`. -/
structure AcceleratedForwardBackward {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (psi : H → EReal) (s alpha : ℝ) where
  x : ℕ → H
  y : ℕ → H
  x0 : H
  x1 : H
  initial_zero : x 0 = x0
  initial_one : x 1 = x1
  alpha_pos : 0 < alpha
  s_pos : 0 < s
  differentiable_phi : Differentiable ℝ phi
  proximal_mapping : ProximalMapping psi s
  extrapolation : ∀ k : ℕ, 1 ≤ k →
    y k = x k + (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (x k - x (k - 1))
  update : ∀ k : ℕ, 1 ≤ k →
    x (k + 1) = proximal_mapping.prox (y k - s • gradient phi (y k))

/-- The iteration can be initialized at any two points. -/
theorem AcceleratedForwardBackward.exists_with_initial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {phi : H → ℝ} {psi : H → EReal} {s alpha : ℝ}
    (hphi : Differentiable ℝ phi) (hproper : ERealFunction.IsProper psi)
    (hlsc : LowerSemicontinuous psi)
    (hconv : ∀ ⦃u v : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
      psi (a • u + (1 - a) • v) ≤ (a : EReal) * psi u + (1 - a : EReal) * psi v)
    (hs : 0 < s) (halpha : 0 < alpha) (x0 x1 : H) :
    ∃ alg : AcceleratedForwardBackward phi psi s alpha, alg.x 0 = x0 ∧ alg.x 1 = x1 := by
  let prox := ProximalMapping.ofProper hs hproper hlsc hconv
  let extrapolate (k : ℕ) (previous current : H) : H :=
    current + (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (current - previous)
  let state : ℕ → H × H := Nat.rec (x0, x1) fun n pair =>
    let extrapolated := extrapolate (n + 1) pair.1 pair.2
    (pair.2, prox.prox (extrapolated - s • gradient phi extrapolated))
  let extrapolatedAt : ℕ → H := fun k =>
    match k with
    | 0 => x0
    | n + 1 => extrapolate (n + 1) (state n).1 (state n).2
  refine ⟨{
    x := fun k => (state k).1
    y := extrapolatedAt
    x0 := x0
    x1 := x1
    initial_zero := rfl
    initial_one := rfl
    alpha_pos := halpha
    s_pos := hs
    differentiable_phi := hphi
    proximal_mapping := prox
    extrapolation := ?_
    update := ?_ }, rfl, rfl⟩
  · intro k hk
    cases k with
    | zero => omega
    | succ n => rfl
  · intro k hk
    cases k with
    | zero => omega
    | succ n => rfl

end AttouchRate
