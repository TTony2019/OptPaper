import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_3
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5

namespace Guler1991

private theorem proximal_distance_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hAmono : A.IsMonotone)
    (x : ℕ → H) (σ : ℕ → ℝ) (hx : x = P.x) (hσ : ∀ j, σ j = proximalTime ρ j)
    (hresidual : ∀ j : ℕ, (ρ (j + 1))⁻¹ • (P.x j - P.x (j + 1)) ∈ A (P.x (j + 1)))
    (k : ℕ) (u a0u : H) (ha0u : a0u ∈ A u) :
    ‖x k - u‖ ≤ ‖x 0 - u‖ + σ k * ‖a0u‖ := by
  subst x
  have hstep : ∀ j : ℕ, ‖P.x (j + 1) - u‖ ≤ ‖P.x j - u‖ + ρ (j + 1) * ‖a0u‖ := by
    intro j
    have hρpos : 0 < ρ (j + 1) := P.positive j
    have hρne : ρ (j + 1) ≠ 0 := ne_of_gt hρpos
    have hvector :
        P.x (j + 1) - u + ρ (j + 1) •
            ((ρ (j + 1))⁻¹ • (P.x j - P.x (j + 1)) - a0u) =
          P.x j - u - ρ (j + 1) • a0u := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hρne, one_smul]
      module
    calc
      ‖P.x (j + 1) - u‖ ≤
          ‖P.x (j + 1) - u + ρ (j + 1) •
              ((ρ (j + 1))⁻¹ • (P.x j - P.x (j + 1)) - a0u)‖ :=
        monotone_norm_estimate A hAmono (ρ (j + 1)) hρpos (hresidual j) ha0u
      _ = ‖P.x j - u - ρ (j + 1) • a0u‖ := by rw [hvector]
      _ ≤ ‖P.x j - u‖ + ‖ρ (j + 1) • a0u‖ := norm_sub_le _ _
      _ = ‖P.x j - u‖ + ρ (j + 1) * ‖a0u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
  have hbound : ∀ n : ℕ, ‖P.x n - u‖ ≤ ‖P.x 0 - u‖ + proximalTime ρ n * ‖a0u‖ := by
    intro n
    induction n with
    | zero => simp [proximalTime]
    | succ j ih =>
      have htime : proximalTime ρ (j + 1) = proximalTime ρ j + ρ (j + 1) := by
        simp [proximalTime, Finset.sum_range_succ]
      calc
        ‖P.x (j + 1) - u‖ ≤ ‖P.x j - u‖ + ρ (j + 1) * ‖a0u‖ := hstep j
        _ ≤ (‖P.x 0 - u‖ + proximalTime ρ j * ‖a0u‖) + ρ (j + 1) * ‖a0u‖ :=
          by simpa [add_comm] using add_le_add_right ih (ρ (j + 1) * ‖a0u‖)
        _ = ‖P.x 0 - u‖ + proximalTime ρ (j + 1) * ‖a0u‖ := by
          rw [htime]
          ring
  simpa only [hσ] using hbound k

theorem kobayashi_one_step_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (x : ℕ → H) (σ : ℕ → ℝ) (hx : x = P.x) (hσ : ∀ j, σ j = proximalTime ρ j)
    (hresidual : ∀ j : ℕ, (ρ (j + 1))⁻¹ • (P.x j - P.x (j + 1)) ∈ A (P.x (j + 1)))
    (k : ℕ) (u : H) (hu : u ∈ A.dom) :
    ∃! a0u, IsLeastNormElement A u a0u ∧ ‖x k - u‖ ≤ ‖x 0 - u‖ + σ k * ‖a0u‖ := by
  have hAmax : A.IsMaximalMonotone := by
    rw [hA]
    exact subdifferential_isMaximalMonotone hproper hconvex hclosed
  obtain ⟨a0u, ha0u, hunique⟩ := existsUnique_leastNormElement A hAmax hu
  refine ⟨a0u, ⟨ha0u, ?_⟩, ?_⟩
  · exact proximal_distance_bound A f ρ P hAmax.1 x σ hx hσ hresidual k u a0u ha0u.1
  · intro v hv
    exact hunique v hv.1

end Guler1991
