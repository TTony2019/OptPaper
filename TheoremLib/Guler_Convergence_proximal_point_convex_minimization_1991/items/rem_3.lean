import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_2

namespace Guler1991

private theorem minimizer_zero_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {u : H} (hu : u ∈ minimizers f) :
    (0 : H) ∈ subdifferential f hproper hconvex u := by
  unfold subdifferential
  intro z
  simp only [inner_zero_left, EReal.coe_zero, add_zero]
  change f u = sInf (Set.range f) at hu
  rw [hu]
  exact sInf_le ⟨z, rfl⟩

private theorem minimizer_zero_least_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (A : SetValuedOperator H H)
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex) {u : H} (hu : u ∈ minimizers f) :
    u ∈ A.dom ∧ IsLeastNormElement A u (0 : H) := by
  have hzero : (0 : H) ∈ A u := by
    rw [hA]
    exact minimizer_zero_subgradient hproper hconvex hu
  constructor
  · exact ⟨0, hzero⟩
  · exact ⟨hzero, fun w _ => by rw [norm_zero]; exact norm_nonneg w⟩

theorem brezis_lions_comparison_remark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → EReal) (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex) (ρ : ℕ → ℝ) (x y : ℕ → H)
    (σ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (hx : x = P.x)
    (hX : (minimizers f).Nonempty)
    (hy : ∀ k, y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩)
    (hσ : ∀ k, σ k = proximalTime ρ k)
    (n : ℕ) (hn : 0 < n) :
    ‖y n‖ ≤ (distanceTo (x 0) (minimizers f)).toReal / σ n ∧
      ‖y n‖ ≤ Real.sqrt 2 * (distanceTo (x 0) (minimizers f)).toReal / σ n := by
  have hres (k : ℕ+) : proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k) := by
    have hk : (k : ℕ) - 1 + 1 = k := Nat.sub_add_cancel k.pos
    have hstep := P.step ((k : ℕ) - 1)
    rw [hk] at hstep
    exact (proximalPoint_subdifferential_resolvent hproper hconvex hstep).1
  have hσpos : 0 < σ n := by
    rw [hσ n]
    unfold proximalTime
    apply Finset.sum_pos
    · intro k _
      exact P.positive k
    · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  have hmin : ∀ u : minimizers f, ‖y n‖ ≤ ‖(u : H) - x 0‖ / σ n := by
    intro u
    obtain ⟨hu, hleast⟩ := minimizer_zero_least_norm A hproper hconvex hA u.property
    obtain ⟨_, hestimate⟩ := proximal_residual_estimate (f := f) (A := A)
      (hproper := hproper) (hclosed := hclosed) (hconvex := hconvex) (hA := hA)
      (ρ := ρ) (x := x) (y := y) (σ := σ) (P := P) (hx := hx) (hy := hy)
      (hσ := hσ) (hres := hres) (u := (u : H)) (a0u := 0) hu hleast n hn
    simpa using hestimate
  have hstrong : ‖y n‖ ≤ (distanceTo (x 0) (minimizers f)).toReal / σ n := by
    apply (le_div_iff₀ hσpos).2
    change ‖y n‖ * σ n ≤ Metric.infDist (x 0) (minimizers f)
    refine (Metric.le_infDist hX).2 fun u hu => ?_
    simpa only [dist_eq_norm, norm_sub_rev] using
      (le_div_iff₀ hσpos).mp (hmin ⟨u, hu⟩)
  have hdistnonneg : 0 ≤ (distanceTo (x 0) (minimizers f)).toReal :=
    ENNReal.toReal_nonneg
  have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrtsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtone : 1 ≤ Real.sqrt 2 := by nlinarith
  refine ⟨hstrong, hstrong.trans ?_⟩
  apply (div_le_div_iff_of_pos_right hσpos).2
  simpa using mul_le_mul_of_nonneg_right hsqrtone hdistnonneg
end Guler1991
