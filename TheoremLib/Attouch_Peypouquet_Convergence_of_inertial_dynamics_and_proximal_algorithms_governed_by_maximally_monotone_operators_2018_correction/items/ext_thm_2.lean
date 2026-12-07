import Foundation.Hilbert.WeakConvergence
import Foundation.SetValued.MaximalMonotone

/-! External result: weak--strong closedness of a maximal monotone graph. -/
theorem maximalMonotoneGraphWeakStrongClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (u ustar : H) (un ustar_n : ℕ → H)
    (hu : Filter.Tendsto (fun n => toWeakSpace ℝ H (un n)) Filter.atTop (nhds (toWeakSpace ℝ H u)))
    (hustar : Filter.Tendsto ustar_n Filter.atTop (nhds ustar))
    (hgraph : ∀ n, ustar_n n ∈ A (un n)) : ustar ∈ A u := by
  apply mem_of_monotonically_related_to_graph (T := A) hA
  intro y v hv
  have hmono : ∀ n, 0 ≤ inner ℝ (ustar_n n - v) (un n - y) := by
    intro n
    exact hA.1 (ustar_n n) (hgraph n) v hv
  have hbounded : Bornology.IsBounded (Set.range un) :=
    bounded_range_of_tendsto_weakly hu
  rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0 + ‖y‖
  have hC : ∀ n, ‖un n - y‖ ≤ C := by
    intro n
    calc
      ‖un n - y‖ ≤ ‖un n‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ max C₀ 0 + ‖y‖ := by
        exact add_le_add (le_trans (hC₀ _ (Set.mem_range_self n)) (le_max_left _ _)) le_rfl
      _ = C := rfl
  have hdual0 : Filter.Tendsto (fun n => ustar_n n - ustar) Filter.atTop (nhds 0) := by
    simpa using hustar.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ustar) Filter.atTop (nhds ustar))
  have herror : Filter.Tendsto
      (fun n => inner ℝ (ustar_n n - ustar) (un n - y)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm
    · intro n
      calc
        ‖inner ℝ (ustar_n n - ustar) (un n - y)‖ =
            |inner ℝ (ustar_n n - ustar) (un n - y)| := Real.norm_eq_abs _
        _ ≤ ‖ustar_n n - ustar‖ * ‖un n - y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ustar_n n - ustar‖ * C :=
          mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
    · have hmul := hdual0.norm.mul
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => C) Filter.atTop (nhds C))
      simpa using hmul
  have hweakcoord : Filter.Tendsto
      (fun n => inner ℝ (ustar - v) (un n - y)) Filter.atTop
        (nhds (inner ℝ (ustar - v) (u - y))) := by
    have hcoord : Filter.Tendsto (fun n => inner ℝ (un n) (ustar - v)) Filter.atTop
        (nhds (inner ℝ u (ustar - v))) := by
      simpa using
        (weakSpace_continuous_inner_right (ustar - v)).tendsto (toWeakSpace ℝ H u) |>.comp hu
    have hsub := hcoord.sub (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℕ => inner ℝ y (ustar - v)) Filter.atTop (nhds (inner ℝ y (ustar - v))))
    simpa [real_inner_comm, inner_sub_right] using hsub
  have hinner : Filter.Tendsto
      (fun n => inner ℝ (ustar_n n - v) (un n - y)) Filter.atTop
        (nhds (inner ℝ (ustar - v) (u - y))) := by
    rw [show (fun n => inner ℝ (ustar_n n - v) (un n - y)) =
        (fun n => inner ℝ (ustar_n n - ustar) (un n - y) +
          inner ℝ (ustar - v) (un n - y)) by
      funext n
      rw [show ustar_n n - v = (ustar_n n - ustar) + (ustar - v) by abel,
        inner_add_left]]
    simpa using herror.add hweakcoord
  exact ge_of_tendsto hinner (Filter.Eventually.of_forall hmono)
