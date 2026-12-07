import Mathlib

namespace Guler1991

private theorem weighted_error_rewrite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) (lambda σ : ℕ → ℝ) (limit : E)
    (hpositive : ∀ i, 0 < lambda (i + 1))
    (hσ : ∀ n, σ n = ∑ i ∈ Finset.range n, lambda (i + 1)) :
    ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (σ n)⁻¹ • (∑ i ∈ Finset.range n, lambda (i + 1) • z (i + 1)) - limit =
        (σ n)⁻¹ • ∑ i ∈ Finset.range n, lambda (i + 1) • (z (i + 1) - limit) := by
  intro n hn
  have hpos : 0 < σ n := by
    rw [hσ]
    calc
      0 < lambda (0 + 1) := hpositive 0
      _ ≤ ∑ i ∈ Finset.range n, lambda (i + 1) := by
        exact Finset.single_le_sum
          (fun i _ => le_of_lt (hpositive i))
          (Finset.mem_range.mpr (Nat.zero_lt_one.trans_le hn))
  have hne : σ n ≠ 0 := ne_of_gt hpos
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hσ n]
  rw [smul_sub, smul_smul]
  simp [hne]

/-- Weighted Silverman--Toeplitz convergence theorem. -/
theorem weighted_silverman_toeplitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℕ → E) (lambda : ℕ → ℝ) (σ : ℕ → ℝ) (limit : E)
    (hz : Filter.Tendsto z Filter.atTop (nhds limit))
    (hpositive : ∀ i, 0 < lambda (i + 1)) (hσ : ∀ n, σ n = ∑ i ∈ Finset.range n, lambda (i + 1))
    (hdiv : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (σ n)⁻¹ • ∑ i ∈ Finset.range n, lambda (i + 1) • z (i + 1)) Filter.atTop (nhds limit) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hz) (ε / 2) (half_pos hε)
  let B : ℝ := ∑ i ∈ Finset.range N, lambda (i + 1) * ‖z (i + 1) - limit‖
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hpositive i)) (norm_nonneg _)
  have hB : Filter.Tendsto (fun n ↦ B * (σ n)⁻¹) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n ↦ (σ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    simpa using hinv.const_mul B
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hB) (ε / 2) (half_pos hε)
  refine ⟨max (max N K) 1, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hKn : K ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have h1n : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hσpos : 0 < σ n := by
    rw [hσ]
    calc
      0 < lambda (0 + 1) := hpositive 0
      _ ≤ ∑ i ∈ Finset.range n, lambda (i + 1) :=
        Finset.single_le_sum (fun i _ => le_of_lt (hpositive i))
          (Finset.mem_range.mpr (Nat.zero_lt_one.trans_le h1n))
  have hσne : σ n ≠ 0 := ne_of_gt hσpos
  have hhead : B * (σ n)⁻¹ < ε / 2 := by
    have := hK n hKn
    simpa [dist_zero_right, abs_of_nonneg hBnonneg, abs_of_pos hσpos] using this
  rw [dist_eq_norm_sub, weighted_error_rewrite z lambda σ limit hpositive hσ h1n]
  rw [← Finset.sum_range_add_sum_Ico _ hNn, smul_add]
  calc
    ‖(σ n)⁻¹ • ∑ x ∈ Finset.range N, lambda (x + 1) • (z (x + 1) - limit) +
        (σ n)⁻¹ • ∑ x ∈ Finset.Ico N n, lambda (x + 1) • (z (x + 1) - limit)‖
        ≤ ‖(σ n)⁻¹ • ∑ x ∈ Finset.range N, lambda (x + 1) • (z (x + 1) - limit)‖ +
          ‖(σ n)⁻¹ • ∑ x ∈ Finset.Ico N n, lambda (x + 1) • (z (x + 1) - limit)‖ := norm_add_le _ _
    _ < ε := by
      have hheadnorm : ‖(σ n)⁻¹ • ∑ x ∈ Finset.range N, lambda (x + 1) • (z (x + 1) - limit)‖ < ε / 2 := by
        calc
          ‖(σ n)⁻¹ • ∑ x ∈ Finset.range N, lambda (x + 1) • (z (x + 1) - limit)‖
              ≤ (σ n)⁻¹ * B := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσpos)]
                calc
                  (σ n)⁻¹ * ‖∑ x ∈ Finset.range N, lambda (x + 1) • (z (x + 1) - limit)‖
                      ≤ (σ n)⁻¹ * ∑ x ∈ Finset.range N, ‖lambda (x + 1) • (z (x + 1) - limit)‖ :=
                        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt (inv_pos.mpr hσpos))
                  _ = (σ n)⁻¹ * B := by
                    unfold B
                    congr 1
                    apply Finset.sum_congr rfl
                    intro x hx
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpositive x)]
          _ = B * (σ n)⁻¹ := mul_comm _ _
          _ < ε / 2 := hhead
      have htailnorm : ‖(σ n)⁻¹ • ∑ x ∈ Finset.Ico N n, lambda (x + 1) • (z (x + 1) - limit)‖ ≤ ε / 2 := by
        have herrors :
            ∑ x ∈ Finset.Ico N n, lambda (x + 1) * ‖z (x + 1) - limit‖
              ≤ (ε / 2) * ∑ x ∈ Finset.Ico N n, lambda (x + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro x hx
          have hxN : N ≤ x := (Finset.mem_Ico.mp hx).1
          have hxlt : x < n := (Finset.mem_Ico.mp hx).2
          have hxerr : ‖z (x + 1) - limit‖ ≤ ε / 2 := by
            rw [← dist_eq_norm_sub]
            exact le_of_lt (hN (x + 1) (by omega))
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hxerr (le_of_lt (hpositive x))
        have hweights : ∑ x ∈ Finset.Ico N n, lambda (x + 1) ≤ σ n := by
          rw [hσ]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
          · intro x _ _
            exact le_of_lt (hpositive x)
        calc
          ‖(σ n)⁻¹ • ∑ x ∈ Finset.Ico N n, lambda (x + 1) • (z (x + 1) - limit)‖
              = (σ n)⁻¹ * ‖∑ x ∈ Finset.Ico N n, lambda (x + 1) • (z (x + 1) - limit)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσpos)]
          _ ≤ (σ n)⁻¹ * ∑ x ∈ Finset.Ico N n, ‖lambda (x + 1) • (z (x + 1) - limit)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt (inv_pos.mpr hσpos))
          _ = (σ n)⁻¹ * ∑ x ∈ Finset.Ico N n, lambda (x + 1) * ‖z (x + 1) - limit‖ := by
            congr 2
            funext x
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpositive x)]
          _ ≤ (σ n)⁻¹ * ((ε / 2) * ∑ x ∈ Finset.Ico N n, lambda (x + 1)) :=
            mul_le_mul_of_nonneg_left herrors (le_of_lt (inv_pos.mpr hσpos))
          _ ≤ (σ n)⁻¹ * ((ε / 2) * σ n) := by
            apply mul_le_mul_of_nonneg_left
            exact mul_le_mul_of_nonneg_left hweights (le_of_lt (half_pos hε))
            exact le_of_lt (inv_pos.mpr hσpos)
          _ = ε / 2 := by
            calc
              (σ n)⁻¹ * ((ε / 2) * σ n) = (ε / 2) * ((σ n)⁻¹ * σ n) := by ring
              _ = ε / 2 := by simp [hσne]
      linarith
end Guler1991
