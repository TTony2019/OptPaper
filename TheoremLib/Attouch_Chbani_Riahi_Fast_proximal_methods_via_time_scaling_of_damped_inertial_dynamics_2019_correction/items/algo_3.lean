import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.algo_1

/-- Perturbed IPA from `x 0, x 1`, with perturbations of the proximal input. -/
structure IsPerturbedInertialProximalTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (α l : ℕ → ℝ) (e x : ℕ → H) : Prop where
  proper_convex : IsProperConvexFunction Φ
  lowerSemicontinuous : LowerSemicontinuous Φ
  α_nonneg : ∀ k : ℕ, 0 < k → 0 ≤ α k
  α_pos : ∀ k : ℕ, 1 < k → 0 < α k
  l_pos : ∀ k : ℕ, 0 < k → 0 < l k
  step : ∀ k : ℕ, 0 < k →
    IsExtendedProximalPoint Φ (l k) (x k + α k • (x k - x (k - 1)) + e k) (x (k + 1))

/-- With the coefficients of Section 6, the perturbed proximal step is equivalent
to the forced inclusion (6.2). Taking `g = 0` gives (2.8). -/
theorem perturbedIPA_proximal_iff_inclusion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (hΦ : IsProperConvexFunction Φ)
    (_hlsc : LowerSemicontinuous Φ) (α β : ℝ)
    {k : ℕ} (hk : 0 < k) (hden : 0 < (k : ℝ) + α - 1) (hβ : 0 < β)
    (prev curr next g : H) :
    IsExtendedProximalPoint Φ ((k : ℝ) * β / ((k : ℝ) + α - 1))
      (curr + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (curr - prev) +
        ((k : ℝ) / ((k : ℝ) + α - 1)) • g) next ↔
    ∃ ξ ∈ extendedConvexSubdifferential Φ hΦ next,
      (next - 2 • curr + prev) + ((α - 1) / (k : ℝ)) • (next - curr) +
        (1 / (k : ℝ)) • (curr - prev) + β • ξ = g := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl := div_pos (mul_pos hkR hβ) hden
  rw [isExtendedProximalPoint_iff_mem_identityAddScaled Φ hl,
    extendedConvexSubdifferential_eq]
  let D : ℝ := (k : ℝ) + α - 1
  let l : ℝ := (k : ℝ) * β / D
  let y : H := curr + (((k : ℝ) - 1) / D) • (curr - prev) + ((k : ℝ) / D) • g
  change (∃ ξ ∈ ERealFunction.subdifferential Φ next, next + l • ξ = y) ↔ _
  refine exists_congr (fun ξ => and_congr_right (fun _ => ?_))
  have hscale : D / (k : ℝ) ≠ 0 := div_ne_zero hden.ne' hkR.ne'
  have heq :
      ((next - (2 : ℝ) • curr + prev) + ((α - 1) / (k : ℝ)) • (next - curr) +
        (1 / (k : ℝ)) • (curr - prev) + β • ξ) - g =
      (D / (k : ℝ)) • ((next + l • ξ) - y) := by
    dsimp [l, y]
    have hD : D ≠ 0 := hden.ne'
    match_scalars <;> field_simp [hkR.ne', hD] <;> (try dsimp [D]) <;> ring
  rw [two_nsmul, ← two_smul ℝ, ← sub_eq_zero (b := g), heq, smul_eq_zero,
    or_iff_right hscale, sub_eq_zero]
