import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_2

open ERealFunction

/-- Discrete inclusion (2.8) with a designated subgradient at every update.
The algebraic inclusion permits zero extrapolation, including at `k = 1`. -/
def SatisfiesDiscreteIPAInclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (α : ℝ) (β a l : ℕ → ℝ) (Φ : H → EReal) (x ξ : ℕ → H) : Prop :=
  IsProperConvexFunction Φ ∧ ∀ k : ℕ, 0 < k →
    (k : ℝ) + α - 1 ≠ 0 ∧ 0 < l k ∧
    a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
    l k = (k : ℝ) * β k / ((k : ℝ) + α - 1) ∧
      ξ k ∈ subdifferential Φ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / k) • (x k - x (k - 1)) + β k • ξ k = 0

/-- At a step with positive proximal parameter, proximal optimality is equivalent to the
existence of a subgradient satisfying (2.8). -/
theorem discreteIPA_proximal_iff_inclusion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → EReal)
    (hΦ : IsProperConvexFunction Φ) (α : ℝ) (β : ℝ)
    {k : ℕ} (hk : 0 < k) (hden : (k : ℝ) + α - 1 ≠ 0)
    (hl : 0 < (k : ℝ) * β / ((k : ℝ) + α - 1)) (prev curr next : H) :
    IsExtendedProximalPoint Φ ((k : ℝ) * β / ((k : ℝ) + α - 1))
      (curr + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (curr - prev)) next ↔
    ∃ ξ ∈ extendedConvexSubdifferential Φ hΦ next,
      (next - 2 • curr + prev) + ((α - 1) / (k : ℝ)) • (next - curr) +
        (1 / (k : ℝ)) • (curr - prev) + β • ξ = 0 := by
  rw [isExtendedProximalPoint_iff_mem_identityAddScaled Φ hl,
    extendedConvexSubdifferential_eq]
  let a : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + α - 1)
  let l : ℝ := (k : ℝ) * β / ((k : ℝ) + α - 1)
  change (∃ ξ ∈ subdifferential Φ next, next + l • ξ = curr + a • (curr - prev)) ↔ _
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hscale : (((k : ℝ) + α - 1) / (k : ℝ)) ≠ 0 := div_ne_zero hden hkR
  have hstep (ξ : H) :
      next + l • ξ = curr + a • (curr - prev) ↔
      (next - 2 • curr + prev) + ((α - 1) / (k : ℝ)) • (next - curr) +
        (1 / (k : ℝ)) • (curr - prev) + β • ξ = 0 := by
    have heq :
        (next - (2 : ℝ) • curr + prev) + ((α - 1) / (k : ℝ)) • (next - curr) +
        (1 / (k : ℝ)) • (curr - prev) + β • ξ =
          (((k : ℝ) + α - 1) / (k : ℝ)) • ((next + l • ξ) - (curr + a • (curr - prev))) := by
      dsimp [a, l]
      match_scalars <;> field_simp [hkR, hden] <;> ring
    rw [two_nsmul, ← two_smul ℝ, heq, smul_eq_zero, or_iff_right hscale, sub_eq_zero]
  exact exists_congr (fun ξ => and_congr_right (fun _ => hstep ξ))
