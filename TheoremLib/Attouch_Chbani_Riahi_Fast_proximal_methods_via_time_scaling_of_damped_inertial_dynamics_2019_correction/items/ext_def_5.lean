import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_2

open ERealFunction

/-- Theta-parametrized discrete inclusion (7.2) with a designated subgradient at every
update. The algebraic inclusion permits nonpositive extrapolation. -/
def SatisfiesThetaIPAInclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (α θ : ℝ) (β a l : ℕ → ℝ) (Φ : H → EReal) (x ξ : ℕ → H) : Prop :=
  IsProperConvexFunction Φ ∧ ∀ k : ℕ, 0 < k →
    (k : ℝ) + α - θ ≠ 0 ∧ 0 < l k ∧
    a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
    l k = (k : ℝ) * β k / ((k : ℝ) + α - θ) ∧
      ξ k ∈ subdifferential Φ (x (k + 1)) ∧
      (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0

/-- At a step with positive proximal parameter, proximal optimality is equivalent to the
existence of a subgradient satisfying (7.2). -/
theorem thetaIPA_proximal_iff_inclusion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → EReal)
    (hΦ : IsProperConvexFunction Φ) (α θ : ℝ) (β : ℝ)
    {k : ℕ} (hk : 0 < k) (hden : (k : ℝ) + α - θ ≠ 0)
    (hl : 0 < (k : ℝ) * β / ((k : ℝ) + α - θ)) (prev curr next : H) :
    IsExtendedProximalPoint Φ ((k : ℝ) * β / ((k : ℝ) + α - θ))
      (curr + (((k : ℝ) - θ) / ((k : ℝ) + α - θ)) • (curr - prev)) next ↔
    ∃ ξ ∈ extendedConvexSubdifferential Φ hΦ next,
      (k : ℝ) • (next - 2 • curr + prev) + (α - θ) • (next - curr) +
        θ • (curr - prev) + ((k : ℝ) * β) • ξ = 0 := by
  rw [isExtendedProximalPoint_iff_mem_identityAddScaled Φ hl,
    extendedConvexSubdifferential_eq]
  let a : ℝ := ((k : ℝ) - θ) / ((k : ℝ) + α - θ)
  let l : ℝ := (k : ℝ) * β / ((k : ℝ) + α - θ)
  change (∃ ξ ∈ subdifferential Φ next, next + l • ξ = curr + a • (curr - prev)) ↔ _
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hscale : ((k : ℝ) + α - θ) ≠ 0 := hden
  have hstep (ξ : H) :
      next + l • ξ = curr + a • (curr - prev) ↔
      (k : ℝ) • (next - 2 • curr + prev) + (α - θ) • (next - curr) +
        θ • (curr - prev) + ((k : ℝ) * β) • ξ = 0 := by
    have heq :
        (k : ℝ) • (next - (2 : ℝ) • curr + prev) + (α - θ) • (next - curr) +
        θ • (curr - prev) + ((k : ℝ) * β) • ξ =
          ((k : ℝ) + α - θ) • ((next + l • ξ) - (curr + a • (curr - prev))) := by
      dsimp [a, l]
      match_scalars <;> field_simp [hkR, hden] <;> ring
    rw [two_nsmul, ← two_smul ℝ, heq, smul_eq_zero, or_iff_right hscale, sub_eq_zero]
  exact exists_congr (fun ξ => and_congr_right (fun _ => hstep ξ))
