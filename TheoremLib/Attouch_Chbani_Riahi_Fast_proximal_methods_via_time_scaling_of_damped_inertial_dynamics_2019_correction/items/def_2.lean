import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_5

/-- Growth condition `(H_{β,θ}^{+})` of Definition 7.2. -/
def SatisfiesThetaGrowthConditionPlus (α θ : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ k₁ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ≥ k₁,
    β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - θ - ρ * (α - 1)) /
      (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k
