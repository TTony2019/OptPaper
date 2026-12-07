import Mathlib

/-- Growth condition `(H_{β}^{+})` of Definition 3.2. -/
def SatisfiesGrowthConditionPlus (α : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ k₁ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ≥ k₁,
    β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) / ((k + 1 : ℕ) : ℝ)^2 * β k

/-- Growth condition `(H_{β})`, obtained by setting `ρ = 0` in the coefficient. -/
def SatisfiesGrowthCondition (α : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ k₁ : ℕ, ∀ k ≥ k₁,
    β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + (α - 1)) / ((k + 1 : ℕ) : ℝ)^2 * β k

/-- The quantity `Γ_k` in equation (3.4). -/
def growthGamma (α : ℝ) (β : ℕ → ℝ) (k : ℕ) : ℝ :=
  -((k + 1 : ℕ) : ℝ)^2 * β (k + 1) + (k : ℝ)^2 * β k + (α - 1) * (k : ℝ) * β k

theorem growthBound_iff_le_growthGamma (α ρ : ℝ) (β : ℕ → ℝ) (k : ℕ) :
    β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) / ((k + 1 : ℕ) : ℝ)^2 * β k ↔
      ρ * (α - 1) * (k : ℝ) * β k ≤ growthGamma α β k := by
  have hpos : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  unfold growthGamma
  constructor <;> intro h <;> linarith only [h]

theorem satisfiesGrowthConditionPlus_iff_growthGamma (α : ℝ) (β : ℕ → ℝ) :
    SatisfiesGrowthConditionPlus α β ↔
      ∃ k₁ : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ≥ k₁,
        ρ * (α - 1) * (k : ℝ) * β k ≤ growthGamma α β k := by
  simp only [SatisfiesGrowthConditionPlus, growthBound_iff_le_growthGamma]
