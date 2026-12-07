import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_4

/-- IPAHDD-CDC with free initial points `x 0` and `x 1`. -/
def algo_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (g q : H → Set.Ioi (⊥ : EReal))
    (hg : g ∈ Γ₀(H)) (hq : q ∈ Γ₀(H))
    (φ : H → ℝ) (hφ : φ.toEReal ∈ Γ₀(H))
    (h γ β : ℝ) (lam : ERealFunction.PosReal) (hstep : 0 < h / (1 + γ * h)) : Prop :=
  let proxG := ERealFunction.scaledProximityOperator g hg lam
  let proxQ := ERealFunction.scaledProximityOperator q hq lam
  let proxφ := ERealFunction.scaledProximityOperator φ.toEReal hφ ⟨h / (1 + γ * h), hstep⟩
  ∀ k : ℕ,
    y (k + 1) = h⁻¹ • (x (k + 1) - x k) - (β / (lam : ℝ)) •
      (proxG (x k) - proxQ (x k)) ∧
    x (k + 2) = x (k + 1) + (β * h / (lam : ℝ)) •
      (proxG (x (k + 1)) - proxQ (x (k + 1))) + h • proxφ
      ((1 + γ * h)⁻¹ • y (k + 1) -
        (((γ * β - 1) * h) / ((lam : ℝ) * (1 + γ * h))) •
          (proxG (x (k + 1)) - proxQ (x (k + 1))))
