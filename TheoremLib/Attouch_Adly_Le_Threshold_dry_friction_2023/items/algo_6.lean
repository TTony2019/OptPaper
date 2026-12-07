import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_3
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6

/-- IPAHDD-C for a nonsmooth objective, with free initial points `x 0` and `x 1`. -/
def algo_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y w : ℕ → H) (f : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (φ : H → ℝ) (hφ : φ.toEReal ∈ Γ₀(H))
    (h γ β : ℝ) (lam : ERealFunction.PosReal) (hstep : 0 < h / (1 + γ * h)) : Prop :=
  let proxF := ERealFunction.scaledProximityOperator f hf lam
  let proxφ := ERealFunction.scaledProximityOperator φ.toEReal hφ ⟨h / (1 + γ * h), hstep⟩
  ∀ k : ℕ,
    y (k + 1) = h⁻¹ • (x (k + 1) - x k) + (β / (lam : ℝ)) • (x (k + 1) - proxF (x k)) ∧
    w (k + 1) = (1 + γ * h)⁻¹ • y (k + 1) +
      (((γ * β - 1) * h) / ((1 + γ * h) * (lam : ℝ))) • (x (k + 1) - proxF (x (k + 1))) ∧
    x (k + 2) = x (k + 1) - (β * h / (lam : ℝ)) • (x (k + 1) - proxF (x (k + 1))) +
      h • proxφ (w (k + 1))
