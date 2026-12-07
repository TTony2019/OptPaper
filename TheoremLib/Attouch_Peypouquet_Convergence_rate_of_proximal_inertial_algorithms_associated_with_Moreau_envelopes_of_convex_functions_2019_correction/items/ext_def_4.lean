import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

/-- A trajectory solving the regularized inertial gradient system (1.1). -/
def SolvesRegularizedInertialGradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ α : ℝ) (Φ : H → EReal) (ell : ℝ → ℝ)
    (M : ∀ t : Set.Ici t₀, ExtendedMoreauData H Φ (ell t))
    (x : Set.Ici t₀ → H) (x₀ v₀ : H) : Prop :=
  0 < t₀ ∧ x ⟨t₀, Set.self_mem_Ici⟩ = x₀ ∧
    ∃ X V : ℝ → H, (∀ t : Set.Ici t₀, X t = x t) ∧ V t₀ = v₀ ∧
      ∀ t : Set.Ici t₀, HasDerivWithinAt X (V t) (Set.Ici t₀) t ∧
        ∃ a : H, HasDerivWithinAt V a (Set.Ici t₀) t ∧
          a + (α / (t : ℝ)) • V t + (M t).gradient (x t) = 0
