import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

/-- A point realizing the proximal minimization problem. -/
def IsProximalPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (ρ : ℝ) (x z : H) : Prop :=
  0 < ρ ∧ (∀ w, f w ≠ ⊥) ∧
    ∀ w, f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      f w + ((‖w - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal)

/-- The proximal mapping in (1.2), on the inputs with a unique proximal point. -/
noncomputable def proximalMapping {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (_hf : ∀ w, f w ≠ ⊥) (ρ : ℝ)
    (x : {x : H // ∃! z, IsProximalPoint f ρ x z}) : H :=
  Classical.choose x.property.exists

theorem proximalMapping_isProximalPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hf : ∀ w, f w ≠ ⊥) (ρ : ℝ)
    (x : {x : H // ∃! z, IsProximalPoint f ρ x z}) :
    IsProximalPoint f ρ x.val (proximalMapping f hf ρ x) := by
  exact Classical.choose_spec x.property.exists

theorem eq_proximalMapping_of_isProximalPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hf : ∀ w, f w ≠ ⊥) (ρ : ℝ)
    (x : {x : H // ∃! z, IsProximalPoint f ρ x z}) {z : H}
    (hz : IsProximalPoint f ρ x.val z) : z = proximalMapping f hf ρ x := by
  exact x.property.unique hz (proximalMapping_isProximalPoint f hf ρ x)

end Guler1991
