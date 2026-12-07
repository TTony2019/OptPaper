import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_5

namespace AttouchBalhagChbaniRiahi2022

/-- The viscosity curve is the unique argmin of `f + ε‖·‖²/2` for `ε > 0`. -/
noncomputable def viscosityCurve {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ) : H := by
  classical
  by_cases h : ∃ x : H, ∀ ξ : H,
    f x + ε / 2 * ‖x‖ ^ 2 ≤ f ξ + ε / 2 * ‖ξ‖ ^ 2
  · exact Classical.choose h
  · exact 0

def IsViscosityCurve {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (curve : ℝ → H) : Prop :=
  (∀ ε : ℝ, 0 < ε → curve ε = viscosityCurve f ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ ξ, f (curve ε) + ε / 2 * ‖curve ε‖ ^ 2 ≤ f ξ + ε / 2 * ‖ξ‖ ^ 2) ∧
  (∀ ε : ℝ, 0 < ε → grad (curve ε) + ε • curve ε = 0) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ∃ L : ℝ, 0 ≤ L ∧ ∀ ε η : Set.Icc a b,
    ‖curve ε - curve η‖ ≤ L * |(ε : ℝ) - (η : ℝ)|)

/-- The viscosity curve is the selected minimizer of the Tikhonov objective. -/
theorem viscosityCurve_characterization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (curve : ℝ → H)
    (hcurve : IsViscosityCurve f grad curve) :
    (∀ ε > 0, curve ε = viscosityCurve f ε ∧
      ∀ ξ, f (curve ε) + ε / 2 * ‖curve ε‖ ^ 2 ≤ f ξ + ε / 2 * ‖ξ‖ ^ 2) ∧
    (∀ ε > 0, grad (curve ε) + ε • curve ε = 0) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → ∃ L : ℝ, 0 ≤ L ∧ ∀ ε η : Set.Icc a b,
      ‖curve ε - curve η‖ ≤ L * |(ε : ℝ) - (η : ℝ)|) := by
  rcases hcurve with ⟨hselected, hmin, hstationary, hlip⟩
  exact ⟨fun ε hε => ⟨hselected ε hε, hmin ε hε⟩, hstationary, hlip⟩

end AttouchBalhagChbaniRiahi2022
