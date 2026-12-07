import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1

namespace AttouchBalhagChbaniRiahi2022

/-- The Tikhonov-regularized objective `φ_t(x) = f(x) + ε(t)‖x‖²/2`. -/
noncomputable def regularizedFunction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ) (x : H) : ℝ :=
  f x + ε t / 2 * ‖x‖ ^ 2

/-- The argmin set defining the viscosity minimizer at time `t`. -/
def viscosityMinimizers {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ) : Set H :=
  {x | ∀ y, regularizedFunction f ε t x ≤ regularizedFunction f ε t y}

/-- The unique argmin of the Tikhonov-regularized objective. -/
noncomputable def viscosityMinimizer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ)
    (hunique : ∃! x, x ∈ viscosityMinimizers f ε t) :
    {x : H // x ∈ viscosityMinimizers f ε t} := ⟨hunique.choose, hunique.choose_spec.1⟩

theorem viscosityMinimizer_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ)
    (hunique : ∃! x, x ∈ viscosityMinimizers f ε t) :
    (viscosityMinimizer f ε t hunique).1 ∈ viscosityMinimizers f ε t :=
  (viscosityMinimizer f ε t hunique).2

/-- The properties of the paper's selected Tikhonov minimizer. -/
theorem viscosity_minimizer_characterization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (xe : ℝ → H) (t0 : ℝ)
    (hunique : ∀ t, ∃! x, x ∈ viscosityMinimizers f ε t)
    (hxe : ∀ t, xe t = (viscosityMinimizer f ε t (hunique t)).1) :
    ∀ t ≥ t0, xe t = (viscosityMinimizer f ε t (hunique t)).1 ∧
      xe t ∈ viscosityMinimizers f ε t ∧
      ∀ y ∈ viscosityMinimizers f ε t, y = xe t := by
  intro t _
  refine ⟨hxe t, ?_, ?_⟩
  · rw [hxe t]
    exact viscosityMinimizer_mem f ε t (hunique t)
  · intro y hy
    exact (hunique t).unique hy ((viscosityMinimizer f ε t (hunique t)).2) |>.trans (hxe t).symm

end AttouchBalhagChbaniRiahi2022
