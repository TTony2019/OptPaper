import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_3

namespace AttouchBalhagChbaniRiahi2022

/-- The auxiliary velocity in the Lyapunov energy. -/
def energyVelocity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (τ : ℝ → ℝ) (x xe dx : ℝ → H) (t : ℝ) : H :=
  τ t • (x t - xe t) + dx t

/-- Energy `E` from equations (18)--(19). -/
noncomputable def energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε τ : ℝ → ℝ) (x xe dx : ℝ → H) (t : ℝ) : ℝ :=
  regularizedFunction f ε t (x t) - regularizedFunction f ε t (xe t) +
    ‖energyVelocity τ x xe dx t‖ ^ 2 / 2

/-- The paper's Lyapunov energy is nonnegative. -/
def IsEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε τ : ℝ → ℝ) (x xe dx : ℝ → H) : Prop :=
  ∀ t, 0 ≤ energy f ε τ x xe dx t

end AttouchBalhagChbaniRiahi2022
