import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1

namespace AttouchBalhagChbaniRiahi2022

open scoped Topology

/-- The parameter range in the controlled-decay condition `(CD)_λ`. -/
def ControlledDecayParameter (δ ell : ℝ) : Prop :=
  (0 < δ ∧ δ ≤ 2 ∧ δ / 2 < ell ∧ ell < δ) ∨
  (2 < δ ∧ (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < ell ∧ ell < δ)

/-- Controlled decay: `ε` is nonincreasing on `[t0, +∞[` and, after some time, `(1 / sqrt ε)'`
has the stated upper bound. -/
def ControlledDecay (t0 δ ell : ℝ) (ε : ℝ → ℝ) : Prop :=
  AntitoneOn ε (Set.Ici t0) ∧ ControlledDecayParameter δ ell ∧ ∃ t1 ≥ t0, ∀ t ≥ t1,
    DifferentiableAt ℝ (fun s => 1 / Real.sqrt (ε s)) t ∧
    deriv (fun s => 1 / Real.sqrt (ε s)) t ≤ min (2 * ell - δ) (δ - ell)

end AttouchBalhagChbaniRiahi2022
