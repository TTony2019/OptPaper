import Mathlib

/-! Formal Taylor truncation is arithmetic in powers of the step, modulo h³.
The residual polynomial is calculated from the scheme; it contains no field
asserting the desired ODE. An ODE means setting this computed polynomial to zero.
Analytic remainder estimates are separate from this formal coefficient calculation. -/
namespace ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Jet2 (H : Type*) := Fin 3 → H

def scalar (a b c : ℝ) : Jet2 ℝ := ![a,b,c]
def vector (a b c : H) : Jet2 H := ![a,b,c]

/-- Multiplication of Taylor coefficients with all degrees ≥ 3 discarded. -/
def scale (a : Jet2 ℝ) (v : Jet2 H) : Jet2 H :=
  ![a 0 • v 0, a 0 • v 1 + a 1 • v 0,
    a 0 • v 2 + a 1 • v 1 + a 2 • v 0]

def evaluate (h : ℝ) (v : Jet2 H) : H := v 0 + h • v 1 + h^2 • v 2

def orderOne (h : ℝ) (v : Jet2 H) : H := v 0 + h • v 1

/-- Evaluation of a truncated product differs from the exact product by the
explicit discarded cubic and quartic terms. -/
theorem scale_remainder (h : ℝ) (a : Jet2 ℝ) (v : Jet2 H) :
    evaluate h (scale a v) =
      (a 0+h*a 1+h^2*a 2) • evaluate h v -
        h^3 • (a 1 • v 2+a 2 • v 1) - h^4 • (a 2 • v 2) := by
  simp [evaluate,scale]
  module

/-- A C² residual has its genuine second-order Taylor polynomial with Peano
remainder o(h²). C² alone does not claim the stronger O(h³) remainder. -/
theorem actual_taylor_remainder (F : ℝ → H) (hF : ContDiff ℝ 2 F) :
    (fun h => F h-taylorWithinEval F 2 Set.univ 0 h)
      =o[nhds (0 : ℝ)] (fun h => h^2) := by
  simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ)) hF

end ComparativeTaylor
