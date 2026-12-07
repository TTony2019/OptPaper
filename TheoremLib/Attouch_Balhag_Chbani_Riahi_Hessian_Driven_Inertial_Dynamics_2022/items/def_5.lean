import Mathlib

namespace AttouchBalhagChbaniRiahi2022

/-- The coefficient `w = b - β' - β/t` in the `γ(t)=α/t` specialization. -/
noncomputable def wCoefficient (b β : ℝ → ℝ) (t : ℝ) : ℝ :=
  b t - deriv β t - β t / t

end AttouchBalhagChbaniRiahi2022
