import Mathlib.Tactic
import Foundation.SetValued.Minty
import Foundation.SetValued.Yosida

open scoped Pointwise

namespace AttouchSvaiter2011

open SetValuedOperator

/-- Proposition 2.3: the resolvent equation and its parameter Lipschitz estimate. -/
theorem resolvent_parameter_estimate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SetValuedOperator H H) (hT : T.IsMaximalMonotone) :
    ∀ (lambda mu : ℝ) (hlambda : 0 < lambda) (hmu : 0 < mu) (x : H),
      resolventMap T hT lambda hlambda x =
        resolventMap T hT mu hmu ((mu / lambda) • x +
          (1 - mu / lambda) • resolventMap T hT lambda hlambda x) ∧
      ‖resolventMap T hT lambda hlambda x - resolventMap T hT mu hmu x‖ ≤
        |lambda - mu| * ‖yosidaRegularization T hT lambda hlambda x‖ ∧
      ∀ (delta Lambda : ℝ) (hdelta : 0 < delta) (_ : delta < Lambda) (l m : ℝ)
        (hl : l ∈ Set.Icc delta Lambda) (hm : m ∈ Set.Icc delta Lambda),
        ‖resolventMap T hT l (lt_of_lt_of_le hdelta hl.1) x -
          resolventMap T hT m (lt_of_lt_of_le hdelta hm.1) x‖ ≤
          |l - m| * ‖yosidaRegularization T hT delta hdelta x‖ := by
  intro lambda mu hlambda hmu x
  let J := maximal_monotone_resolvent_choice T hT
  have hJ : ∀ rho : ℝ, 0 < rho → ∀ y : H, J rho y ∈ J[(rho • T)] y := by
    intro rho hrho y
    exact maximal_monotone_resolvent_choice_mem T hT rho hrho y
  rcases SetValuedOperator.resolvent_equation_and_parameter_estimate T hT.1 J hJ
      lambda mu hlambda hmu x with ⟨hres, hparam⟩
  have hres' : resolventMap T hT lambda hlambda x =
      resolventMap T hT mu hmu ((mu / lambda) • x +
        (1 - mu / lambda) • resolventMap T hT lambda hlambda x) := by
    simpa [J, maximal_monotone_resolvent_choice, hlambda, hmu] using hres
  have hparam' : ‖resolventMap T hT lambda hlambda x - resolventMap T hT mu hmu x‖ ≤
      |lambda - mu| * ‖yosidaRegularization T hT lambda hlambda x‖ := by
    simpa [J, maximal_monotone_resolvent_choice, hlambda, hmu, yosidaRegularization] using hparam
  refine ⟨hres', hparam', ?_⟩
  intro delta Lambda hdelta hdeltaLambda l m hl hm
  have hlpos : 0 < l := lt_of_lt_of_le hdelta hl.1
  have hmpos : 0 < m := lt_of_lt_of_le hdelta hm.1
  have hparam_lm := (SetValuedOperator.resolvent_equation_and_parameter_estimate T hT.1 J hJ
      l m hlpos hmpos x).2
  have hparam_lm' : ‖resolventMap T hT l hlpos x - resolventMap T hT m hmpos x‖ ≤
      |l - m| * ‖yosidaRegularization T hT l hlpos x‖ := by
    simpa [J, maximal_monotone_resolvent_choice, hlpos, hmpos, yosidaRegularization] using hparam_lm
  exact hparam_lm'.trans
    (mul_le_mul_of_nonneg_left
      (yosidaRegularization_norm_antitone T hT x hdelta hl.1)
      (abs_nonneg _))

end AttouchSvaiter2011
