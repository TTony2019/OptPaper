import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_5

namespace AttouchBalhagChbaniRiahi2022

/-- The nonsmooth Moreau envelope together with its proximal-point characterization. -/
structure MoreauData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (θ : ℝ) where
  theta_pos : 0 < θ
  proper : ERealFunction.IsProper f
  lower_semicontinuous : LowerSemicontinuous f
  convex_epigraph : Convex ℝ (ERealFunction.epigraph f)
  envelope : H → ℝ
  proximalPoint : H → H
  gradient : H → H
  gradient_formula : ∀ x, gradient x = θ⁻¹ • (x - proximalPoint x)
  gradient_lipschitz : ∀ x y, ‖gradient x - gradient y‖ ≤ θ⁻¹ * ‖x - y‖
  envelope_convex : ConvexOn ℝ Set.univ envelope
  envelope_differentiable : Differentiable ℝ envelope
  envelope_formula : ∀ x, f (proximalPoint x) + ‖x - proximalPoint x‖ ^ 2 / (2 * θ) = envelope x
  infimum_preserved : sInf (Set.range f) = sInf (Set.range envelope)
  minimizers_preserved : {x | envelope x = sInf (Set.range envelope)} =
    {x | f x = sInf (Set.range f)}

end AttouchBalhagChbaniRiahi2022
