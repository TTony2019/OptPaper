import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Analysis.Semicontinuity
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_3

/-- The argmin set defining `prox_{s g}(u)`. -/
def proximalOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H → EReal) (_hg : ERealFunction.IsProper g)
    (_hgc : IsERealConvex g) (_hlsc : LowerSemicontinuous g) (s : ℝ) (_hs : 0 < s) (u : H) :
    Set H :=
  {z | IsMinOn (fun z => g z + ((‖z - u‖ ^ 2 / (2 * s) : ℝ) : EReal)) Set.univ z}
