import Mathlib
import Foundation.Differentiation.ODE

/-! Item `ext_lem_2`: the integral Gronwall--Bellman (sqrt) estimate and its
  sqrt-energy companion are supplied canonically by Foundation
  (`integral_gronwall_sqrt_inequality`, `integral_gronwall_sqrt_energy_le`,
  both in `Foundation.Differentiation.ODE`); this file recalls them.  The
  Foundation names differ from the paper's item names (`ext_lem_2`,
  `ext_lem_2_sqrt_energy_le`).  Downstream items use the Foundation names. -/

recall integral_gronwall_sqrt_inequality

recall integral_gronwall_sqrt_energy_le
