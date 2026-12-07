import Foundation.SetValued.Yosida
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.ext_def_1

open scoped Pointwise

/-! The relation-valued Yosida regularization (avoiding a choice of resolvent selection) is
supplied canonically by `Foundation.SetValued.Yosida` as
`SetValuedOperator.yosidaRegularization`. -/
recall SetValuedOperator.yosidaRegularization

/-! The resolvent equation `(A_λ)_μ = A_(λ+μ)` of Proposition 1 is supplied canonically by
`Foundation.SetValued.Resolvent` as `SetValuedOperator.resolvent_equation_and_parameter_estimate`,
in the equivalent selection form `J_λ x = J_μ ((μ/λ) • x + (1 - μ/λ) • J_λ x)` (no maximal
monotonicity hypothesis needed). -/
recall SetValuedOperator.resolvent_equation_and_parameter_estimate
