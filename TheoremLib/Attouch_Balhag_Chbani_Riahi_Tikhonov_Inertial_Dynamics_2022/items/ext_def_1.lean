import Foundation.SetValued.Yosida

open scoped Pointwise

/-! `yosidaRegularization` is supplied canonically by
`Foundation.SetValued.Yosida` (`SetValuedOperator.yosidaRegularization`), matching the
paper's Yosida approximation `A_λ := (I - J_λ) / λ` of index `λ` for a maximally monotone
operator `A`. -/
recall SetValuedOperator.yosidaRegularization
