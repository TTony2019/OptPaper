import Mathlib
import Foundation.Optimization.DescentStructures

/-! Item `ext_def_4`: the value-drop (standard) form of the Kurdyka--Łojasiewicz
property is supplied canonically by Foundation as
`Foundation.Optimization.DescentStructures.HasKLProperty`, placed alongside the
chain-rule form `HasKurdykaLojasiewiczProperty` (the two forms are related but
not definitionally equal).  The paper-local rfl item-marker theorem `ext_def_4`
is dropped; no importer uses the name. -/
recall HasKLProperty
