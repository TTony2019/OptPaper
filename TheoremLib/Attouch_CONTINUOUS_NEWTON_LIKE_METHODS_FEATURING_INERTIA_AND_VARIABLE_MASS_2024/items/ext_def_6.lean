import Mathlib
import Foundation.Convex.Coercive

/-! The paper's `IsCoercive` (all sublevel sets bounded) is supplied canonically by
`Foundation.Convex.Coercive` as `ERealFunction.Coercive` (Bauschke–Combettes
Definition 11.11 (1): values tend to `+∞` along the cobounded filter). -/
recall ERealFunction.Coercive
