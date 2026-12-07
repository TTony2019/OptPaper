import Mathlib
import Foundation.Convex.MoreauEnvelope
import Foundation.Convex.ProximalOperator

/-! The Moreau envelope and proximal points are supplied canonically by
`Foundation.Convex.MoreauEnvelope` and `Foundation.Convex.ProximalOperator`:
`ERealFunction.moreauEnvelope` (`{}^[γ] f`, arbitrary positive `γ`) for the
envelope, and `ERealFunction.proximalPoints` / `ERealFunction.IsProxPoint`
(unit parameter) for proximal points.  The paper's local `ell`-parameterized
variants were unused. -/
recall ERealFunction.moreauEnvelope
recall ERealFunction.proximalPoints
recall ERealFunction.IsProxPoint
