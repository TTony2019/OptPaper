import Foundation.Differentiation.MoreauGradient

/-! Item `lem_2` (Lemma 3): the derivative formula for the Moreau envelope is supplied
canonically by `Foundation.Differentiation.MoreauGradient`
(`ERealFunction.moreau_parameter_hasDerivAt` and `ERealFunction.moreauEnvelope_deriv`);
this file recalls them.  The paper's bundled `structure MoreauEnvelopeFamily` is not
promoted: the data functions `envelope`, `gradient`, `φ`, `p` are explicit parameters
and their properties (Moreau formula, gradient formula, scaled-derivative hypothesis,
continuity of the gradient on `γ > 0`) are direct hypotheses of the Foundation
theorems. -/
recall ERealFunction.moreau_parameter_hasDerivAt
recall ERealFunction.moreauEnvelope_deriv
