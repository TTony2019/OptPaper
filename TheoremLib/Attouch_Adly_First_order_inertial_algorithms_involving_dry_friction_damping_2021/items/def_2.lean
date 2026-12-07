import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import Foundation.Convex.ProximalOperator

open ERealFunction

/-!
The proximal mapping of Definition 2 is supplied canonically by Foundation as the scaled
proximity operator `Prox[γ, f, hf]` of `Foundation.Convex.ProximalOperator`, applied with
`γ = ⟨λ, hλ⟩` (the positive index), `f = φ.toEReal` (the potential coerced to the extended
reals), and `hf : φ.toEReal ∈ Γ₀(H)` (convexity, lower semicontinuity, properness). All
statements in this paper use that definition directly, together with Foundation's
`IsProxPoint` / `proximityOperator_isProxPoint` / `eq_proximityOperator_of_isProxPoint`.
-/
