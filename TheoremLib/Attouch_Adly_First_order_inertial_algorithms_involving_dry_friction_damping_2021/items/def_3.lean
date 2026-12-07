import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_3
import Foundation.Convex.MoreauEnvelope
import Foundation.Convex.ProximalOperator

open ERealFunction


/-- The gradient of the Moreau envelope of positive index. -/
theorem moreauEnvelope_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → EReal) (lam : ℝ) (hlam : 0 < lam) (prox : H → H)
    (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F)
    (hprox : ∀ x, prox x ∈ proximalPoints ((⟨lam, hlam⟩ : PosReal) • properIoi F hproper) x)
    (hstationary : ∀ x, 0 ∈ (fun u => lam • u + prox x - x) ''
      subdifferential F (prox x)) :
    ∀ x, HasGradientAt (fun z => (({}^[⟨lam, hlam⟩] F) z).toReal)
      (lam⁻¹ • (x - prox x)) x := by
  rcases proximal_mapping_moreau_facts F lam hlam hproper hconvex hlsc with
    ⟨hunique, _, q, envelope, hq, henvelope, hgradient, _⟩
  have hprox_eq : ∀ x, prox x = q x := by
    intro x
    exact (hunique x).unique ⟨hprox x, hstationary x⟩ (hq x)
  have henvelope_eq : envelope = ({}^[⟨lam, hlam⟩] F) := by
    funext x
    exact henvelope x
  intro x
  simpa [henvelope_eq, hprox_eq x] using hgradient x
