import Mathlib.Tactic

namespace AttouchSvaiter2011

open Filter Topology

/-- Remark 3.15: the Moreau--Yosida estimates transfer envelope-value convergence
to convergence of the original objective along the associated trajectory. -/
theorem moreau_yosida_gradient_flow_remark
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f f_mu : H → EReal) (x z : ℝ → H) (J_mu : H → H) :
    (∀ t, x t = J_mu (z t)) →
    Tendsto (fun t => f_mu (z t)) atTop (𝓝 (sInf (Set.range f))) →
    (∀ t, sInf (Set.range f) ≤ f (J_mu (z t))) →
    (∀ t, f (J_mu (z t)) ≤ f_mu (z t)) →
    Tendsto (fun t => f (x t)) atTop (𝓝 (sInf (Set.range f))) := by
  intro hxJ hEnvelope hLower hUpper
  let m : EReal := sInf (Set.range f)
  have hLowerX : (fun _ : ℝ => m) ≤ fun t => f (x t) := by
    intro t
    calc
      m ≤ f (J_mu (z t)) := hLower t
      _ = f (x t) := by rw [hxJ t]
  have hUpperX : (fun t => f (x t)) ≤ fun t => f_mu (z t) := by
    intro t
    calc
      f (x t) = f (J_mu (z t)) := by rw [hxJ t]
      _ ≤ f_mu (z t) := hUpper t
  have hConst : Tendsto (fun _ : ℝ => m) atTop (𝓝 m) := tendsto_const_nhds
  simpa [m] using
    tendsto_of_tendsto_of_tendsto_of_le_of_le hConst hEnvelope hLowerX hUpperX

end AttouchSvaiter2011
