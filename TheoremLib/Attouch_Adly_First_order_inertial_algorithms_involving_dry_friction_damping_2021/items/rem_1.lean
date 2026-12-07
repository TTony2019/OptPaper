import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import Foundation.Convex.ProximalOperator

open ERealFunction

/- The vanishing of the scaled proximal point at `0` under the scaled subgradient inclusion
`λ⁻¹ • z ∈ ∂φ(0)` is supplied canonically by Foundation as
`proximityOperator_eq_zero_of_inv_smul_mem_subdifferential`. -/

set_option linter.unusedVariables false in
/-- Finite-dimensional interior dry friction also forces finite convergence. -/
theorem finite_dimensional_interior_implies_finite_convergence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (x : ℕ → H) (grad : H → H) (phi f : H → ℝ) (xInf : H) (r h gamma L : ℝ)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hDF : HasDryFrictionAtRadius phi r)
    (_hr : 0 < r)
    (hf_phi : phi.toEReal ∈ Γ₀(H))
    (hlower : ∃ c, ∀ z, c ≤ f z) (hL : 0 ≤ L) (hLip : LipschitzWith ⟨L, hL⟩ grad)
    (hparams : 0 < h ∧ 0 < gamma ∧ h ≤ 2 * gamma / L)
    (hupdate : ∀ k : ℕ, 1 ≤ k → x (k + 1) = x k + h •
      Prox[⟨h / (1 + h * gamma), by
        rcases hparams with ⟨hh, hgamma, _⟩
        exact div_pos hh (by nlinarith [mul_pos hh hgamma])⟩,
        phi.toEReal, hf_phi]
      ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
        (h / (1 + h * gamma)) • grad (x k)))
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xInf))
    (hinterior : -grad xInf ∈ interior (subdifferential (fun x => (phi x : EReal)) 0)) :
    ∃ k0, ∀ k ≥ k0, x k = xInf := by
  rcases hparams with ⟨hh, hgamma, hstep⟩
  have hone : 0 < 1 + h * gamma := by nlinarith [mul_pos hh hgamma]
  let lam : ℝ := h / (1 + h * gamma)
  have hlam : 0 < lam := div_pos hh hone
  have hprev : Filter.Tendsto (fun k : ℕ => x k - x (k - 1)) Filter.atTop (nhds 0) := by
    have hshift := hlimit.comp (Filter.tendsto_sub_atTop_nat 1)
    simpa using hlimit.sub hshift
  let z : ℕ → H := fun k =>
    (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)
  have hgradlim : Filter.Tendsto (fun k : ℕ => grad (x k)) Filter.atTop (nhds (grad xInf)) :=
    hLip.continuous.tendsto xInf |>.comp hlimit
  have hfirst : Filter.Tendsto (fun k : ℕ =>
      lam⁻¹ • ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)))) Filter.atTop (nhds 0) := by
    simpa only [smul_smul, smul_zero] using
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ =>
        lam⁻¹ * (h * (1 + h * gamma))⁻¹) Filter.atTop
          (nhds (lam⁻¹ * (h * (1 + h * gamma))⁻¹))).smul hprev)
  have hzlim : Filter.Tendsto (fun k : ℕ => lam⁻¹ • z k) Filter.atTop
      (nhds (-grad xInf)) := by
    have hmain := hfirst.sub hgradlim
    have hcancel : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
    simpa only [z, smul_sub, smul_smul, hcancel, one_smul, zero_sub] using hmain
  have hevent : ∀ᶠ k in Filter.atTop, lam⁻¹ • z k ∈ subdifferential (fun x => (phi x : EReal)) 0 :=
    hzlim.eventually (mem_interior_iff_mem_nhds.mp hinterior)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  let K := max N 1
  have hK (k : ℕ) (hk : K ≤ k) := hN k (le_trans (le_max_left N 1) hk)
  have hstationary (k : ℕ) (hk : K ≤ k) : x (k + 1) = x k := by
    have hz : Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi] (z k) = 0 := by
      simpa using (proximityOperator_eq_zero_of_inv_smul_mem_subdifferential
        (fun x : H => (phi x : EReal)) (isProper_coe_real phi) hf_phi ⟨lam, hlam⟩ (z k) (hK k hk))
    have hlam' : 0 < h / (1 + h * gamma) := by simpa only [lam] using hlam
    have hz' : Prox[⟨h / (1 + h * gamma), hlam'⟩, phi.toEReal, hf_phi]
        ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
          (h / (1 + h * gamma)) • grad (x k)) = 0 := by
      simpa only [z, lam] using hz
    rw [hupdate k (le_trans (le_max_right N 1) hk)]
    rw [hz']
    simp
  have htail : ∀ n : ℕ, x (K + n) = x K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, hstationary (K + n) (Nat.le_add_right K n), ih]
  have htail' (k : ℕ) (hk : K ≤ k) : x k = x K := by
    rw [show k = K + (k - K) by omega]
    exact htail (k - K)
  have htail_lim : Filter.Tendsto x Filter.atTop (nhds (x K)) :=
    tendsto_atTop_of_eventually_const htail'
  have hxK : x K = xInf := tendsto_nhds_unique htail_lim hlimit
  exact ⟨K, fun k hk => (htail' k hk).trans hxK⟩
