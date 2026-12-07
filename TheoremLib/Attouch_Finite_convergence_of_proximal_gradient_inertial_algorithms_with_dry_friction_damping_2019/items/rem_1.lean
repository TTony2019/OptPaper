import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.thm_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_1
import Mathlib

open scoped InnerProductSpace

open ERealFunction
namespace Attouch2019

/-- Monotonicity of the real-valued convex subdifferential. -/
private theorem convex_subdifferential_monotone_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) {u v p q : H}
    (hp : p ∈ subdifferential φ u)
    (hq : q ∈ subdifferential φ v) :
    0 ≤ inner ℝ (p - q) (u - v) := by
  have hpv := hp v
  have hqu := hq u
  change (⟪v - u, p⟫_ℝ : EReal) + (φ u : EReal) ≤ (φ v : EReal) at hpv
  change (⟪u - v, q⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ u : EReal) at hqu
  norm_cast at hpv hqu
  rw [real_inner_comm p (v - u)] at hpv
  rw [real_inner_comm q (u - v)] at hqu
  simp only [inner_sub_left, inner_sub_right] at hpv hqu ⊢
  linarith only [hpv, hqu]

/-- A positive proximal map has zero output when its scaled input is a
subgradient at zero. -/
private theorem proximal_value_eq_zero_of_scaled_input_mem_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (prox : ℝ → H → H) (hprox : IsProximalMap φ prox)
    (hconv : ConvexOn ℝ Set.univ φ) {lam : ℝ} (hlam : 0 < lam) (z : H)
    (hz : lam⁻¹ • z ∈ subdifferential φ 0) : prox lam z = 0 := by
  let y := prox lam z
  have hyprox : IsProximalPoint φ lam z y := hprox lam z hlam
  obtain ⟨p, hp, hzp⟩ := (proximal_optimality_iff φ hconv hlam z y).mp hyprox
  have hmono := convex_subdifferential_monotone_local φ hp hz
  have hdiff : p - lam⁻¹ • z = -lam⁻¹ • y := by
    rw [hzp]
    simp only [smul_add, smul_smul]
    field_simp [ne_of_gt hlam]
    module
  rw [hdiff, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hsq : ‖y‖ ^ 2 = 0 := by nlinarith
  have hy : y = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖y‖]
  exact hy

/-- Remark 2.1: in finite dimension, strict interiority forces finite convergence. -/
theorem finite_dimensional_finite_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (φ : H → ℝ) (subd : H → Set H) (grad : H → H) (x : ℕ → H) (xlim : H)
    (hsubd : subd = subdifferential φ)
    (prox : ℝ → H → H) (L h γ r : ℝ) (f : H → ℝ)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L)
    (hinf : ∃ m, ∀ z, m ≤ f z) (hh : 0 < h) (hγ : 0 < γ)
    (hLpos : 0 < L) (hφconv : ConvexOn ℝ Set.univ φ) (hφcont : Continuous φ)
    (hφ0 : φ 0 = 0) (hproper : ∃ z, φ z = φ z) (hDF : HasDryFriction φ subd r)
    (hstep : h ≤ 2 * γ / L) (halgo : IsIPGDF φ f prox grad h γ x)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xlim))
    (hinterior : -grad xlim ∈ interior (subd 0)) : ∃ N, ∀ k ≥ N, x k = x N := by
  obtain ⟨ylim, hylim, hlength, hlength_bound, hacc_bound, p, hp, hpstat⟩ :=
    ipgdf_converges f φ subd prox grad hgrad L h γ r hL hinf hh hγ hLpos
      hφconv hφcont hφ0 hproper hDF hstep x halgo
  have hsame : ylim = xlim := tendsto_nhds_unique hylim hlimit
  subst ylim
  rcases halgo with ⟨hprox, _, hrec⟩
  have hinc : Filter.Tendsto (fun n => x (n + 2) - x (n + 1)) Filter.atTop
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using hlength.tendsto_atTop_zero
  have hxshift : Filter.Tendsto (fun n => x (n + 1)) Filter.atTop
      (nhds xlim) := hlimit.comp (Filter.tendsto_add_atTop_nat 1)
  have hgradshift : Filter.Tendsto (fun n => grad (x (n + 1))) Filter.atTop
      (nhds (grad xlim)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.1 hxshift (ε / (L + 1))
      (div_pos hε (by linarith [hLpos]))) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    calc
      dist (grad (x (n + 1))) (grad xlim) = ‖grad (x (n + 1)) - grad xlim‖ := dist_eq_norm _ _
      _ ≤ L * ‖x (n + 1) - xlim‖ := hL _ _
      _ < ε := by
        have hx := hN n hn
        rw [dist_eq_norm] at hx
        calc
          L * ‖x (n + 1) - xlim‖ < L * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left hx hLpos
          _ = (L * ε) / (L + 1) := by ring
          _ < ε := (div_lt_iff₀ (by linarith [hLpos])).mpr (by nlinarith [hLpos])
  have hgradshift' : Filter.Tendsto (fun n => grad (x (n + 2))) Filter.atTop
      (nhds (grad xlim)) := hgradshift.comp (Filter.tendsto_add_atTop_nat 1)
  let q : ℕ → H := fun n => (h ^ 2)⁻¹ • (x (n + 2) - x (n + 1)) - grad (x (n + 2))
  have hq : Filter.Tendsto q Filter.atTop (nhds (-grad xlim)) := by
    have hscaled : Filter.Tendsto (fun n => (h ^ 2)⁻¹ • (x (n + 2) - x (n + 1)))
        Filter.atTop (nhds 0) := by
      simpa using hinc.const_smul ((h ^ 2)⁻¹)
    simpa [q] using hscaled.sub hgradshift'
  have hnhds : subd 0 ∈ nhds (-grad xlim) := mem_interior_iff_mem_nhds.mp hinterior
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ρ, hρ, hball⟩
  rcases (Filter.eventually_atTop.1 (hq.eventually (Metric.ball_mem_nhds _ hρ))) with ⟨K, hK⟩
  have hqmem (n : ℕ) (hn : K ≤ n) : q n ∈ subdifferential φ 0 := by
    rw [← hsubd]
    exact hball (hK n hn)
  have hden : 0 < 1 + h * γ := by nlinarith [mul_pos hh hγ]
  have hlam : 0 < h / (1 + h * γ) := div_pos hh hden
  have htail (n : ℕ) (hn : K ≤ n) : x (n + 3) = x (n + 2) := by
    let z : H := (h * (1 + h * γ))⁻¹ • (x (n + 2) - x (n + 1)) -
      (h / (1 + h * γ)) • grad (x (n + 2))
    have hscaled : (h / (1 + h * γ))⁻¹ • z = q n := by
      dsimp [z, q]
      simp only [smul_sub, smul_smul]
      field_simp [hh.ne', hden.ne']
      module
    have hzero : prox (h / (1 + h * γ)) z = 0 := by
      apply proximal_value_eq_zero_of_scaled_input_mem_local φ prox hprox hφconv hlam z
      rw [hscaled]
      exact hqmem n hn
    have hupdate : x (n + 3) = x (n + 2) + h • prox (h / (1 + h * γ)) z := by
      simpa [z, Nat.add_sub_cancel] using (hrec (n + 2) (by omega)).2
    rw [hzero] at hupdate
    simpa using hupdate
  refine ⟨K + 2, ?_⟩
  intro k hk
  refine Nat.le_induction (m := K + 2) rfl ?_ k hk
  intro k hk ih
  
  calc
    x (k + 1) = x k := by
      have hkminus : K ≤ k - 2 := Nat.le_sub_of_add_le hk
      have ht := htail (k - 2) hkminus
      have hleft : k - 2 + 3 = k + 1 := by omega
      have hright : k - 2 + 2 = k := by omega
      rw [hleft, hright] at ht
      exact ht
    _ = x (K + 2) := ih
end Attouch2019
