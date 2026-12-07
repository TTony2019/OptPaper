import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.lem_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.thm_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_2
import Mathlib

open scoped InnerProductSpace

open ERealFunction
namespace Attouch2019
/-- Monotonicity of the real-valued convex subdifferential. -/
private theorem convex_subgradient_monotone_variant_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) {u v p s : H}
    (hp : p ∈ subdifferential φ u)
    (hs : s ∈ subdifferential φ v) :
    0 ≤ inner ℝ (p - s) (u - v) := by
  change ∀ y, (⟪y - u, p⟫_ℝ : EReal) + (φ u : EReal) ≤ (φ y : EReal) at hp
  change ∀ y, (⟪y - v, s⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal) at hs
  norm_cast at hp hs
  have hpv := hp v
  have hsu := hs u
  rw [real_inner_comm] at hpv
  rw [real_inner_comm] at hsu
  simp only [inner_sub_right] at hpv hsu
  simp only [inner_sub_left, inner_sub_right]
  linarith

/-- Theorem 2.4: the alternate IPGDF scheme has the stated geometric bound and
stops in finitely many steps under the strict norm threshold. -/
theorem ipgdf_variant_geometric_and_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (grad : H → H) (subd : H → Set H) (prox : ℝ → H → H)
    (L h γ r : ℝ) (x : ℕ → H) (xlim : H)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L) (hinf : ∃ m, ∀ z, m ≤ f z)
    (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L)
    (hφconv : ConvexOn ℝ Set.univ φ) (hφcont : Continuous φ) (hφ0 : φ 0 = 0)
    (hproper : ∃ z, φ z = φ z) (hDF : HasDryFriction φ subd r)
    (hstep : h < min (2 * γ / L) (1 / γ))
    (halgo : IsIPGDFVariant φ f prox grad h γ x)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xlim)) :
    (-grad xlim ∈ interior (subd 0) →
      ∃ K, ∀ k ≥ K, ‖x k - xlim‖ ≤ ((1 - h * γ) ^ k / (h * γ)) * ‖x 1 - x 0‖) ∧
    (‖grad xlim‖ < r → ∃ N, ∀ k ≥ N, x k = x N) := by
  obtain ⟨_, _, hsum, _, _⟩ :=
    ipgdf_variant_converges f φ subd prox grad L h γ r hgrad hL hinf hh hγ hLpos
      hφconv hφcont hφ0 hproper hDF hstep x halgo
  have hgrad_cont : Continuous grad := by
    have hLip : LipschitzWith ⟨L, hLpos.le⟩ grad := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa only [dist_eq_norm] using hL a b
    exact hLip.continuous
  have hxshift : Filter.Tendsto (fun k : ℕ => x (k + 1)) Filter.atTop (nhds xlim) :=
    hlimit.comp (Filter.tendsto_add_atTop_nat 1)
  let ξ : ℕ → H := fun k =>
    ((1 - h * γ) / h) • (x (k + 1) - x k) - h • grad (x (k + 1))
  have hinput : Filter.Tendsto (fun k => h⁻¹ • ξ k) Filter.atTop (nhds (-grad xlim)) := by
    have hinc := tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero
    have hforce := hgrad_cont.continuousAt.tendsto.comp hxshift
    have hlim := ((hinc.const_smul ((1 - h * γ) / h)).sub
      (hforce.const_smul h)).const_smul h⁻¹
    simpa only [ξ, smul_zero, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ hh.ne',
      one_smul, Function.comp_def] using hlim
  have hstop (hi : -grad xlim ∈ interior (subd 0)) : ∃ N, ∀ k ≥ N, x k = x N := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hinput.eventually (mem_interior_iff_mem_nhds.mp hi))
    have hnext (k : ℕ) (hk : N ≤ k) : x (k + 2) = x (k + 1) := by
      have hs : h⁻¹ • ξ k ∈ subdifferential φ 0 := by
        simpa only [hDF.subd_eq] using hN k hk
      obtain ⟨p, hp, heq⟩ :=
        (proximal_optimality_iff φ hφconv hh (ξ k) (prox h (ξ k))).mp
          (halgo.1 h (ξ k) hh)
      have hp_diff : p - h⁻¹ • ξ k = -(h⁻¹ • prox h (ξ k)) := by
        calc
          p - h⁻¹ • ξ k = p - h⁻¹ • (prox h (ξ k) + h • p) :=
            congrArg (fun z : H => p - h⁻¹ • z) heq
          _ = -(h⁻¹ • prox h (ξ k)) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
            abel
      have hmono := convex_subgradient_monotone_variant_local φ hp hs
      rw [hp_diff, sub_zero, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hmono
      have hz : prox h (ξ k) = 0 := by
        by_contra hne
        exact (not_le_of_gt (mul_pos (inv_pos.mpr hh) (sq_pos_of_pos (norm_pos_iff.mpr hne))))
          (neg_nonneg.mp hmono)
      have hrec := (halgo.2.2 (k + 1) (by omega)).2
      change x (k + 2) = x (k + 1) + h • prox h (ξ k) at hrec
      simpa only [hz, smul_zero, add_zero] using hrec
    refine ⟨N + 1, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have heq := hnext (k - 1) (by omega)
      rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at heq
  constructor
  · intro hi
    obtain ⟨N, hN⟩ := hstop hi
    have hconst : Filter.Tendsto x Filter.atTop (nhds (x N)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk => (hN k hk).symm⟩)
    have hNlim := tendsto_nhds_unique hconst hlimit
    have hq : 0 ≤ 1 - h * γ := by
      have hγstep := hstep.trans_le (min_le_right (2 * γ / L) (1 / γ))
      exact sub_nonneg.mpr ((lt_div_iff₀ hγ).mp hγstep).le
    refine ⟨N, fun k hk => ?_⟩
    rw [hN k hk, hNlim, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg hq _) (mul_nonneg hh.le hγ.le)) (norm_nonneg _)
  · intro hg
    apply hstop
    apply mem_interior_iff_mem_nhds.mpr
    rw [hDF.subd_eq]
    apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) hDF.ball_subset
    simpa [Metric.mem_ball, dist_zero_right] using hg

end Attouch2019
