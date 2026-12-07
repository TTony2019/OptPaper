import Mathlib
import Foundation.Convex.Subdifferential
import Foundation.SetValued.Basic
import Foundation.SetValued.Resolvent
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_1

open Filter ERealFunction
open scoped Pointwise

/-- Corollary 1.3.2(a): the maximally monotone specialization. -/
theorem maximal_monotone_corollary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (x p : ℕ → H) (α β c r : ℝ)
    (hα : 3 ≤ α) (hβpos : 0 < β) (hβ : β < α * (α - 2)) (hr : 2 ≤ r) (hc : 0 < c)
    (hA : A.IsMaximalMonotone) (hzero : A.zeros.Nonempty)
    (hparams : ∀ k : ℕ, 1 ≤ k →
      let ρ := β / (k : ℝ)^2
      let μ := c * (k : ℝ)^r
      let y := x k + (1 - α / k) • (x k - x (k - 1))
      (p k, (μ⁻¹) • (y - p k)) ∈ A.graph ∧ x (k + 1) = (1 - ρ) • y + ρ • p k)
    :
    ∃ z ∈ A.zeros, (∀ q : H →L[ℝ] ℝ, Filter.Tendsto (fun k => q (x k)) Filter.atTop (nhds (q z))) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x (k + 1) - x k‖) (fun k => 1 / (k : ℝ)) :=
  relaxed_inertial_resolvent_convergence A x p α β c r hα hβpos hβ hr hc hA hzero hparams

private theorem weak_orbit_norm_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} {z : H}
    (hweak : ∀ q : H →L[ℝ] ℝ, Tendsto (fun k => q (x k)) atTop (nhds (q z))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖x k - z‖ ≤ M := by
  let g : ℕ → H →L[ℝ] ℝ := fun k => innerSL ℝ (x k - z)
  have hg (v : H) : Tendsto (fun k => g k v) atTop (nhds 0) := by
    have h := (hweak (innerSL ℝ v)).sub
      (tendsto_const_nhds (x := innerSL ℝ v z) (f := (atTop : Filter ℕ)))
    simpa only [g, innerSL_apply_apply, ← real_inner_comm v, inner_sub_left, sub_self] using h
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) (fun v => by
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ (hg v)).subset_closedBall 0
    exact ⟨R, fun k => by simpa [dist_zero_right] using hR (Set.mem_range_self k)⟩)
  exact ⟨max M 0, le_max_right _ _, fun k => by
    have hk := (hM k).trans (le_max_left M 0)
    change ‖innerSL ℝ (x k - z)‖ ≤ max M 0 at hk
    rwa [innerSL_apply_norm] at hk⟩

/-- Corollary 1.3.2(b): the objective gap at the eventually defined proximal points. -/
theorem subdifferential_corollary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → Set.Ioi (⊥ : EReal)) (hΦ : Φ ∈ gammaZero H)
    (x : ℕ → H) (α β c r : ℝ)
    (hα : 3 ≤ α) (hβpos : 0 < β) (hβ : β < α * (α - 2)) (hr : 2 ≤ r) (hc : 0 < c)
    (hmin : (Optimization.argminSet Φ.asEReal).Nonempty)
    (hiter : ∀ k : ℕ, ∀ hk : 1 ≤ k,
      let ρ := β / (k : ℝ)^2
      let μ : PosReal := ⟨c * (k : ℝ)^r,
        mul_pos hc (Real.rpow_pos_of_pos
          (by exact_mod_cast (show 0 < k by omega)) _)⟩
      let y := x k + (1 - α / k) • (x k - x (k - 1))
      x (k + 1) = (1 - ρ) • y + ρ • scaledProximityOperator Φ hΦ μ y) :
    ∃ p : ℕ → H,
      (∀ᶠ k in atTop,
        0 < ripaLambda (fun j => β / (j : ℝ)^2) (fun j => c * (j : ℝ)^r) k) ∧
      (∀ (k : ℕ) (γ : PosReal),
        (γ : ℝ) = ripaLambda (fun j => β / (j : ℝ)^2) (fun j => c * (j : ℝ)^r) k →
        p k = scaledProximityOperator Φ hΦ γ (x k) ∧ p k ∈ effectiveDomain Φ) ∧
      Asymptotics.IsBigO atTop
        (fun k => (Φ.asEReal (p k)).toReal - (sInf (Set.range Φ.asEReal)).toReal)
        (fun k => 1 / (k : ℝ)^2) := by
  classical
  let ρ := fun k : ℕ => β / (k : ℝ)^2
  let μ := fun k : ℕ => c * (k : ℝ)^r
  let y := fun k : ℕ => x k + (1 - α / k) • (x k - x (k - 1))
  have hμ (k : ℕ) (hk : 1 ≤ k) : 0 < μ k :=
    mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _)
  let u := fun k : ℕ => if hk : 1 ≤ k then
    scaledProximityOperator Φ hΦ ⟨μ k, hμ k hk⟩ (y k) else x k
  have hu (k : ℕ) (hk : 1 ≤ k) :
      (u k, (μ k)⁻¹ • (y k - u k)) ∈ (subdifferential Φ).graph ∧
        x (k + 1) = (1 - ρ k) • y k + ρ k • u k := by
    have hueq : u k = scaledProximityOperator Φ hΦ ⟨μ k, hμ k hk⟩ (y k) :=
      dif_pos hk
    rw [hueq]
    exact ⟨scaledProximityOperator_residual_mem hΦ ⟨μ k, hμ k hk⟩ (y k), hiter k hk⟩
  have hzero : (subdifferential Φ).zeros.Nonempty := by
    rwa [← argmin_eq_zeros_subdifferential]
  obtain ⟨z, hz, hweak, _⟩ := maximal_monotone_corollary (subdifferential Φ) x u
    α β c r hα hβpos hβ hr hc (subdifferential_isMaximalMonotone_of_mem_gammaZero hΦ)
    hzero hu
  have hzmin : z ∈ Optimization.argminSet Φ.asEReal := by
    rwa [argmin_eq_zeros_subdifferential]
  have hzdom : z ∈ effectiveDomain Φ :=
    SubdifferentiableAt.mem_effectiveDomain hΦ.2.nonempty
      ⟨0, (SetValuedOperator.mem_zeros_iff (subdifferential Φ) z).mp hz⟩
  have hinf : sInf (Set.range Φ.asEReal) = Φ.asEReal z :=
    Optimization.minimumValue_eq_of_mem_argminSet Φ.asEReal hzmin
  obtain ⟨M, hM, hbound⟩ := weak_orbit_norm_bound hweak
  let ell := ripaLambda ρ μ
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 * β))
  have hkpos (k : ℕ) (hk : K ≤ k) : (0 : ℝ) < k := by
    have hKk : (K : ℝ) ≤ k := by exact_mod_cast hk
    exact lt_of_lt_of_le ((zero_lt_one.trans_le (le_max_left _ _)).trans hK) hKk
  have hell (k : ℕ) (hk : K ≤ k) : (c / 2) * (k : ℝ)^2 ≤ ell k := by
    have hKk : (K : ℝ) ≤ k := by exact_mod_cast hk
    have hk₁ : (1 : ℝ) ≤ k := ((le_max_left _ _).trans hK.le).trans hKk
    have hk₂ : 2 * β ≤ (k : ℝ)^2 := by
      have hβk : 2 * β ≤ (k : ℝ) := ((le_max_right _ _).trans hK.le).trans hKk
      exact hβk.trans (by nlinarith)
    have hρ : ρ k ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpow : (k : ℝ)^2 ≤ (k : ℝ)^r := by
      simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hk₁ hr
    have hμk : c * (k : ℝ)^2 ≤ μ k := mul_le_mul_of_nonneg_left hpow hc.le
    calc
      (c / 2) * (k : ℝ)^2 = (1 / 2) * (c * (k : ℝ)^2) := by ring
      _ ≤ (1 - ρ k) * μ k :=
        mul_le_mul (by linarith) hμk (by positivity) (by linarith)
      _ = ell k := rfl
  have hpos (k : ℕ) (hk : K ≤ k) : 0 < ell k := by
    have hk₀ := hkpos k hk
    exact lt_of_lt_of_le (by positivity) (hell k hk)
  let p := fun k : ℕ => if hk : 0 < ell k then
    scaledProximityOperator Φ hΦ ⟨ell k, hk⟩ (x k) else z
  have hprox (k : ℕ) (hk : 0 < ell k) :
      p k = scaledProximityOperator Φ hΦ ⟨ell k, hk⟩ (x k) := dif_pos hk
  have hsub (k : ℕ) (hk : 0 < ell k) :
      (ell k)⁻¹ • (x k - p k) ∈ subdifferential Φ (p k) := by
    rw [hprox k hk]
    exact scaledProximityOperator_residual_mem hΦ ⟨ell k, hk⟩ (x k)
  have hpdom (k : ℕ) (hk : 0 < ell k) : p k ∈ effectiveDomain Φ :=
    SubdifferentiableAt.mem_effectiveDomain hΦ.2.nonempty ⟨_, hsub k hk⟩
  refine ⟨p, ?_, ?_, Asymptotics.isBigO_iff.mpr ⟨M^2 / c, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop K] with k hk
    exact hpos k hk
  · intro k γ hγ
    change (γ : ℝ) = ell k at hγ
    have hk : 0 < ell k := hγ ▸ γ.2
    have heq : (⟨ell k, hk⟩ : PosReal) = γ := Subtype.ext hγ.symm
    exact ⟨heq ▸ hprox k hk, hpdom k hk⟩
  · filter_upwards [eventually_ge_atTop K] with k hk
    have hγ := hpos k hk
    have hk₀ := hkpos k hk
    have hgap : 0 ≤ (Φ.asEReal (p k)).toReal - (Φ.asEReal z).toReal :=
      sub_nonneg.mpr (EReal.toReal_le_toReal (hzmin (p k)) (Φ z).2.ne'
        (ne_of_lt (mem_effectiveDomain_iff.mp (hpdom k hγ))))
    have hineq := subgradient_ineq_toReal_of_mem_gammaZero hΦ (hsub k hγ) hzdom
    rw [real_inner_smul_left, inner_sub_right] at hineq
    have hinner : inner ℝ (x k - p k) (p k - z) ≤ M^2 / 2 := by
      have hsq := norm_add_sq_real (x k - p k) (p k - z)
      rw [show x k - p k + (p k - z) = x k - z by abel] at hsq
      have hsqbound : ‖x k - z‖^2 ≤ M^2 := by gcongr; exact hbound k
      nlinarith [sq_nonneg ‖x k - p k‖, sq_nonneg ‖p k - z‖]
    have hrate :
        (Φ.asEReal (p k)).toReal - (Φ.asEReal z).toReal ≤ M^2 / (2 * ell k) := by
      have hmul := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hγ.le)
      rw [inner_sub_right] at hmul
      rw [show (ell k)⁻¹ * (M^2 / 2) = M^2 / (2 * ell k) by ring] at hmul
      change (Φ.asEReal z).toReal ≥
        (Φ.asEReal (p k)).toReal + (ell k)⁻¹ *
          (inner ℝ (x k - p k) z - inner ℝ (x k - p k) (p k)) at hineq
      linarith
    rw [hinf, Real.norm_of_nonneg hgap, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ M^2 / (2 * ell k) := hrate
      _ ≤ M^2 / (c * (k : ℝ)^2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hell k hk])
      _ = M^2 / c * (1 / (k : ℝ)^2) := by ring
