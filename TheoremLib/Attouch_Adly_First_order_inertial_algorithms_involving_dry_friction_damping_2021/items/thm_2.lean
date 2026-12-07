import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.lem_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1

open ERealFunction
open Filter

/-- A finite geometric tail is bounded by the corresponding infinite tail. -/
private theorem geometric_range_sum_le_local (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n p : ℕ) :
    (∑ i ∈ Finset.range p, q ^ (n + i)) ≤ q ^ n / (1 - q) := by
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 ≤ q ^ p := pow_nonneg hq0 _
  have hgeom : (∑ i ∈ Finset.range p, q ^ i) * (1 - q) = 1 - q ^ p :=
    geom_sum_mul_neg q p
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range p, q ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hq0 _
  have hsum : ∑ i ∈ Finset.range p, q ^ i ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hden).mpr
    nlinarith
  calc
    ∑ i ∈ Finset.range p, q ^ (n + i) = q ^ n * (∑ i ∈ Finset.range p, q ^ i) := by
      rw [Finset.mul_sum]
      congr with i
      exact pow_add q n i
    _ ≤ q ^ n * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum (pow_nonneg hq0 _)
    _ = q ^ n / (1 - q) := by rw [div_eq_mul_inv]

/-- Geometric convergence and finite stopping conclusions for the proximal IPGDF update. -/
theorem ipgdf_geometric_and_finite_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℕ → H) (xInf : H) (h gamma r L : ℝ) (phi : H → ℝ)
    (grad : H → H) (f : H → ℝ) (_hgrad : ∀ z, HasGradientAt f (grad z) z)
    (hDF : HasDryFrictionAtRadius phi r) (_hr : 0 < r)
    (hf_phi : phi.toEReal ∈ Γ₀(H)) (hL : 0 ≤ L)
    (hLip : LipschitzWith ⟨L, hL⟩ grad)
    (_hlower : ∃ c, ∀ z, c ≤ f z)
    (_hbase : -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0)
    (hparams : 0 < h ∧ 0 < gamma ∧ h ≤ 2 * gamma / L) (lam : ℝ) (hlam : 0 < lam)
    (hlam_def : lam = h / (1 + h * gamma))
    (hupdate : ∀ k : ℕ, 1 ≤ k → x (k + 1) = x k + h • Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi]
      ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)))
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xInf)) :
    let q := 1 / Real.sqrt (1 + 2 * h * gamma)
    let rates (k0 : ℕ) :=
      (∀ k ≥ k0, ‖x (k + 1) - x k‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖) ∧
      (∀ k ≥ k0, ‖x k - xInf‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖ / (1 - q))
    0 < q ∧ q < 1 ∧
      (-grad xInf ∈ interior (subdifferential (fun x => (phi x : EReal)) 0) →
        ∃ k0, 1 ≤ k0 ∧ rates k0) ∧
      (‖grad xInf‖ < r → ∃ k0, 1 ≤ k0 ∧ rates k0 ∧
        (∃ K, ∀ j ≥ K, x j = xInf) ∧
        ∀ kStop ≥ k0 + 1,
          q ^ (kStop - 1 - k0) * ((h⁻¹ ^ 2 + L * q / (1 - q)) * ‖x (k0 + 1) - x k0‖)
            ≤ r - ‖grad xInf‖ → ∀ j ≥ kStop, x j = xInf) := by
  dsimp only
  set q := 1 / Real.sqrt (1 + 2 * h * gamma) with hq
  rcases hparams with ⟨hh, hgamma, hstep⟩
  have hden : 0 < 1 + 2 * h * gamma := by positivity
  have hsqrt : 0 < Real.sqrt (1 + 2 * h * gamma) := Real.sqrt_pos.mpr hden
  have hq0 : 0 < q := one_div_pos.mpr hsqrt
  have hden_gt_one : 1 < 1 + 2 * h * gamma := by nlinarith [mul_pos hh hgamma]
  have hq1 : q < 1 := by
    have hsqrt_gt_one : 1 < Real.sqrt (1 + 2 * h * gamma) := by
      nlinarith [Real.sq_sqrt hden.le]
    rw [hq]
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hsqrt_gt_one
  have hone : 0 < 1 + h * gamma := by nlinarith [mul_pos hh hgamma]
  have hcoef : (1 + h * gamma)⁻¹ ≤ q := by
    rw [hq, ← one_div]
    apply one_div_le_one_div_of_le hsqrt
    apply (sq_le_sq₀ hsqrt.le hone.le).mp
    rw [Real.sq_sqrt hden.le]
    nlinarith only [sq_nonneg (h * gamma)]
  let prox : H → H := Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi]
  let z : ℕ → H := fun k =>
    (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)
  have hgradlim : Tendsto (fun k : ℕ => -grad (x k)) atTop (nhds (-grad xInf)) :=
    (hLip.continuous.tendsto xInf |>.comp hlimit).neg
  have hprox_zero {u : H} (hu : u ∈ subdifferential (fun x => (phi x : EReal)) 0) :
      prox (lam • u) = 0 := by
    apply proximityOperator_eq_zero_of_inv_smul_mem_subdifferential
      (fun x : H => (phi x : EReal)) (isProper_coe_real phi) hf_phi ⟨lam, hlam⟩
    simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using hu
  have hprox_le (a b : H) : ‖prox a - prox b‖ ≤ ‖a - b‖ := by
    have hfirm : FirmlyNonexpansive prox :=
      proximityOperator_firmlyNonexpansive_of_mem_gammaZero
        (smul_mem_gammaZero phi.toEReal hf_phi ⟨lam, hlam⟩)
    have hle := (firmlyNonexpansive_iff_norm_sq_le_inner.mp hfirm a b).trans
      (real_inner_le_norm (prox a - prox b) (a - b))
    by_contra! hlt
    exact (not_lt_of_ge hle) (by
      simpa [pow_two] using
        mul_lt_mul_of_pos_left hlt ((norm_nonneg _).trans_lt hlt))
  have hstep_rate (k : ℕ) (hk : 1 ≤ k)
      (hsub : -grad (x k) ∈ subdifferential (fun x => (phi x : EReal)) 0) :
      ‖x (k + 1) - x k‖ ≤ q * ‖x k - x (k - 1)‖ := by
    have hb := hprox_le (z k) (lam • (-grad (x k)))
    rw [hprox_zero hsub, sub_zero] at hb
    rw [show z k - lam • (-grad (x k)) =
        (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) by simp [z, sub_eq_add_neg]]
      at hb
    have hup : x (k + 1) - x k = h • prox (z k) := by
      rw [hupdate k hk, add_sub_cancel_left]
    rw [hup, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hh hone))] at hb
    calc
      h * ‖prox (z k)‖ ≤ h * ((h * (1 + h * gamma))⁻¹ * ‖x k - x (k - 1)‖) :=
        mul_le_mul_of_nonneg_left hb hh.le
      _ = (1 + h * gamma)⁻¹ * ‖x k - x (k - 1)‖ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel_left₀ hh.ne']
      _ ≤ q * ‖x k - x (k - 1)‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hgeom
      (hint : -grad xInf ∈ interior (subdifferential (fun x => (phi x : EReal)) 0)) :
      ∃ k0 : ℕ, 1 ≤ k0 ∧
        (∀ k ≥ k0, ‖x (k + 1) - x k‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖) ∧
        (∀ k ≥ k0, ‖x k - xInf‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖ / (1 - q)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hgradlim.eventually (mem_interior_iff_mem_nhds.mp hint))
    let k0 := max N 1
    have hk0 : 1 ≤ k0 := le_max_right _ _
    have hk0N : N ≤ k0 := le_max_left _ _
    have hrate (n : ℕ) :
        ‖x (k0 + n + 1) - x (k0 + n)‖ ≤ q ^ n * ‖x (k0 + 1) - x k0‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        calc
          _ ≤ q * ‖x (k0 + n + 1) - x (k0 + n)‖ := by
            simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
              hstep_rate (k0 + n + 1) (by omega) (hN _ (by omega))
          _ ≤ q * (q ^ n * ‖x (k0 + 1) - x k0‖) :=
            mul_le_mul_of_nonneg_left ih hq0.le
          _ = _ := by ring
    have hrate' (k : ℕ) (hk : k0 ≤ k) :
        ‖x (k + 1) - x k‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖ := by
      simpa only [Nat.add_sub_of_le hk] using hrate (k - k0)
    refine ⟨k0, hk0, hrate', ?_⟩
    intro k hk
    have hshift : Tendsto (fun n : ℕ => k + n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
    have hlim : Tendsto (fun n : ℕ => dist (x k) (x (k + n))) atTop
        (nhds (dist (x k) xInf)) := tendsto_const_nhds.dist (hlimit.comp hshift)
    rw [← dist_eq_norm]
    apply le_of_tendsto hlim
    filter_upwards with n
    calc
      dist (x k) (x (k + n)) ≤ ∑ i ∈ Finset.range n,
          q ^ (k - k0 + i) * ‖x (k0 + 1) - x k0‖ := by
        simpa only [Nat.add_zero] using
          (dist_le_range_sum_of_dist_le (f := fun i => x (k + i)) n
            (d := fun i => q ^ (k - k0 + i) * ‖x (k0 + 1) - x k0‖) fun {i} _ => by
              rw [dist_comm, dist_eq_norm]
              change ‖x (k + (i + 1)) - x (k + i)‖ ≤
                q ^ (k - k0 + i) * ‖x (k0 + 1) - x k0‖
              rw [← Nat.add_assoc,
                show k - k0 + i = k + i - k0 by omega]
              exact hrate' (k + i) (by omega))
      _ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖ / (1 - q) := by
        rw [← Finset.sum_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (geometric_range_sum_le_local q hq0.le hq1 _ _)
          (norm_nonneg _)
  refine ⟨hq0, hq1, hgeom, ?_⟩
  intro hmargin
  have hball : -grad xInf ∈ Metric.ball (0 : H) r := by simpa using hmargin
  have hint : -grad xInf ∈ interior (subdifferential (fun x => (phi x : EReal)) 0) :=
    interior_maximal hDF.ball_subset Metric.isOpen_ball hball
  obtain ⟨k0, hk0, hrate, herror⟩ := hgeom hint
  let C := (h⁻¹ ^ 2 + L * q / (1 - q)) * ‖x (k0 + 1) - x k0‖
  have hinput_coef : (h * (1 + h * gamma))⁻¹ = lam * h⁻¹ ^ 2 := by
    rw [hlam_def]
    field_simp [hh.ne', hone.ne']
  have hzero_step (k : ℕ) (hk : 1 ≤ k)
      (hb : h⁻¹ ^ 2 * ‖x k - x (k - 1)‖ + ‖grad (x k)‖ ≤ r) :
      x (k + 1) = x k := by
    have hz : ‖z k‖ ≤ lam * r := by
      dsimp [z]
      rw [hinput_coef]
      calc
        _ ≤ ‖(lam * h⁻¹ ^ 2) • (x k - x (k - 1))‖ + ‖lam • grad (x k)‖ :=
          norm_sub_le _ _
        _ = lam * (h⁻¹ ^ 2 * ‖x k - x (k - 1)‖ + ‖grad (x k)‖) := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg hlam.le (sq_nonneg _)), abs_of_pos hlam]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb hlam.le
    rw [hupdate k hk, proximal_zero_of_mem_dry_friction_ball phi r lam (z k) hDF hf_phi hlam hz]
    simp
  have hstop (k : ℕ) (hk : k0 + 1 ≤ k) (hb : q ^ (k - 1 - k0) * C ≤ r - ‖grad xInf‖) :
      ∀ j ≥ k, x j = xInf := by
    have hg : ‖grad (x k)‖ ≤ ‖grad xInf‖ + L * ‖x k - xInf‖ := by
      calc
        _ ≤ ‖grad (x k) - grad xInf‖ + ‖grad xInf‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by
          simpa only [add_comm] using add_le_add_right (hLip.norm_sub_le (x k) xInf) ‖grad xInf‖
    have hprev := hrate (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hprev
    have herr := herror k (by omega)
    rw [show k - k0 = (k - 1 - k0) + 1 by omega, pow_succ] at herr
    have hbound : h⁻¹ ^ 2 * ‖x k - x (k - 1)‖ + ‖grad (x k)‖ ≤ r := by
      have h₁ := mul_le_mul_of_nonneg_left hprev (sq_nonneg h⁻¹)
      have h₂ := mul_le_mul_of_nonneg_left herr hL
      dsimp [C] at hb
      simp only [div_eq_mul_inv] at h₂ hb
      linarith only [h₁, h₂, hg, hb]
    have hgradk : ‖grad (x k)‖ ≤ r :=
      le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (norm_nonneg _))) hbound
    have htail (n : ℕ) : x (k + n) = x k ∧ x (k + n + 1) = x k := by
      induction n with
      | zero => exact ⟨rfl, hzero_step k (by omega) hbound⟩
      | succ n ih =>
        refine ⟨ih.2, hzero_step (k + n + 1) (by omega) ?_ |>.trans ih.2⟩
        simpa only [Nat.add_sub_cancel, ih.1, ih.2, sub_self, norm_zero, mul_zero, zero_add]
          using hgradk
    have htail' (j : ℕ) (hj : k ≤ j) : x j = x k := by
      simpa only [Nat.add_sub_of_le hj] using (htail (j - k)).1
    have hxk : x k = xInf := tendsto_nhds_unique (tendsto_atTop_of_eventually_const htail') hlimit
    exact fun j hj => (htail' j hj).trans hxk
  refine ⟨k0, hk0, ⟨hrate, herror⟩, ?_, hstop⟩
  have hlim : Tendsto (fun n : ℕ => q ^ n * C) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const C
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually_lt_const (sub_pos.mpr hmargin))
  refine ⟨k0 + 1 + n, hstop _ (by omega) ?_⟩
  rw [show k0 + 1 + n - 1 - k0 = n by omega]
  exact (hn n le_rfl).le
