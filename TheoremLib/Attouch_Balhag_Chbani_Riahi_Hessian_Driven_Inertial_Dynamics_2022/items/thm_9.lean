import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_6
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

namespace AttouchBalhagChbaniRiahi2022

private theorem pGamma_exp_power (t₀ α q t : ℝ) (ht₀ : 0 < t₀) (hq : 0 < q)
    (ht : t₀ ≤ t) :
    pGamma t₀ (fun s : ℝ => α / s ^ (1 - q)) t =
      Real.exp ((α / q) * (t ^ q - t₀ ^ q)) := by
  let F : ℝ → ℝ := fun s => (α / q) * s ^ q
  have hderiv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt F (α / s ^ (1 - q)) s := by
    intro s hs
    have hs_pos : 0 < s := by
      rcases Set.mem_uIcc.mp hs with hs | hs
      · exact lt_of_lt_of_le ht₀ hs.1
      · exact lt_of_lt_of_le ht₀ (le_trans ht hs.1)
    convert (Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs_pos.ne')).const_mul
      (α / q) using 1
    rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg (le_of_lt hs_pos)]
    field_simp [ne_of_gt hq]
  have hint : IntervalIntegrable (fun s : ℝ => α / s ^ (1 - q)) MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs.1
    exact continuousAt_const.div
      (Real.continuousAt_rpow_const s (1 - q) (Or.inl hs_pos.ne'))
      (ne_of_gt (Real.rpow_pos_of_pos hs_pos _)) |>.continuousWithinAt
  rw [pGamma, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  congr 1
  ring

private theorem exp_power_weight_eq (t₀ α μ q t : ℝ) (ht₀ : 0 < t₀) (hq : 0 < q)
    (ht : t₀ ≤ t) :
    ((pGamma t₀ (fun s : ℝ => α / s ^ (1 - q)) t) ^ (2 * (q / 3)) *
        (Real.exp (μ * t ^ q)) ^ (1 / 3 : ℝ))⁻¹ =
      Real.exp ((2 * α / 3) * t₀ ^ q) *
        Real.exp (-((2 * α + μ) / 3) * t ^ q) := by
  rw [pGamma_exp_power t₀ α q t ht₀ hq ht]
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  rw [← Real.exp_neg]
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_gt hq]
  ring

private theorem scaled_rpow_derivWithin (t₀ a p : ℝ) (ht₀ : 0 < t₀) :
    Set.EqOn (derivWithin (fun t : ℝ => a * t ^ p) (Set.Ici t₀))
      (fun t => (a * p) * t ^ (p - 1)) (Set.Ici t₀) := by
  intro t ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hd := (Real.hasDerivAt_rpow_const (x := t) (p := p)
    (Or.inl ht_pos.ne')).const_mul a
  simpa [mul_assoc] using hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Theorem 5.4 for exponential time scaling. -/
theorem theorem_5_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α μ q : ℝ) (f : H → ℝ) (x : ℝ → H)
    (ht₀ : 0 < t₀) (hμ : 0 ≤ μ) (hq : q ≤ 1) (hα : 0 < α) (hα_le : α ≤ μ * q)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H) (hz : z ∈ Optimization.argminSet f)
    (hx : IsClassicalIGSSolution t₀ f x (fun t => α / t ^ (1 - q)) (fun _ => 0)
      (fun t => Real.exp (μ * t ^ q))) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => Real.exp (-((2 * α + μ * q) / 3) * t ^ q)) := by
  have hq_pos : 0 < q := by
    by_contra hn
    have hn' : q ≤ 0 := le_of_not_gt hn
    have hmq : μ * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ hn'
    linarith [lt_of_lt_of_le hα hα_le]
  let I := Set.Ici t₀
  let r := q / 3
  let m := 2 * r
  let γ := fun t : ℝ => α / t ^ (1 - q)
  let b := fun t : ℝ => Real.exp (μ * t ^ q)
  let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
  have hr : 0 < r := by dsimp [r]; linarith
  have hr_le : r ≤ 1 / 3 := by dsimp [r]; linarith
  have hm_hi : m ≤ 1 - r := by dsimp [m]; linarith
  have hm_nonneg : 0 ≤ m := by dsimp [m]; positivity
  have ht_pos (t : ℝ) (ht : t ∈ I) : 0 < t := ht₀.trans_le ht
  have hγ_power : Set.EqOn γ (fun t => α * t ^ (q - 1)) I := by
    intro t ht
    change α / t ^ (1 - q) = α * t ^ (q - 1)
    rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg (ht_pos t ht).le]
    exact div_eq_mul_inv _ _
  have hγ_smooth : ContDiffOn ℝ 1 γ I := by
    intro t ht
    exact (contDiffAt_const.div (Real.contDiffAt_rpow_const_of_ne (ht_pos t ht).ne')
      (Real.rpow_pos_of_pos (ht_pos t ht) _).ne').contDiffWithinAt
  have hb_smooth : ContDiffOn ℝ 2 b I := by
    intro t ht
    have hpow : ContDiffAt ℝ 2 (fun s : ℝ => s ^ q) t :=
      Real.contDiffAt_rpow_const_of_ne (ht_pos t ht).ne'
    exact (contDiffAt_const.mul hpow).exp.contDiffWithinAt
  have hγ_pos : ∀ t ∈ I, 0 < γ t :=
    fun t ht => div_pos hα (Real.rpow_pos_of_pos (ht_pos t ht) _)
  have hb_pos : ∀ t ∈ I, 0 < b t := fun t _ => Real.exp_pos _
  have hγ_anti : AntitoneOn γ I := by
    intro s hs t _ hst
    exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos (ht_pos s hs) _)
      (Real.rpow_le_rpow (ht_pos s hs).le hst (sub_nonneg.mpr hq))
  have hb_mono : MonotoneOn b I := by
    intro s hs t _ hst
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ht_pos s hs).le hst hq_pos.le) hμ)
  have hb' : Set.EqOn (derivWithin b I)
      (fun t => b t * ((μ * q) * t ^ (q - 1))) I := by
    intro t ht
    have hd := ((Real.hasDerivAt_rpow_const (x := t) (p := q)
      (Or.inl (ht_pos t ht).ne')).const_mul μ).exp
    simpa [b, mul_assoc] using
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hlog : ∀ t ∈ I,
      derivWithin (derivWithin (fun s => Real.log (b s)) I) I t ≤ 0 := by
    have hb_log : (fun s => Real.log (b s)) = fun s => μ * s ^ q := by
      funext s
      exact Real.log_exp _
    intro t ht
    rw [hb_log]
    have hfirst := scaled_rpow_derivWithin t₀ μ q ht₀
    rw [derivWithin_congr hfirst (hfirst ht),
      scaled_rpow_derivWithin t₀ (μ * q) (q - 1) ht₀ ht]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hμ hq_pos.le) (sub_nonpos.mpr hq))
      (Real.rpow_nonneg (ht_pos t ht).le _)
  let k := m * α + μ * q / 3
  have hk : 0 ≤ k := add_nonneg (mul_nonneg hm_nonneg hα.le)
    (div_nonneg (mul_nonneg hμ hq_pos.le) (by norm_num))
  have hσ_power : Set.EqOn σ (fun t => k * t ^ (q - 1)) I := by
    intro t ht
    change m * γ t + derivWithin b I t / (3 * b t) = _
    rw [hγ_power ht, hb' ht]
    dsimp [k]
    field_simp [(hb_pos t ht).ne']
  have hσ' : Set.EqOn (derivWithin σ I)
      (fun t => (k * (q - 1)) * t ^ ((q - 1) - 1)) I := by
    intro t ht
    rw [derivWithin_congr hσ_power (hσ_power ht),
      scaled_rpow_derivWithin t₀ k (q - 1) ht₀ ht]
  have hσ'd : DifferentiableOn ℝ (derivWithin σ I) I := by
    apply DifferentiableOn.congr _ hσ'
    intro t ht
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ht_pos t ht).ne')).const_mul
      (k * (q - 1))).differentiableAt.differentiableWithinAt
  have hcoeff : 0 ≤ μ * q / 3 - r * α := by
    have hqα := mul_le_mul_of_nonneg_right hq hα.le
    dsimp [r]
    linarith
  have hP : 0 ≤ (1 - 2 * (r + m)) * α + k := by
    dsimp [k, m]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 3 * r by linarith) hα.le]
  have hgap : 0 ≤ k - (r + m) * α := by
    dsimp [k]
    linarith
  have hthird : 0 ≤ 2 * k + (1 - 2 * (r + m)) * α := by
    dsimp [k]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * r by linarith) hα.le,
      mul_nonneg hμ hq_pos.le]
  have hH1plus : DifferentiableOn ℝ (derivWithin σ I) I ∧
      ∀ t ∈ I,
        0 ≤ ((1 - 2 * (r + m)) * γ t + σ t) * σ t - derivWithin σ I t ∧
        0 ≤ σ t * (σ t - (r + m) * γ t) * (2 * σ t + (1 - 2 * (r + m)) * γ t) +
          derivWithin (derivWithin σ I) I t / 2 := by
    refine ⟨hσ'd, ?_⟩
    intro t ht
    have hu : 0 ≤ t ^ (q - 1) := Real.rpow_nonneg (ht_pos t ht).le _
    have hσ_nonneg : 0 ≤ σ t := by rw [hσ_power ht]; exact mul_nonneg hk hu
    have hσ'_coeff : k * (q - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hq)
    have hσ'_nonpos : derivWithin σ I t ≤ 0 := by
      rw [hσ' ht]
      exact mul_nonpos_of_nonpos_of_nonneg hσ'_coeff (Real.rpow_nonneg (ht_pos t ht).le _)
    have hσ''_nonneg : 0 ≤ derivWithin (derivWithin σ I) I t := by
      rw [derivWithin_congr hσ' (hσ' ht),
        scaled_rpow_derivWithin t₀ (k * (q - 1)) ((q - 1) - 1) ht₀ ht]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hσ'_coeff (by linarith))
        (Real.rpow_nonneg (ht_pos t ht).le _)
    have hP_nonneg : 0 ≤ (1 - 2 * (r + m)) * γ t + σ t := by
      rw [hγ_power ht, hσ_power ht, ← mul_assoc, ← add_mul]
      exact mul_nonneg hP hu
    have hgap_nonneg : 0 ≤ σ t - (r + m) * γ t := by
      rw [hγ_power ht, hσ_power ht, ← mul_assoc, ← sub_mul]
      exact mul_nonneg hgap hu
    have hthird_nonneg : 0 ≤ 2 * σ t + (1 - 2 * (r + m)) * γ t := by
      rw [hγ_power ht, hσ_power ht, ← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_nonneg hthird hu
    exact ⟨sub_nonneg.mpr (hσ'_nonpos.trans (mul_nonneg hP_nonneg hσ_nonneg)),
      add_nonneg (mul_nonneg (mul_nonneg hσ_nonneg hgap_nonneg) hthird_nonneg)
        (div_nonneg hσ''_nonneg (by norm_num))⟩
  have hbase := (theorem_4_4 t₀ r m f x γ b hf z hz hx hr hr_le le_rfl hm_hi
    hγ_smooth hb_smooth hγ_pos hγ_anti hb_pos hb_mono hlog hH1plus).1
  change HasRate (fun t => f (x t) - Optimization.minimumValue f)
    (fun t => ((pGamma t₀ (fun s => α / s ^ (1 - q)) t) ^ (2 * (q / 3)) *
      (Real.exp (μ * t ^ q)) ^ (1 / 3 : ℝ))⁻¹) at hbase
  rw [HasRate, Asymptotics.isBigO_iff] at hbase ⊢
  rcases hbase with ⟨C, hC⟩
  refine ⟨max C 0 * ‖Real.exp ((2 * α / 3) * t₀ ^ q)‖, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop t₀] with t htC ht
  rw [exp_power_weight_eq t₀ α μ q t ht₀ hq_pos ht] at htC
  rw [norm_mul] at htC
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have htq_nonneg : 0 ≤ t ^ q := Real.rpow_nonneg (le_of_lt ht_pos) _
  have hmq : μ * q ≤ μ := by
    nlinarith [mul_nonneg hμ (sub_nonneg.mpr hq)]
  have hexp : Real.exp (-((2 * α + μ) / 3) * t ^ q) ≤
      Real.exp (-((2 * α + μ * q) / 3) * t ^ q) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hnorm : ‖Real.exp (-((2 * α + μ) / 3) * t ^ q)‖ ≤
      ‖Real.exp (-((2 * α + μ * q) / 3) * t ^ q)‖ := by
    simpa [abs_of_pos (Real.exp_pos _)] using hexp
  have hconst : 0 ≤ ‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ := norm_nonneg _
  have hprod : 0 ≤ ‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ *
      ‖Real.exp (-((2 * α + μ) / 3) * t ^ q)‖ := mul_nonneg hconst (norm_nonneg _)
  calc
    ‖f (x t) - Optimization.minimumValue f‖ ≤ C * (‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ *
        ‖Real.exp (-((2 * α + μ) / 3) * t ^ q)‖) := htC
    _ ≤ max C 0 * (‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ *
        ‖Real.exp (-((2 * α + μ) / 3) * t ^ q)‖) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hprod
    _ ≤ max C 0 * (‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ *
        ‖Real.exp (-((2 * α + μ * q) / 3) * t ^ q)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hconst) (le_max_right _ _)
    _ = max C 0 * ‖Real.exp ((2 * α / 3) * t₀ ^ q)‖ *
        ‖Real.exp (-((2 * α + μ * q) / 3) * t ^ q)‖ := by ring

end AttouchBalhagChbaniRiahi2022
